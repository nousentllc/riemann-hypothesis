"""Generate exact singleton budgets and CRT word certificates on the original schedule."""

import argparse
from collections import Counter, deque
from contextlib import chdir
import csv
from fractions import Fraction as F
from itertools import groupby
import json
from math import ceil, gcd, isqrt, prod
from pathlib import Path
import sys


def weights(x, primes, logs):
    r = isqrt(x * 4**20)
    s, t = F(r, 2**20), F(r + 1, 2**20)
    lo, hi = logs(x, 1024)
    lower = (s + 1 + lo / 2) / (1 + F(1, x) - 2 / t)
    upper = (t + 1 + hi / 2) / (1 + F(1, x) - 2 / s)
    k = lower * (1 - F(1, x)) + lo / 2
    out = []
    for p in primes:
        if p > x:
            break
        p_lo, p_hi = logs(p, 1024)
        up = (hi - p_lo / 2)**2 / 2 + 2 * upper * p_hi / (p - 1)
        out.append((p, ceil((up + max(0, up - k * p_lo)) * 2**32)))
    return out


def families(start, stop, primes, logs, envelope):
    a = start
    rows = []
    while a < stop:
        b = min(stop, a + max(1, a >> 10))
        lo = logs(a, 1024)[0]
        x = int(2 * lo * lo)
        assert 64 <= x < 300
        rows.append(dict(a=a, b=b, x=x))
        a = b
    for x, group in groupby(rows, key=lambda row: row["x"]):
        group = list(group)
        a, b = group[0]["a"], group[-1]["b"]
        table = weights(x, primes, logs)
        _, base, k = envelope(x)
        assert k > 0
        budget = int((base - k * logs(b, 1024)[1]) * 2**32) - 1
        assert budget >= 0
        hits = [
            dict(q=q, x=x, cost=score)
            for q in range(a, b)
            if (score := sum(w for p, w in table if q % p == 0)) > budget
        ]
        yield dict(x=x, a=a, b=b, budget=budget, rows=group, weights=table, hits=hits)


def mask_states(modulus, words):
    generators = [prod(word) % modulus for word in words]
    target = sum(1 << r for r in range(modulus) if gcd(r, modulus) == 1)
    present = 2
    states = [present]
    for _ in range(modulus):
        before = present
        for residue in range(modulus):
            if present >> residue & 1:
                for g in generators:
                    present |= 1 << ((residue * g) % modulus)
        states.append(present)
        if present & target == target:
            return states
        if present == before:
            break
    raise ValueError(f"Seed words did not generate the units of {modulus}")


def primitive_word(n, words, primes):
    # Use an exact prime divisor and its Euler count. The stage generator supplies prime powers.
    prime = next(p for p in primes if n % p == 0)
    phi = n - n // prime
    tests = [phi // p for p in primes if phi % p == 0]
    residues = [prod(w) % n for w in words]
    work = deque([(1, [])])
    seen = {1}
    while work:
        residue, word = work.popleft()
        if all(pow(residue, exponent, n) != 1 for exponent in tests):
            return word
        for seed, letters in zip(residues, words, strict=True):
            new = residue * seed % n
            if new not in seen:
                work.append((new, word + letters))
                seen.add(new)
    raise ValueError(f"No primitive residue among the generated units of {n}")


EVEN_FALLBACKS = {
    (15360, 185): "FM06.Chunk0.EvenProbe.Q15360.fallback",
    (107520, 268): "FM06.Chunk0.EvenProbe.Q107520.fallback",
}


def render_lifts(name, namespace, fams, primes, find_words, render_order, mask_only, reuse_even,
                 *, wide=False, previous_stages=None):
    out = [
        "import Chunk0CRT", f"namespace {namespace}",
        "open LLS.Check Ankeny.Checker FM06.Search",
        "set_option maxRecDepth 100000", "set_option maxHeartbeats 20000000",
    ]
    witnesses = []
    order_rows = []
    imports = set()
    previous_stages = previous_stages or {}
    for family in fams:
        x = family["x"]
        for hit in family["hits"]:
            q = hit["q"]
            proof = EVEN_FALLBACKS.get((q, x)) if reuse_even else None
            if proof:
                out += [f"namespace Q{q}", f"theorem fallback : checkGen {q} {x} = true := {proof}", f"end Q{q}"]
                witnesses.append(dict(q=q, x=x, stages=[], reused_theorem=proof))
                continue
            stages = find_words(q, x, primes)
            orders = []
            for stage in stages:
                n, words = stage["n"], stage["words"]
                residues = tuple(prod(word) % n for word in words)
                previous = previous_stages.get((q, n, residues))
                if previous:
                    module, theorem = previous
                    stage.update(method="prior-order", theorem=theorem, sweeps=0)
                    imports.add(module)
                    continue
                states = mask_states(n, words)
                stage["sweeps"] = len(states) - 1
                stage["method"] = "mask"
                if not mask_only and n * stage["sweeps"] * max(1, len(words)) >= 512:
                    if n % 2:
                        stage["words"] = [primitive_word(n, words, primes)]
                        stage["method"] = "order"
                        orders.append(stage)
                    else:
                        stage["method"] = "checkpoint"
                        stage["mask_states"] = states
            if orders:
                order_rows.append(dict(q=q, stages=orders))
            allowed = sorted({p for s in stages for w in s["words"] for p in w})
            out += [
                f"namespace Q{q}", f"def allowed : List Nat := {allowed}",
                f"abbrev gs := gensFor {q} {x} {q}",
                "theorem ok : allowed ⊆ gs :=",
                ("  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)" if wide else
                 "  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)"),
                f"theorem level1 : Covers {q} gs 1 := initial_cover _ _",
            ]
            for stage in stages:
                m, n, words = (stage[key] for key in ("m", "n", "words"))
                rounds = stage["sweeps"]
                out.append(f"def words{m} : List (List Nat) := {words}")
                if stage["method"] == "order":
                    lift = f"lift_from_reaches (n:={n})"
                    check = f"FM06.OrderWitness.reaches_Q{q}_N{n}"
                elif stage["method"] == "prior-order":
                    lift = f"lift_from_reaches (n:={n})"
                    check = stage["theorem"]
                else:
                    lift = f"enlarge_with_mask (n:={n}) (rounds:={rounds})"
                    check = "(by decide +kernel)"
                    if stage["method"] == "checkpoint":
                        states = stage["mask_states"]
                        gens = f"gens{m}"
                        out.append(f"def {gens} : List Nat := words{m}.map fun w => w.prod % {n}")
                        for i, (before, after) in enumerate(zip(states, states[1:]), 1):
                            out += [
                                f"theorem sweep{m}_{i} : FM06.Chunk0.sweep {n} {gens} {before} = {after} := by decide +kernel",
                                f"theorem mask{m}_{i} : FM06.Chunk0.closeN {n} {gens} {i} 2 = {after} := by",
                                (f"  exact sweep{m}_1" if i == 1 else
                                 f"  rw [FM06.Chunk0.CRT.closeN_succ_right, mask{m}_{i-1}, sweep{m}_{i}]"),
                            ]
                        check = (f"(by change FM06.Chunk0.coversUnits {n} "
                                 f"(FM06.Chunk0.closeN {n} {gens} {rounds} 2) = true;"
                                 f" rw [mask{m}_{rounds}]; decide +kernel)")
                out += [
                    f"theorem level{m*n} : Covers {q} gs {m*n} :=",
                    f"  FM06.Chunk0.CRT.{lift} (words:=words{m})",
                    f"    level{m} ok (by decide) (by decide) (by decide) (by decide +kernel) {check}",
                ]
            out += [
                f"theorem fallback : checkGen {q} {x} = true := check_of_cover (by decide) level{q}",
                f"end Q{q}",
            ]
            witnesses.append(dict(q=q, x=x, stages=stages))
    if not mask_only:
        out[0] = "import Chunk0Stage"
        if order_rows:
            order_source = render_order(order_rows, 0).splitlines()
            out[1:1] = [line for line in order_source if not line.startswith("import ")]
        if any("reused_theorem" in row for row in witnesses):
            out.insert(1, "import Chunk0EvenProbe")
        out[1:1] = [f"import {module}" for module in sorted(imports)]
    Path(f"{name}.lean").write_text("\n".join(out + [f"end {namespace}", ""]))
    archived = witnesses
    if mask_only:
        archived = [dict(w, stages=[{k: v for k, v in s.items() if k != "method"}
                                   for s in w["stages"]]) for w in witnesses]
    Path(f"{name}.json").write_text(json.dumps(archived, separators=(",", ":")) + "\n")
    return witnesses


def render_result(prefix, namespace, lo, hi, fams, modules, balanced):
    x_values = [f["x"] for f in fams]
    block_count = sum(len(f["rows"]) for f in fams)
    blocks = balanced([f"N{x}.blocks" for x in x_values], lambda a, b: f"({a} ++ {b})")
    proofs = balanced([f"N{x}.all_blocks" for x in x_values], lambda a, b: f"(join {a} {b})")
    source = [f"import {name}" for name in modules]
    source += [
        "import Chunk0.Prefix", "import LLS.Bach2.Sound",
        f"namespace {namespace}",
        "open LLS.Check W03Uniform FM06.Chunk0",
        "set_option maxRecDepth 100000", "set_option maxHeartbeats 20000000",
        "theorem join {xs ys : BlockList} (a : accepted 1024 xs) (b : accepted 1024 ys) :",
        "    accepted 1024 (xs ++ ys) := by",
        "  intro p hp; exact (List.mem_append.mp hp).elim (a p) (b p)",
        f"def schedule : BlockList := {blocks}",
        f"theorem all_blocks : accepted 1024 schedule := {proofs}",
        f"theorem row_count : schedule.length = {block_count} := by decide +kernel",
        f"theorem linked_segment : linked 10 {hi} {lo} schedule = true := by decide +kernel",
        f"theorem go_segment : go 1024 10 {hi} {block_count+1} {lo} = true :=",
        f"  go_of_linked 1024 10 {hi} schedule {lo} {block_count+1} linked_segment all_blocks",
        "    (by rw [row_count]; decide)",
        f"theorem sound : ∀ q, {lo} ≤ q → q < {hi} → LLS.Good2 q := by",
        "  intro q hq hhi",
        f"  exact go_sound 1024 10 {hi} (by decide) {block_count+1} {lo} (by decide) go_segment q hq hhi",
        f"theorem linked_full : linkedTo 10 (2 ^ 17) {lo} {hi} schedule = true := by decide +kernel",
        f"theorem peel_tail (f : Nat) : go 1024 10 (2 ^ 17) (f + {block_count}) {lo} = true ↔",
        f"    go 1024 10 (2 ^ 17) f {hi} = true := by",
        "  rw [← row_count]",
        f"  exact ⟨go_tail_of_linkedTo _ _ _ _ _ {lo} {hi} linked_full,",
        f"    go_of_linkedTo _ _ _ _ _ {lo} {hi} linked_full all_blocks⟩",
        "#check go_segment", "#check sound", "#check peel_tail",
        "#print axioms all_blocks", "#print axioms go_segment", "#print axioms sound",
        "#print axioms peel_tail", f"end {namespace}", "",
    ]
    Path(f"{prefix}Segment.lean").write_text("\n".join(source))


def bounded_exception_proof(family, limit):
    """Check a wide family with multiple individually bounded integer scans."""
    a, b, budget, x = (family[key] for key in ("a", "b", "budget", "x"))
    ranges = [(lo, min(b, lo + limit)) for lo in range(a, b, limit)]
    result = f"sumDiv q (wList anchor) 0 ≤ {budget} ∨ Ankeny.Checker.checkGen q {x}=true"
    for i, (lo, hi) in enumerate(ranges):
        hits = [hit["q"] for hit in family["hits"] if lo <= hit["q"] < hi]
        yield (f"theorem candidates_eq{i} : FM06.Chunk0.CRT.budgetMisses "
               f"{lo} {hi} {budget} weights = {hits} := by decide +kernel")
        yield f"theorem familyPart{i} (q : Nat) (lo : {lo}≤q) (hi : q<{hi}) : {result} := by"
        yield "  rw [same_weights]"
        yield f"  rcases FM06.Chunk0.CRT.passes_or_mem (budget:={budget}) weights lo hi with good | bad"
        yield "  · exact .inl good"
        yield f"  · rw [candidates_eq{i}] at bad"
        if hits:
            yield "    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad"
            yield "    apply Or.inr"
            yield "    rcases bad with " + " | ".join("rfl" for _ in hits)
            for q in hits:
                yield f"    · exact Q{q}.fallback"
        else:
            yield "    simp at bad"
    yield f"theorem family (q : Nat) (lo : {a}≤q) (hi : q<{b}) : {result} := by"
    indent = "  "
    for i, (_, hi) in enumerate(ranges[:-1]):
        yield f"{indent}{'· ' if i else ''}by_cases bound{i} : q < {hi}"
        if i:
            indent += "  "
        yield f"{indent}· exact familyPart{i} q (by omega) bound{i}"
    yield f"{indent}· exact familyPart{len(ranges)-1} q (by omega) hi"


def use_linear_scan(lines, family):
    """Verify the exact set of exceptions with integer comparisons in Lean."""
    a, b, budget = (family[key] for key in ("a", "b", "budget"))
    if b-a > 256:
        start = next(i for i, line in enumerate(lines) if line.startswith("theorem candidates_eq"))
        stop = next(i for i, line in enumerate(lines) if line.startswith("def rowData"))
        yield from lines[:start]
        yield from bounded_exception_proof(family, 256)
        yield from lines[stop:]
        return
    misses = [row["q"] for row in family["hits"]]
    for line in lines:
        if line.startswith("theorem candidates_eq"):
            yield (
                f"theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses {a} {b} {budget} "
                f"weights = {misses} := by decide +kernel"
            )
        elif line.startswith("  have cnt :="):
            continue
        elif line == "  rw [same_weights] at cnt ⊢":
            yield "  rw [same_weights]"
        elif line.startswith("  rcases FM06.FiniteSieve.passes_or_mem"):
            yield f"  rcases FM06.Chunk0.CRT.passes_or_mem (budget:={budget}) weights lo hi with good | bad"
        else:
            yield line


def survey(fams, start, baseline, factors):
    ordered = [(r["a"], r["b"], r["x"]) for f in fams for r in f["rows"]]
    proposed = {(r["q"], r["x"]) for f in fams for r in f["hits"]}
    ranked = sorted([(max(factors(q)), q, x) for q, x in proposed], reverse=True)
    result = dict(
        original_blocks=len(ordered), cutoff_families=len(fams),
        shared_budget_fallback_rows=len(proposed),
        largest_local_factor_counts={
            str(bound): sum(n >= bound for n, _, _ in ranked)
            for bound in (256, 512, 1024, 2048, 4096, 8192, 16384)
        },
        largest_factor_modulus_cutoff=ranked[:12],
        status="numerical survey",
    )
    if baseline:
        upper = ordered[-1][1]
        with (baseline / "fallbacks_ge1024.csv").open() as source:
            exact = {(int(r["q"]), int(r["x"])) for r in csv.DictReader(source)
                     if start <= int(r["q"]) < upper}
        with (baseline / "blocks.csv").open() as source:
            original = [(int(r["a"]), int(r["b"]), int(r["x"])) for r in csv.DictReader(source)
                        if start <= int(r["a"]) < upper]
        assert exact <= proposed and ordered == original
        result.update(pointwise_fallback_rows=len(exact),
                      status="numerical survey with source-readback comparison")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("records", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--lo", type=int, default=1024)
    parser.add_argument("--hi", type=int, default=2048)
    parser.add_argument("--families-per-module", type=int, default=3)
    parser.add_argument("--survey-only", action="store_true")
    parser.add_argument("--baseline-csv-dir", type=Path)
    parser.add_argument("--mask-only", action="store_true")
    parser.add_argument("--reuse-even-probes", action="store_true",
                        help="Import the previously verified exact fallback for either matching modulus and cutoff.")
    parser.add_argument("--module-prefix", default="Chunk0")
    args = parser.parse_args()
    if args.reuse_even_probes and args.mask_only:
        parser.error("--reuse-even-probes uses order certificates and cannot be combined with --mask-only")
    records = args.records.resolve()
    target = args.out.resolve()
    target.mkdir(parents=True, exist_ok=True)
    sys.path[:0] = [str(records / "lower"), str(records / "uniform"), str(records / "chunk4")]
    from audit_envelope import envelope
    from generate import balanced, familysrc, gen_sums
    from generate_chunk import cesaro
    from render import literal
    from render_order_stages import render as render_order
    from scan import factors
    from seed_words import find_words
    from select_block import constants, logs, PRIMES

    fams = list(families(args.lo, args.hi, PRIMES, logs, envelope))
    if args.survey_only:
        print(json.dumps(survey(fams, args.lo, args.baseline_csv_dir, factors), indent=2))
        return
    lifts, modules = [], []
    prefix = args.module_prefix
    namespace = "FM06.Lower.C0" if prefix == "Chunk0" else f"FM06.Lower.C0.{prefix}"
    with chdir(target):
        sums = gen_sums(0, [f["x"] for f in fams], cesaro)
        for i, j in enumerate(range(0, len(fams), args.families_per_module)):
            part = fams[j:j+args.families_per_module]
            lift = f"{prefix}Lift{i:02}"
            name = f"{prefix}Family{i:02}"
            lifts.extend(render_lifts(lift, namespace, part, PRIMES, find_words, render_order,
                                      args.mask_only, args.reuse_even_probes))
            lines = ["import FamilyRows", f"import {lift}"]
            for fam in part:
                lines.extend(sums[fam["x"]])
                lines.extend(use_linear_scan(familysrc(0, fam, {}, logs, constants, literal, True), fam))
            text = "\n".join(lines) + "\n"
            if prefix != "Chunk0":
                text = text.replace("FM06.Lower.C0", namespace)
                text = text.replace("FM06.LowerSum0_", f"FM06.{prefix}Sum_")
            Path(f"{name}.lean").write_text(text)
            modules.append(name)
        render_result(prefix, namespace, args.lo, args.hi, fams, modules, balanced)
        Path("budgets.json").write_text(json.dumps(fams, separators=(",", ":")) + "\n")
        manifest = dict(
            lo=args.lo, hi=args.hi, families=len(fams), blocks=sum(len(f["rows"]) for f in fams),
            fallbacks=len(lifts), maximum_factor=max((s["n"] for w in lifts for s in w["stages"]), default=0),
            sweeps=dict(Counter(s["sweeps"] for w in lifts for s in w["stages"])),
        )
        if not args.mask_only:
            manifest["methods"] = dict(Counter(s["method"] for w in lifts for s in w["stages"]))
        if args.reuse_even_probes:
            manifest["reused_fallbacks"] = [w for w in lifts if "reused_theorem" in w]
        print(json.dumps(manifest, indent=2))


if __name__ == "__main__":
    main()
