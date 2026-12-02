"""Generate the remaining original LLS chunks from frozen inputs."""
import argparse
from collections import Counter
from contextlib import chdir
from hashlib import file_digest
import json
from pathlib import Path
import re
import sys

def digest(path):
    with path.open("rb") as src:
        return file_digest(src, "sha256").hexdigest()


def frontier_proofs(frontier):
    proofs = {}
    for name in ("RemainingFrontier", "OrderProduct"):
        source = frontier / f"{name}.lean"
        for q, n, residues in re.findall(
            r"theorem reaches_Q(\d+)_N(\d+) : reachesAll \d+ (\[[^\]]*\]) = true",
            source.read_text(),
        ):
            proofs[int(q), int(n), tuple(json.loads(residues))] = (
                name, f"FM06.OrderWitness.reaches_Q{q}_N{n}",
            )
    assert len(proofs) == 16
    return proofs


def generate(chunk, output, surveys, frontier):
    from generate import familysrc, gen_sums, schedule
    from generate_chunk import cesaro
    from generate_chunk0 import render_lifts
    from render import literal
    from render_chunk4 import family_part
    from render_order_stages import render as render_order
    from scan import RANGES
    from select_block import constants, logs, PRIMES

    survey_file = surveys / f"survey{chunk}.json"
    seed_file = surveys / f"seeds{chunk}.json"
    families = json.loads(survey_file.read_text())
    saved = json.loads(seed_file.read_text())
    seeds = {(w["q"], w["x"]): w["stages"] for w in saved}
    hits = {(h["q"], f["x"]) for f in families for h in f["hits"]}
    assert seeds.keys() == hits
    lo, hi = RANGES[chunk]
    cursor = lo
    for row in (row for family in families for row in family["rows"]):
        assert row["a"] == cursor and row["b"] == min(hi, cursor + max(1, cursor >> 10))
        assert int(2 * logs(cursor, 1024)[0] ** 2) == row["x"]
        cursor = row["b"]
    assert cursor == hi
    proofs = frontier_proofs(frontier)
    locations = {}
    witnesses = []
    numeric, heavy, lifts = [], [], []
    ns = f"FM06.Lower.C{chunk}"
    output.mkdir(parents=True, exist_ok=False)
    with chdir(output):
        # Small groups allow local compilation without one enormous elaboration.
        for index, start in enumerate(range(0, len(families), 2)):
            group = families[start:start + 2]
            name = f"RemainingLift{chunk}_{index:02d}"
            lifts.append(name)
            distinct = [dict(f, hits=list({h["q"]: h for h in f["hits"]}.values())) for f in group]
            ss = render_lifts(name, ns, distinct, PRIMES,
                              lambda q, x, _: seeds[q, x], render_order, False, False,
                              wide=True, previous_stages=proofs)
            witnesses.extend(ss)
            locations.update({str(w["q"]): name for w in ss})
        sums = gen_sums(chunk, [f["x"] for f in families], cesaro)
        for index, start in enumerate(range(0, len(families), 2)):
            group = families[start:start + 2]
            path = Path(f"CertifiedFamily{chunk}_{index:02d}.lean")
            source = []
            for family in group:
                source.extend(sums[family["x"]])
                source.extend(familysrc(chunk, family, {}, logs, constants, literal, True))
            path.write_text("\n".join(source) + "\n")
            proof = family_part(path, locations, chunk=chunk, expected_cutoffs=len(group))
            heavy.append(proof)
            numeric.append(proof.replace("ProofFamily", "NumericFamily"))
            path.unlink()
        schedule(chunk, families, heavy, True)
        methods = Counter(s["method"] for w in witnesses for s in w["stages"])
        reused = sorted({s["theorem"] for w in witnesses for s in w["stages"] if s["method"] == "prior-order"})
        counts = {1: 5, 2: 8, 3: 3}
        assert len(reused) == methods["prior-order"] == counts[chunk]
        assert len(witnesses) == len(seeds)
        data = dict(chunk=chunk, interval=[lo,hi], blocks=sum(len(f["rows"]) for f in families),
                    cutoffs=[f["x"] for f in families], exceptions=len(seeds),
                    methods=methods, reused_frontier_proofs=reused,
                    inputs={p.name: digest(p) for p in (survey_file, seed_file, frontier/"RemainingFrontier.lean",
                                                        frontier/"OrderProduct.lean")},
                    modules=dict(lifts=lifts, numeric=numeric, families=heavy, target=f"LowerClosed{chunk}"))
        data["generated_sha256"] = {p.name: digest(p) for p in sorted(Path.cwd().iterdir())}
        Path("generation.json").write_text(json.dumps(data, indent=2) + "\n")
        print(json.dumps({k:v for k,v in data.items() if k not in ("modules","generated_sha256","cutoffs","inputs")}), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for spec in ("records", "surveys", "frontier", "output"):
        parser.add_argument(spec, type=Path)
    parser.add_argument("chunks", nargs="+", type=int, choices=(1,2,3))
    args = parser.parse_args()
    records = args.records.resolve()
    sys.path[:0] = [str(records / name) for name in ("chunk0","lower","chunk4","uniform")]
    for chunk in args.chunks:
        generate(chunk, args.output.resolve()/f"chunk{chunk}", args.surveys.resolve(), args.frontier.resolve())
