"""Split chunk 4 into locally checked CRT and cutoff modules."""
from pathlib import Path
import re

CHUNK = 4
FAMILY = f"FM06.Lower.C{CHUNK}"
opts = ["set_option maxRecDepth 100000", "set_option maxHeartbeats 20000000"]
family_opts = ["open LLS.Check W03Uniform W03Analytic FM06.C11", *opts,
               "set_option exponentiation.threshold 2048"]


def save(name, lines):
    Path(name + ".lean").write_text("\n".join(lines).rstrip() + "\n")


def seed_shards():
    parts = re.findall(r"(?ms)^namespace Q(\d+)\n(.*?)^end Q\1\n", Path("LowerLift4.lean").read_text())
    locations = {}
    assert len(parts) == 291
    for start in range(0, len(parts), 28):
        shard = f"{start // 28:02d}"
        numeric_name = f"SeedNumeric4_{shard}"
        bridge_name = f"SeedProof4_{shard}"
        numeric = ["import LowerSeedArithmetic", f"namespace {FAMILY}", "open Ankeny.Checker", *opts]
        bridge = ["import SeedLift", f"import {numeric_name}", f"namespace {FAMILY}",
                  "open FM06.Search Ankeny.Checker", *opts]
        for modulus, body in parts[start:start+28]:
            locations[modulus] = bridge_name
            cutoff = re.search(r"gensFor \d+ (\d+) \d+", body)[1]
            for lines in (numeric, bridge):
                lines.append(f"namespace Q{modulus}")
            for line in body.splitlines():
                if line.startswith("def allowed"):
                    numeric += [line, f"theorem allowedCheck : FM06.SeedNumeric.allowedOK {modulus} {cutoff} allowed = true := by decide +kernel"]
                elif line.startswith("theorem ok"):
                    bridge.append(line.replace("(by decide +kernel)", "allowedCheck"))
                elif line.startswith("def words"):
                    numeric.append(line)
                elif "enlarge_seeds" in line:
                    prime_power, prior = re.search(r"\(n:=(\d+)\) \(ws:=words(\d+)\)", line).groups()
                    numeric.append(f"theorem step{prior} : FM06.SeedNumeric.valid {modulus} {prior} {prime_power} allowed words{prior} = true := by decide +kernel")
                    bridge.append(line.replace("(by decide +kernel)", f"step{prior}"))
                else:
                    bridge.append(line)
            for lines in (numeric, bridge):
                lines.append(f"end Q{modulus}")
        for lines in (numeric, bridge):
            lines.append(f"end {FAMILY}")
        save(numeric_name, numeric)
        save(bridge_name, bridge)
    return locations


def family_part(path, locations, chunk=4, expected_cutoffs=2):
    sums = {}
    numeric = ["import LowerNumeric"]
    name = path.stem
    numeric_name = name.replace("CertifiedFamily", "NumericFamily")
    heavy_name = name.replace("CertifiedFamily", "ProofFamily")
    heavy = []
    needed = set()
    for namespace, body in re.findall(r"(?ms)^namespace (FM06\.(?:LowerSum\S+|Lower\.C\d+\.N\d+))\n(.*?)^end \1\n", path.read_text()):
        if namespace.startswith("FM06.LowerSum"):
            expressions, proof = body.split("theorem cesaro", 1)
            numeric += [f"namespace {namespace}", expressions.strip(), f"end {namespace}"]
            sums[namespace] = "theorem cesaro" + proof.rstrip()
            continue
        cutoff = int(namespace.rsplit("N", 1)[-1])
        sum_name = f"FM06.LowerSum{chunk}_{cutoff}"
        numeric += [f"namespace {namespace}", "open LLS.Check", *opts, "set_option exponentiation.threshold 2048"]
        for line in body.strip().splitlines():
            if line.startswith(("def base", "def anchor", "theorem side", "theorem positiveK", "theorem room",
                                "def weights :", "theorem candidates_eq", "def rowData", "theorem rowDataOK", "def blocks")):
                line = line.replace("endpoints base 0 ", "{base with Lb :=")
                if line.startswith("def anchor"):
                    line += "}"
                line = line.replace("FM06.FiniteSieve", "FM06.Numeric").replace("FM06.LowerRows", "FM06.LightRows").replace(" : BlockList :=", " : List (Nat × Nat) :=")
                numeric.append(line)
        numeric += ["theorem numeric_valid : FM06.Numeric.weightsValid anchor = true := by decide +kernel",
                    "theorem numeric_weights : FM06.Numeric.costs anchor = weights := by decide +kernel",
                    f"end {namespace}"]
        heavy += [f"namespace {sum_name}", "open LLS.Check W03Uniform W03Analytic W03Uniform.Tables",
                  sums[sum_name], f"end {sum_name}",
                  f"namespace {namespace}", *family_opts,
                  body[body.index("theorem core_eq"):body.index("theorem side")].strip(),
                  "theorem weights_ok : wListOK anchor = true := by",
                  "  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]",
                  "  exact numeric_valid",
                  "theorem same_weights : wList anchor = weights := by",
                  "  rw [table anchor (by decide)]; exact numeric_weights"]
        cases = body[body.index("theorem family"):body.index("def rowData")].strip().replace("FM06.FiniteSieve", "FM06.Numeric")
        needed.update(locations[q] for q in re.findall(r"Q(\d+)\.fallback", cases))
        row_proof = body[body.index("theorem all_blocks :"):].strip().replace("FM06.LowerRows", "FM06.LightRows")
        row_proof = row_proof.replace("core_eq rfl ", "core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) ")
        heavy += [cases, row_proof, f"end {namespace}"]
    assert len(sums) == expected_cutoffs
    save(numeric_name, numeric)
    save(heavy_name, ["import LowerUnified", f"import {numeric_name}", *(f"import {p}" for p in sorted(needed)), *heavy])
    return heavy_name


def main():
    locations = seed_shards()
    parts = [family_part(p, locations) for p in sorted(Path().glob("CertifiedFamily4_*.lean"))]
    assert len(parts) == 20
    original = Path("LowerClosed4.lean").read_text()
    original = "\n".join(line for line in original.splitlines() if not line.startswith("import "))
    save("LowerChunk4", ["import LowerExtended", *(f"import {p}" for p in parts), original,
        "namespace FM06.LowerC4",
        "theorem contiguous_good (q : Nat) (lo : 1048576 ≤ q) (hi : q < 2^2500) : LLS.Good2 q := by",
        "  rcases lt_or_ge q 2097152 with h | h",
        "  · exact FM06.Lower.C4.sound q lo h",
        "  exact FM06.LowerExtended.contiguous_good q h hi",
        "#check contiguous_good",
        "#print axioms contiguous_good",
        "end FM06.LowerC4"])


if __name__ == "__main__":
    main()
