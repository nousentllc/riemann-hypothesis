"""Compile the next original schedule in order, with one heavy build at a time."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

from verify import STANDARD, read_axioms, export


def build(name):
    module = Path(name + ".lean")
    target = module.with_suffix(".olean")
    log = module.with_suffix(".json")
    command = ["lean", "-o", target.name, module.name]
    if target.is_file() and log.is_file() and target.stat().st_mtime_ns >= module.stat().st_mtime_ns:
        receipt = json.loads(log.read_text())
        if receipt["exit"] == 0 and receipt["command"] == command:
            return
    subprocess.run([sys.executable, "check.py", name, "2700", *command], check=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--export-only", action="store_true")
    args = p.parse_args()
    if not args.export_only:
        for filename in sorted(Path().glob("SeedProof4_*.lean")):
            build(filename.stem.replace("Proof", "Numeric"))
            build(filename.stem)
        for filename in sorted(Path().glob("ProofFamily4_*.lean")):
            build(filename.stem.replace("Proof", "Numeric"))
            build(filename.stem)
        build("LowerChunk4")
    prefix = "FM06.Lower.C4."
    main = [prefix + v for v in ("closed", "sound", "all_blocks")]
    count = prefix + "row_count"
    axioms = read_axioms("LowerChunk4.log")
    assert all(axioms[r] == STANDARD for r in (*main,"FM06.LowerC4.contiguous_good"))
    assert axioms[count] == set()
    for filename in sorted(Path().glob("SeedProof4_*.log")):
        fallback = read_axioms(filename)
        assert fallback and all(x == STANDARD for x in fallback.values())
    print("Accepted the original 711-block chunk 4 Lean schedule", flush=True)
    export("LowerChunk4", [*main, count], "chunk4")


if __name__ == "__main__":
    main()
