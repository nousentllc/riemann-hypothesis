"""Amortize the library imports by grouping cutoff proofs after the completed batches."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re

from build_chunk4 import build
from verify import STANDARD, read_axioms
from replay_existing4 import launch


def layout(keep):
    families = sorted(Path().glob("ProofFamily4_*.lean"))
    assert len(families) == 20
    used = [p.stem for p in families[:keep]]
    for start in range(keep, len(families), 4):
        combined = []
        imports = set()
        for path in families[start:start+4]:
            lines = path.read_text().splitlines()
            imports.update(s for s in lines if s.startswith("import "))
            combined += [s for s in lines if not s.startswith("import ")]
        name = f"Group4_{start:02d}"
        Path(name+".lean").write_text("\n".join(sorted(imports) + combined)+"\n")
        used.append(name)
    original = Path("LowerChunk4.lean").read_text()
    matched, count = re.subn(r"^(?:import ProofFamily4_\d+\n)+",
                           "".join(f"import {name}\n" for name in used), original, count=1, flags=re.M)
    assert count==1
    Path("LowerGrouped4.lean").write_text(matched)
    Path("chunk4-layout.json").write_text(json.dumps({"reused":keep,"families":used},indent=2)+"\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--keep",type=int)
    parser.add_argument("--render-only",action="store_true")
    args = parser.parse_args()
    if args.keep is not None:
        if not 0 <= args.keep <= 20:
            parser.error("Expected a saved cutoff batch count between 0 and 20")
        layout(args.keep)
    if args.render_only:
        return
    grouping = json.loads(Path("chunk4-layout.json").read_text())
    for p in sorted(Path().glob("SeedProof4_*.lean")):
        build(p.stem.replace("Proof","Numeric"))
        build(p.stem)
    with ThreadPoolExecutor(max_workers=2) as jobs:
        results = list(jobs.map(build, [x.stem for x in sorted(Path().glob("NumericFamily4_*.lean"))]))
        assert len(results) == 20
    for name in grouping["families"]:
        build(name)
    build("LowerGrouped4")
    prefix = "FM06.Lower.C4."
    main = [prefix + s for s in ("closed","sound","all_blocks")]
    count = prefix + "row_count"
    axioms = read_axioms("LowerGrouped4.log")
    assert all(axioms[r] == STANDARD for r in (*main,"FM06.LowerC4.contiguous_good"))
    assert axioms[count] == set()
    assumptions = {name:value for p in Path().glob("SeedProof4_*.log") for name,value in read_axioms(p).items()}
    assert len(assumptions) == 291 and all(value == STANDARD for value in assumptions.values())
    print("Accepted the original 711-block chunk 4 Lean schedule", flush=True)
    launch()


if __name__ == "__main__":
    main()
