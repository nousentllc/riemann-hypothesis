"""Rerun the archived source audit, finite control survey, and adapter suite in scratch space."""
import argparse
import filecmp
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources", type=Path, required=True, help="FM06 private_sources with pinned, built dependencies")
    parser.add_argument("--out", type=Path, required=True, help="New receipt directory")
    args = parser.parse_args()
    sources = args.sources.resolve(strict=True)
    args.out.mkdir(parents=True, exist_ok=False)
    original = ROOT / "records/baseline"
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp) / "FM06"
        case = work / "research/uriel/experiments/fm06-dirichlet-grh"
        case.mkdir(parents=True)
        for name in ("scripts","tests","evidence"):
            shutil.copytree(original/name,case/name)
        (case/"logs").mkdir()
        (work/"private_sources").symlink_to(sources, target_is_directory=True)
        suite = ["scripts/finite_audit.py","tests/test_adapter.py"]
        for script in suite:
            with (args.out/(Path(script).stem+".log")).open("wb") as out:
                subprocess.run([sys.executable,str(case/script)],cwd=case,stdout=out,
                               stderr=subprocess.STDOUT,check=True)
        compared = {}
        for name in ("finite-range-manifest.json","verified-source-files.json","subgroup-controls.csv","dependency-license-manifest.json"):
            a, b = original/"evidence"/name, case/"evidence"/name
            if name.endswith(".csv"):
                same = filecmp.cmp(a,b,shallow=False)
            else:
                same = json.loads(a.read_text()) == json.loads(b.read_text())
            compared[name] = same
        for name in ("subgroup-controls.json","adapter-tests.json"):
            out = json.loads((case/"logs"/name).read_text())
            old = json.loads((original/"logs"/name).read_text())
            for k in ("wall_seconds","core_seconds"):
                old.pop(k,None)
                out.pop(k,None)
            compared[name] = old == out
            shutil.copyfile(case/"logs"/name,args.out/name)
        (args.out/"comparison.json").write_text(json.dumps(compared,indent=2)+"\n")
        print(json.dumps(compared))
        raise SystemExit(0 if all(compared.values()) else 1)


if __name__=="__main__":
    main()
