"""Run both pinned export checkers on the exact frontier tests."""
from hashlib import file_digest
import json
from pathlib import Path
import re
import subprocess
import sys

root_pattern=r"'(FM06\.OrderWitness\.reaches_Q\d+_N\d+)' depends on axioms: \[([^\]]+)\]"
standard={"propext","Classical.choice","Quot.sound"}


def run(label, timeout, *args):
    subprocess.run([sys.executable, "check.py", label, str(timeout), *args], check=True)


def main():
    rows = []
    for filename in ("RemainingFrontier.log","OrderProduct.log"):
        rows += re.findall(root_pattern, Path(filename).read_text())
    roots = [n for n,s in rows if set(s.split(", "))==standard]
    assert len(roots)==16 and len(set(roots))==16
    module = "RemainingExport"
    label = "remaining-frontier"
    stream = label+"-export.log"
    run(module, 1800, "lean", "-o", module+".olean", module+".lean")
    run(label+"-export", 1800, "leanexport", module, "--", *roots)
    run(label+"-leanchecker", 7200, "leanchecker", "--from-export", stream)
    run(label+"-conron", 7200, "con-ron", "--verified", "--jobs=1", "--progress=5000", stream)
    assert "Lean default kernel accepts the solution" in Path(label+"-leanchecker.log").read_text()
    observed = re.search(r"accepted (\d+) declarations \(--verified\)",Path(label+"-conron.log").read_text())
    assert observed
    with Path(stream).open("rb") as f:
        digest = file_digest(f, "sha256").hexdigest()
    result = {"roots":roots,"standard_axioms":sorted(standard),"bytes":Path(stream).stat().st_size,
              "sha256":digest,"verified_declarations":int(observed[1]),
              **{v:json.loads(Path(label+"-"+v+".json").read_text()) for v in ("export","leanchecker","conron")}}
    Path(label+"-result.json").write_text(json.dumps(result,indent=2)+"\n")
    print("Exact verified roots",len(roots),flush=True)


if __name__=="__main__":
    main()
