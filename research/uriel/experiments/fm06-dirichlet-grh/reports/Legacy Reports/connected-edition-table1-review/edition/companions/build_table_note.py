"""Rebuild the Table 1 note from its source and title-page figure."""
from pathlib import Path
import argparse
import hashlib
import os
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--engine", default="lualatex")
parser.add_argument("--output", type=Path, default=here / "Bach-Huelsbergen-Table-1.pdf")
args = parser.parse_args()
env = dict(os.environ, SOURCE_DATE_EPOCH="1796428800", FORCE_SOURCE_DATE="1", TZ="UTC")
with tempfile.TemporaryDirectory() as folder:
    build = Path(folder)
    for name in ("Bach-Huelsbergen-Table-1.tex", "Nous Black.png"):
        shutil.copyfile(here / name, build / name)
    for _ in range(3):
        run = subprocess.run([args.engine, "-interaction=nonstopmode", "-halt-on-error", "Bach-Huelsbergen-Table-1.tex"],
                             env=env, cwd=build, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if run.returncode:
            raise RuntimeError(run.stdout.decode(errors="replace")[-5000:])
    log = (build / "Bach-Huelsbergen-Table-1.log").read_text()
    for message in ("undefined references", "Overfull \\hbox", "Missing character:", "Rerun to get"):
        if message in log:
            raise ValueError(message)
    shutil.copyfile(build / "Bach-Huelsbergen-Table-1.pdf", args.output)
print(hashlib.sha256(args.output.read_bytes()).hexdigest())
