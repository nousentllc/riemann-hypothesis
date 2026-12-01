"""Export named Lean roots, time each checker, and require their acceptance messages."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess
import sys


def run(*args):
    subprocess.run([sys.executable,"check.py",*args],check=True)


def check_export(stem, module, roots, prefix, workers=1):
    run(prefix+"export","360","leanexport",module,"--",*roots)
    file=Path(prefix+"export.log")
    if file.stat().st_size==0:
        raise RuntimeError("Empty export")
    with ThreadPoolExecutor(max_workers=2) as pool:
        tasks=[pool.submit(run,prefix+"conron","10800","con-ron","--verified",f"--jobs={workers}","--progress=5000",str(file)),
               pool.submit(run,prefix+"leanchecker","10800","leanchecker","--from-export",str(file))]
        for task in tasks:
            task.result()
    assert "Lean default kernel accepts the solution" in Path(prefix+"leanchecker.log").read_text()
    assert "declarations (--verified)" in Path(prefix+"conron.log").read_text()
    with file.open('rb') as f:
        digest=hashlib.file_digest(f,'sha256').hexdigest()
    print(json.dumps({'target':stem,'bytes':file.stat().st_size,'sha256':digest}))
