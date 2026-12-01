"""Build the actual upstream interval roots, export them and run both independent checker programs."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess
import sys


def run(*args):
    subprocess.run([sys.executable,"check.py",*args],check=True)


def check_export(stem, module, roots, prefix):
    run(prefix+"export","360","leanexport",module,"--",*roots)
    file=Path(prefix+"export.log")
    if file.stat().st_size==0:
        raise RuntimeError("Empty export")
    with ThreadPoolExecutor(max_workers=2) as pool:
        tasks=[pool.submit(run,prefix+"conron","10800","con-ron","--verified","--jobs=1","--progress=5000",str(file)),
               pool.submit(run,prefix+"leanchecker","10800","leanchecker","--from-export",str(file))]
        for task in tasks:
            task.result()
    assert "Lean default kernel accepts the solution" in Path(prefix+"leanchecker.log").read_text()
    assert "declarations (--verified)" in Path(prefix+"conron.log").read_text()
    with file.open('rb') as f:
        digest=hashlib.file_digest(f,'sha256').hexdigest()
    print(json.dumps({'target':stem,'bytes':file.stat().st_size,'sha256':digest}))


def main():
    run("block","900","lean","-o","Block113570441.olean","Block113570441.lean")
    run("interval","300","lean","-o","Interval.olean","Interval.lean")
    namespace="W03Uniform.B113570441."
    roots=[namespace+x for x in ("uniform_ok","block_ok","interval_sound")]
    txt=Path("interval.log").read_text()
    for name in roots:
        assert f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" in txt
    check_export("uniform-block","Interval",roots,"primary-")


if __name__=='__main__':
    main()
