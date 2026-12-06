"""Elaborate the distribution source against its named interface and export its proof application."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

HERE = Path(__file__).resolve().parent
TARGET = "FM06.Primality.decidesPrime"
def sha(p):
    with p.open("rb") as f: return hashlib.file_digest(f, "sha256").hexdigest()

def main(a):
    d = a.work.resolve()
    d.mkdir(exist_ok=True,parents=True)
    shutil.copyfile(HERE / "BachSignature.lean", d / "DischargedApplications.lean")
    shutil.copyfile(HERE / "ClosedPrimality.lean", d / "ClosedPrimality.lean")
    libs = [d, a.reference, a.lls/".lake/build/lib/lean"]
    libs.extend(x/".lake/build/lib/lean" for x in sorted((a.lls/".lake/packages").iterdir()))
    env=dict(os.environ, LEAN_PATH=os.pathsep.join(str(p.resolve()) for p in libs),
             LEAN_SYSROOT=str(a.bin.resolve().parent),LEAN_NUM_THREADS="1")
    results={}
    for module in ("DischargedApplications","ClosedPrimality"):
        start=time.monotonic()
        with (d/(module+".stdout")).open("wb") as out, (d/(module+".stderr")).open("wb") as err:
            subprocess.run([a.bin.resolve()/"lean","-j1","-o",module+".olean",module+".lean"],
                           cwd=d,env=env,stdout=out,stderr=err,check=True)
        results[module]=dict(seconds=time.monotonic()-start,source_sha256=sha(d/(module+".lean")),
                             stdout_sha256=sha(d/(module+".stdout")))
    start=time.monotonic()
    with (d/"template.ndjson").open("wb") as dst,(d/"export.stderr").open("wb") as err:
        subprocess.run([a.bin.resolve()/"leanexport","ClosedPrimality","--",TARGET],
                       cwd=d,env=env,stdout=dst,stderr=err,check=True)
    (d/"template-result.json").write_text(json.dumps(dict(elaboration=results,target=TARGET,
        scope="Template export, includes the local Bach interface axiom; ineligible as a final proof.",
        sha256=sha(d/"template.ndjson"),bytes=(d/"template.ndjson").stat().st_size,
        export_seconds=time.monotonic()-start,exporter_sha256=sha(a.bin/"leanexport")),indent=2)+"\n")
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("work","reference","lls","bin"):p.add_argument("--"+name,type=Path,required=True)
    main(p.parse_args())
