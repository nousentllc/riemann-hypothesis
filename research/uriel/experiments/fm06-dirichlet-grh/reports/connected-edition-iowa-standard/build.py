"""Build the distributed standalone paper. Optionally compare with a second source-only build."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

SLUG="FM06-The-Finite-Proof-and-the-Open-Premise"

def build(directory,engine):
    env=dict(os.environ)
    env.update(SOURCE_DATE_EPOCH=str(int(datetime(2026,12,4,tzinfo=timezone.utc).timestamp())),
               FORCE_SOURCE_DATE="1",TZ="UTC")
    for _ in range(3):
        with (directory/"build-latest.log").open("wb") as output:
            subprocess.run([engine,"-interaction=nonstopmode","-halt-on-error",SLUG+".tex"],
                           env=env,cwd=directory,stdout=output,stderr=subprocess.STDOUT,check=True)
    return hashlib.sha256((directory/(SLUG+".pdf")).read_bytes()).hexdigest()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--engine",default="lualatex")
    p.add_argument("--directory",type=Path,default=Path(__file__).resolve().parent)
    p.add_argument("--verify-copy",action="store_true")
    a=p.parse_args()
    digest=build(a.directory,a.engine)
    report=dict(edition=SLUG,compiler=subprocess.check_output([a.engine,"--version"],text=True).splitlines()[0],
                pdf_sha256=digest,source_date_utc="2026-12-04T00:00:00Z")
    if a.verify_copy:
        with TemporaryDirectory() as copy_path:
            copied=Path(copy_path)
            for name in (SLUG+".tex","Nous Black.png","figures/linux-cohort.pdf","figures/export-growth.pdf","figures/solo-resources.pdf","figures/on-demand-resources.pdf","figures/application-resources.pdf"):
                (copied/name).parent.mkdir(parents=True,exist_ok=True)
                shutil.copyfile(a.directory/name,copied/name)
            second=build(copied,a.engine)
            if second!=digest:
                raise ValueError("The fresh build PDF digest differed: "+second)
        report["source_only_fresh_build_byte_identical"]=True
    (a.directory/"standalone-build.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report))
if __name__=="__main__":
    main()
