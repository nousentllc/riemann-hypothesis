"""Run a checker and preserve the input identity, elapsed resources, output and terminal status."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()

def run(binpath, stream, out, checker):
    out.parent.mkdir(exist_ok=True,parents=True)
    binary=binpath / ("leanchecker" if checker=="stock" else "con-ron")
    cmd=[binary,"--from-export" if checker=="stock" else "--verified",stream]
    start=time.monotonic()
    with out.with_suffix(".stdout").open("wb") as fo,out.with_suffix(".stderr").open("wb") as fe:
        with subprocess.Popen(cmd,stdout=fo,stderr=fe,env=dict(os.environ,LEAN_NUM_THREADS="1",MIMALLOC_GENERIC_COLLECT="1000000")) as proc:
            _,status,u=os.wait4(proc.pid,0)
            proc.returncode=os.waitstatus_to_exitcode(status)
    raw="\n".join(out.with_suffix(s).read_text(errors="replace") for s in (".stdout",".stderr"))
    found = re.search(r"con-ron: accepted ([0-9]+) declarations \(--verified\)",raw)
    accepted=proc.returncode==0 and (bool(found) if checker=="con-ron" else "Lean default kernel accepts the solution" in raw)
    record=dict(checker=checker,input_sha256=sha(stream),input_bytes=stream.stat().st_size,binary_sha256=sha(binary),
         command=[binary.name,cmd[1],stream.name],exit=proc.returncode,accepted=accepted,wall_seconds=time.monotonic()-start,
         peak_rss_bytes=u.ru_maxrss*(1 if sys.platform=="darwin" else 1024),user_seconds=u.ru_utime,system_seconds=u.ru_stime,
         declarations=int(found.group(1)) if found else None,stdout_sha256=sha(out.with_suffix(".stdout")),stderr_sha256=sha(out.with_suffix(".stderr")))
    out.with_suffix(".json").write_text(json.dumps(record,indent=2)+"\n")
    return record
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("bin","stream","out"):p.add_argument("--"+k,required=True,type=Path)
    p.add_argument("--checker",choices=("stock","con-ron"),required=True)
    a=p.parse_args()
    if not run(a.bin,a.stream,a.out,a.checker)["accepted"]:sys.exit(1)
