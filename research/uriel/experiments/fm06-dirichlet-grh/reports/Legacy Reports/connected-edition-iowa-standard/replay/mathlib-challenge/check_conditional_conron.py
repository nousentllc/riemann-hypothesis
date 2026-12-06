"""Independently replay the identical conditionally scoped solution used by the Lake comparator."""
import json
import re
import resource
import subprocess
import sys
import time
from challenge_env import BIN,ENV,HERE,digest

def run():
    seed=json.loads((HERE/"macos-sandbox-preflight.json").read_text())
    stream=HERE/"ConditionalSolution.ndjson"
    expected=seed["solution_sha256"]
    if digest(stream)!=expected:raise ValueError("Conditional proof changed")
    log=HERE/"conditional-conron.stdout";err=HERE/"conditional-conron.stderr"
    cmd=[BIN/"con-ron","--verified",stream.name]
    start=time.monotonic()
    with log.open("wb") as o,err.open("wb") as e:
        status=subprocess.call(cmd,cwd=HERE,env=ENV,stdout=o,stderr=e)
    measurement=resource.getrusage(resource.RUSAGE_CHILDREN)
    rows=[m[1] for line in log.read_text().splitlines() if (m:=re.fullmatch(r"con-ron: accepted (\d+) declarations \(--verified\)",line))]
    post=digest(stream)
    record=dict(accepted=status==0 and len(rows)==1 and post==expected,exit=status,declarations=int(rows[0]) if len(rows)==1 else None,
                command=[cmd[0].name,*cmd[1:]],input_sha256=expected,post_sha256=post,bytes=stream.stat().st_size,
                checker_sha256=digest(cmd[0]),wall_seconds=time.monotonic()-start,user_seconds=measurement.ru_utime,
                system_seconds=measurement.ru_stime,max_rss_bytes=measurement.ru_maxrss*(1 if sys.platform=="darwin" else 1024),
                stdout_sha256=digest(log),stderr_sha256=digest(err))
    (HERE/"conditional-conron.json").write_text(json.dumps(record,indent=2)+"\n")
    if not record["accepted"]:raise SystemExit(1)
if __name__=="__main__":run()
