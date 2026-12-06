"""Use the remaining, already rented slot only after the stock result is saved off the VM.

Invoke from the guest with the digest of the downloaded stock receipt; no changes to the VM lifecycle.
"""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

ROOT = Path("/srv/fm06-applications")
OUT = Path("/tmp/fm06-compare-evidence")
CHALLENGE_SHA = "9c3e8115a55d359b35ac28c2114c304ba840f585fedd55e5adc8395c417e636a"
ARCHIVE_SHA = "47e2d2902126c366885cad042b304b0d8951603392671889051f57f08c7196cf"
SOLUTION_SHA = "622184b4e2dd53b619a7d1ad1e0e6f50b833fafac08a4586c22254d2599d5717"
BINARY_SHA = "0e1c67897098eba513f88b16305e24dfd64b35693e7a880f6a2d90c3006cc41b"
NAMES = ["FM06.ProviderReplay.bach","FM06.ProviderReplay.miller"]

def sha(p):
    with p.open("rb") as h:return hashlib.file_digest(h,"sha256").hexdigest()

def utc():
    return datetime.datetime.now(datetime.timezone.utc)

def save(label, data):
    dest=OUT/(label+".json")
    tmp=dest.with_suffix(".tmp")
    tmp.write_text(json.dumps(data,indent=2)+"\n")
    tmp.replace(dest)

def run(stock_sha, deadline):
    until=datetime.datetime.fromisoformat(deadline)
    if until.tzinfo is None or (until-utc()).total_seconds()<43*60:
        raise ValueError("Outside the remaining compare window")
    receipt=ROOT/"pure-receipts/pure-stock-verdict.json"
    if sha(receipt)!=stock_sha or json.loads(receipt.read_text())["postcheck_sha256"]!=SOLUTION_SHA:
        raise ValueError("Stock receipt differs from saved copy")
    if any(p.read_text().strip()=="leanchecker" for p in Path("/proc").glob("[0-9]*/comm") if p.exists()):
        raise ValueError("A stock checker is still running")
    OUT.mkdir(mode=0o700,exist_ok=False)
    compressed=Path("/tmp/fm06-mathlib-challenge-9c3e8115.ndjson.zst")
    challenge=OUT/"challenge.ndjson"
    solution=ROOT/"three-axiom.ndjson"
    binary=ROOT/"con-ron-source"
    if sha(binary)!=BINARY_SHA or sha(compressed)!=ARCHIVE_SHA or sha(solution)!=SOLUTION_SHA:
        raise ValueError("Source identity differs")
    with challenge.open("xb") as h:
        subprocess.run(["zstd","-qdc","--",str(compressed)],stdout=h,check=True)
    if sha(challenge)!=CHALLENGE_SHA:raise ValueError("Challenge digest differs")
    cmd=[str(binary),"--verified","--jobs=4","--compare","--",str(challenge),str(solution)]
    save("started",dict(utc=utc().isoformat(),args=cmd,challenge_sha256=CHALLENGE_SHA,solution_sha256=SOLUTION_SHA,
                        source_binary_sha256=BINARY_SHA,stock_receipt_sha256=stock_sha))
    started=time.monotonic()
    with (OUT/"stdout.log").open("w") as out,(OUT/"stderr.log").open("w") as err:
        with subprocess.Popen(cmd,stdout=out,stderr=err) as proc:
            _,status,usage=os.wait4(proc.pid,0)
            proc.returncode=os.waitstatus_to_exitcode(status)
    elapsed=time.monotonic()-started
    lines=(OUT/"stdout.log").read_text().splitlines()
    matches=[m.groups() for line in lines if (m:=re.fullmatch(
        r"con-ron: accepted (\d+) declarations, (\d+) axioms justified by the solution .+ \((\d+) declarations accepted\) \(--verified\)",line))]
    justified=[name for name in NAMES if any(name in line and " justified by the solution" in line for line in lines)]
    post_solution=sha(solution);post_challenge=sha(challenge)
    accepted=(proc.returncode==0 and len(matches)==1 and len(justified)==2 and post_solution==SOLUTION_SHA and post_challenge==CHALLENGE_SHA)
    save("verdict",dict(utc=utc().isoformat(),exit=proc.returncode,accepted=accepted,stdout=lines,
         declarations=matches,justified=justified,post_solution_sha256=post_solution,post_challenge_sha256=post_challenge,
         wall_seconds=elapsed,user_seconds=usage.ru_utime,system_seconds=usage.ru_stime,
         max_rss_bytes=1024*usage.ru_maxrss,stdout_sha256=sha(OUT/"stdout.log"),stderr_sha256=sha(OUT/"stderr.log")))
    return 0 if accepted else 1
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("saved_stock_receipt_sha256")
    p.add_argument("scheduled_deletion_utc")
    a=p.parse_args()
    raise SystemExit(run(a.saved_stock_receipt_sha256,a.scheduled_deletion_utc))
