"""Recover the closed proof locally, bind every byte to its accepted hash, and select raw records."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import threading
import time
from challenge_env import HERE,digest

EXPECTED="622184b4e2dd53b619a7d1ad1e0e6f50b833fafac08a4586c22254d2599d5717"
SIZE=62113469673

def run(archive, recovery):
    sys.path.insert(0, str(recovery))
    from rebuild_applications import parse_plan,feed_reference,decompress
    plan=archive/"three-axiom.plan"
    delta=archive/"three-axiom.delta.zst"
    base=archive/"provider.ndjson.zst"
    spans,expected_size=parse_plan(plan)
    if expected_size!=SIZE or shutil.disk_usage(HERE).free<5*2**30:
        raise ValueError("Unexpected proof length or insufficient scratch disk")
    selector=HERE/"select_records"
    subprocess.run(["c++","-std=c++20","-O3",str(HERE/"select_records.cc"),"-o",str(selector)],check=True)
    reader,writer=os.pipe()
    errors=[];cache=[]
    def feed():
        try:
            with os.fdopen(writer,"wb") as dst:cache.append(feed_reference(base,spans,dst,HERE))
        except Exception as e:errors.append(e)
    start=time.monotonic()
    out=HERE/"closed-scope.ndjson"
    with decompress(delta) as patch, subprocess.Popen([archive/"proof_delta","decode-ordered",f"/dev/fd/{reader}"],
            stdin=patch.stdout,stdout=subprocess.PIPE,pass_fds=(reader,)) as decoder:
        os.close(reader);patch.stdout.close()
        thread=threading.Thread(target=feed);thread.start()
        try:
            with out.open("wb") as dst,(HERE/"selection.log").open("w") as log,subprocess.Popen(
                    [selector,HERE/"ClosedChallenge.ndjson"],stdin=subprocess.PIPE,stdout=dst,stderr=log) as extractor:
                h=hashlib.sha256();count=0
                while data:=decoder.stdout.read(1<<22):
                    h.update(data);count+=len(data);extractor.stdin.write(data)
                    if count//(1<<30)!=(count-len(data))//(1<<30):
                        print(f"{count} / {SIZE} bytes",flush=True)
                        if shutil.disk_usage(HERE).free<2*2**30:raise RuntimeError("Scratch reserve reached")
                extractor.stdin.close()
                if extractor.wait():raise RuntimeError("Statement selection failed")
        finally:
            decoder.stdout.close()
        if decoder.wait() or patch.wait():raise RuntimeError("Archive decoder failed")
        thread.join()
    if errors:raise errors[0]
    if h.hexdigest()!=EXPECTED or count!=SIZE:raise ValueError("Full stream identity failed")
    receipt=dict(full_sha256=h.hexdigest(),full_bytes=count,projected_sha256=digest(out),projected_bytes=out.stat().st_size,
                 challenge_sha256=digest(HERE/"ClosedChallenge.ndjson"),selector_source_sha256=digest(HERE/"select_records.cc"),
                 decoder_source_sha256=digest(recovery/"proof_delta.cc"),elapsed_seconds=time.monotonic()-start,
                 cached_reference_bytes=cache[0])
    (HERE/"closed-selection.json").write_text(json.dumps(receipt,indent=2)+"\n")
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--archive",type=Path,required=True);p.add_argument("--recovery",type=Path,required=True)
    a=p.parse_args();run(a.archive.resolve(),a.recovery.resolve())
