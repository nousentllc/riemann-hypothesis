"""Distinguish a local binder label change from a proof-body substitution on a small export."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
from check_stream import run

def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def main(a):
    a.output.mkdir(exist_ok=True,parents=True)
    before=a.controls/"joined.ndjson"
    after=a.output/"renamed.ndjson"
    replacements=0
    with before.open("rb") as src, after.open("wb") as dst:
        for line in src:
            v=json.loads(line)
            if v.get("ie")==49 and v.get("lam",{}).get("name")==16:
                v["lam"]["name"]=15
                line=json.dumps(v,sort_keys=True,separators=(",",":")).encode()+b"\n"
                replacements+=1
            dst.write(line)
    if replacements!=1:raise ValueError("Unexpected control fixture")
    result={"source_sha256":digest(before),"renamed_sha256":digest(after),"tests":{}}
    for label,filename,mode,want in [("exact_unchanged",before,[],0),("exact_rename",after,[],1),
              ("normalized_rename",after,["--erase-binder-names"],0),
              ("normalized_invalid_proof",a.controls/"mutant.ndjson",["--erase-binder-names"],1)]:
        with filename.open("rb") as f:
            d=json.loads(subprocess.check_output([a.binary,before,*mode],stdin=f))
            if d["different_groups"]!=want:raise ValueError((label,d))
            result["tests"][label]=d
    for role,path in [("stock",a.stock),("con-ron",a.conron)]:
        stem=a.output/("renamed-"+role)
        run(path,after,stem,role)
        if not json.loads(stem.with_suffix(".json").read_text())["accepted"]:raise ValueError(role)
    (a.output/"binder-controls.json").write_text(json.dumps(result,indent=2)+"\n")
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("controls","output","binary","stock","conron"):p.add_argument("--"+k,type=Path,required=True)
    main(p.parse_args())
