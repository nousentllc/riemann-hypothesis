"""Test cross-stream replacement of a named axiom with its proof and perturb the resulting proof."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
from check_stream import run,sha
from link_export import make_suffix

HERE=Path(__file__).resolve().parent
ROOT="FM06.LinkTest.result"
PROVIDER="FM06.LinkTest.seed"

def main(a):
    b=a.bin.resolve()
    w=a.work.resolve()
    w.mkdir(exist_ok=True,parents=True)
    env=dict(os.environ,LEAN_PATH=str(w),LEAN_SYSROOT=str(b.parent),LEAN_NUM_THREADS="1")
    def build(mod,source,target,export):
        (w/(mod+".lean")).write_text(source)
        subprocess.run([b/"lean","-j1","-o",mod+".olean",mod+".lean"],cwd=w,env=env,check=True)
        with (w/export).open("wb") as out:
            subprocess.run([b/"leanexport",mod,"--",target],cwd=w,env=env,stdout=out,check=True)
    build("Standalone","theorem "+PROVIDER+" : True := True.intro\n",PROVIDER,"base.ndjson")
    build("Signature","axiom "+PROVIDER+" : True\n",PROVIDER,"interface.ndjson")
    build("Client","import Signature\ntheorem "+ROOT+" : True ∧ True := ⟨"+PROVIDER+", "+PROVIDER+"⟩\n",ROOT,"client.ndjson")
    with (w/"base.ndjson").open("rb") as inp,(w/"index.ndjson").open("wb") as out,(w/"counts.json").open("wb") as err:
        subprocess.run([a.indexer.resolve()],stdin=inp,stdout=out,stderr=err,check=True)
    subprocess.run(["zstd","-q","-f",str(w/"index.ndjson")],check=True)
    make_suffix(argparse.Namespace(template=w/"client.ndjson",counts=w/"counts.json",index=w/"index.ndjson.zst",
        output=w/"suffix.ndjson",audit=w/"link-audit.json",provider=PROVIDER,target=ROOT))
    data=(w/"base.ndjson").read_bytes()+(w/"suffix.ndjson").read_bytes()
    (w/"joined.ndjson").write_bytes(data)
    lines=data.splitlines(keepends=True)
    root=json.loads(lines[-1])
    root["thm"]["value"]=root["thm"]["type"]
    lines[-1]=json.dumps(root,sort_keys=True,separators=(",",":")).encode()+b"\n"
    (w/"mutant.ndjson").write_bytes(b"".join(lines))
    records={}
    for label in ("joined","mutant"):
        for chk in ("stock","con-ron"):
            records[label+"/"+chk]=run(b,w/(label+".ndjson"),w/(label+"-"+chk),chk)
            result=records[label+"/"+chk]
            if result["accepted"]!=(label=="joined") or (label=="mutant" and result["exit"]<=0):
                raise RuntimeError(f"Unexpected control verdict for {label} {chk}")
    (w/"tests.json").write_text(json.dumps(dict(scope="Small linked True-and-True theorem and ill-typed mutation",checks=records),indent=2)+"\n")
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("bin","work","indexer"):p.add_argument("--"+k,type=Path,required=True)
    main(p.parse_args())
