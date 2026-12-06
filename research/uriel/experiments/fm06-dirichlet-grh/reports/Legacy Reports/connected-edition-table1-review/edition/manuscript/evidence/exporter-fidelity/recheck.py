"""Replay both kernels, field inventories and normalized comparisons on the two small test suites."""
import argparse
import csv
import hashlib
import json
import os
import platform
import subprocess
from pathlib import Path
from time import perf_counter

ROOT = Path(__file__).resolve().parent

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def fields(text):
    rows = [r.split("\t", 2) for r in text.splitlines()]
    result = {(n,k): value for n,k,value in rows}
    if len(result) != len(rows):
        raise ValueError("Duplicate fields in the readback.")
    return result

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean_bin", type=Path)
    parser.add_argument("math_project", type=Path)
    args = parser.parse_args()
    lean_bin = args.lean_bin.resolve()
    math_project = args.math_project.resolve()
    demo = ROOT / "replay"
    saved = ROOT / "submission/results"
    out = ROOT / "results"
    out.mkdir(exist_ok=True)
    env = dict(os.environ, PATH=str(lean_bin)+os.pathsep+os.environ["PATH"])
    def call(argv, cwd, ok=(0,)):
        p = subprocess.run(argv, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if p.returncode not in ok:
            raise RuntimeError(f"{argv} returned {p.returncode}: {p.stderr.decode()[:1200]} {p.stdout.decode()[-500:]}")
        return p.stdout.decode(), p.returncode
    def lake(argv,cwd,ok=(0,)):
        return call([lean_bin/"lake","env",*argv],cwd,ok)
    root_names=["ExportOrder."+s for s in ("addExplicit","addImplicit","reflX","reflY","idInst","idDefault")]
    targets=[("forward",root_names),("reverse",root_names[::-1])]+[("alone_"+n.split(".")[-1],[n]) for n in root_names]
    math_targets=[("galois","Mathlib.Order.GaloisConnection.Defs","GaloisConnection.le_iff_le"),("prime","Mathlib.Data.Nat.Prime.Defs","Nat.Prime.two_le")]
    math_hashes={n:h for h,n in (l.split("  ") for l in (saved/"mathlib/exports.sha256").read_text().splitlines())}
    with (saved/"demo/summary.tsv").open() as f:
        expected={(r["exporter"],r["order"]):int(r["mismatched_fields"]) for r in csv.DictReader(f,delimiter="\t")}
    compiled=demo/".lake/build/bin"
    truth=fields(lake([compiled/"ground-truth",*root_names],demo)[0])
    assert truth==fields((saved/"demo/ground_truth.tsv").read_text()) and len(truth)==12
    observations=[]
    for name,module,roots,cwd in [*( (n,'Demo',roots,demo) for n,roots in targets),*((n,m,[r],math_project) for n,m,r in math_targets)]:
        for exporter,command in [("stock",lean_bin/"leanexport"),("patched",compiled/"patched-leanexport")]:
            stem=f"{exporter}_{name}"
            stream=out/(stem+".ndjson")
            start=perf_counter()
            with stream.open("wb") as f:
                proc=subprocess.run([lean_bin/"lake","env",command,module,"--",*roots],cwd=cwd,env=env,stdout=f,stderr=subprocess.PIPE)
            if proc.returncode:
                raise RuntimeError(proc.stderr.decode())
            elapsed=perf_counter()-start
            row=dict(case=name,exporter=exporter,bytes=stream.stat().st_size,sha256=sha(stream),export_seconds=elapsed)
            if module=="Demo":
                got=fields(call(["python3","-I",demo/"tools/decode.py",stream,*roots],demo)[0])
                want={k:v for k,v in truth.items() if k[0] in roots}
                assert set(want)==set(got)
                mismatch=sum(got[k]!=v for k,v in want.items())
                assert mismatch==expected[exporter,name]
                row["root_fields_changed"]=mismatch
                row["submitted_hash_match"]=sha(stream)==sha(saved/"demo"/stream.name)
            else:
                row["submitted_hash_match"]=sha(stream)==math_hashes[f"{name}_{exporter}.ndjson"]
            rt,rc=lake([compiled/"roundtrip",module,stream],cwd,(0,1))
            (out/(stem+".roundtrip.tsv")).write_text(rt)
            details=rt.splitlines()
            assert details[-1].startswith("SUMMARY\t")
            counts={k:int(v) for k,v in (x.split("=") for x in details[-1].split("\t")[1:])}
            assert len(details)-1==counts["structurally_different_fields"]
            assert all(s.endswith("eqv=true\tequal=false") for s in details[:-1])
            assert bool(rc)==bool(counts["structurally_different_fields"])
            if exporter=="patched": assert rc==0
            row.update(counts)
            for tag,cmd,token in [("stock_lean",[lean_bin/"leanchecker","--from-export",stream],"accepts"),("verified_con_ron",[lean_bin/"con-ron","--verified","--jobs=1",stream],"accepted")]:
                p=subprocess.run(cmd,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
                msg=p.stdout.decode().strip()
                assert p.returncode==0 and token in msg, (cmd,msg)
                row[tag]=dict(exit=p.returncode,message=msg)
            observations.append(row)
            print(stem,row["submitted_hash_match"],counts,flush=True)
            result=dict(host=platform.platform(),lean=call([lean_bin/"lean","--version"],demo)[0].strip(),checker_hashes={n:sha(lean_bin/n) for n in ["leanchecker","con-ron"]},cases=observations)
            (out/"replay.json").write_text(json.dumps(result,indent=2)+"\n")
if __name__=="__main__":
    main()
