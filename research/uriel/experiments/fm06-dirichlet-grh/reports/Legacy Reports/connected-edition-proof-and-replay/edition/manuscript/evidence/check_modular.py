"""Replay the exact arithmetic artifacts against Mathlib challenges with a shared bound."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream,"sha256").hexdigest()

def run(a):
    w=a.work.resolve()
    w.mkdir(parents=True,exist_ok=True)
    bin_dir=a.lean_bin.resolve()
    pkgs=a.packages.resolve()
    b_source=a.bound.resolve()
    conron=a.conron.resolve()
    cfg=json.loads((pkgs/"mathlib/lake-manifest.json").read_text())
    deps=[pkgs/d/".lake/build/lib/lean" for d in ["mathlib",*[r["name"] for r in cfg["packages"]]]]
    env=dict(os.environ,LEAN_SYSROOT=str(bin_dir.parent),LEAN_PATH=os.pathsep.join(map(str,[w,*deps])),LEAN_NUM_THREADS="1",MIMALLOC_GENERIC_COLLECT="1000000")
    assert "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in subprocess.check_output([bin_dir/"lean","--version"],text=True)
    assert subprocess.check_output(["git","-C",pkgs/"mathlib","rev-parse","HEAD"],text=True).strip()=="fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
    data=b_source.read_text()
    imports,rest=data.split("namespace Ankeny\n",1)
    bound,ignored=rest.split("end Ankeny",1)
    program="FM06.LogGap.unlimitedMiller"
    header={"bound_source_sha256":sha(b_source),"conron_sha256":sha(conron),"lean_sha256":sha(bin_dir/"lean"),"exporter_sha256":sha(bin_dir/"leanexport"),"artifacts":{}}
    for label,namespace,root,sol,identity,coefficient in [
        ("Bridge","Ankeny","FM06.Primality.referenceOfExactBachType",a.bridge,"072ace52e6483aadcac31c42b4e7b04fd5faa6916ea3f88f0b730ffcea8b528b",2),
        ("Mutation","Ankeny","FM06.Primality.referenceOfExactBachType",a.bridge,"072ace52e6483aadcac31c42b4e7b04fd5faa6916ea3f88f0b730ffcea8b528b",1),
        ("Arithmetic","Miller","FM06.LogGap.unlimitedMiller_iff_prime",a.arithmetic,"cde003c86ed230781afe65e087043c6f7b1c1e24b0b9b604f42a8713bc588b43",2)]:
        assert sha(sol)==identity
        src=w/(label+".lean")
        src.write_text(imports+"namespace "+namespace+"\n"+bound+"end "+namespace+"\n\n"+
                       f"axiom {program} : ℕ → Bool\ntheorem {root} (h : {namespace}.BachSubgroupBound {coefficient}) (n : ℕ) :\n    {program} n = true ↔ n.Prime := by sorry\n")
        target=w/(label+".ndjson")
        item={"solution_bytes":sol.stat().st_size,"solution_sha256":identity,"source_sha256":sha(src),"bound_definition_body_sha256":hashlib.sha256(bound.encode()).hexdigest()}
        for step,cmd,stdout in [
          ("compile",[bin_dir/"lean","-j1","-o",label+".olean",src.name],w/(label+"-compile.stdout")),
          ("export",[bin_dir/"leanexport",label,"--",root],target),
          ("compare",[conron,"--verified","--jobs=2","--compare","--",target.name,sol.resolve()],w/(label+"-compare.stdout"))]:
            start=time.monotonic()
            err=w/(label+"-"+step+".stderr")
            with stdout.open("wb") as f,err.open("wb") as e:
                ret=subprocess.run(cmd,cwd=w,env=env,stdout=f,stderr=e)
            item[step]={"exit":ret.returncode,"seconds":time.monotonic()-start,"command":[Path(cmd[0]).name,*[Path(x).name if os.path.isabs(x) else str(x) for x in cmd[1:]]],"stdout_sha256":sha(stdout),"stderr_sha256":sha(err)}
            if step!="compare" and ret.returncode:raise RuntimeError((label,step,stdout.read_text()[-900:],err.read_text()[-900:]))
        out=(w/(label+"-compare.stdout")).read_text()
        err=(w/(label+"-compare.stderr")).read_text()
        m=re.search(r"accepted (\d+) declarations, (\d+) axioms justified by the solution .*?\((\d+) declarations accepted\)",out)
        item["justified"]=[name for name in (root,program) if re.search(r"con-ron: (?:theorem|axiom|definition) "+re.escape(name)+r" justified by the solution",out)]
        if m:item["counts"]=list(map(int,m.groups()))
        item["expected_outcome_observed"]=(item["compare"]["exit"]==0 and m is not None and len(item["justified"])==2) if coefficient==2 else (item["compare"]["exit"]!=0 and root in (out+err) and "another type" in (out+err))
        item["challenge_sha256"]=sha(target)
        item["post_solution_sha256"]=sha(sol)
        assert item["post_solution_sha256"]==identity
        header["artifacts"][label]=item
        (w/"modular-comparison.json").write_text(json.dumps(header,indent=2)+"\n")
        print(label,item["compare"]["exit"],out[:550],err[:500],flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("work","lean-bin","packages","bound","conron","arithmetic","bridge"):p.add_argument("--"+name,type=Path,required=True)
    run(p.parse_args())
