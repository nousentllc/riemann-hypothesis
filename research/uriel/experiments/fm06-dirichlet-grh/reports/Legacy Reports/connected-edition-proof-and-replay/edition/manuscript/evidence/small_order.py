"""Control whether export order can change shared declarations from one compiled module."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def walk(path):
    names={0:""}
    expr={}
    roots={}
    for line in path.read_bytes().splitlines():
        r=json.loads(line)
        if "in" in r:
            x=r.get("str",r.get("num"));part=str(x.get("str",x.get("i")))
            names[r["in"]]=(names[x["pre"]]+"."+part).lstrip(".")
        if "ie" in r:expr[r.pop("ie")]=r
        if "def" in r and names[r["def"]["name"]].startswith("FM06.Traversal."):
            def chain(i):
                result=[]
                while "lam" in expr[i] or "forallE" in expr[i]:
                    v=next(iter(expr[i].values()))
                    result.append([names[v["name"]],v["binderInfo"]]);i=v["body"]
                return result
            roots[names[r["def"]["name"]]]={k:chain(r["def"][k]) for k in ("type","value")}
    return roots

def run(a):
    w=a.work.resolve();w.mkdir(parents=True,exist_ok=True)
    b=a.bin.resolve()
    src=Path(__file__).with_name("OrderFixture.lean")
    shutil.copyfile(src,w/src.name)
    env=dict(os.environ,LEAN_SYSROOT=str(b.parent),LEAN_PATH=str(w),LEAN_NUM_THREADS="1")
    subprocess.run([b/"lean","-j1","-o","OrderFixture.olean",src.name],cwd=w,env=env,check=True)
    roots=["FM06.Traversal.visible","FM06.Traversal.hidden"]
    report={"source_sha256":sha(src),"object_sha256":sha(w/"OrderFixture.olean"),"exporter_sha256":sha(b/"leanexport"),"runs":{}}
    for label,order in [("forward",roots),("reverse",roots[::-1]),("repeat",roots)]:
        out=w/(label+".ndjson")
        with out.open("wb") as f:subprocess.run([b/"leanexport","OrderFixture","--",*order],cwd=w,env=env,stdout=f,check=True)
        rec={"ordered_roots":order,"sha256":sha(out),"roots":walk(out),"checks":{}}
        for name,cmd in [("stock",[b/"leanchecker","--from-export",out.name]),("conron",[a.conron.resolve(),"--verified","--jobs=1",out.name])]:
            res=subprocess.run(cmd,cwd=w,env=env,capture_output=True,text=True,check=True)
            if not ("accepts the solution" in res.stdout or "con-ron: accepted " in res.stdout):raise ValueError(res.stdout)
            rec["checks"][name]={"exit":res.returncode,"stdout":res.stdout.strip(),"binary_sha256":sha(cmd[0])}
        report["runs"][label]=rec
    assert report["runs"]["forward"]==report["runs"]["repeat"]
    (w/"order-fixture.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps({k:v["roots"] for k,v in report["runs"].items()}))

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("work","bin","conron"):p.add_argument("--"+k,type=Path,required=True)
    run(p.parse_args())
