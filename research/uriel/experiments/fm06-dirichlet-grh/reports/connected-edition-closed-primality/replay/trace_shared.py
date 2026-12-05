"""Localize exact-record differences in the first two shared order structures at their numeric leaves."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import sys

from link_export import declarations, fields, table_name, format_name, transform_expr

def sample(stream):
    names=[None]
    levels={0:"zero"}
    expressions=[]
    targets={}
    digest=hashlib.sha256()
    size=0
    for raw in stream:
        digest.update(raw)
        size+=len(raw)
        row=json.loads(raw)
        if "in" in row:
            names.append(table_name(row))
        elif "il" in row:
            i=row.pop("il")
            k,v=next(iter(row.items()))
            levels[i]={k:format_name(names,v) if k=="param" else ([levels[x] for x in v] if isinstance(v,list) else levels[v])}
        elif "ie" in row:
            if row["ie"]!=len(expressions):raise ValueError("Nonsequential expression")
            expressions.append(row)
        elif "inductive" in row:
            ident=format_name(names,declarations(row)[0])
            if ident in ("LT","LE"):
                def read(i):
                    return transform_expr(expressions[i],lambda n:format_name(names,n),read,levels.__getitem__)
                targets[ident]=fields(row["inductive"],lambda n:format_name(names,n),read)
                if len(targets)==2:break
    if len(targets)!=2:raise ValueError("Unlocated structure")
    return targets,{"prefix_bytes":size,"prefix_sha256":digest.hexdigest()}

def leaves(a,b,path=""):
    if isinstance(a,dict) and isinstance(b,dict) and set(a)==set(b):
        for k,v in a.items():yield from leaves(v,b[k],path+"/"+k)
    elif isinstance(a,list) and isinstance(b,list) and len(a)==len(b):
        for i,(x,y) in enumerate(zip(a,b)):yield from leaves(x,y,path+"/"+str(i))
    elif a!=b:yield {"path":path,"reference":a,"base":b}

def main(o):
    with o.reference.open("rb") as f:reference,rr=sample(f)
    cmd=[sys.executable,"-Bu",str(Path(__file__).with_name("recover_and_link.py")),"--emit","--archive",str(o.archive),"--recovery",str(o.recovery),
         "--work",str(o.work),"--suffix",str(o.suffix),"--receipt",str(o.work/"unused.json")]
    with subprocess.Popen(cmd,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,start_new_session=True) as proc:
        try:base,br=sample(proc.stdout)
        finally:os.killpg(proc.pid,signal.SIGTERM);proc.stdout.close();proc.wait()
    result={"reference":rr,"base":br,"differences":{k:list(leaves(reference[k],base[k])) for k in sorted(base)}}
    o.output.write_text(json.dumps(result,indent=2)+"\n")
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("reference","archive","recovery","work","suffix","output"):p.add_argument("--"+k,type=Path,required=True)
    main(p.parse_args())
