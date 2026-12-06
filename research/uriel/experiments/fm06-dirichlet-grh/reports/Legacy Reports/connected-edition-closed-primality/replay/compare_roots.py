"""Compare the binder structure and named constants of two independently assembled application exports."""
import argparse
import json
import mmap
from pathlib import Path
from link_export import index_template,format_name,transform_expr

def root(path):
    with path.open("rb") as fd,mmap.mmap(fd.fileno(),0,access=mmap.ACCESS_READ) as mm:
        _,names,offsets,decls=index_template(mm)
        levels={0:"zero"}
        for raw in fd:
            if not raw.startswith(b'{"il":'):continue
            row=json.loads(raw)
            key,=(k for k in row if k!="il")
            v=row[key]
            value=format_name(names,v) if key=="param" else ([levels[x] for x in v] if isinstance(v,list) else levels[v])
            levels[row["il"]]={key:value}
        target="FM06.Primality.decidesPrime"
        r=next(d["thm"] for d in decls if "thm" in d and format_name(names,d["thm"]["name"])==target)
        def read(i):
            mm.seek(offsets[i])
            return transform_expr(json.loads(mm.readline()),lambda n:format_name(names,n),read,levels.__getitem__)
        return {"type":read(r["type"]),"value":read(r["value"])}
def main(a):
    left,right=root(a.left),root(a.right)
    result={"identical_type":left["type"]==right["type"],"identical_proof_body":left["value"]==right["value"],
            "scope":"Names and universes resolved structurally; binder names, indices and applicative structure retained.","left":left,"right":right}
    a.result.write_text(json.dumps(result,indent=2)+"\n")
    if not result["identical_type"] or not result["identical_proof_body"]:raise ValueError("Application roots differ")
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("left","right","result"):p.add_argument("--"+k,type=Path,required=True)
    main(p.parse_args())
