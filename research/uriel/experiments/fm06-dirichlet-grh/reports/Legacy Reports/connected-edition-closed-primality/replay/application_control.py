"""Build a small application test from the already checked Miller stream.

Close over an explicit bound argument, applying the actual reference with the identical
two application nodes. Both export checkers can check this control with standard axioms.
"""
import argparse
import hashlib
import json
import mmap
from pathlib import Path
import shutil
from link_export import index_template, format_name

SOURCE="FM06.LogGap.unlimitedMiller_iff_prime"
def main(a):
    with a.reference.open("rb") as f:
        observed=hashlib.file_digest(f,"sha256").hexdigest()
    # Bind this to the recorded arithmetic reference receipt.
    facts=json.loads(a.receipt.read_text())
    if observed!=facts["sha256"] or a.reference.stat().st_size!=facts["bytes"]:raise ValueError("Reference identity")
    with a.reference.open("rb") as f,mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ) as mm:
        trie,names,offsets,decls=index_template(mm)
        def name(s):
            i=0
            for x in s.split("."):i=trie[i,"str",x]
            return i
        idx=name(SOURCE)
        root=next(r["thm"] for r in decls if "thm" in r and r["thm"]["name"]==idx)
        def expr(i):mm.seek(offsets[i]);return json.loads(mm.readline())
        h=expr(root["type"])["forallE"]
        n=expr(h["body"])["forallE"]
        rows=[]
        num_names=len(names)
        num_exprs=len(offsets)
        def qualified(s):
            nonlocal num_names
            i=0
            for x in s.split("."):
                t=i,"str",x
                if t not in trie:
                    trie[t]=num_names
                    rows.append({"in":num_names,"str":{"pre":i,"str":x}})
                    num_names+=1
                i=trie[t]
            return i
        def put(key,v):
            nonlocal num_exprs
            i=num_exprs;num_exprs+=1;rows.append({"ie":i,key:v});return i
        def const(i):return put("const",{"name":i,"us":[]})
        def app(f,x):return put("app",{"fn":f,"arg":x})
        def lam(v,body):return put("lam",{**v,"body":body})
        def emit(target,typ,value):
            i=qualified(target)
            rows.append({"thm":{"name":i,"levelParams":[],"all":[i],"type":typ,"value":value}})
        cond=const(idx)
        var0=put("bvar",0);var1=put("bvar",1)
        proof=lam(h,lam(n,app(app(cond,var1),var0)))
        emit("FM06.Primality.explicitBoundControl",root["type"],proof)
        def write(path):
            with path.open("wb") as dst,a.reference.open("rb") as src:
                shutil.copyfileobj(src,dst)
                for row in rows:dst.write(json.dumps(row,sort_keys=True,separators=(",",":")).encode()+b"\n")
        write(a.output)
        if a.independent_template:
            # The formerly published type-identity theorem identifies the two Bach
            # interfaces definitionally. This second construction uses Miller's type.
            rows.clear()
            # Rebuild the fresh table entries in order, independent of the control.
            num_names=len(names);num_exprs=len(offsets)
            trie={k:v for k,v in trie.items() if v<len(names)}
            provider=qualified("FM06.ProviderReplay.bach")
            rows.append({"axiom":{"name":provider,"levelParams":[],"type":h["type"],"isUnsafe":False}})
            proof=lam(n,app(app(const(idx),const(provider)),put("bvar",0)))
            emit("FM06.Primality.decidesPrime",h["body"],proof)
            write(a.independent_template)
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("reference","receipt","output"):p.add_argument("--"+k,type=Path,required=True)
    p.add_argument("--independent-template",type=Path)
    main(p.parse_args())
