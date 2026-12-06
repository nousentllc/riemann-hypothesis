"""Link a Lean application export to an indexed proof stream by structured kernel names.

The prefix is immutable. Only expressions reachable from new declarations are copied.
Independent kernels remain the authority on the types and values in the resulting stream.
"""
import argparse
from array import array
from collections import Counter
import hashlib
import json
import mmap
from pathlib import Path
import subprocess

KINDS = {"axiom", "def", "opaque", "quot", "thm", "inductive"}
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
EXPR_FIELDS = {"arg","fn","body","type","value","struct","rhs"}
NAME_FIELDS = {"name","induct","ctor","typeName"}
NAME_LISTS = {"levelParams","all","ctors"}
LITERALS = {"isUnsafe","numParams","numFields","numIndices","numNested","isRec","isReflexive",
            "cidx","k","nfields","numMotives","numMinors","kind","safety","hints",
            "binderInfo","nondep","idx"}

def table_name(row):
    tag = "str" if "str" in row else "num"
    val = row[tag]
    return val["pre"], tag, val["str" if tag == "str" else "i"]

def declarations(row):
    kind, = row
    if kind not in KINDS:
        raise ValueError(f"Unknown declaration {kind}")
    v = row[kind]
    return [x["name"] for k in ("types","ctors","recs") for x in v[k]] if kind == "inductive" else [v["name"]]

def fields(record, name, expr):
    out = {}
    for k, v in record.items():
        if k in EXPR_FIELDS: out[k] = expr(v)
        elif k in NAME_FIELDS: out[k] = name(v)
        elif k in ("types","recs","rules") or (k == "ctors" and any(isinstance(x,dict) for x in v)):
            out[k] = [fields(x,name,expr) for x in v]
        elif k in NAME_LISTS: out[k] = [name(x) for x in v]
        elif k in LITERALS: out[k] = v
        else: raise ValueError(f"Unknown field {k}")
    return out

def transform_expr(row, name, expr, level):
    kind, = (k for k in row if k != "ie")
    v = row[kind]
    if kind in ("lam","letE","forallE","proj","app"): v = fields(v,name,expr)
    elif kind == "sort": v = level(v)
    elif kind == "const": v = {"name":name(v["name"]), "us":[level(x) for x in v["us"]]}
    elif kind not in ("strVal","natVal","bvar"): raise ValueError(kind)
    return {kind:v}

def index_template(mm):
    trie = {}
    names = [None]
    offsets = array("Q")
    decls = []
    while True:
        pos = mm.tell()
        raw = mm.readline()
        if not raw: break
        if raw.startswith((b'{"ie":',b'{"const":',b'{"app":',b'{"bvar":',b'{"forallE":')):
            offsets.append(pos)
        else:
            r = json.loads(raw)
            if "in" in r:
                key = table_name(r)
                if r["in"] != len(names) or key in trie: raise ValueError("Noncanonical template name")
                trie[key] = len(names)
                names.append(key)
            elif "il" not in r and "meta" not in r:
                declarations(r)
                decls.append(r)
    return trie,names,offsets,decls

def format_name(names, idx):
    parts = []
    while idx:
        idx, _, part = names[idx]
        parts.append(str(part))
    return ".".join(reversed(parts))

def index_base(path, trie, names, provider, target):
    reverse = array("i",[0])
    forward = {0:0}
    common = set()
    base_axioms = []
    lastlevel = 0
    witness = None
    with subprocess.Popen(["zstd","-dc",str(path)],stdout=subprocess.PIPE) as proc:
        for raw in proc.stdout:
            r = json.loads(raw)
            if "in" in r:
                parent,tag,v = table_name(r)
                t = trie.get((reverse[parent],tag,v),-1)
                if r["in"] != len(reverse): raise ValueError("Noncanonical base name")
                if t >= 0: forward[t] = r["in"]
                reverse.append(t)
            elif "il" in r: lastlevel = max(lastlevel,r["il"])
            elif "meta" not in r:
                for n in declarations(r):
                    t = reverse[n]
                    if t >= 0: common.add(t)
                    if t == provider:
                        if witness or "thm" not in r: raise ValueError("Expected a unique proof-bearing provider")
                        witness = r["thm"]
                    if t == target: raise ValueError("Target already present in base")
                    if "axiom" in r:
                        if t < 0: raise ValueError("Unidentified base axiom")
                        base_axioms.append(format_name(names,t))
        if proc.wait(): raise ValueError("Could not decompress complete base index")
    if witness is None or set(base_axioms)-STANDARD: raise ValueError("Invalid base")
    return forward, common, len(reverse)-1, lastlevel, witness, sorted(base_axioms)

def make_suffix(args):
    counts = json.loads(args.counts.read_text())
    with args.template.open("rb") as inp, mmap.mmap(inp.fileno(),0,access=mmap.ACCESS_READ) as mm:
        trie,names,offsets,decls = index_template(mm)
        def named(s):
            n=0
            for part in s.split("."): n=trie[n,"str",part]
            return n
        provider,target = named(args.provider),named(args.target)
        forward,common,nbase,lbase,witness,ax = index_base(args.index,trie,names,provider,target)
        if not any("axiom" in r and r["axiom"]["name"] == provider for r in decls): raise ValueError("Missing interface fixture")
        new_names, selected = [], set()
        marked = bytearray(len(offsets))
        todo = []
        def ident(x): return x
        def mark(x):
            if not marked[x]:
                marked[x]=1
                todo.append(x)
            return x
        for row in decls:
            ids = declarations(row)
            if all(n in common for n in ids): continue
            if any(n in common for n in ids) or "axiom" in row: raise ValueError("Partial inductive group or new axiom")
            kind, = row
            fields(row[kind],ident,mark)
            new_names.extend(format_name(names,x) for x in ids)
            selected.add(ids[0])
        if args.target not in new_names: raise ValueError("Missing new root")
        def expression(i):
            mm.seek(offsets[i])
            r=json.loads(mm.readline())
            if r["ie"] != i: raise ValueError("Bad template expression identifier")
            return r
        while todo: transform_expr(expression(todo.pop()),ident,mark,ident)
        def tree(i,depth=0):
            if depth>20: raise ValueError("Unexpectedly large root expression")
            r=expression(i)
            return transform_expr(r,lambda n:format_name(names,n),lambda e:tree(e,depth+1),ident)
        final = next(row["thm"] for row in decls if "thm" in row and row["thm"]["name"]==target)
        root = {"type":tree(final["type"]), "value":tree(final["value"])}
        if args.provider not in json.dumps(root["value"],ensure_ascii=False): raise ValueError("Missing provider in proof")
        next_name=nbase+1
        next_expr=counts["expressions"]
        ids=array("q",[-1])*len(offsets)
        written=Counter()
        final_record=None
        def enumber(x):
            if ids[x] < 0: raise ValueError("Forward expression reference")
            return ids[x]
        def level(x): return lbase+x if x else 0
        def name(x): return forward[x]
        tmp=args.output.with_suffix(".pending")
        mm.seek(0)
        with tmp.open("wb") as output:
            for raw in iter(mm.readline,b""):
                if raw.startswith((b'{"ie":',b'{"const":',b'{"app":',b'{"bvar":',b'{"forallE":')):
                    # Rows are sequential by construction of the template offset table.
                    i=written["visited_expressions"]
                    written["visited_expressions"]+=1
                    if not marked[i]: continue
                    r=json.loads(raw)
                    if r["ie"]!=i: raise ValueError("Expression order changed")
                    out=transform_expr(r,name,enumber,level)
                    ids[i]=next_expr
                    out["ie"]=next_expr
                    next_expr+=1
                    written["expressions"]+=1
                else:
                    r=json.loads(raw)
                    if "meta" in r: continue
                    if "in" in r:
                        i=r["in"]
                        if i in forward: continue
                        parent,tag,v=table_name(r)
                        out={"in":next_name,tag:{"pre":name(parent),("str" if tag=="str" else "i"):v}}
                        forward[i]=next_name
                        next_name+=1
                        written["names"]+=1
                    elif "il" in r:
                        tag,=(k for k in r if k!="il")
                        if tag not in ("param","max","imax","succ"): raise ValueError(tag)
                        v=r[tag]
                        out={"il":level(r["il"]),tag:name(v) if tag=="param" else ([level(x) for x in v] if isinstance(v,list) else level(v))}
                        written["levels"]+=1
                    else:
                        if declarations(r)[0] not in selected: continue
                        kind,=r
                        out={kind:fields(r[kind],name,enumber)}
                        if "thm" in r and r["thm"]["name"]==target: final_record=out
                        written[kind]+=1
                output.write(json.dumps(out,sort_keys=True,ensure_ascii=False,separators=(",",":")).encode()+b"\n")
        if final_record is None: raise ValueError("Missing linked root")
        with tmp.open("rb") as f: sha=hashlib.file_digest(f,"sha256").hexdigest()
        args.audit.write_text(json.dumps(dict(provider=args.provider,provider_record=witness,target=args.target,
            root_record=final_record,root_structure=root,base_axioms=ax,appended_axioms=[],added_declarations=new_names,
            base_counts=counts,counts=dict(written),suffix_bytes=tmp.stat().st_size,suffix_sha256=sha),indent=2)+"\n")
        tmp.replace(args.output)

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("template","counts","index","output","audit"): p.add_argument("--"+k,type=Path,required=True)
    p.add_argument("--provider",default="FM06.ProviderReplay.bach")
    p.add_argument("--target",default="FM06.Primality.decidesPrime")
    make_suffix(p.parse_args())
