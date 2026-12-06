"""Identify references in the actual appended expressions to the remaining structurally differing declarations."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
from link_export import table_name, format_name

def hash_file(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()

def load_ancestors(names, seeds, index):
    # Each pass through the index selects one pending ancestry level. The base need not fit in RAM.
    pending=set(seeds)
    name_line=re.compile(rb'^\{"in":(\d+),[^\n]+',re.M)
    while pending:
        missing=pending-names.keys()
        if missing:
            keys={str(n).encode() for n in missing}
            with subprocess.Popen(["zstd","-dc",index],stdout=subprocess.PIPE) as p:
                carry=b""
                while block:=p.stdout.read(4<<20):
                    data=carry+block
                    cut=data.rfind(b"\n")+1
                    for m in name_line.finditer(data,0,cut):
                        if m[1] in keys:
                            v=json.loads(m[0])
                            names[v["in"]]=table_name(v)
                    carry=data[cut:]
                if p.wait() or carry or missing-names.keys():raise ValueError("Incomplete base index")
        pending={names[i][0] for i in pending if names[i][0]}

def main(a):
    alpha=json.loads(a.comparison.read_text())
    controls=json.loads(a.extension.read_text())
    if hash_file(a.suffix)!=controls['suffix_sha256'] or hash_file(a.index)!=controls['base_index_zstd_sha256']:raise ValueError('Wrong inputs')
    dif=set(alpha["first_differing_reference_names"])
    if len(dif)!=alpha["different_groups"]:raise ValueError('Truncated difference list')
    names={};symbols=set();declared=set();counts={"const":0,"proj":0}
    for raw in a.suffix.open("rb"):
        r=json.loads(raw)
        if "in" in r:names[r["in"]]=table_name(r)
        if "const" in r:symbols.add(r["const"]["name"]);counts["const"]+=1
        if "proj" in r:symbols.add(r["proj"]["typeName"]);counts["proj"]+=1
        for k in ("thm","def"):
            if k in r:declared.add(r[k]["name"])
    load_ancestors(names,symbols|declared,a.index)
    def spelling(x):return format_name(names,x)
    boundary={spelling(i) for i in symbols-declared}
    published={spelling(i) for i in declared}
    if len(symbols-declared)!=len(boundary):raise ValueError("Ambiguous spelling of external symbol")
    if len(published)!=184 or "FM06.ProviderReplay.bach" not in boundary:raise ValueError("Unexpected boundary")
    result={"suffix_sha256":controls["suffix_sha256"],"full_sha256":controls["frozen_full_sha256"],
            "counts":counts,"added_declarations":len(published),"unique_reused_names":len(boundary),
            "differing_groups":len(dif),"direct_intersection":sorted(dif & boundary),
            "all_reused_names":sorted(boundary),
            "scope":"Constant and projection references in the 90,003 emitted expressions of all 184 added declarations. Transitive reductions and references internal to earlier declarations are outside this direct count."}
    a.output.write_text(json.dumps(result,indent=2,ensure_ascii=False)+"\n")
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("comparison","extension","suffix","index","output"):p.add_argument("--"+k,type=Path,required=True)
    main(p.parse_args())
