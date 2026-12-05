"""Keep original records for selected declarations and exactly the expression, name and level IDs they use."""
import json
from pathlib import Path
from tempfile import TemporaryFile
from challenge_env import HERE,digest

def backwards(handle):
    end=handle.seek(0,2)
    carry=b""
    while end:
        start=max(0,end-(4<<20))
        handle.seek(start)
        data=handle.read(end-start)+carry
        pieces=data.split(b"\n")
        carry=pieces[0]
        for line in reversed(pieces[1:]):
            if line:yield line+b"\n"
        end=start
    if carry:yield carry+b"\n"

def minimize():
    source=HERE/"closed-scope.ndjson"
    receipt=json.loads((HERE/"closed-selection.json").read_text())
    if digest(source)!=receipt["projected_sha256"]:raise ValueError("Mismatch before pruning")
    dest=HERE/"closed-statement-records.ndjson"
    names=set();levels=set();expr=set()
    counts={}
    def visit(decl):
        if isinstance(decl,list):
            for entry in decl:visit(entry)
        elif isinstance(decl,dict):
            for field,value in decl.items():
                if field in ("type","value","rhs") and isinstance(value,int):
                    expr.add(value)
                elif field in ("name","induct","ctor") and isinstance(value,int):
                    names.add(value)
                elif field in ("all","levelParams","ctors") and isinstance(value,list) and all(type(v)==int for v in value):
                    names.update(value)
                elif isinstance(value,(list,dict)):visit(value)
    with source.open("rb") as raw,TemporaryFile(dir=HERE) as reversed_out:
        for line in backwards(raw):
            item=json.loads(line)
            if "in" in item:
                n=item["in"]
                if n not in names:continue
                names.remove(n);names.add((item.get("str") or item["num"])["pre"])
                kind="names"
            elif "il" in item:
                n=item["il"]
                if n not in levels:continue
                levels.remove(n)
                if "succ" in item:levels.add(item["succ"])
                elif "param" in item:names.add(item["param"])
                else:levels.update(item.get("max") or item["imax"])
                kind="levels"
            elif "ie" in item:
                n=item["ie"]
                if n not in expr:continue
                expr.remove(n)
                k=next(key for key in item if key!="ie");v=item[k]
                if k=="const":names.add(v["name"]);levels.update(v["us"])
                elif k=="app":expr.update((v["arg"],v["fn"]))
                elif k in ("lam","forallE","letE"):
                    names.add(v["name"]);expr.update((v["body"],v["type"]))
                    if k=="letE":expr.add(v["value"])
                elif k=="proj":names.add(v["typeName"]);expr.add(v["struct"])
                elif k=="sort":levels.add(v)
                elif k not in ("natVal","strVal","bvar"):raise ValueError(k)
                kind="expressions"
            else:
                kind=next(iter(item))
                if kind!="meta":visit(item[kind])
            counts[kind]=counts.get(kind,0)+1
            reversed_out.write(line)
        if expr or names-{0} or levels-{0}:
            raise ValueError(("Unresolved node references",len(expr),sorted(expr)[:25],sorted(names-{0})[:25],sorted(levels-{0})[:25]))
        with dest.open("wb") as out:
            for line in backwards(reversed_out):out.write(line)
    (HERE/"minimized-scope.json").write_text(json.dumps(dict(original_selection_sha256=receipt["projected_sha256"],
        full_solution_sha256=receipt["full_sha256"],bytes=dest.stat().st_size,sha256=digest(dest),records=counts),indent=2)+"\n")
if __name__=="__main__":minimize()
