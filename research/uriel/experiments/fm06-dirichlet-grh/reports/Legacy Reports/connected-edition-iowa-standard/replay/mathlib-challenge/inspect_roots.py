"""Read the two proof-bearing theorem rows and decode their actual proof applications."""
import json
from challenge_env import HERE,digest
from minimize_scope import backwards
ROOTS={"FM06.ProviderReplay.bach":(17567188,1072862045),"FM06.ProviderReplay.miller":(1072873492,1072873500)}
def run():
    file=HERE/"closed-statement-records.ndjson"
    names={0:""};found={};edges={};resolved={}
    with file.open("rb") as f:
        for line in f:
            if line.startswith(b'{"in":'):
                obj=json.loads(line);n=obj.get("str") or obj["num"]
                name=n["str"] if "str" in n else str(n["i"])
                names[obj["in"]]=".".join(x for x in (names[n["pre"]],name) if x)
            elif line.startswith(b'{"thm":'):
                obj=json.loads(line)["thm"]
                name=names[obj["name"]]
                if name in ROOTS:
                    if name in found or (obj["type"],obj["value"])!=ROOTS[name]:raise ValueError(name)
                    found[name]={"name":name,"type_id":obj["type"],"proof_id":obj["value"]}
        need={r["proof_id"] for r in found.values()}
        for line in backwards(f):
            if b'"ie":' not in line:continue
            obj=json.loads(line)
            n=obj.get("ie")
            if n not in need:continue
            need.remove(n)
            if "app" in obj:
                v=obj["app"];edges[n]=[v["fn"],v["arg"]];need.update(edges[n])
            elif "const" in obj:resolved[n]=names[obj["const"]["name"]]
            else:raise ValueError("Unexpected closed-proof application shape")
        if need or set(found)!=set(ROOTS):raise ValueError("Incomplete proof application")
    def show(n):
        if n in resolved:return resolved[n]
        return [show(i) for i in edges[n]]
    for name,r in found.items():
        r["application"]=show(r["proof_id"])
        if r["application"]!=[name.replace("ProviderReplay","FinalFinite"),"LFunction_ne_zero_of_half_lt_re"]:
            raise ValueError(r)
    (HERE/"closed-root-bindings.json").write_text(json.dumps(dict(projection_sha256=digest(file),roots=found),indent=2)+"\n")
if __name__=="__main__":run()
