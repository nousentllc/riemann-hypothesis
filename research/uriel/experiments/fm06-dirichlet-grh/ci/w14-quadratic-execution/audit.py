import sys,json,re,hashlib
from pathlib import Path
p=Path(sys.argv[1]); plan=json.loads((p/"plan.json").read_text())
source=(p/(plan["module"]+".lean")).read_bytes()
log=(p/"kernel.log").read_text()
if re.search(rb'\b(sorry|admit|native_decide)\b',source) or "sorryAx" in log:raise ValueError("untrusted")
roots={}
for x in plan["roots"]:
    name=x["name"]
    m=re.findall(r"'"+re.escape(name)+r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log)
    if len(m)!=1:raise ValueError("missing/duplicate "+name)
    ax={a.strip() for a in m[0].split(",") if a.strip()}
    allowed={"propext","Quot.sound","Classical.choice"}
    if x["no_choice"]:allowed.remove("Classical.choice")
    if not ax<=allowed:raise ValueError("axioms "+name+str(ax))
    roots[name]=sorted(ax)
# Validate that the plan covers precisely the frozen domains (and no omitted shard).
for t in plan["targets"]:
    pos=t["lo"]
    for a,b,n in t["shards"]:
        assert a==pos and a<b<=t["hi"] and "FM06.QuadraticExecution."+n in roots
        pos=b
    assert pos==t["hi"] and "FM06.QuadraticExecution."+t["tag"]+"cover" in roots
print(json.dumps({"status":"PASS","job":plan["job"],"module":plan["module"],"source_sha256":hashlib.sha256(source).hexdigest(),
 "roots":roots,"root_count":len(roots),"targets":[{k:v for k,v in t.items() if k!="shards"}|{"shard_count":len(t["shards"])} for t in plan["targets"]],
 "scope":"Concrete verified residue shards. Complete acceptedCandidates empty only for targets covering whole wheel; final-band partial jobs do not alone prove complete band."},indent=2))
