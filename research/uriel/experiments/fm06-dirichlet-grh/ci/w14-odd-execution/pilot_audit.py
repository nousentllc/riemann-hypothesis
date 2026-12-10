import json,re,sys,hashlib
from pathlib import Path
p=Path(sys.argv[1]);plan=json.loads((p/"pilot-plan.json").read_text());log=(p/"pilot.log").read_text()
source=(p/"OddPilot.lean").read_bytes()
if re.search(rb'\b(sorry|admit|native_decide)\b',source) or "sorryAx" in log:raise ValueError("untrusted")
roots={}
for x in plan["roots"]:
    name="FM06.OddPilot."+x["name"]
    m=re.findall(r"'"+re.escape(name)+r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log)
    if len(m)!=1:raise ValueError("missing/duplicate "+name)
    ax={a.strip() for a in m[0].split(",") if a.strip()}
    allowed={"propext","Quot.sound","Classical.choice"}
    if x["no_choice"]:allowed.remove("Classical.choice")
    if not ax<=allowed:raise ValueError("unexpected axiom "+name+str(ax))
    roots[name]=sorted(ax)
pos=3
for s in plan["shards"]:
    assert s["lo"]==pos and s["hi"]>=pos
    pos=s["hi"]+1
assert pos==plan["cap"]+1
print(json.dumps({"status":"PASS","roots":roots,"root_count":len(roots),"source_sha256":hashlib.sha256(source).hexdigest(),"plan":plan,"scope":"Complete concrete odd-order conductor-budget exclusion through 512 at y=167, no larger coverage implied."},indent=2))
