import json,re,hashlib,sys
from pathlib import Path
p=Path(sys.argv[1]);plan=json.loads((p/"assembly-plan.json").read_text());s=(p/"OddScaleAll.lean").read_bytes();log=(p/"assembly.log").read_text()
name=f"FM06.OddScale.B{plan['B']}Y{plan['y']}.completeOdd"
m=re.findall(r"'"+re.escape(name)+r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log)
assert len(m)==1 and "sorryAx" not in log and not re.search(rb'\b(sorry|admit|native_decide)\b',s)
ax={v.strip() for v in m[0].split(",") if v.strip()}
assert ax<={"propext","Quot.sound","Classical.choice"}
print(json.dumps({"status":"PASS","roots":{name:sorted(ax)},"source_sha256":hashlib.sha256(s).hexdigest(),**plan},indent=2))
