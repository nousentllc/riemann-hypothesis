import json,re,hashlib,sys
from pathlib import Path
p=Path(sys.argv[1]);log=(p/"assembly.log").read_text()
roots={}
for name in ["FM06.QuadraticExecution.finalCover","FM06.QuadraticExecution.finalEmpty"]:
    m=re.findall(r"'"+re.escape(name)+r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log)
    if len(m)!=1:raise ValueError(name)
    ax={x.strip() for x in m[0].split(",") if x.strip()}
    if not ax<={"propext","Quot.sound","Classical.choice"}:raise ValueError(ax)
    roots[name]=sorted(ax)
plan=json.loads((p/"assembly-plan.json").read_text())
print(json.dumps({"status":"PASS","roots":roots,"part_root_count":plan["part_root_count"],"groups":plan["groups"],"source_sha256":hashlib.sha256((p/"QuadAll.lean").read_bytes()).hexdigest(),"scope":"All eight concrete signed quadratic empty-list theorems under stock Lean; no odd or all-order integration, independent replay pending."},indent=2))
