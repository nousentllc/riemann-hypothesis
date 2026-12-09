#!/usr/bin/env python3
import hashlib,json,re,sys
from pathlib import Path
p=Path(sys.argv[1])
j=json.loads((p/"pilot-inputs.json").read_text())
expected={"FM06.TypedPilot."+x["name"] for x in j["cases"]}|{"FM06.TypedPilot.intervalAccepted","FM06.TypedPilot.oddExclusion"}
s=(p/"pilot-kernel.log").read_text()
if re.search(r"\bsorryAx\b|declaration uses ['\"]sorry['\"]",s):raise ValueError("sorry dependency")
roots={}
for name,axs in re.findall(r"'(FM06\.TypedPilot\.[^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",s):
    a={v.strip() for v in axs.split(",") if v.strip()}
    if name in roots or not a<={"propext","Classical.choice","Quot.sound"}:raise ValueError("bad root "+name)
    roots[name]=sorted(a)
if set(roots)!=expected:raise ValueError("missing/extra roots")
v={"status":"PASS","cap":j["cap"],"cutoff":j["cutoff"],"tuples":j["tuples"],"supply_pairs":j["supply_pairs"],"positive_controls":sum(x["expected"] for x in j["cases"]),"negative_controls":sum(not x["expected"] for x in j["cases"]),"kernel_checked_targets":len(roots),"axioms":roots,"pilot_source_sha256":hashlib.sha256((p/"TypedPilot.lean").read_bytes()).hexdigest(),"scope":"Kernel decide on concrete small interval and controls; odd exclusion conditional on quadratic premise, not 100B proof."}
(p/"pilot-verdict.json").write_text(json.dumps(v,indent=2)+"\n")
print(json.dumps(v,indent=2))
