import json,re,sys,hashlib
from pathlib import Path
out=Path(sys.argv[1])
roots="residuePeriod signedResidue signedResiduePeriod prefixCostLe prefixMagnitudeBound wheelCandidates wheelCandidateComplete wheelCandidateSound residueBound positiveControl zeroResidueControl overBudgetControl signedResidueControl".split()
s=(out/"kernel.log").read_text()
result={}
for root in roots:
    full="FM06.Wheel."+root
    matches=re.findall(r"'"+re.escape(full)+r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",s)
    if len(matches)!=1:raise ValueError("missing/duplicate root "+full)
    axioms={x.strip() for x in matches[0].split(",") if x.strip()}
    allowed={"propext","Quot.sound"} if root in {"signedResidue","wheelCandidates","positiveControl","zeroResidueControl","overBudgetControl","signedResidueControl"} else {"propext","Quot.sound","Classical.choice"}
    if not axioms<=allowed:raise ValueError("unexpected axiom "+full+str(axioms))
    result[full]=sorted(axioms)
if "sorryAx" in s:raise ValueError("sorry")
print(json.dumps({"status":"PASS","roots":result,"source_sha256":hashlib.sha256((out/"WheelArithmetic.lean").read_bytes()).hexdigest(),"scope":"Arithmetic residue and candidate coverage only; primitive-character correspondence and full enumeration not formalized."},indent=2))
