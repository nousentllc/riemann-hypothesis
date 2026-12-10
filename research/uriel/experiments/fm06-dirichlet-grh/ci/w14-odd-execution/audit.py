import json,re,sys,hashlib
from pathlib import Path
p=Path(sys.argv[1]);source=(p/"OddExecution.lean").read_bytes();log=(p/"kernel.log").read_text()
roots="BudgetBlock labels labelsSpec blocksDisjoint asBudget blocksDisjointSpec budgetCheck budgetCheckSound zeroCost conductorCandidate blockBudget blockBudgetSound coveredOddBudgets".split()
if re.search(rb'\b(sorry|admit|native_decide)\b',source) or "sorryAx" in log:raise ValueError("untrusted")
result={}
for root in roots:
    name="FM06.OddExecution."+root
    m=re.findall(r"'"+re.escape(name)+r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log)
    if len(m)!=1:raise ValueError("missing/duplicate "+name)
    ax={a.strip() for a in m[0].split(",") if a.strip()}
    allowed={"propext","Quot.sound","Classical.choice"}
    if root in {"BudgetBlock","labels","blocksDisjoint","budgetCheck","blockBudget"}:allowed.remove("Classical.choice")
    if not ax<=allowed:raise ValueError("unexpected axiom "+name+str(ax))
    result[name]=sorted(ax)
print(json.dumps({"status":"PASS","roots":result,"root_count":len(result),"source_sha256":hashlib.sha256(source).hexdigest(),
"scope":"Concrete raw data checker soundness and zero-cutoff conductor routing; no concrete finite acceptance."},indent=2))
