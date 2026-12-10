import json,re,sys,hashlib
from pathlib import Path
out=Path(sys.argv[1]); layer=sys.argv[2]
names={"quadratic":("QuadraticFast","FM06.QuadraticFast."),"odd":("OddBudget","FM06.OddBudget.")}
name,prefix=names[layer]
roots=json.loads("{\"quadratic\":[\"squareTrial\",\"squareTrialSpec\",\"fastSquarefree\",\"fastSquarefreeEq\",\"fastFundamental\",\"fastFundamentalEq\",\"SignTable\",\"tableBit\",\"tableCheck\",\"tablePositive\",\"tableBitEq\",\"tableSupp\",\"tableSuppEq\",\"mappedPositive\",\"withinBand\",\"withinBandSpec\",\"residuePass\",\"shardPass\",\"shardSound\",\"coveredShardsEmpty\"],\"odd\":[\"selectedRankSound\",\"selectedLabels\",\"selectedSuppressed\",\"disjointHitBudget\",\"conductorBudgetSound\",\"conductorBudgetExcluded\",\"boundedGenerationFromConductorBudgets\"]}")[layer]
source=(out/(name+".lean")).read_bytes(); log=(out/"kernel.log").read_text()
if re.search(rb'\b(sorry|admit|native_decide)\b',source) or "sorryAx" in log: raise ValueError("untrusted proof")
result={}
for root in roots:
    full=prefix+root
    m=re.findall(r"'"+re.escape(full)+r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log)
    if len(m)!=1: raise ValueError("missing/duplicate "+full)
    axioms={a.strip() for a in m[0].split(",") if a.strip()}
    allowed={"propext","Quot.sound","Classical.choice"}
    if root in {"squareTrial","fastSquarefree","fastFundamental","SignTable","tableBit","tableCheck","tableSupp","withinBand","residuePass","shardPass"}: allowed.remove("Classical.choice")
    if not axioms<=allowed: raise ValueError("unexpected axioms "+full+str(axioms))
    result[full]=sorted(axioms)
print(json.dumps({"status":"PASS","layer":layer,"roots":result,"source_sha256":hashlib.sha256(source).hexdigest(),"scope":"Scoped selected-label/budget soundness or optimized quadratic/shard arithmetic; no full finite evaluation or independent replay."},indent=2))
