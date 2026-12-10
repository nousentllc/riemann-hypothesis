import hashlib,json,re,sys
from pathlib import Path
out=Path(sys.argv[1]); source=(out/"QuadraticIntegration.lean").read_bytes(); log=(out/"kernel.log").read_text()
if re.search(rb'\b(sorry|admit|native_decide)\b',source) or "sorryAx" in log:raise ValueError("untrusted proof")
roots="primitiveQuadraticRepresentation costAtSmallerCutoff primitiveQuadraticCostExcluded boundedGenerationFromWheelAndRaw".split()
result={}
for root in roots:
    full="FM06.QuadraticIntegration."+root
    m=re.findall(r"'"+re.escape(full)+r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log)
    if len(m)!=1:raise ValueError("missing/duplicate "+full)
    ax={x.strip() for x in m[0].split(",") if x.strip()}
    if not ax<={"propext","Quot.sound","Classical.choice"}:raise ValueError("unexpected axiom "+full+str(ax))
    result[full]=sorted(ax)
print(json.dumps({"status":"PASS","layer":"integration","roots":result,"source_sha256":hashlib.sha256(source).hexdigest(),"scope":"Global primitive quadratic representation, exact wheel exclusion and mixed-cutoff all-order conditional certificate interface. Actual finite acceptance premises remain explicit."},indent=2))
