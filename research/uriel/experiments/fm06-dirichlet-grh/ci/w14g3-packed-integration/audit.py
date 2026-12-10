import json,re,sys,hashlib
from pathlib import Path
p=Path(sys.argv[1])
sources={"FM06.FiniteSharp.OddPremise":"finite-sharp.log","FM06.FiniteSharp.finiteSharpFromOdd":"finite-sharp.log","FM06.FinalBandIntegration.finalBandFromOdd":"final-band.log"}
for i in range(1,8):sources[f"FM06.SmallBandIntegration.band{i}"]="mixed.log"
roots={}
for name,fn in sources.items():
    s=(p/fn).read_text()
    m=re.findall(r"'"+re.escape(name)+r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",s)
    assert len(m)==1 and "sorryAx" not in s,(name,m)
    ax={a.strip() for a in m[0].split(",") if a.strip()}
    assert ax<={"propext","Classical.choice","Quot.sound"},(name,ax)
    roots[name]=sorted(ax)
assert json.loads((p/"packed-verdict.json").read_text())["status"]=="PASS"
assert json.loads((p/"quad/verdict.json").read_text())["status"]=="PASS"
assert json.loads((p/"mixed-verdict.json").read_text())["status"]=="PASS"
print(json.dumps({"status":"PASS","roots":roots,"scope":"Recompiled small bands and actual quadratic exclusions in same packed environment; finite sharp bound has explicit OddPremise (10M). No complete 10M claim."},indent=2))
