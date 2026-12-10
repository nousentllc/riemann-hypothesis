import json,re,hashlib,sys
from pathlib import Path
p=Path(sys.argv[1]);s=(p/"SmallBands.lean").read_bytes();log=(p/"mixed.log").read_text()
assert "sorryAx" not in log and not re.search(rb'\b(sorry|admit|native_decide)\b',s)
roots={}
bands=[]
for i,(A,B,y) in enumerate([(3,3,2),(4,5,3),(6,11,5),(12,19,7),(20,69,13),(70,713,29),(714,22901,71)],1):
    n=f"FM06.SmallBandIntegration.band{i}"
    m=re.findall(r"'"+re.escape(n)+r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log)
    assert len(m)==1,n
    ax={x.strip() for x in m[0].split(",") if x.strip()}
    assert ax<={"propext","Classical.choice","Quot.sound"}
    roots[n]=sorted(ax)
    receipt=json.loads((p/f"band-{i}"/"assembly-verdict.json").read_text())
    assert receipt["status"]=="PASS" and (receipt["B"],receipt["y"])==(B,y)
    bands.append({"A":A,"B":B,"y":y,"odd_receipt":receipt})
print(json.dumps({"status":"PASS","roots":roots,"source_sha256":hashlib.sha256(s).hexdigest(),"bands":bands,"scope":"Seven actual unconditional finite-band generationFails exclusion theorems through 22901. No claim about band8, analytic log bounds or independent replay."},indent=2))
