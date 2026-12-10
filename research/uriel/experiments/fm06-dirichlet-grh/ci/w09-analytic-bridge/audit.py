import json,re,sys,pathlib
root=pathlib.Path(sys.argv[1])
expected=json.loads((root/"roots.json").read_text())
s=(root/"kernel.log").read_text()
results={}
for name in expected:
    key="FM06.W09."+name
    m=re.findall(r"'"+re.escape(key)+r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",s)
    assert len(m)==1,(key,len(m))
    ax={x.strip() for x in m[0].split(",") if x.strip()}
    assert ax<={"propext","Classical.choice","Quot.sound"}
    results[key]=sorted(ax)
assert "sorryAx" not in s
print(json.dumps({"status":"PASS","roots":results,"scope":"Elementary logarithmic and angular inequalities only; no formal explicit formula, GRH, LLS or full mixed-band theorem."},indent=2))
