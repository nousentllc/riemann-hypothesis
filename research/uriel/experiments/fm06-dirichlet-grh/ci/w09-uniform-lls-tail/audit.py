import json,re,sys,pathlib
p=pathlib.Path(sys.argv[1]); text=(p/"kernel.log").read_text()
roots=json.loads((p/"roots.json").read_text()); result={}
assert __debug__ and len(roots)==len(set(roots))==37
for n in roots:
    key="FM06.W09.UniformTail."+n
    m=re.findall(r"'"+re.escape(key)+r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",text)
    assert len(m)==1,(key,len(m))
    ax={v.strip() for v in m[0].split(",") if v.strip()};assert ax<={"propext","Classical.choice","Quot.sound"},(key,ax)
    result[key]=sorted(ax)
assert "sorryAx" not in text
print(json.dumps({"status":"PASS","roots":result,"scope":"Uniform exact comparison of the LLS numerical bound for every log q≥58. LLS Theorem 1.1(1) and GRH are not proved."},indent=2))
