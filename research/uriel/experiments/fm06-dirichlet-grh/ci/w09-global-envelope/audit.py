import hashlib,json,pathlib,re,sys
p=pathlib.Path(sys.argv[1]);text=(p/"kernel.log").read_text();roots={}
names=json.loads((p/"roots.json").read_text())
assert __debug__ and len(set(names))==len(names)==27
lower=sys.argv[2:]==["lower"]
assert sys.argv[2:] in ([],["lower"])
source="W09CoefficientLower.lean" if lower else "W09GlobalEnvelope.lean"
if lower:
    names=["belowTwoFails","WeakUniversal","coefficientLower"]
    assert all(n in json.loads((p/"roots.json").read_text()) for n in names)
decls=re.findall(r"^#print axioms ([a-zA-Z0-9_]+)$",(p/source).read_text(),re.M)
assert decls==names,(decls,names)
for n in names:
    key="FM06.W09.Global."+n
    m=re.findall(r"'"+re.escape(key)+r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",text)
    assert len(m)==1,(key,m)
    ax={x.strip() for x in m[0].split(",") if x.strip()}
    assert ax<={"propext","Classical.choice","Quot.sound"},(key,ax);roots[key]=sorted(ax)
assert "sorryAx" not in text and "error:" not in text
print(json.dumps({"status":"PASS","roots":roots,"source_sha256":hashlib.sha256((p/source).read_bytes()).hexdigest(),"scope":"Unconditional lower bound by modulus three." if lower else "Explicit finite, twelve middle-cell, LLS outside-subgroup and numerical tail premises. Modulo-3 lower coefficient proof unconditional."},indent=2))
