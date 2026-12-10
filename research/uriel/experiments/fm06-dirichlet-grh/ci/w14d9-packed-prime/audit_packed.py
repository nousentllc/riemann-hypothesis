import re,json,sys
from pathlib import Path
s=Path(sys.argv[1]).read_text()
names=["primeBase","primeBaseSpec","wheelPrimes","wheelProduct","wheelProductEq","wheelPrimeMem","wheelPrimeDvd","noLargePrimeDvdProd","packedPrimeControl","packedCompositeControl","packedSquareControl","packedBoundaryControl","primeFast","primeFastSpec","primeFastEq"]
result={}
for n in names:
    key="FM06.Fast."+n
    m=re.findall(r"'"+re.escape(key)+r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",s)
    assert len(m)==1,(key,len(m))
    ax={v.strip() for v in m[0].split(",") if v.strip()}
    assert ax<={"propext","Classical.choice","Quot.sound"},(key,ax)
    if n in {"primeBase","wheelPrimes","wheelProduct","wheelProductEq","primeFast","packedPrimeControl","packedCompositeControl","packedSquareControl","packedBoundaryControl"}:
        assert "Classical.choice" not in ax,(key,ax)
    result[key]=sorted(ax)
assert "sorryAx" not in s
print(json.dumps({"status":"PASS","roots":result},indent=2))
