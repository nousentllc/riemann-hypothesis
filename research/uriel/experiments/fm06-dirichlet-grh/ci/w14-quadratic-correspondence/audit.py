import json,re,sys,hashlib
from pathlib import Path
out=Path(sys.argv[1]); layer=sys.argv[2]
name,prefix={"local":("LocalQuadratic","FM06.QuadraticLocal."),"enumerator":("SignedEnumerator","FM06.SignedEnumerator.")}[layer]
roots={
"local":"unitSign cyclicQuadraticUnique oddPrimeQuadraticClassified unitsFourCases unitsEightCases modFourDetermined modEightDetermined modFourThreeNegative modFourClassified kernelEightCases primitiveEightFiveNegative modEightClassified",
"enumerator":"signPeriod negativeBit negativeBitPeriod suppression suppressionAppend suppressionPositive suppressionPeriod signedCandidates signedCandidatesComplete multipleInBandIff squarefreeBit fundamentalBit acceptedCandidates acceptedCandidatesComplete acceptedCandidatesSound emptyExcludes oddTwoNegative zeroTwoNotNegative oddThreeNegative primitiveFourSignControl primitiveEightSignControl finiteEmptyControl finiteNonemptyControl"}[layer].split()
computable=set("signPeriod negativeBit suppression signedCandidates squarefreeBit fundamentalBit acceptedCandidates oddTwoNegative zeroTwoNotNegative oddThreeNegative primitiveFourSignControl primitiveEightSignControl finiteEmptyControl finiteNonemptyControl unitsFourCases unitsEightCases".split())
source=(out/(name+".lean")).read_bytes()
s=(out/"kernel.log").read_text()
assert b"sorry" not in source and b"native_decide" not in source
assert "sorryAx" not in s
result={}
for root in roots:
    full=prefix+root
    m=re.findall(r"'"+re.escape(full)+r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",s)
    if len(m)!=1:raise ValueError("missing/duplicate "+full)
    axioms={x.strip() for x in m[0].split(",") if x.strip()}
    allowed={"propext","Quot.sound"} if root in computable else {"propext","Quot.sound","Classical.choice"}
    if not axioms<=allowed:raise ValueError("unexpected axiom "+full+str(axioms))
    result[full]=sorted(axioms)
print(json.dumps({"status":"PASS","layer":layer,"roots":result,"source_sha256":hashlib.sha256(source).hexdigest(),"scope":"Named local classification or signed enumeration arithmetic only; global CRT/Kronecker bridge and large-domain certification separate."},indent=2))
