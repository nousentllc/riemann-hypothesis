import json,re,sys,hashlib
from pathlib import Path
out=Path(sys.argv[1]); layer=sys.argv[2]
name,prefix={"crt":("QuadraticCRT","FM06.QuadraticCRT."),"semantics":("QuadraticSemantics","FM06.QuadraticSemantics."),"star":("QuadraticPrimeStar","FM06.QuadraticPrimeStar.")}[layer]
roots=json.loads("{\"crt\":[\"crtUnits\",\"crtFst\",\"crtSnd\",\"leftCharacter\",\"rightCharacter\",\"leftEval\",\"rightEval\",\"crtEval\",\"crtFactor\",\"leftTorsion\",\"rightTorsion\",\"localPrimitive\",\"primitiveQuadraticFactors\"],\"semantics\":[\"signedInteger\",\"signedResidueLt\",\"signedResidueCast\",\"squareResidueSpec\",\"oddBitSpec\",\"twoBitSpec\",\"squarefreeBitSpec\",\"FundamentalShape\",\"fundamentalBitSpec\"],\"star\":[\"primeStar\",\"primeStarOdd\",\"primeStarTwo\",\"twoSymbolSquare\",\"fourSymbol\",\"minusFourSymbol\",\"eightSymbol\",\"minusEightSymbol\",\"OddPrime\",\"localSymbol\",\"listOddSymbols\",\"listTwoSymbols\"]}")[layer]
source=(out/(name+".lean")).read_bytes(); log=(out/"kernel.log").read_text()
if re.search(rb'\b(sorry|admit|native_decide)\b',source) or "sorryAx" in log:raise ValueError("untrusted proof")
result={}
for root in roots:
    full=prefix+root
    m=re.findall(r"'"+re.escape(full)+r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log)
    if len(m)!=1:raise ValueError("missing/duplicate root "+full)
    axioms={x.strip() for x in m[0].split(",") if x.strip()}
    allowed={"propext","Quot.sound","Classical.choice"}
    if root in {"signedInteger","primeStar"}:allowed.remove("Classical.choice")
    if not axioms<=allowed:raise ValueError("unexpected axiom "+full+str(axioms))
    result[full]=sorted(axioms)
print(json.dumps({"status":"PASS","layer":layer,"roots":result,"source_sha256":hashlib.sha256(source).hexdigest(),"scope":"Binary CRT, reference sign/shape semantics or prime-star/list symbol transport; no global signed-discriminant representation or 10M theorem."},indent=2))
