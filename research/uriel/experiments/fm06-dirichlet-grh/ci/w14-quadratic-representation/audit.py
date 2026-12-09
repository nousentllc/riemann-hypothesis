import hashlib,json,re,sys
from pathlib import Path
out=Path(sys.argv[1]); layer=sys.argv[2]
names={"symbols":("RepresentationSymbols","FM06.QuadraticRepresentation."),"global":("QuadraticGlobal","FM06.QuadraticGlobal."),"cost":("QuadraticCost","FM06.QuadraticCost.")}
name,prefix=names[layer]
roots=json.loads("{\"symbols\":[\"primeSymbol\",\"primeSymbolOne\",\"primeSymbolMul\",\"primeSymbolStar\",\"primeStarMagnitude\",\"primeStarModFour\",\"signBitSymbol\",\"signedIntegerMagnitude\",\"signedScale\",\"signedFlip\",\"residueOfCast\",\"conductorShape\",\"coreFundamental\"],\"global\":[\"crtEvalNat\",\"primitiveNonprincipal\",\"oddLocalRepresentation\",\"oddRepresentation\",\"twoPartOne\",\"twoPartFour\",\"twoPartEight\",\"twoPartRepresentation\",\"globalRepresentationFromShape\",\"globalRepresentation\"],\"cost\":[\"quadraticSuppressedValue\",\"suppressionListProduct\",\"costEquality\",\"representedCostExcluded\"]}")[layer]
source=(out/(name+".lean")).read_bytes()
log=(out/"kernel.log").read_text()
if re.search(rb'\b(sorry|admit|native_decide)\b',source) or "sorryAx" in log:raise ValueError("untrusted proof")
result={}
for root in roots:
    full=prefix+root
    m=re.findall(r"'"+re.escape(full)+r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log)
    if len(m)!=1:raise ValueError("missing/duplicate root "+full)
    ax={x.strip() for x in m[0].split(",") if x.strip()}
    if not ax<={"propext","Quot.sound","Classical.choice"}:raise ValueError("unexpected axiom "+full+str(ax))
    result[full]=sorted(ax)
print(json.dumps({"status":"PASS","layer":layer,"roots":result,"source_sha256":hashlib.sha256(source).hexdigest(),"scope":"Scoped mathematical source gate; no independent replay or large-domain evaluation."},indent=2))
