#!/usr/bin/env python3
import hashlib,json,re,sys
from pathlib import Path
p=Path(sys.argv[1])
groups={
"quadratic-arithmetic.log":("FM06.Quadratic.",["eligibleBit","squareRow","squareCheck","squareInterval"]),
"quadratic-bridge.log":("FM06.Quadratic.",["twoPowerKernel","primitiveTwoFourthExcluded","primitiveOddSquareExcluded","primitiveEvenConductorFour","quadraticConductorNecessary","quadraticCostNecessary","eligibleBitSpec","squareRowSpec","squareCheckRow","wordValueOne","squareCheckSound","squareIntervalSound","squareIntervalCostExclusion","boundedGenerationFromAllReferenceCertificates"]),
"quadratic-pilot.log":("FM06.QuadraticPilot.",["oddPrime","twoPrimary","mixed","nonunitRoot","invalidPrime","wrongProduct","missingModulus","tooSmallCutoff","intervalAccepted","fullGeneration"])}
v={}
for log,(prefix,names) in groups.items():
    s=(p/log).read_text()
    if re.search(r"\bsorryAx\b|declaration uses ['\"]sorry['\"]",s):raise ValueError("sorry "+log)
    roots={}
    for name,axs in re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",s):
        a={x.strip() for x in axs.split(",") if x.strip()}
        if name in roots or not a<={"propext","Classical.choice","Quot.sound"}:raise ValueError("axioms "+name)
        if (log=="quadratic-arithmetic.log" or (log=="quadratic-pilot.log" and not name.endswith(".fullGeneration"))) and "Classical.choice" in a:raise ValueError("choice in executable evaluation "+name)
        roots[name]=sorted(a)
    if set(roots)!={prefix+n for n in names}:raise ValueError("inventory "+log)
    v[log]=roots
i=json.loads((p/"quadratic-inputs.json").read_text())
if (i["cap"],i["cutoff"],i["moduli"],i["unit_witnesses"])!=(63,13,61,1226):raise ValueError("domain/witness inventory")
if hashlib.sha256((p/"QuadraticPilot.lean").read_bytes()).hexdigest()!=i["source_sha256"]:raise ValueError("input hash")
out={"status":"PASS","kernel_checked_targets":sum(map(len,v.values())),"roots":v,"cap":63,"cutoff":13,"unit_witnesses":1226,"positive_controls":3,"negative_controls":5,"interval":True,"full_generation":True,"source_sha256":{n:hashlib.sha256((p/n).read_bytes()).hexdigest() for n in ["QuadraticArithmetic.lean","QuadraticBridge.lean","QuadraticPilot.lean"]},"scope":"All-order bounded reference theorem, not scalable quadratic enumeration or 100B record proof"}
(p/"quadratic-verdict.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps(out,indent=2))
