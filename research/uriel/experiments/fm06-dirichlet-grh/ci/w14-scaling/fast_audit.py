#!/usr/bin/env python3
import hashlib,json,re,sys
from pathlib import Path
p=Path(sys.argv[1])
groups={
 "fast-arithmetic.log":("FM06.Fast.",["primeFast","primeFastSpec","primeFastEq","binaryPowEq","factorFast","rootFast","rootGuardFast","rowFast","rowsFast","fullFast","factorFastEq","rootFastEq","rootGuardFastEq","rowFastEq","rowsFastEq","fullFastEq","fullFastSound","fastPrimeSmoke","fastPowerSmoke","fastPowerReduction","fastFullSmoke","fastRejectSmoke","trialFast","trialFastSpec","powFuel","powFuelEq","powFast","powFastEq"]),
 "fast-routing.log":("FM06.Fast.",["squareKeys","largeKeys","listGcd","gcdKeysSpec","gcdFast","shapeFast","dedupKeys","memDedupKeys","tableCheck","orderKeys","factorKeys","squareKeysSet","largeKeysSet","gcdFastCorrect","shapeFastSpec","orderKeysCorrect","blockFast","blockFastSound","boundedGenerationFromFastBlocks"]),
 "fast-pilot.log":("FM06.FastPilot.",["blockLeft","blockRight","blockWhole","missingFactor","missingRank","missingUnionTable","missingGcdTable","corruptUnionTable","ignoredSquareTables","covers","acceptedBlocks","composedOddExclusion"])
}
no_choice={"trialFast","powFuel","powFast","primeFast","factorFast","rootFast","rootGuardFast","rowFast","rowsFast","fullFast","squareKeys","largeKeys","listGcd","gcdFast","shapeFast","dedupKeys","tableCheck","orderKeys","blockFast","fastPrimeSmoke","fastPowerReduction","fastFullSmoke","fastRejectSmoke","blockLeft","blockRight","blockWhole","missingFactor","missingRank","missingUnionTable","missingGcdTable","corruptUnionTable","ignoredSquareTables"}
result={}
for log,(prefix,names) in groups.items():
    s=(p/log).read_text()
    if re.search(r"\bsorryAx\b|declaration uses ['\"]sorry['\"]",s):raise ValueError("sorry "+log)
    roots={}
    for name,axs in re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",s):
        a={v.strip() for v in axs.split(",") if v.strip()}
        if name in roots or not a<={"propext","Classical.choice","Quot.sound"}:raise ValueError("bad root "+name)
        if name.split(".")[-1] in no_choice and "Classical.choice" in a:raise ValueError("choice in executable boundary "+name)
        roots[name]=sorted(a)
    expected={prefix+n for n in names}
    if set(roots)!=expected:raise ValueError("root inventory "+log+": "+str(set(roots)^expected))
    result[log]=roots
v={"status":"PASS","roots":result,"kernel_checked_targets":sum(map(len,result.values())),"source_sha256":{n:hashlib.sha256((p/n).read_bytes()).hexdigest() for n in ["FastArithmetic.lean","FastRouting.lean","FastPilot.lean"]},"scope":"Arithmetic equivalence, exact route equality, compositional bounded block check; concrete 3..63 cutoff 13; no full-domain certificate."}
(p/"fast-verdict.json").write_text(json.dumps(v,indent=2)+"\n");print(json.dumps(v,indent=2))
