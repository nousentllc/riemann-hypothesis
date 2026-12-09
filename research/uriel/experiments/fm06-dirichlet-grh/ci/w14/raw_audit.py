#!/usr/bin/env python3
"""Audit computation definitions separately from the mathematical bridge."""
import re,sys,json,hashlib
from pathlib import Path
p=Path(sys.argv[1])
groups={
 "raw-arithmetic.log":["primeBit","rawPow","nodupBit","rawFactorCheck","rawActive","rawFullCheck","rawRelevant","rawIntervalCheck"],
 "raw-bridge.log":["primeBitSpec","nodupBitSpec","rawPowReference","rawFactorSpec","interpretFactors","interpretExponent","interpretSupport","rawFactorSound","rawActiveSet","rawRootSpec","rawRootGuardSpec","rawRowSpec","rawFullSpec","rawFullEquiv","rawFullSound","rawIntervalFactor","rawIntervalPair","rawCandidateRelevant","rawIntervalOddExclusion","boundedGenerationFromRawCertificates"],
 "raw-smoke.log":["smokePrime","smokeFactor","smokeFull","smokeBad"]}
result={}
for log,names in groups.items():
    s=(p/log).read_text()
    if re.search(r"\bsorryAx\b|declaration uses ['\"]sorry['\"]",s):raise ValueError("sorry "+log)
    roots={}
    for name,axs in re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",s):
        a={v.strip() for v in axs.split(",") if v.strip()}
        if name in roots or not a<={"propext","Classical.choice","Quot.sound"}:raise ValueError("bad root "+name)
        if log in {"raw-arithmetic.log","raw-smoke.log"} and "Classical.choice" in a:raise ValueError("choice in executable boundary "+name)
        roots[name]=sorted(a)
    expected={("FM06.Raw." if log!="raw-smoke.log" else "")+n for n in names}
    if set(roots)!=expected:raise ValueError("root inventory "+log+": "+str(set(roots)^expected))
    result[log]=roots
v={"status":"PASS","roots":result,"kernel_checked_targets":sum(map(len,result.values())),"source_sha256":{n:hashlib.sha256((p/n).read_bytes()).hexdigest() for n in ["RawArithmetic.lean","RawBridge.lean","RawSmoke.lean"]},"scope":"Computable list-based reference checker, equivalence and composition. Not full 100B coverage."}
(p/"raw-verdict.json").write_text(json.dumps(v,indent=2)+"\n");print(json.dumps(v,indent=2))
