#!/usr/bin/env python3
import hashlib,json,re,sys
from pathlib import Path
p=Path(sys.argv[1])
groups={
"record-arithmetic.log":("FM06.Envelope.",["eligible","upperCheck","validUnit","lowerRows","lowerCheck","envelopeCheck"]),
"record-bridge.log":("FM06.Envelope.",["eligibleSpec","validUnitSpec","generationMonotone","wordTrivial","upperCheckSound","containsSpec","notContainsSpec","guardContainsSpec","lowerCheckSpec","lowerCheckSound","leastCutoff","strictRecord","leastCutoffFromEndpoints","recordEnvelopeCorrect","envelopeCheckSound"]),
"record-pilot.log":("FM06.RecordPilot.",["upperPositive","lowerPositive","badOutsider","badInverse","tooLargeLowerCutoff","tooSmallUpperCutoff","missingUpper","missingRecord","acceptedEnvelope","exactRecords","exactEndpoints"])}
v={}
for log,(prefix,names) in groups.items():
    s=(p/log).read_text()
    if re.search(r"\bsorryAx\b|declaration uses ['\"]sorry['\"]",s):raise ValueError("sorry "+log)
    roots={}
    for name,axs in re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",s):
        a={x.strip() for x in axs.split(",") if x.strip()}
        if name in roots or not a<={"propext","Classical.choice","Quot.sound"}:raise ValueError("axioms "+name)
        if (log=="record-arithmetic.log" or (log=="record-pilot.log" and name.split(".")[-1] not in {"exactRecords","exactEndpoints"})) and "Classical.choice" in a:raise ValueError("choice in computation "+name)
        roots[name]=sorted(a)
    if set(roots)!={prefix+n for n in names}:raise ValueError("inventory "+log+": "+str(set(roots)^{prefix+n for n in names}))
    v[log]=roots
i=json.loads((p/"record-inputs.json").read_text())
if (i["cap"],i["moduli"],i["unit_witnesses"])!=(63,61,1226) or i["records"]!=[[3,2],[4,3],[6,5],[12,7],[20,11],[24,13]]:raise ValueError("domain")
if hashlib.sha256((p/"RecordPilot.lean").read_bytes()).hexdigest()!=i["source_sha256"]:raise ValueError("input digest")
out={"status":"PASS","kernel_checked_targets":sum(map(len,v.values())),"roots":v,"cap":63,"records":i["records"],"unit_witnesses":1226,"positive_controls":2,"negative_controls":6,"exact_envelope":True,"source_sha256":{n:hashlib.sha256((p/n).read_bytes()).hexdigest() for n in ["RecordArithmetic.lean","RecordBridge.lean","RecordPilot.lean"]},"scope":"Exact small strict-record envelope and endpoints, not 100B numerical coverage"}
(p/"record-verdict.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps(out,indent=2))
