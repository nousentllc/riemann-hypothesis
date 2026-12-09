#!/usr/bin/env python3
import hashlib,json,re,sys
from pathlib import Path
p=Path(sys.argv[1]);names=['unitValuePowOne','reductionKernelCard','factorsThroughOfCoprimeKernel','primitiveProperReduction','primitivePrimeStep','factorsThroughOfPowerKernel'];prefix='FM06.Conductor.'
s=(p/'kernel.log').read_text();allowed={'propext','Classical.choice','Quot.sound'}
roots={}
for n in names:
    t=prefix+n
    m=re.findall(r"'"+re.escape(t)+r"' depends on axioms:\s*\[([^\]]*)\]",s)
    z=re.findall(r"'"+re.escape(t)+r"' does not depend on any axioms",s)
    assert len(m)+len(z)==1,(t,m,z)
    a={x.strip() for x in m[0].split(',') if x.strip()} if m else set()
    assert a<=allowed,(t,a);roots[t]=sorted(a)
assert len(roots)==6
j={'scope':'W07 reduction-kernel lemmas only; wild root-lifting premise remains explicit','toolchain':'leanprover/lean4:v4.35.0','mathlib':'56a005855ea17e0b0958f73ec801ae140b0a1679','source_sha256':hashlib.sha256((p/'ConductorReduction.lean').read_bytes()).hexdigest(),'kernel_checked_targets':6,'axioms':roots}
(p/'verdict.json').write_text(json.dumps(j,indent=2)+'\n')
print(json.dumps(j,indent=2))
