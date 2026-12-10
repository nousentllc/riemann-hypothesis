#!/usr/bin/env python3
"""One source-level API repair, applied only to the disposable verified W06 project."""
import hashlib,json,sys
from pathlib import Path
p=Path(sys.argv[1])/'lean/FM06/PrimeOrder.lean'
out=Path(sys.argv[2])
raw=p.read_bytes()
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(raw)=='c5841aa6e75e476b631b7f307fa2292e3eeccb3736e1fd37e1f6c4184c807139'
before=b'      apply Subgroup.closure_le.mpr\n'
after=b'      apply (Subgroup.closure_le (K := chi_placeholder)).mpr\n'.replace(b'chi_placeholder','χ.toUnitHom.ker'.encode())
assert raw.count(before)==1
new=raw.replace(before,after)
p.write_bytes(new)
out.mkdir(parents=True,exist_ok=True)
receipt={'source_checkpoint':'107a1194d4f48458a66340935fb889d03b13ab09','prior_run':48247492745,'old_sha256':sha(raw),'new_sha256':sha(new),'repair':'explicit subgroup argument to pinned Mathlib closure_le; no statement changes'}
(out/'repair.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2))

