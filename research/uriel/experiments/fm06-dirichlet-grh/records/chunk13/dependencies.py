"""Trace local Lean imports against the committed chunk-12 and chunk-14 source records."""
from pathlib import Path
import argparse
import hashlib
import json
import re

def digest(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for n in ['records','prior12','prior14']:
        parser.add_argument('--'+n,type=Path,required=True)
    args=parser.parse_args()
    roots=[('current',Path.cwd()),('dyadic',args.prior14.resolve()),('uniform',args.prior12.resolve())]
    rec=args.records.resolve()
    todo=['Consumers13','Closed13']
    visited=set()
    trace=[]
    pins={}
    while todo:
        name=todo.pop()
        if name in visited: continue
        visited.add(name)
        rel=Path(*name.split('.')).with_suffix('.lean')
        for kind,d in roots:
            p=d/rel
            if p.is_file() and (kind=='current' or p.with_suffix('.olean').is_file()):break
        else:continue
        imports=re.findall(r'^import\s+([A-Za-z0-9_.]+)\s*$',p.read_text(),re.M)
        todo.extend(imports)
        if kind=='current':continue
        known=next((f for f in [rec/kind/rel,rec/'analytic'/rel,rec/'uniform'/rel,rec/'baseline/lean/CertificateInterface.lean' if name=='CertificateInterfaceLocal' else rec/kind/rel] if f.is_file() and digest(f)==digest(p)),None)
        if known is None:raise ValueError(f'Unmatched prior source: {kind}/{name}')
        pins[str(known.relative_to(rec))]=digest(known)
        trace.append({'module':name,'tree':kind,'source':known.relative_to(rec).as_posix(),
                      'source_sha256':digest(p),'loaded_olean_sha256':digest(p.with_suffix('.olean'))})
    for n in ['select_block.py','generate_chunk.py','generate_budgets.py','audit_envelope.py','render.py']:
        raw=args.prior12/n
        expected=rec/'uniform'/n
        assert digest(raw)==digest(expected),n
        pins[str(expected.relative_to(rec))]=digest(raw)
    Path('prior-inputs.json').write_text(json.dumps({'source_pins':dict(sorted(pins.items())),'lean_imports':sorted(trace,key=lambda r:r['module'])},indent=2)+'\n')
if __name__=='__main__':main()
