"""Trace local proof dependencies to recorded source bytes and record the loaded compiled modules."""
from pathlib import Path
import argparse,hashlib,json,re
def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def main():
    parser=argparse.ArgumentParser()
    for name in ['records','prior12','prior13','prior14']:
        parser.add_argument('--'+name,type=Path,required=True)
    args=parser.parse_args()
    roots=[('new',Path.cwd()),('chunk13',args.prior13.resolve()),('dyadic',args.prior14.resolve()),('uniform',args.prior12.resolve())]
    todo=['Consumers11','Closed11'];seen=set();trace=[]
    while todo:
        name=todo.pop()
        if name in seen:continue
        seen.add(name);rel=Path(*name.split('.')).with_suffix('.lean')
        for kind,root in roots:
            p=root/rel
            if p.is_file() and (kind=='new' or p.with_suffix('.olean').exists()):break
        else:continue
        todo.extend(re.findall(r'^import\s+([A-Za-z0-9_.]+)\s*$',p.read_text(),re.M))
        if kind=='new':continue
        rec=args.records
        known=next((s for s in [rec/kind/rel,rec/'analytic'/rel,rec/'uniform'/rel,rec/'baseline/lean/CertificateInterface.lean' if name=='CertificateInterfaceLocal' else rec/kind/rel] if s.is_file() and sha(s)==sha(p)),None)
        if known is None:raise ValueError((kind,name))
        trace.append(dict(module=name,path=str(known.relative_to(rec)),source_sha256=sha(p),compiled_sha256=sha(p.with_suffix('.olean'))))
    scripts={}
    for name in ['audit_envelope.py','select_block.py','render.py','generate_chunk.py']:
        v=sha(args.prior12/name)
        assert v==sha(args.records/'uniform'/name)
        scripts[name]=v
    Path('prior-inputs.json').write_text(json.dumps(dict(imports=sorted(trace,key=lambda r:r['module']),python_sources=scripts),indent=2)+'\n')
if __name__=='__main__':main()
