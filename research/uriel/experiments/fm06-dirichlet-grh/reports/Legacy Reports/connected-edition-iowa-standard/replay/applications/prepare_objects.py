"""Collect just the serialized research modules reached by the two applications."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[2]
PINS = BASE / 'FM06_2026-11-30/private_sources'
LLS = next(PINS.glob('lls-grh-*'))
BIN = PINS / 'lean-4.36.0-darwin_aarch64/bin'
FINAL = BASE / 'FM06_W03_Final_Three_2026-12-02'
CHUNK = BASE / 'FM06_W03_Chunk0_2026-12-01'
EXTERNAL = {'Mathlib', 'Batteries', 'Qq', 'Aesop', 'Lean', 'Lake', 'Init', 'Std',
            'ProofWidgets', 'Plausible', 'ImportGraph', 'LeanSearchClient', 'Cli'}

def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

def support_dirs():
    names = ('twelfth-consumers-compact twelfth-slice-compact eleventh-slice-reuse dense-pilot '
             'tenth-slice ninth-slice eighth-compose-fixed eighth-slice next-slice third-resume '
             'third-slice fourth-pilot fourth-slice fifth-slice sixth-slice seventh-slice '
             'frontier-32803-link-build frontier-32803-link even-order-build final-certificates low-comparison')
    roots = [FINAL/'consumers', *(FINAL/'selected'/f'chunk{i}' for i in (1,2,3)),
             *(CHUNK/n for n in names.split()),
             *(BASE/f'FM06_W03_{n}_run' for n in 'light lower chunk11 chunk13 dyadic uniform chunk4'.split()),
             BASE/'FM06_W03_remaining_2026-12-01', HERE/'prefix']
    roots.extend(p/'.lake/build/lib/lean' for p in [LLS, *(LLS/'.lake/packages'/n for n in ('Ankeny','Miller','Erdos985','Robin'))])
    return roots

def closure(targets):
    roots=support_dirs()
    visited={}
    pending=set(targets)
    while pending:
        batch={}
        for module in sorted(pending):
            rel=Path(*module.split('.')).with_suffix('.olean')
            choices=[d/rel for d in roots if (d/rel).is_file()]
            if not choices:
                raise FileNotFoundError(module)
            batch[module]=choices[0]
        pending.clear()
        result=subprocess.check_output([str(BIN/'lean'),'--run',str(HERE/'ApplicationImports.lean'),*map(str,batch.values())],
                                      cwd=HERE, text=True)
        rows=[json.loads(line) for line in result.splitlines()]
        if [str(p) for p in batch.values()]!=[r['path'] for r in rows]:
            raise ValueError('Object-header evidence out of order')
        for (module,path),row in zip(batch.items(),rows):
            visited[module]=dict(path=path,imports=row['imports'])
            pending.update(n for n in row['imports'] if n.split('.')[0] not in EXTERNAL)
        pending.difference_update(visited)
    return visited

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--variant', choices=['original','standard'], required=True)
    args=p.parse_args()
    target='LLS' if args.variant=='original' else 'RemainingConsumers'
    modules=closure([target])
    output=HERE/(args.variant+'-objects.tar.zst')
    manifest={}
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        artifact=Path(tmp)/output.name
        with artifact.open('wb') as dest:
            proc=subprocess.Popen(['zstd','-q','-T2','-3','--stdout'],stdin=subprocess.PIPE,stdout=dest)
            try:
                with tarfile.open(fileobj=proc.stdin,mode='w|',dereference=True) as tar:
                    for mod,record in sorted(modules.items()):
                        src=record['path']
                        item={'imports':record['imports'],'parts':{}}
                        for suffix in ('','.server','.private','.ir','.ir.sig'):
                            part=src.with_suffix(suffix) if suffix.startswith('.ir') else Path(str(src)+suffix)
                            if not part.is_file(): continue
                            rel='/'.join(mod.split('.'))+('.olean'+suffix if not suffix.startswith('.ir') else suffix)
                            info=tar.gettarinfo(str(part),arcname='application-olean/'+rel)
                            if not info.isreg():
                                raise ValueError('Expected bytes for '+rel)
                            with part.open('rb') as content:
                                tar.addfile(info,content)
                            item['parts'][rel]=dict(sha256=digest(part),bytes=part.stat().st_size)
                        manifest[mod]=item
            finally:
                proc.stdin.close()
                if proc.wait()!=0: raise RuntimeError('Compression failed')
        artifact.replace(output)
    (HERE/(args.variant+'-objects.json')).write_text(json.dumps(dict(root=target,archive_bytes=output.stat().st_size,
           archive_sha256=digest(output),modules=manifest),sort_keys=True,indent=2)+'\n')
    print(target,len(modules),output.stat().st_size,flush=True)

if __name__=='__main__':
    main()
