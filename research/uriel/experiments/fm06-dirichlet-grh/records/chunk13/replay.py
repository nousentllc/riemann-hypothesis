"""Regenerate the chunk-13 sources, compile the certificates, and replay the proof exports."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

def digest(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for label in ['bin','lls','records','prior12','prior14','work']:
        p.add_argument('--'+label,type=Path,required=True)
    p.add_argument('--regenerate-only',action='store_true')
    args=p.parse_args()
    here=Path(__file__).resolve().parent
    work=args.work.resolve()
    records=args.records.resolve(strict=True)
    p12,p14=args.prior12.resolve(strict=True),args.prior14.resolve(strict=True)
    binary,lls=args.bin.resolve(strict=True),args.lls.resolve(strict=True)
    env=dict(os.environ,FM06_LEAN_BIN=str(binary),FM06_LLS_CHECKOUT=str(lls),
             FM06_CHUNK12_BUILD=str(p12),FM06_CHUNK14_BUILD=str(p14))
    work.mkdir(parents=True,exist_ok=False)
    inputs=['Row13','CesBound13','Sound13','Route13','Consumers13']
    for file in [*here.glob('*.py'),*[here/(m+'.lean') for m in inputs]]:
        shutil.copy2(file,work/file.name)
    def step(file,*args,output=None):
        cmd=[sys.executable,file,*map(str,args)]
        if output is None:
            subprocess.run(cmd,cwd=work,env=env,check=True)
        else:
            with (work/output).open('w') as f:
                subprocess.run(cmd,cwd=work,env=env,check=True,stdout=f)
    step('preflight.py','--bin',binary,'--lls',lls,'--records',records,output='preflight.json')
    step('generate.py','--prior',p12,'--scout',records/'dyadic/scout13.csv')
    step('control.py',p12)
    step('Anchors.py',p12)
    step('fallback.py',p12)
    step('assemble.py',p12)
    step('dependencies.py','--records',records,'--prior12',p12,'--prior14',p14)
    if json.loads((work/'prior-inputs.json').read_text())['source_pins']!=json.loads((here/'prior-inputs.json').read_text())['source_pins']:
        raise ValueError('Prior source hashes differ')
    shutil.copy2(records/'dyadic/Observe13.lean',work/'Observe13.lean')
    step('check.py','observe13','1200','lean','--run','Observe13.lean')
    if (work/'observe13.log').read_bytes()!=(records/'dyadic/Observe13.log').read_bytes():
        raise ValueError('Pinned executable observation mismatch')
    generated=['Closed13.lean','SplitData.lean','Table705.lean','Ces705.lean','Fallback13.lean','rows.csv','batches.json','divisor-budget.json','one-anchor-control.json','preflight.json',
               *[f'Cert13_{i}.lean' for i in range(7)]]
    observed={}
    for name in generated:
        observed[name]=digest(work/name)
        if observed[name]!=digest(here/name):raise ValueError('Regeneration mismatch: '+name)
    (work/'regeneration.json').write_text(json.dumps({'files':observed,'upstream_observations':838,
        'upstream_sha256':digest(work/'observe13.log')},indent=2)+'\n')
    if args.regenerate_only:return
    def build(m):
        step('check.py',m,'900','lean','-o',m+'.olean',m+'.lean')
    for name in ['Row13','SplitData','Table705','Ces705','CesBound13','Sound13','Route13','Fallback13']:
        build(name)
    step('build_rows.py')
    step('check_closed.py')
    step('check_consumers13.py')
if __name__=='__main__':main()
