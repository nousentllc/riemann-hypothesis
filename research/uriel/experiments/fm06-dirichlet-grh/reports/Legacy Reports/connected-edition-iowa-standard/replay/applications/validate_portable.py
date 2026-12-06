"""Use only the packed research objects and the pinned external libraries in a local control."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import time
import tempfile

from prepare_objects import HERE,BIN,LLS,digest

def run(variant):
    d=HERE/'portable-control'
    d.mkdir(exist_ok=True)
    temporary=tempfile.TemporaryDirectory(dir=d)
    objects=Path(temporary.name)
    used={}
    for tag in (['original','standard'] if variant=='both' else ['original']):
        rec=json.loads((HERE/(tag+'-objects.json')).read_text())
        if digest(HERE/(tag+'-objects.tar.zst'))!=rec['archive_sha256']: raise ValueError('Package checksum')
        for mod in rec['modules'].values():
            for rel,f in mod['parts'].items():
                if rel in used and used[rel]!=f:raise ValueError('Conflicting module '+rel)
                used[rel]=f
        subprocess.run(['tar','-xf',str(HERE/(tag+'-objects.tar.zst')),'-C',str(objects)],check=True)
        if any(path.is_symlink() for path in objects.rglob('*')):raise ValueError('Portable archive contains a symlink')
    env=dict(os.environ,PATH=str(BIN)+os.pathsep+os.environ['PATH'],LEAN_NUM_THREADS='1')
    allpaths=subprocess.check_output([BIN/'lake','env','printenv','LEAN_PATH'],cwd=LLS,env=env,text=True).strip().split(os.pathsep)
    homes=[(LLS/p).resolve() for p in allpaths]
    libs=[p for p in homes if '/.lake/packages/' in str(p) and not any('/packages/'+x+'/' in str(p) for x in ('Ankeny','Miller','Erdos985','Robin'))]
    env['LEAN_PATH']=os.pathsep.join(map(str,[objects/'application-olean',*libs]))
    module='ControlApplications' if variant=='both' else 'ControlOriginal'
    start=time.monotonic()
    log=d/(variant+'-matched-control.log')
    with log.open('wb') as f:
        p=subprocess.run([BIN/'lean','-j1',module+'.lean'],cwd=HERE,env=env,stdout=f,stderr=subprocess.STDOUT)
    if p.returncode: raise ValueError(log.read_text()[-2000:])
    declarations={}
    for name,axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]",log.read_text()):
        declarations[name]=sorted(a.strip() for a in axioms.split(','))
    base={'Classical.choice','Quot.sound','propext'}
    native={f'LLS.chunk2_ok_{i}._native.native_decide.ax_1_1' for i in range(15)}
    targets=['bach2_unconditional','miller2_unconditional']
    if variant=='both': targets+=['FM06.ProviderReplay.bach','FM06.ProviderReplay.miller']
    for name in targets:
        if set(declarations[name])!=(base if name.startswith('FM06.') else base|native):
            raise ValueError('Unexpected conditional axiom dependencies')
    (d/(variant+'-validated.json')).write_text(json.dumps(dict(control='provider supplied as an explicit hypothesis',
        exit=p.returncode,wall_seconds=round(time.monotonic()-start,3),packed_parts=len(used),axioms=declarations,
        source_sha256=digest(HERE/(module+'.lean')),log_sha256=digest(log)),indent=2)+'\n')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--variant',choices=['original','both'],required=True)
    args=p.parse_args()
    run(args.variant)
