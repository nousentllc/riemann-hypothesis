"""Replay the preserved lower-chunk Lean sources in an empty build directory."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys


def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for arg in ('bin','lls','prior11','prior12','prior13','prior14','work'):
        ap.add_argument(f'--{arg}',type=Path,required=True)
    ap.add_argument('--workers',type=int,default=2)
    ap.add_argument('--individual8',action='store_true',help='Also replay the earlier standalone chunk-8 route')
    ap.add_argument('--prepare-only',action='store_true',help='Verify pins and stage sources without compilation')
    a=ap.parse_args()
    assert a.workers>0
    source=Path(__file__).resolve().parent
    evidence=json.loads((source/'campaign-results.json').read_text())
    pins=json.loads((source/'preflight-lower.json').read_text())
    bins,checkout=a.bin.resolve(strict=True),a.lls.resolve(strict=True)
    for name,want in pins['binaries'].items():
        assert sha(bins/name)==want,name
    for name,want in pins['source_sha256'].items():
        assert sha(checkout/name)==want,name
    cwd=a.work.resolve()
    cwd.mkdir(exist_ok=False,parents=True)
    for p in source.iterdir():
        if p.is_file() and p.suffix in {'.lean','.py'}:
            shutil.copyfile(p,cwd/p.name)
    priors={c:getattr(a,'prior'+str(c)).resolve(strict=True) for c in range(11,15)}
    for module,entry in pins['prior_local_modules'].items():
        s=next(p/(module+'.lean') for p in (priors[c] for c in (11,13,14,12))
               if (p/(module+'.olean')).is_file() and (p/(module+'.lean')).is_file())
        assert sha(s)==entry['source_sha256'],module
    env={**os.environ,'FM06_LEAN_BIN':str(bins),'FM06_LLS_CHECKOUT':str(checkout),'FM06_LOWER_BUILD':str(cwd),
         **{f'FM06_CHUNK{c}_BUILD':str(p) for c,p in priors.items()}}

    if a.prepare_only:
        print(f'Staged {len(list(cwd.glob("*.lean")))} Lean sources with the recorded upstream pins')
        return

    def python(script,*args):
        subprocess.run([sys.executable,script,*map(str,args)],cwd=cwd,env=env,check=True)

    def build(module):
        python('check.py',module,4800,'lean','-o',module+'.olean',module+'.lean')

    def numeric(chunks):
        modules=[p.stem for c in chunks for p in sorted(cwd.glob(f'FastCertifiedFamily{c}_*.lean'))]
        with ThreadPoolExecutor(max_workers=a.workers) as pool:
            list(pool.map(build,modules))

    selected=set(evidence['closed_chunk_indices'])
    if 8 in selected and (a.individual8 or not {8,9,10}<=selected):
        for name in ('CaseSieve','FamilyRows','FastLift','LowerLift8','CertifiedFamily8_00','CertifiedFamily8_01','LowerClosed8'):
            build(name)
        python('verify.py',8)
    if not {8,9,10}<=selected:
        python('verify.py','--consumers-template',priors[11]/'Consumers11.lean',*sorted(selected))
        return
    build('LowerNumeric')
    build('FastLift')
    for c in (8,9,10):
        if not (cwd/f'LowerLift{c}.olean').is_file():
            build(f'LowerLift{c}')
    numeric((8,9,10))
    build('LowerUnified')
    python('verify_unified.py')
    extended={5,6,7}<=selected
    if extended:
        build('SeedLift')
        build('LowerSeedArithmetic')
        for c in (5,6,7):
            build(f'SeedNumeric{c}')
        numeric((5,6,7))
        build('LowerExtended')
        python('verify_unified.py','--extended')
    flags=['--extended'] if extended else []
    python('verify_unified.py','--consumers-template',priors[11]/'Consumers11.lean',*flags)


if __name__=='__main__':
    main()
