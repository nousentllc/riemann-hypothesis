"""Rebuild the final dyadic certificates in a fresh directory with a pinned, built LLS tree."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

SOURCES = ['BoundedTable','UniformTools','Dyadic','Data','Boundary','Observe','Observe13','Schedule','Arithmetic','Consumers']
GENERATORS = ['emit_table.py','generate.py','generate_schedule.py']
SCRIPTS = ['check.py','preflight.py','select_block.py','explore.py','audit.py','scout13.py',
           'run_primary.py','check_cover.py','check_schedule.py','finish_schedule.py','check_consumers.py',*GENERATORS]

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('bin','lls','records','work'):
        p.add_argument('--'+name,required=True,type=Path)
    p.add_argument('--chunk12',type=Path,help='Built directory with the prior verified FullChunk.olean for the downstream export')
    p.add_argument('--regenerate-only',action='store_true',help='Check generated evidence against retained files before the formal builds')
    args=p.parse_args()
    src=Path(__file__).resolve().parent
    work=args.work.resolve()
    records=args.records.resolve(strict=True)
    env=dict(os.environ,FM06_LEAN_BIN=str(args.bin.resolve(strict=True)),FM06_LLS_CHECKOUT=str(args.lls.resolve(strict=True)))
    if args.chunk12:
        prior=args.chunk12.resolve(strict=True)
        if not (prior/'FullChunk.olean').is_file():
            p.error('The supplied chunk-12 build does not contain FullChunk.olean')
        env['FM06_CHUNK12_BUILD']=str(prior)
    work.mkdir(parents=True,exist_ok=False)
    for name in SCRIPTS+[mod+'.lean' for mod in SOURCES]:
        shutil.copy2(src/name,work/name)
    def step(script,*params):
        subprocess.run([sys.executable,script,*map(str,params)],cwd=work,env=env,check=True)
    def build(mod):
        step('check.py',mod,'600','lean','-o',mod+'.olean',mod+'.lean')
    step('preflight.py','--bin',env['FM06_LEAN_BIN'],'--lls',env['FM06_LLS_CHECKOUT'],'--records',records)
    step('explore.py')
    for mod in ['Observe','Observe13']:
        step('check.py',mod,'1200','lean','--run',mod+'.lean')
    for script in ['audit.py','scout13.py',*GENERATORS]:
        step(script)
    generated=['PrimeTable.lean','Cover.lean','OriginalSchedule.lean',*[f'Rows{i}.lean' for i in range(0,2400,200)]]
    for name in generated+['schedule.csv','cover.csv','scout13.csv','audit.json','scout13.json','Observe.log','Observe13.log']:
        if (work/name).read_bytes()!=(src/name).read_bytes():
            raise ValueError('Regeneration mismatch for '+name)
    if args.regenerate_only:
        return
    for mod in ('BoundedTable','UniformTools','Dyadic','Data','Boundary','PrimeTable','Cover','Schedule','Arithmetic'):
        build(mod)
    step('check_cover.py')
    step('check_schedule.py')
    if args.chunk12:
        step('check_consumers.py')

if __name__=='__main__':
    main()
