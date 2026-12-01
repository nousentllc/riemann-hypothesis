"""Rebuild the original chunk 11 certificate and recheck its exported roots in a fresh directory."""
from pathlib import Path
import argparse,hashlib,json,os,shutil,subprocess,sys
def digest(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for name in ['bin','lls','prior12','prior13','prior14','records','work']:
        ap.add_argument('--'+name,required=True,type=Path)
    ap.add_argument('--regenerate-only',action='store_true')
    ap.add_argument('--workers',type=int,default=2)
    args=ap.parse_args(); assert args.workers>=1
    cwd=args.work.resolve();cwd.mkdir(parents=True,exist_ok=False)
    here=Path(__file__).resolve().parent
    bins,lls,p12,p13,p14,records=[p.resolve(strict=True) for p in [args.bin,args.lls,args.prior12,args.prior13,args.prior14,args.records]]
    env=dict(os.environ,FM06_LEAN_BIN=str(bins),FM06_LLS_CHECKOUT=str(lls),FM06_CHUNK12_BUILD=str(p12),FM06_CHUNK13_BUILD=str(p13),FM06_CHUNK14_BUILD=str(p14))
    for p in [*here.glob('*.py'),*[here/(m+'.lean') for m in ('BFSComplete','UnitLift','SieveBridge','Consumers11','Observe11','Observe10','SearchCharacterization')]]:
        shutil.copy2(p,cwd/p.name)
    def step(name,*args,output=None):
        cmd=[sys.executable,name+'.py',*map(str,args)]
        if output:
            with (cwd/output).open('w') as f:subprocess.run(cmd,cwd=cwd,env=env,check=True,stdout=f)
        else:subprocess.run(cmd,cwd=cwd,env=env,check=True)
    step('preflight','--bin',bins,'--lls',lls,'--records',records,output='preflight.json')
    for mod in ['discover','make_sums','make_lifts','make_families','make_controls']:step(mod,p12)
    step('input_pins','--records',records,'--prior12',p12,'--prior13',p13,'--prior14',p14)
    a=json.loads((cwd/'prior-inputs.json').read_text());b=json.loads((here/'prior-inputs.json').read_text())
    assert a['python_sources']==b['python_sources']
    assert [(v['module'],v['source_sha256']) for v in a['imports']]==[(v['module'],v['source_sha256']) for v in b['imports']]
    step('check','observe','900','lean','--run','Observe11.lean')
    step('exhaustive')
    step('check','observe10','600','lean','--run','Observe10.lean')
    step('next_field',p12)
    step('make_lifts',p12,'--next')
    files=[*sorted(cwd.glob('Family*.lean')),*sorted(cwd.glob('C11Sum*.lean')),
           *[cwd/p for p in ('preflight.json','lifts.json','families.json','exceptions.json','rows.json',
                            'Closed11.lean','Fallback11.lean','Controls11.lean','observe.log','row-maxima.csv','observe10.log','NextLifts.lean','chunk10-frontier.json')]]
    hashes={p.name:digest(p) for p in files}
    for name,h in hashes.items():assert h==digest(here/name),name
    (cwd/'regeneration.json').write_text(json.dumps(hashes,indent=2)+'\n')
    if args.regenerate_only:return
    def build(m):
        step('check',m,'1500','lean','-o',m+'.olean',m+'.lean')
    for m in ('BFSComplete','UnitLift','Fallback11','SieveBridge'):build(m)
    step('check_search')
    step('batch','C11Sum*.lean',args.workers)
    step('batch','Family*.lean',args.workers)
    build('Controls11')
    build('Closed11')
    step('check_closed11')
    step('check_consumers11')
    step('check_next')
if __name__=='__main__':main()
