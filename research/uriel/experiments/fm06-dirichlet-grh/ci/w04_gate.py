#!/usr/bin/env python3
"""Fail-closed W04 continuation driver; the checkpoint remains immutable."""
import argparse,csv,hashlib,json,os,re,shutil,subprocess,sys,tempfile
from pathlib import Path
PIN='107a1194d4f48458a66340935fb889d03b13ab09'
SRC='c36f44f53419859ad338678a900872cb2d72152a6b0885d6ca413b3a091c87bb'
PLAN='0c5a1304449179cd1bc44c97f66c220c5f55b9e8376f4760759ee1abeb40c811'
KEYS=['shape_excluded','incompatible','tested','odd_obstructions','ell_tests']
FIELDS=['first','last']+KEYS

def need(ok,msg):
    if not ok: raise ValueError(msg)
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def get(p): return json.loads(p.read_text())
def put(p,x): p.write_text(json.dumps(x,indent=2,sort_keys=True)+'\n')
def identity(): return dict(checkpoint=PIN,source_sha256=SRC,plan_sha256=PLAN,cutoff=139,run_id=os.getenv('GITHUB_RUN_ID','local'),attempt=os.getenv('GITHUB_RUN_ATTEMPT','1'),workflow_commit=os.getenv('GITHUB_SHA','local'))
def plan(root):
    need(sha(root/'code/odd_harmonic.cpp')==SRC and sha(root/'shard-plan.csv')==PLAN,'source or plan pin')
    rows=list(csv.DictReader((root/'shard-plan.csv').open())); need(len(rows)==88,'shard count')
    out={}; at=12200000001
    for i,r in enumerate(rows,1):
        n=r['shard']; a,b,k=map(int,(r['first'],r['last'],r['moduli']))
        need(n==f'missing-{i:03d}' and a==at and b>=a and k==b-a+1,'plan interval '+n); out[n]=(a,b); at=b+1
    need(at==99980000001,'plan endpoint'); return out

def check_rows(d,n,a,b,bad=0):
    need((d/(n+'.status')).read_text().strip()==str(int(bool(bad))),'exit '+n)
    with (d/(n+'.csv')).open() as f:
        reader=csv.DictReader(f); need(reader.fieldnames==FIELDS,'header '+n); rows=sorted(reader,key=lambda r:int(r['first']))
    at=a; t={k:0 for k in KEYS}
    for r in rows:
        need(set(r)==set(FIELDS) and all(re.fullmatch('[0-9]+',r[k] or '') for k in FIELDS),'invalid counts '+n)
        lo,hi=int(r['first']),int(r['last']); v={k:int(r[k]) for k in KEYS}
        need(lo==at and lo<=hi<=b and sum(v[k] for k in KEYS[:4])==hi-lo+1 and v['ell_tests']>=v['tested']+v['odd_obstructions'],'coverage '+n)
        for k in KEYS:t[k]+=v[k]
        at=hi+1
    need(at==b+1 and t['odd_obstructions']==bad,'incomplete/obstruction '+n)
    log=(d/(n+'.log')).read_text(); matches=re.findall(r'done=(\d+) shape_excluded=(\d+) incompatible=(\d+) tested=(\d+) odd_obstructions=(\d+) ell_tests=(\d+)',log)
    need(len(matches)==1 and list(map(int,matches[0]))==[b-a+1]+[t[k] for k in KEYS],'log counts '+n)
    need(len(re.findall(r'^OBSTRUCTION n=\d+ ell=\d+$',log,re.M))==bad,'obstruction log '+n); return t

def manifest(d):
    files=sorted(p for p in d.rglob('*') if p.is_file() and p!=d/'SHA256SUMS'); (d/'SHA256SUMS').write_text(''.join(f'{sha(p)}  {p.relative_to(d)}\n' for p in files))
def verify_manifest(d):
    seen=set()
    for line in (d/'SHA256SUMS').read_text().splitlines():
        h,n=line.split(maxsplit=1); p=d/n
        need(n not in seen and not p.is_symlink() and p.resolve().is_relative_to(d.resolve()) and p.is_file() and sha(p)==h,'artifact hash '+n); seen.add(n)
    need(seen=={str(p.relative_to(d)) for p in d.rglob('*') if p.is_file() and p!=d/'SHA256SUMS'},'artifact file set')

def execute(binary,d,n,a,b,threads):
    with (d/(n+'.log')).open('w') as f:
        rc=subprocess.run(['/usr/bin/time','-f','peak_rss_kib=%M elapsed_s=%e',str(binary),str(a),str(b),str(threads),str(d/(n+'.csv')),'500000000'],stdout=f,stderr=subprocess.STDOUT).returncode
    (d/(n+'.status')).write_text(str(rc)+'\n'); need(rc==0,'nonzero exit '+n); return check_rows(d,n,a,b)

def prepare(root,d,threads):
    plan(root); d.mkdir(parents=True,exist_ok=False)
    with (d/'pilot.log').open('w') as f: rc=subprocess.run(['bash',str(root/'reproduce.sh')],stdout=f,stderr=subprocess.STDOUT).returncode
    need(rc==0,'archived fresh control runner failed')
    matches=re.findall(r'^Fresh replay outputs: (.+)$',(d/'pilot.log').read_text(),re.M); need(len(matches)==1,'control output location'); fresh=Path(matches[0])
    v=get(fresh/'receipts/harmonic-controls.json'); need(v['factorization_controls']==6492 and v['minimal_candidate_hits']==619 and v['induced_failure_moduli']==1378 and v['all_match_sympy'] is True and v['identical_parent_positive_control'] is True,'positive/factor controls')
    check_rows(fresh/'receipts','harmonic-positive',3,20000,619)
    key=lambda j:sorted((x['n'],x['G'],x['index_before'],x['index_at']) for x in j['endpoint_checks'])
    new=key(get(fresh/'receipts/quadratic139-exact-endpoints.json')); old=key(get(root/'receipts/quadratic139-exact-endpoints.json')); need(len(new)==11 and new==old,'quadratic endpoints')
    shutil.copytree(fresh/'receipts',d/'controls'); shutil.copyfile(fresh/'odd_harmonic',d/'odd139'); (d/'odd139').chmod(0o755)
    # The archived runner executed this exact binary in both fresh pilots.
    for n,a,b in [('harmonic-pilot',10000000001,10020000000),('odd139-high-end',99980000001,100000000000)]:
        need(check_rows(fresh/'receipts',n,a,b)==check_rows(root/'receipts',n,a,b),'pilot mismatch '+n)
    put(d/'build.json',{**identity(),'binary_sha256':sha(d/'odd139'),'compiler':subprocess.check_output(['g++','--version'],text=True),'controls_passed':True})
    manifest(d); verify_manifest(d); print('PASS: fresh controls, 11 exact endpoints, both 20M pilots, common binary.')

def check_build(d):
    verify_manifest(d); m=get(d/'build.json'); need(all(m.get(k)==v for k,v in identity().items()) and m.get('controls_passed') is True and m.get('binary_sha256')==sha(d/'odd139'),'build provenance'); return m

def shard(root,build,d,n,threads):
    a,b=plan(root)[n]; m=check_build(build); binary=build/'odd139'; binary.chmod(0o755); d.mkdir(parents=True,exist_ok=False)
    t=execute(binary,d,n,a,b,threads); need(sha(binary)==m['binary_sha256'],'binary changed')
    for ext,h in [('source.sha256',SRC),('binary.sha256',m['binary_sha256'])]: (d/(n+'.'+ext)).write_text(f'{h}  {ext}\n')
    (d/(n+'.receipts.sha256')).write_text(''.join(f'{sha(d/(n+"."+e))}  {n}.{e}\n' for e in ['csv','log','status']))
    put(d/'shard.json',{**identity(),'name':n,'first':a,'last':b,'binary_sha256':m['binary_sha256'],'threads':threads,'counts':t}); manifest(d); print('PASS',n,t)

def aggregate(root,build,shards,d):
    expected=plan(root); m=check_build(build); d.mkdir(parents=True,exist_ok=False); flat=d/'receipts'; flat.mkdir()
    prefix='fm06-w04-shard-'+identity()['run_id']+'-'+identity()['attempt']+'-'
    folders={p.name:p for p in shards.iterdir()}; need(set(folders)=={prefix+n for n in expected} and all(p.is_dir() for p in folders.values()),'missing/extra shard artifacts')
    for n,(a,b) in expected.items():
        f=folders[prefix+n]; verify_manifest(f); j=get(f/'shard.json')
        need(all(j.get(k)==v for k,v in identity().items()) and (j['name'],j['first'],j['last'],j['binary_sha256'])==(n,a,b,m['binary_sha256']) and j['counts']==check_rows(f,n,a,b),'shard provenance '+n)
        need((f/(n+'.source.sha256')).read_text().split()[0]==SRC and (f/(n+'.binary.sha256')).read_text().split()[0]==m['binary_sha256'],'hash mismatch '+n)
        lines=(f/(n+'.receipts.sha256')).read_text().splitlines(); need(len(lines)==3 and {x.split(maxsplit=1)[1] for x in lines}=={n+'.'+e for e in ['csv','log','status']},'receipt set '+n)
        for line in lines:
            h,k=line.split(maxsplit=1); need(sha(f/k)==h,'receipt hash '+k)
        for e in ['csv','log','status','source.sha256','binary.sha256','receipts.sha256']: shutil.copyfile(f/(n+'.'+e),flat/(n+'.'+e))
    with (d/'aggregate.log').open('w') as f: rc=subprocess.run([sys.executable,str(root/'code/validate_extension.py'),'--extra-dir',str(flat),'--require-full','--write',str(d/'extension-summary.json')],stdout=f,stderr=subprocess.STDOUT).returncode
    need(rc==0,'archived validator failed'); s=get(d/'extension-summary.json'); need(s['full_target_complete'] is True and not s['coverage_gaps'] and s['contiguous_all_order_frontier']==10**11 and s['counts']['odd_obstructions']==0,'full coverage')
    need([(r['n'],r['G']) for r in s['quadratic_only_record_candidates']]==[(37764610555,149),(48194014340,157),(83441524724,167)] and s['record_count_at_contiguous_frontier']==24 and s['maximum_at_contiguous_frontier']==167,'record envelope')
    put(d/'verdict.json',{**identity(),'binary_sha256':m['binary_sha256'],'new_shards':88,'new_candidates':87780000000,'all_order_computational_gate':'PASS','record_count':24,'maximum':167,'scope':'Integer computation and archived reductions; not a Lean kernel proof or external replication.'}); manifest(d); print('PASS: complete recorded 100B computational coverage.')

def selftest(root):
    need(sum(b-a+1 for a,b in plan(root).values())==87780000000,'plan total')
    with tempfile.TemporaryDirectory() as td:
        p=Path(td); n='test'; (p/(n+'.status')).write_text('0\n'); (p/(n+'.log')).write_text('done=2 shape_excluded=0 incompatible=1 tested=1 odd_obstructions=0 ell_tests=1\n'); c=p/(n+'.csv'); h=','.join(FIELDS)+'\n'; valid='10,11,0,1,1,0,1\n'; c.write_text(h+valid); check_rows(p,n,10,11)
        for bad in ['10,10,0,0,1,0,1\n','10,11,-1,2,1,0,1\n','10,11,0,0,1,1,2\n','10,11,0,1,1,0,0\n','10,10,0,0,1,0,1\n10,11,0,1,1,0,1\n']:
            c.write_text(h+bad)
            try: check_rows(p,n,10,11)
            except ValueError: pass
            else: raise AssertionError('accepted malformed coverage')
        c.write_text(h+valid); manifest(p); verify_manifest(p); c.write_text('changed')
        try: verify_manifest(p)
        except ValueError: pass
        else: raise AssertionError('accepted changed digest')
    print('PASS: exact plan and six rejection controls.')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__); p.add_argument('action',choices=['plan','selftest','prepare','shard','aggregate']); p.add_argument('--root',required=True,type=Path); p.add_argument('--out',type=Path); p.add_argument('--build',type=Path); p.add_argument('--shards',type=Path); p.add_argument('--name'); p.add_argument('--threads',type=int,default=4); a=p.parse_args(); need(1<=a.threads<=16,'threads')
    if a.action=='plan': print(json.dumps({'shard':list(plan(a.root))},separators=(',',':')))
    elif a.action=='selftest': selftest(a.root)
    elif a.action=='prepare': prepare(a.root,a.out,a.threads)
    elif a.action=='shard': shard(a.root,a.build,a.out,a.name,a.threads)
    elif a.action=='aggregate': aggregate(a.root,a.build,a.shards,a.out)
