#!/usr/bin/env python3
"""Check exact inclusive coverage, controls, and quadratic survivors; no fresh proof replay.
Every accepted file must have a successful exit receipt and contiguous block rows.
Optionally add completed sharded run output via --extra-dir. Never extrapolate gaps.
"""
import argparse,csv,hashlib,json,math,re
from pathlib import Path
R=Path(__file__).resolve().parents[1]; P=R/'receipts'; B=100_000_000_000; BASE=10_000_000_000; Y=139
parser=argparse.ArgumentParser();parser.add_argument('--extra-dir',type=Path);parser.add_argument('--require-full',action='store_true');parser.add_argument('--write',type=Path);a=parser.parse_args()
files=[('harmonic-pilot',10_000_000_001,10_020_000_000),('odd139-block02',10_020_000_001,10_200_000_000),('odd139-block03',10_200_000_001,11_200_000_000),('odd139-block04',11_200_000_001,12_200_000_000),('odd139-high-end',99_980_000_001,B)]
keys=['shape_excluded','incompatible','tested','odd_obstructions','ell_tests']; totals={k:0 for k in keys}; all_runs=[]; intervals=[]

def load(root,name,lo,hi):
    c=root/(name+'.csv'); log=root/(name+'.log'); status=root/(name+'.status')
    assert status.read_text().strip()=='0',(name,'nonzero exit')
    rows=sorted(list(csv.DictReader(c.open())),key=lambda r:int(r['first'])); now=lo;t={k:0 for k in keys}
    for row in rows:
        x,y=int(row['first']),int(row['last']); assert x==now and x<=y<=hi,(name,x,y,now,hi)
        assert sum(int(row[k]) for k in keys[:4])==y-x+1,(name,row)
        assert int(row['odd_obstructions'])==0,(name,row)
        for k in keys:t[k]+=int(row[k])
        now=y+1
    assert now==hi+1,(name,'incomplete',now,hi)
    text=log.read_text(); matches=re.findall(r'done=(\d+) shape_excluded=(\d+) incompatible=(\d+) tested=(\d+) odd_obstructions=(\d+) ell_tests=(\d+)',text)
    assert matches and list(map(int,matches[-1]))==[hi-lo+1]+[t[k] for k in keys],(name,'log totals do not match CSV')
    if root!=P:
        recorded=(root/(name+'.source.sha256')).read_text().split()[0]
        assert recorded==hashlib.sha256((R/'code/odd_harmonic.cpp').read_bytes()).hexdigest(),(name,'source identity')
        for ln in (root/(name+'.receipts.sha256')).read_text().splitlines():
            digest,fn=ln.split(maxsplit=1);fn=Path(fn.strip().lstrip('*')).name
            assert fn in {name+'.csv',name+'.log',name+'.status'}
            assert hashlib.sha256((root/fn).read_bytes()).hexdigest()==digest,(name,fn,'receipt digest')
    for k in keys:totals[k]+=t[k]
    intervals.append((lo,hi)); all_runs.append(dict(name=name,first=lo,last=hi,moduli=hi-lo+1,blocks=len(rows),sha256=hashlib.sha256(c.read_bytes()).hexdigest(),**t))
for name,lo,hi in files:load(P,name,lo,hi)
plan=list(csv.DictReader((R/'shard-plan.csv').open()))
if a.extra_dir:
    for row in plan:
        name=row['shard'];p=a.extra_dir/(name+'.status')
        if p.exists():load(a.extra_dir,name,int(row['first']),int(row['last']))
intervals.sort(); cursor=BASE+1; gaps=[]; prefix=BASE
for lo,hi in intervals:
    assert lo>=cursor,(lo,hi,'overlap')
    if lo>cursor:gaps.append((cursor,lo-1))
    if not gaps:prefix=hi
    cursor=hi+1
if cursor<=B:gaps.append((cursor,B))
assert sum(r['moduli'] for r in all_runs)+sum(hi-lo+1 for lo,hi in gaps)==B-BASE
q=list(csv.DictReader((P/'quadratic-1e11-y139-candidates.csv').open()));assert (P/'quadratic-1e11-y139.status').read_text().strip()=='0' and len(q)==9
endpoints=json.loads((P/'quadratic139-exact-endpoints.json').read_text());assert {(int(r['signed_D']),int(r['N_y'])) for r in q}=={(r['D'],r['N139']) for r in endpoints['survivors']}
ns={n for r in q for n in range(int(r['N_y']),B+1,int(r['N_y']))};assert ns=={r['n'] for r in endpoints['endpoint_checks']} and len(ns)==11
maxg=139;recs=[]
for r in sorted(endpoints['endpoint_checks'],key=lambda r:r['n']):
    assert r['G']>Y and r['index_before']==2 and r['index_at']==1
    if r['G']>maxg:maxg=r['G'];recs.append({'n':r['n'],'G':maxg})
summary=dict(baseline_inclusive=BASE,target_inclusive=B,cutoff=Y,contiguous_all_order_frontier=prefix,certified_extension_moduli=sum(r['moduli'] for r in all_runs),coverage_gaps=gaps,remaining_minimal_moduli=sum(hi-lo+1 for lo,hi in gaps),full_target_complete=not gaps,counts=totals,coverage_runs=all_runs,quadratic_candidates_at_139=len(q),quadratic_candidate_multiples=len(ns),quadratic_only_record_candidates=recs,record_count_at_contiguous_frontier=21+sum(r['n']<=prefix for r in recs),maximum_at_contiguous_frontier=max([139]+[r['G'] for r in recs if r['n']<=prefix]),scope='Cutoff-139 odd-prime-order minimal obstruction exclusion; quadratic enumeration and exact local endpoint checks. Baseline certificate is inherited; disjoint blocks beyond the prefix do not certify all ordinary moduli there.')
if a.write:a.write.write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=2));
if a.require_full and gaps:raise SystemExit(3)
