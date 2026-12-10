"""Retrospective replication of an already explored and now fixed cell table."""
import argparse,copy,hashlib,json,math,platform,re,subprocess,sys,tempfile
from pathlib import Path
from fractions import Fraction
import flint
from flint import arb,ctx
import arb27
import rational_endpoints

ROOT=Path(__file__).resolve().parent
def need(ok,msg):
    if not ok:raise ValueError(msg)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def emit(out,name,data):
    (out/name).write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
def node(script,inputs,*options):
    r=subprocess.run(['node',str(ROOT/script),str(ROOT/inputs),*options],capture_output=True,text=True,timeout=180)
    need(r.returncode==0,f'{script} failed\n{r.stderr}')
    return json.loads(r.stdout)
def original_part(row):
    q=dict(row)
    q.pop('odd_parity_quadratic_only_lower_1e12',None)
    # Historical fields meant odd parity within the prime-order class.
    # Preserve that original record while making new field names explicit.
    q['odd_prime_order_lower_1e12']=q.pop('odd_parity_prime_order_lower_1e12')
    return q

def controls(raw,rows,out):
    cases=[]
    def add(name,expected,change):
        data=copy.deepcopy(rows);change(data)
        cases.append((name,expected,json.dumps(data,indent=2)+'\n'))
    add('missing-cell','cell count',lambda a:a.pop(4))
    add('gap','cell adjacency',lambda a:a[3].update(L_lo='10.405'))
    add('zero-smoothing','smoothing',lambda a:a[0].update(a='0'))
    add('prime-count','prime-count mismatch 0',lambda a:a[0].update(k=7))
    add('extra-decimal','decimal syntax',lambda a:a[0].update(a='0.46.123'))
    add('negative-start','decimal syntax',lambda a:a[0].update(L_lo='-10.03897'))
    add('exponent','decimal syntax',lambda a:a[0].update(a='46e-2'))
    add('trailing-space','decimal syntax',lambda a:a[0].update(L_hi='10.17 '))
    add('trailing-newline','decimal syntax',lambda a:a[0].update(a='0.46\n'))
    add('number','decimal syntax',lambda a:a[0].update(a=0.46))
    add('null','cell schema',lambda a:a.__setitem__(0,None))
    add('extra-field','cell schema',lambda a:a[0].update(spare=0))
    add('missing-field','cell schema',lambda a:a[0].pop('a'))
    add('k-string','primorial type',lambda a:a[0].update(k='5'))
    add('zero-start','endpoint order',lambda a:a[0].update(L_lo='0'))
    add('reverse','endpoint order',lambda a:a[0].update(L_hi='10'))
    add('equal','endpoint order',lambda a:a[0].update(L_hi=a[0]['L_lo']))
    add('unit-smoothing','smoothing',lambda a:a[0].update(a='1'))
    add('small-x','x domain',lambda a:a[0].update(L_lo='0.5'))
    add('left-overlap','coverage',lambda a:a[0].update(L_lo='10.04'))
    add('right-overlap','coverage',lambda a:a[-1].update(L_hi='58'))
    add('changed-valid','frozen input digest',lambda a:a[0].update(a='0.461'))
    add('spelling','frozen input digest',lambda a:a[0].update(a='0.460'))
    cases.append(('duplicate-key','frozen input digest',raw.replace('"k": 5','"k": 4, "k": 5',1)))
    cases.append(('rounded-k','frozen input digest',raw.replace('"k": 5','"k": 5.00000000000000001',1)))
    observations=[]
    with tempfile.TemporaryDirectory() as tmp:
        for name,expected,body in cases:
            path=Path(tmp)/(name+'.json');path.write_text(body)
            r=subprocess.run(['node',str(ROOT/'directed27.mjs'),str(path)],capture_output=True,text=True,timeout=30)
            need(r.returncode==1 and not r.stdout and 'Error: '+expected in r.stderr.splitlines(),f'{name} did not reject for {expected}\n{r.stderr}')
            observations.append(dict(name=name,result='REJECT',reason=expected,exit_code=r.returncode))
    emit(out,'negative-controls.json',observations)
    return len(observations)

def subgroup(ps):
    m=30030;units={a for a in range(m) if math.gcd(a,m)==1};H={1};trace=[]
    for p in ps:
        if p>31:break
        if math.gcd(p,m)>1:continue
        powers={1};x=p%m
        while x!=1:powers.add(x);x=x*p%m
        H={x*y%m for x in H for y in powers};trace.append([p,len(H)])
    need(H==units and len(H)==5760 and trace[-2][1]<5760,'30030 subgroup regression')
    return dict(modulus=m,exact_cutoff=31,unit_count=len(units),trace=trace)

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--out',type=Path,required=True)
    a=parser.parse_args();out=a.out.resolve();out.mkdir(parents=True,exist_ok=True)
    need(not any(out.iterdir()),'output directory must be empty')
    protocol=json.loads((ROOT/'PROTOCOL.json').read_text())
    for path,digest in protocol['input_sha256'].items():need(sha(ROOT/path)==digest,'input identity '+path)
    raw=(ROOT/'cells27.json').read_text();rows=json.loads(raw)
    need(type(rows) is list and len(rows)==27,'27 cells')
    for row in rows:
        need(type(row) is dict and set(row)=={'L_lo','L_hi','a','k'},'schema')
        for key in ('L_lo','L_hi','a'):need(type(row[key]) is str and re.fullmatch(r'(?:0|[1-9][0-9]*)(?:\.[0-9]+)?',row[key]),'decimal')
        need(type(row['k']) is int and row['k']>0,'prime count')
        need(0<Fraction(row['L_lo'])<Fraction(row['L_hi']) and 0<Fraction(row['a'])<1,'domain')
    need(all(x['L_hi']==y['L_lo'] for x,y in zip(rows,rows[1:])),'adjacency')
    baseline=json.loads((ROOT/'baseline/cells12.json').read_text())
    need(rows[15:]==baseline,'12-cell suffix unchanged')
    need([r['a'] for r in rows[:15]]==['0.46']*15,'added smoothing unchanged')
    control=node('baseline/directed-middle.mjs','baseline/cells12.json')
    need(control==json.loads((ROOT/'baseline/DIRECTED-VERDICT.json').read_text()),'original complete verdict')
    emit(out,'baseline12.json',control)
    big=node('directed27.mjs','cells27.json');emit(out,'directed27.json',big)
    old=json.loads((ROOT/'baseline/exploratory-bigint27.json').read_text())
    need([{**original_part(r),'cell':i+1} for i,r in enumerate(big['cells'])]==old['cells'],'all original exploratory numerators reproduce')
    need([{**original_part(r),'cell':i+1} for i,r in enumerate(big['cells'][15:])]==control['cells'],'exact12 numerical suffix')
    phase=node('directed27.mjs','cells27.json','--phases');emit(out,'phase-controls.json',phase)
    need([(r['cell'],r['p'],r['excess_1e12']) for r in phase]==[(16,11,['261878868144','261878868145']),(26,23,['1275885989239','1275885989240'])],'phase controls')
    rationals=rational_endpoints.check(rows,[r['nx'] for r in big['cells']]);emit(out,'rational-endpoints.json',rationals)
    results={};ps=arb27.primes(20000)
    for bits in (256,384):
        ctx.prec=bits;ctx.cap=3;c=2/arb(3).log()**2
        data=[arb27.cost_row({**r,'kmax':r['k']},c,ps) for r in rows]
        need(all(r['floor_x']==b['nx'] for r,b in zip(data,big['cells'])),'backend floor agreement')
        emit(out,f'arb{bits}.json',data);results[bits]=data
    for arow,brow in zip(results[256],results[384]):
        for m,n in zip(arow['margins'],brow['margins']):
            for key in ('coarse_lower','paired_lower','prime_order_parity_lower','quadratic_only_lower'):
                need(m[key]==n[key] or m[key] is not None and n[key] is not None and abs(m[key]-n[key])<=1,'precision drift')
    historical=json.loads((ROOT/'baseline/exploratory-arb27.json').read_text())
    for new,oldrow in zip(results[256],historical):
        reduced=copy.deepcopy(new)
        for m in reduced['margins']:m.pop('quadratic_only_lower')
        need(reduced==oldrow,'historical Arb numerators')
    b=big['cells'];ar=results[384]
    minima={'directed_paired_even_parity':min(int(x['paired_margin_lower_1e12'][0]) for x in b),
            'directed_paired_odd_parity':min(int(x['paired_margin_lower_1e12'][1]) for x in b),
            'directed_even_parity_2F':min(int(x['unpaired_margin_lower_1e12'][0]) for x in b),
            'directed_odd_parity_Q2':min(int(x['odd_parity_quadratic_only_lower_1e12']) for x in b),
            'arb_paired_even_parity':min(x['margins'][0]['paired_lower'] for x in ar),
            'arb_paired_odd_parity':min(x['margins'][1]['paired_lower'] for x in ar),
            'arb_even_parity_2F':min(x['margins'][0]['coarse_lower'] for x in ar),
            'arb_odd_parity_Q2':min(x['margins'][1]['quadratic_only_lower'] for x in ar)}
    need(min(minima.values())>0,'all primary and sensitivity margins positive')
    controls_count=controls(raw,rows,out)
    result=dict(status='PASS',evidence_level='numerical',study='Wave C preparation, retrospective fixed-input replication',
                rows=27,added_rows=15,unchanged_control_rows=12,denominator=10**12,minima=minima,
                parity_domains={'0':'chi(-1)=+1; includes all characters of odd prime order; paired and 2F are unrestricted phase bounds',
                                '1':'chi(-1)=-1; a prime-order annihilator is quadratic of order 2; Q2 used only for its actual quadratic phases'},
                coarse_odd_parity_nonpositive_directed=[i+1 for i,x in enumerate(b) if int(x['unpaired_margin_lower_1e12'][1])<=0],
                coarse_odd_parity_nonpositive_arb=[i+1 for i,x in enumerate(ar) if x['margins'][1]['coarse_lower']<=0],
                negative_controls=controls_count,subgroup_regression=subgroup(ps),
                python=platform.python_version(),python_flint=flint.__version__,arb_bits=[256,384],
                node=subprocess.check_output(['node','--version'],text=True).strip(),
                protocol_sha256=sha(ROOT/'PROTOCOL.json'),input_sha256=protocol['input_sha256'],
                outstanding=['Analytic formula hypotheses and normalization','Prime-order reduction and primitive descent','Conductor saving and top-k bound applied to every admissible character','Seven-band finite wrapper and new27 global interface','External mathematical review'])
    emit(out,'RESULT.json',result)
    files=sorted(p for p in out.iterdir() if p.is_file())
    (out/'SHA256SUMS').write_text(''.join(sha(p)+'  '+p.name+'\n' for p in files))
    print(json.dumps(result,indent=2))

if __name__=='__main__':main()
