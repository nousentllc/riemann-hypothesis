"""W05: exact subgroup rank thresholds and conditional random-generation benchmark.
Outcome-independent strata frozen below. No simulations needed for the conditional null.
Uses actual unit-group primary ranks and actual eligible prime order, not a fitted null.
"""
import csv,json,math,random,statistics,sys,time
from pathlib import Path
from collections import Counter,defaultdict
from concurrent.futures import ProcessPoolExecutor
from sympy import factorint,primerange,kronecker_symbol
from sympy.ntheory.residue_ntheory import discrete_log
P=list(map(int,primerange(2,600)))
SEED=202612090305
STRATA=[(3,999),(1000,9999),(10000,99999),(100000,999999),(1000000,9999999),(10000000,99999999),(100000000,999999999)]
SAMPLE=2000
K=80

def factor(n):return {int(p):int(e) for p,e in factorint(n).items()}
def groups(fac):
    coords=defaultdict(list)
    for p,e in fac.items():
        if p==2:
            if e>=2:coords[2].append(('sign',4,0))
            if e>=3:coords[2].append(('five',8,0))
        else:
            for l in factor(p-1):coords[l].append(('tame',p,(p-1)//l))
            if e>=2:coords[p].append(('wild',p*p,p-1))
    return coords

def prime_threshold(n,fac=None):
    fac=fac or factor(n);coords=groups(fac);T={}
    state={l:({},[0]*len(cs)) for l,cs in coords.items()}
    for a in P:
        if n%a==0:continue
        for l,cs in coords.items():
            if l in T:continue
            piv,roots=state[l];v=[]
            for j,(kind,m,e) in enumerate(cs):
                if kind=='sign':v.append(int(a%4==3))
                elif kind=='five':v.append(int(a%8 in (3,5)))
                elif kind=='wild':v.append((pow(a,e,m)-1)//l)
                else:
                    w=pow(a,e,m)
                    if w==1:v.append(0)
                    elif l==2 or len(cs)==1:v.append(1)
                    else:
                        if not roots[j]:roots[j]=w
                        k=int(discrete_log(m,w,roots[j],order=l,prime_order=True));assert pow(roots[j],k,m)==w
                        v.append(k)
            for j in range(len(v)):
                x=v[j]
                if not x:continue
                if j in piv:v=[(z-x*w)%l for z,w in zip(v,piv[j])]
                else:
                    iv=pow(x,-1,l);piv[j]=[z*iv%l for z in v];break
            if len(piv)==len(cs):T[l]=a
        if len(T)==len(coords):break
    if len(T)!=len(coords):raise ValueError(('bases exhausted',n))
    return max(T.values()),T,{l:len(c) for l,c in coords.items()}

def fundamental_characters(fac):
    ds=[1]
    for p,e in fac.items():
        if p!=2:ds += [d*((-1 if p%4==3 else 1)*p) for d in ds]
    two=fac.get(2,0);even=[1]+([-4] if two>=2 else [])+([8,-8] if two>=3 else [])
    return [d*t for d in ds for t in even if d*t!=1]

def char_witness(n,g,fac):
    elig=[p for p in P if p<g and n%p]
    ds=[D for D in fundamental_characters(fac) if all(int(kronecker_symbol(D,p))==1 for p in elig) and int(kronecker_symbol(D,g))==-1]
    return [(D,abs(D)*math.prod(p for p in P if p<g and int(kronecker_symbol(D,p))==-1)) for D in ds]

def logcdf(k,ranks):
    if any(k<r for r in ranks.values()):return -math.inf
    return sum(math.log1p(-float(l)**(i-k)) for l,r in ranks.items() for i in range(r))
def cdf(k,ranks):return math.exp(logcdf(k,ranks))
def survival(k,ranks):return -math.expm1(logcdf(k,ranks))
def model(n,ranks,g):
    ps=[p for p in P if n%p][:K];assert len(ps)==K
    ev=ps[0]+sum((ps[k]-ps[k-1])*survival(k,ranks) for k in range(1,K))
    ev2=ps[0]**2+sum((ps[k]**2-ps[k-1]**2)*survival(k,ranks) for k in range(1,K))
    r2={2:ranks[2]} if 2 in ranks else {};odd={l:r for l,r in ranks.items() if l!=2}
    qlate=tie=olate=0.0
    # no odd ranks: odd quotient already full at time zero
    if not odd:qlate=1.0
    else:
        for k in range(1,K+1):
            f2=cdf(k,r2);f2p=cdf(k-1,r2);fo=cdf(k,odd);fop=cdf(k-1,odd)
            qlate+=(f2-f2p)*fop;olate+=(fo-fop)*f2p;tie+=(f2-f2p)*(fo-fop)
    assert abs(qlate+olate+tie-1)<1e-10
    k100=sum(p<101 for p in ps)
    return ev,max(ev2-ev*ev,0),qlate,tie,olate,survival(k100,ranks)

def work(n):
    f=factor(n);g,t,r=prime_threshold(n,f);t2=t.get(2,0);to=max([v for l,v in t.items() if l!=2],default=0)
    ev,var,ql,ti,ol,tail=model(n,r,g)
    return dict(n=n,G=g,T2=t2,Todd=to,omega=len(f),r2=r.get(2,0),max_odd_rank=max([v for l,v in r.items() if l!=2],default=0),model_mean=ev,model_var=var,model_2last=ql,model_tie=ti,model_oddlast=ol,model_tail101=tail,residual=g-ev,quadratic_last=int(t2>to),odd_last=int(to>t2),tie=int(t2==to))

def get_quantile(hist,p):
    n=sum(hist.values());target=math.ceil(p*n);s=0
    for g,v in sorted(hist.items()):
        s+=v
        if s>=target:return g

def main(parent,source,prior,receipts):
    start=time.monotonic();parent=Path(parent);source=Path(source);prior=Path(prior);out=Path(receipts)
    hist={int(g):v for g,v in json.loads((parent/'summary.json').read_text())['histogram'].items()};hist[11]+=1;N=sum(hist.values());assert N==999999998
    mean=sum(g*v for g,v in hist.items())/N;var=sum((g-mean)**2*v for g,v in hist.items())/N
    rec=list(csv.DictReader((source/'source-verified-replacement-table.csv').open()));tail=list(csv.DictReader((parent/'high-tail.csv').open()));before={r['n']:r['index_before'] for r in json.loads(prior.read_text())['rows']}
    sets={'records':rec,'high_tail':tail};census=[]
    for name,rows in sets.items():
        for x in rows:
            n,g=int(x['n']),int(x['G']);f=factor(n);gg,t,r=prime_threshold(n,f);assert gg==g
            witnesses=char_witness(n,g,f);assert len(witnesses)==1 and before[n]==2
            D,minmod=witnesses[0];assert n%minmod==0
            if name=='records':assert minmod==n
            census.append(dict(population=name,n=n,G=g,D=D,conductor=abs(D),suppression_product=minmod//abs(D),minimal_obstruction=minmod,multiple=n//minmod,archived_HNF_index_before=before[n],T2=t[2],Todd=max([v for l,v in t.items() if l!=2],default=0)))
    with (out/'character-census.csv').open('w') as f:w=csv.DictWriter(f,fieldnames=list(census[0]));w.writeheader();w.writerows(census)
    # sample selection frozen by code before evaluating outcomes; strata exclude endpoint 1e9.
    rng=random.Random(SEED);samples=[]
    for i,(lo,hi) in enumerate(STRATA):samples.append((i,lo,hi,list(range(lo,hi+1)) if hi-lo+1<=SAMPLE else sorted(rng.sample(range(lo,hi+1),SAMPLE))))
    (out/'sample-design.json').write_text(json.dumps(dict(seed=SEED,samples=[dict(stratum=i,lo=lo,hi=hi,moduli=ns) for i,lo,hi,ns in samples],null='uniform independent group elements per eligible prime, exact conditional primary rank CDF',K=K),indent=2)+'\n')
    allrows=[];strata=[];weight_total=sum(hi-lo+1 for _,lo,hi,_ in samples)
    with ProcessPoolExecutor(max_workers=2) as pool:
        for i,lo,hi,ns in samples:
            rows=list(pool.map(work,ns,chunksize=32));m=len(rows);size=hi-lo+1;w=size/weight_total
            for row in rows:row['stratum']=i
            allrows.extend(rows);s={'stratum':i,'lo':lo,'hi':hi,'population':size,'sample':m,'weight':w}
            for col in ['G','model_mean','residual','quadratic_last','odd_last','tie','model_2last','model_oddlast','model_tie','model_tail101','omega','r2']:
                v=[x[col] for x in rows];avg=statistics.mean(v);se=math.sqrt(statistics.variance(v)/m*max(0,(size-m)/(size-1))) if m>1 else 0;s[col]=avg;s[col+'_se']=se
            s['residual_ci95']=[s['residual']-1.96*s['residual_se'],s['residual']+1.96*s['residual_se']]
            strata.append(s);print(i,m,'observed',s['G'],'null',s['model_mean'],'difference',s['residual'],flush=True)
    with (out/'statistical-sample.csv').open('w') as f:w=csv.DictWriter(f,fieldnames=list(allrows[0]));w.writeheader();w.writerows(allrows)
    weighted={}
    for col in ['G','model_mean','residual','quadratic_last','odd_last','tie','model_2last','model_oddlast','model_tie','model_tail101','omega','r2']:
        weighted[col]=sum(s['weight']*s[col] for s in strata);weighted[col+'_se']=math.sqrt(sum((s['weight']*s[col+'_se'])**2 for s in strata))
    weighted['residual_ci95']=[weighted['residual']-1.96*weighted['residual_se'],weighted['residual']+1.96*weighted['residual_se']]
    weighted['predicted_tail_count_ge101']=weighted['model_tail101']*weight_total;weighted['predicted_tail_count_ge101_se']=weighted['model_tail101_se']*weight_total
    # exact historical histogram includes extra endpoint. The model is an estimate over the stratified sample.
    summary=dict(scope='existing full histogram plus exact G(1e9)=11; fresh rank and character audit plus stratified conditional null',population=N,population_mean=mean,population_variance=var,population_sd=math.sqrt(var),quantiles={str(p):get_quantile(hist,p) for p in [.5,.75,.9,.95,.99,.999,.9999]},population_tail_ge101=sum(v for g,v in hist.items() if g>=101),record_count=len(rec),all_records_unique_quadratic=True,record_suppressed=sum(r['suppression_product']>1 for r in census if r['population']=='records'),tail_count=len(tail),all_high_tail_unique_quadratic=True,high_tail_suppressed=sum(r['suppression_product']>1 for r in census if r['population']=='high_tail'),sample_size=len(allrows),strata=strata,weighted=weighted,seconds=time.monotonic()-start)
    (out/'statistical-summary.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps({k:v for k,v in summary.items() if k not in ['strata']},indent=2))
if __name__=='__main__':main(*sys.argv[1:])
