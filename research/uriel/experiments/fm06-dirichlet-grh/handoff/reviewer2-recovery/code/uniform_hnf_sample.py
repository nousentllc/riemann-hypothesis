"""Outcome-independent uniform sample of 256 high-range moduli, full HNF indices.
Seed chosen before examining any values. Exact thresholds obtained by successive
lattice-index tests, not the envelope rank code or archived high-tail selection.
"""
import random,sys,json,math,time
from pathlib import Path
from sympy import factorint,primitive_root,primerange,Matrix
from sympy.matrices.normalforms import hermite_normal_form
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
@lru_cache(maxsize=64)
def logs(m,g,o):
    s=math.isqrt(o)+1; a={}; x=1
    for j in range(s):a.setdefault(x,j);x=x*g%m
    return s,a,pow(pow(g,s,m),-1,m)
def dlog(m,g,o,a):
    s,T,inv=logs(m,g,o);x=a%m
    for j in range(s+1):
        if x in T:
            h=j*s+T[x]
            if h<o and pow(g,h,m)==a%m:return h
        x=x*inv%m
    raise RuntimeError((m,a))
def check(n):
    coords=[]
    for p,e in factorint(n).items():
        p,e=int(p),int(e);m=p**e
        if p==2:
            if e>=2:coords.append((2,m,-1,'sign'))
            if e>=3:coords.append((2**(e-2),m,5,'five'))
        else:
            o=(p-1)*p**(e-1);g=int(primitive_root(m)); assert pow(g,o,m)==1 and all(pow(g,o//int(l),m)!=1 for l in factorint(o));coords.append((o,m,g,'odd'))
    mat=Matrix.diag(*[c[0] for c in coords]); before=math.prod(c[0] for c in coords)
    for a in primerange(2,128):
        a=int(a)
        if n%a==0:continue
        v=[]
        for o,m,g,t in coords:
            s=a%4==3
            v.append(int(s) if t=='sign' else dlog(m,g,o,(-a if s else a)%m) if t=='five' else dlog(m,g,o,a%m))
        mat=hermite_normal_form(mat.row_join(Matrix(v)));ix=abs(int(mat.det()))
        if ix==1:return [n,a,before,ix]
        before=ix
    raise RuntimeError(('threshold exceeds sample limit',n))
if __name__=='__main__':
    out=Path(sys.argv[1]);t=time.monotonic();seed=2026120807;ns=random.Random(seed).sample(range(10_000_001,1_000_000_000),256)
    with ProcessPoolExecutor(max_workers=4) as pool:rows=list(pool.map(check,ns))
    R=[3,4,6,12,20,24,70,714,1364,2706,26220,53570,67044,164220,2225685,3442296,5053620,47973864,313114620];G=[2,3,5,7,11,13,19,31,37,43,47,53,59,71,73,79,97,103,127]
    from bisect import bisect_right
    assert all(g<=G[bisect_right(R,n)-1] and before>1 and at==1 for n,g,before,at in rows)
    out.write_text(json.dumps({'seed':seed,'sample_size':len(rows),'uniform_without_replacement':[10_000_001,999_999_999],'all_below_record_envelope':True,'seconds':time.monotonic()-t,'rows':rows},indent=2)+'\n');print('HNF sample:',len(rows),'all exact thresholds within envelope, sec',time.monotonic()-t)
