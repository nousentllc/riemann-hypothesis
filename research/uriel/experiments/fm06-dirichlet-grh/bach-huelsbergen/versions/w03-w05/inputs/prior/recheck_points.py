"""Independent integer-lattice pointwise audit of reported thresholds.
Usage: python recheck_points.py path/to/Three-Verifiable-Corrections-v6 output.json
No threshold search code or point verifier is imported from the original packet.
This is a separate implementation in the same collaboration, not an external replication.
"""
import json,csv,sys,math,hashlib,platform,time
from pathlib import Path
from sympy import factorint, primerange, Matrix, primitive_root, kronecker_symbol
from sympy.matrices.normalforms import hermite_normal_form
from functools import lru_cache

@lru_cache(maxsize=128)
def cyclic_log_table(m,g,order):
    step=math.isqrt(order)+1
    baby={}; v=1
    for j in range(step):
        baby.setdefault(v,j);v=v*g%m
    return step,baby,pow(pow(g,step,m),-1,m)

def log(m,g,order,a):
    step,baby,gi=cyclic_log_table(m,g,order)
    h=a%m
    for i in range(step+1):
        if h in baby:
            x=i*step+baby[h]
            if x<order and pow(g,x,m)==a%m:return x
        h=h*gi%m
    raise ArithmeticError((m,g,order,a))

def index_pair(n,g):
    primes=[int(p) for p in primerange(2,g+1) if n%p]
    assert primes[-1]==g
    orders=[];vectors=[];factors={int(p):int(e) for p,e in factorint(n).items()}
    for p,e in factors.items():
        m=p**e
        if p==2:
            if e==1:continue
            signs=[int(a%4==3) for a in primes]
            orders.append(2);vectors.append(signs)
            if e>=3:
                order=2**(e-2);orders.append(order)
                vectors.append([log(m,5,order,(-a if s else a)%m) for a,s in zip(primes,signs)])
        else:
            order=(p-1)*p**(e-1);generator=int(primitive_root(m))
            assert pow(generator,order,m)==1 and all(pow(generator,order//int(l),m)!=1 for l in factorint(order))
            orders.append(order);vectors.append([log(m,generator,order,a%m) for a in primes])
    diag=Matrix.diag(*orders);cols=Matrix(vectors)
    def idx(c):return abs(int(hermite_normal_form(diag.row_join(c)).det()))
    before,at=idx(cols[:,:-1]),idx(cols)
    if before<=1 or at!=1:raise AssertionError((n,g,before,at))
    return {'n':n,'G':g,'index_before':before,'index_at':at,'factors':factors,'eligible_prime_count':len(primes),'group_order':math.prod(orders)}

def main():
    root=Path(sys.argv[1]);dest=Path(sys.argv[2]);start=time.monotonic()
    supplied=json.loads((root/'subgroup-record-sweep/results/point-checks.json').read_text())['samples']
    # Include every previously audited point and independently select all printed, strict-record and high-tail rows.
    targets={int(x['n']):int(x['G']) for x in supplied}
    for fn in ['data/bh1993_table1.csv','data/bach_errata2023_table1.csv','subgroup-record-sweep/results/records.csv','subgroup-record-sweep/results/high-tail.csv']:
        for r in csv.DictReader((root/fn).read_text().splitlines()):
            n=int(r['n']);g=int(r.get('G') or r.get('G_printed'));assert targets.get(n,g)==g;targets[n]=g
    out=[]
    for n,g in sorted(targets.items()):
        out.append(index_pair(n,g))
    for r in out:
        if r['n'] in (47_973_864,313_114_620,626_229_240,939_343_860):
            D=47_973_864 if r['n']==47_973_864 else 313_114_620
            n,g=r['n'],r['G'];eligible=[int(p) for p in primerange(2,g) if n%p]
            assert all(kronecker_symbol(D,p)==1 for p in eligible) and kronecker_symbol(D,g)==-1
            r['character_conductor']=D;r['character_before']=1;r['character_at']=-1
    archive={int(x['n']):x for x in supplied}
    assert all((r['index_before'],r['index_at'])==(archive[r['n']]['index_before'],archive[r['n']]['index_at']) for r in out if r['n'] in archive)
    dest.write_text(json.dumps({'scope':'pointwise HNF recheck; same collaboration; no prefix exclusion or independent full sweep','python':platform.python_version(),'platform':platform.platform(),'count':len(out),'elapsed_s':time.monotonic()-start,'rows':out},indent=2)+'\n')
    print('HNF point checks:',len(out),'all agree; seconds:',round(time.monotonic()-start,2))
if __name__=='__main__':main()
