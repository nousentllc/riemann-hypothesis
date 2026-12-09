#!/usr/bin/env python3
"""Frozen W14C stress pilot; bounded exact differential test, not formal code verification."""
import argparse, hashlib, itertools, json, math, random, subprocess
from pathlib import Path
from pilot import need, prime, factors, produce, check

CAP=10**11
BUDGET=10**6
SEED=1402026
CUTOFFS=(2,7,139)
ORDERS=(3,5,7,13,263,521,1009,4099)

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def nextprime(a):
    n=max(2,a)
    if n==2:return n
    n|=1
    while not prime(n):n+=2
    return n
def tame(l,start):
    k=max(1,(start-1+l-1)//l)
    if k%2:k+=1
    while not prime(k*l+1):k+=2
    return k*l+1
def safeprime(start):
    q=nextprime((start-1)//2)
    while not prime(2*q+1):q=nextprime(q+1)
    return 2*q+1
def root(p,l):
    # Deliberately choose a different generator than the producer.
    for a in range(p-2,1,-1):
        z=pow(a,(p-1)//l,p)
        if z!=1:return z
    raise ValueError("missing root")
def log_bsgs(g,v,l,p):
    b=math.isqrt(l-1)+1
    table={pow(g,i,p):i for i in range(b)}
    z=v;inv=pow(g,-b,p)
    for j in range(b+1):
        if z in table:
            k=j*b+table[z]
            if k<l and pow(g,k,p)==v:return k
        z=z*inv%p
    raise ValueError("reference log failure")
def independent_full(n,l,y,fac):
    cs=[("t",p) for p,a in fac if (p-1)%l==0]+[("w",p) for p,a in fac if p==l and a>=2]
    roots=[root(p,l) if t=="t" else None for t,p in cs]
    rows=[]
    for a in range(2,y+1):
        if not prime(a) or n%a==0:continue
        row=[]
        for (t,p),g in zip(cs,roots):
            if t=="t":row.append(log_bsgs(g,pow(a,(p-1)//l,p),l,p))
            else:row.append(((pow(a,p-1,p*p)-1)//p)%l)
        rows.append(row)
    r=len(cs)
    if r==0:return True,r
    need(r<=4,"frozen minor width")
    # Independent determinant expansion, no elimination.
    def det(a):
        s=0
        for perm in itertools.permutations(range(r)):
            sign=(-1)**sum(perm[i]>perm[j] for i in range(r) for j in range(i+1,r))
            s+=sign*math.prod(a[i][perm[i]] for i in range(r))
        return s%l
    return any(det(a) for a in itertools.combinations(rows,r)),r

def invoke(binary,cmds,out):
    x=subprocess.run([str(binary)],input="\n".join(cmds)+"\n",text=True,capture_output=True,check=True)
    out.write_text(x.stdout)
    ls=x.stdout.splitlines()
    need(len(ls)==len(cmds),"C++ output coverage")
    return [s.split() for s in ls]

def main():
    ap=argparse.ArgumentParser();ap.add_argument("--out",type=Path,required=True);ap.add_argument("--bin",type=Path,required=True);a=ap.parse_args()
    a.out.mkdir(parents=True,exist_ok=False)
    rng=random.Random(SEED)
    pow_tests=[]
    moduli=[2,3,9,65521,2**32-2,2**32-1,2**32+1,2**32+3,CAP-1,CAP-3]
    for m in moduli:
        for x,e in itertools.product((0,1,m-1,m,m+1),(0,1,2,63,CAP)):
            pow_tests.append((x,e,m))
    for i in range(4096):
        m=rng.randrange(2,CAP)
        if m>2**32-1:m|=1
        pow_tests.append((rng.randrange(0,CAP+1),rng.randrange(0,CAP+1),m))
    dtests=[]
    log_orders=(3,7,251,257,263,521,1009,4099,65537)
    for l in log_orders:
        for start in (1000,2**32+1):
            p=tame(l,start);need(p<=CAP,"tame root domain")
            g=root(p,l);need(g!=1 and pow(g,l,p)==1,"exact order")
            exponents=[0,1,l-1,l//2]+[rng.randrange(l) for _ in range(24)]
            for k in exponents:dtests.append((g,pow(g,k,p),l,p,k))
    # Include high powers, inactive 2-adic factors, mixed tame/wild, and multi-column rank.
    pairs={(2**20,3),(2**33,5),(3**20,3),(5**12,5),(7**10,3),
        (2*9*7*13*19,3),(9*7**2*13,3),(3**5*7**3,3),
        (263**3,263),(521**3,521)}
    for l in ORDERS:
        p=tame(l,1000);q=tame(l,p+1)
        for n in (p,p*p,p*q,p*q*2):
            if n<=CAP:pairs.add((n,l))
        p=tame(l,2**32+1);need(p<=CAP,"large tame")
        pairs.add((p,l))
    for p in (nextprime(65537),nextprime(70000),nextprime(300000)):
        pairs.add((p*p,p))
    pairs=sorted(pairs)
    # Actual harmonic-cache factoring, including a p-1 residual > budget.
    safe=safeprime(2**32+1)
    factor_cases=sorted(set(n for n,l in pairs)|{safe,CAP-1,nextprime(CAP-20000)})
    need(all(3<=n<=CAP for n in factor_cases),"cap")
    fs={n:factors(n) for n in factor_cases}
    need(any(p>BUDGET for n in factor_cases for p,_ in fs[n]),"large modulus residual")
    need(any(q>BUDGET for n in factor_cases for p,_ in fs[n] for q,_ in factors(p-1)),"large p-1 residual")
    cmd=["P %d %d %d"%x for x in pow_tests]+["D %d %d %d %d"%x[:4] for x in dtests]+["T %d"%n for n in factor_cases]
    expected=[["P",str(pow(x,e,m))] for x,e,m in pow_tests]+[["D",str(k)] for *_,k in dtests]
    for n in factor_cases:
        s=["T",str(len(fs[n]))]
        for p,e in fs[n]:
            f=factors(p-1);s.extend(map(str,(p,e,len(f))));s.extend(str(z) for pair in f for z in pair)
        expected.append(s)
    actual=invoke(a.bin/"stress-139",cmd,a.out/"arithmetic-cpp.txt")
    need(actual==expected,"arithmetic mismatch")
    (a.out/"arithmetic-input.txt").write_text("\n".join(cmd)+"\n")
    (a.out/"arithmetic-reference.txt").write_text("\n".join(" ".join(x) for x in expected)+"\n")
    report=[]
    with (a.out/"rank-certificates.jsonl").open("w") as stream:
        for y in CUTOFFS:
            req=["F %d %d"%x for x in pairs]
            out=invoke(a.bin/f"stress-{y}",req,a.out/f"rank-{y}-cpp.txt")
            full=deficient=zero=multi=0
            for (n,l),rec in zip(pairs,out):
                c=produce(n,l,y);v=check(c,(n,l,y));ref,width=independent_full(n,l,y,fs[n])
                exp=["F",str(int(ref)),str(len(fs[n]))]+[str(z) for pair in fs[n] for z in pair]
                need(rec==exp and v==ref,"rank mismatch %s"%((n,l,y),))
                full+=v;deficient+=not v;zero+=width==0;multi+=width>1
                stream.write(json.dumps(c,separators=(",",":"),sort_keys=True)+"\n")
            report.append(dict(cutoff=y,full=full,deficient=deficient,zero_dimension=zero,multi_coordinate=multi))
    need(any(x["deficient"] for x in report) and any(x["full"] for x in report) and any(x["zero_dimension"] for x in report),"controls")
    v=dict(status="PASS",seed=SEED,cap=CAP,cache_budget=BUDGET,power_tests=len(pow_tests),
        montgomery_tests=sum(m>2**32-1 for _,_,m in pow_tests),log_tests=len(dtests),
        bsgs_tests=sum(l>257 for _,_,l,_,_ in dtests),factor_cases=len(factor_cases),
        large_factor_cases=sum(any(p>BUDGET for p,_ in fs[n]) for n in factor_cases),
        large_p_minus_one_cases=sum(any(q>BUDGET for p,_ in fs[n] for q,_ in factors(p-1)) for n in factor_cases),
        rank_pairs=len(pairs),rank_certificates=len(pairs)*len(CUTOFFS),summaries=report,
        rank_certificate_sha256=sha(a.out/"rank-certificates.jsonl"),
        scope="Targeted bounded differential stress; not exhaustive coverage or verified C++")
    (a.out/"verdict.json").write_text(json.dumps(v,indent=2,sort_keys=True)+"\n")
    print(json.dumps(v,indent=2,sort_keys=True))
if __name__=="__main__":main()
