#!/usr/bin/env python3
"""W13: exact certificate producer and independent integer checker, bounded pilot.

The checker does not trust the producer's row reduction, discrete logarithms,
factorization, or result bit. This is ordinary Python, not a Lean decision procedure.
"""
import argparse, copy, hashlib, json, math, subprocess
from pathlib import Path

def need(ok, message):
    if not ok:
        raise ValueError(message)

def isint(x):
    return type(x) is int

def prime(n):
    return isint(n) and n >= 2 and all(n % k for k in range(2, math.isqrt(n)+1))

def factors(n):
    out = []
    p = 2
    while p*p <= n:
        a = 0
        while n % p == 0:
            n //= p
            a += 1
        if a:
            out.append([p,a])
        p += 1
    if n > 1:
        out.append([n,1])
    return out

def validate_factorization(n, f):
    need(type(f) is list and bool(f), "factorization shape")
    last, product = 1, 1
    for pair in f:
        need(type(pair) is list and len(pair)==2, "factor shape")
        p,a = pair
        need(prime(p) and p>last and isint(a) and 1<=a<=n.bit_length(), "factor entry")
        product *= p**a
        last=p
    need(product==n, "factorization product")

def eligible(n,y):
    return [p for p in range(2,y+1) if prime(p) and n%p]

def coordinates(f,l):
    out=[]
    for p,a in f:
        if (p-1)%l==0:
            out.append(("tame",p))
        if p==l and a>=2:
            out.append(("wild",p))
    return out

def tame_root(p,l):
    for a in range(2,p):
        t=pow(a,(p-1)//l,p)
        if t!=1:
            return t
    raise ValueError("no nonidentity tame root")

def row(p,l,cs,roots):
    out=[]
    for i,(kind,q) in enumerate(cs):
        if kind=="wild":
            v=pow(p,q-1,q*q)
            need(v>=1 and (v-1)%q==0,"wild residue")
            out.append((v-1)//q)
        else:
            v=pow(p,(q-1)//l,q)
            out.append(next(k for k in range(l) if pow(roots[i],k,q)==v))
    return out

def rref(rows,l,width):
    a=[list(x) for x in rows]
    piv=[]; i=0
    for j in range(width):
        k=next((k for k in range(i,len(a)) if a[k][j]%l),None)
        if k is None:
            continue
        a[i],a[k]=a[k],a[i]
        z=pow(a[i][j]%l,-1,l)
        a[i]=[(x*z)%l for x in a[i]]
        for k in range(len(a)):
            if k!=i:
                z=a[k][j]%l
                a[k]=[(x-z*y)%l for x,y in zip(a[k],a[i])]
        piv.append(j); i+=1
        if i==len(a):
            break
    return a,piv

def inverse(rows,l):
    r=len(rows)
    if r==0:
        return []
    a,piv=rref([x+[int(i==j) for j in range(r)] for i,x in enumerate(rows)],l,r)
    need(len(piv)==r,"singular producer matrix")
    return [x[r:] for x in a]

def produce(n,l,y):
    f=factors(n); cs=coordinates(f,l); r=len(cs)
    roots=[tame_root(p,l) if kind=="tame" else None for kind,p in cs]
    rows=[[p,row(p,l,cs,roots)] for p in eligible(n,y)]
    a,piv=rref([x[1] for x in rows],l,r)
    c={"version":1,"n":n,"ell":l,"y":y,"factorization":f,"roots":roots}
    if len(piv)==r:
        basis=[]
        for x in rows:
            if len(basis)==r:
                break
            if len(rref([z[1] for z in basis]+[x[1]],l,r)[1])>len(basis):
                basis.append(x)
        c.update(kind="full",rows=basis,inverse=inverse([x[1] for x in basis],l))
    else:
        j=next(j for j in range(r) if j not in piv)
        w=[0]*r; w[j]=1
        for i,k in enumerate(piv):
            w[k]=(-a[i][j])%l
        c.update(kind="deficient",rows=rows,witness=w)
    return c

def check(c, expected):
    """Check exact inputs, primality/product, modular coordinates, then inverse or annihilator.
    No call to producer, discrete log search, rank computation, or reference BFS."""
    n,l,y=expected
    need(type(c) is dict and c.get("kind") in ("full","deficient"),"kind")
    common={"version","n","ell","y","factorization","roots","kind","rows"}
    need(set(c)==common|({"inverse"} if c["kind"]=="full" else {"witness"}),"schema")
    need(all(isint(c[k]) for k in ("version","n","ell","y")) and c["version"]==1,"version/type")
    need((c["n"],c["ell"],c["y"])==expected and n>=3 and y>=2 and l>2 and prime(l),"input")
    validate_factorization(n,c["factorization"])
    cs=coordinates(c["factorization"],l); r=len(cs); roots=c["roots"]
    need(type(roots) is list and len(roots)==r,"root count")
    for (kind,p),root in zip(cs,roots):
        if kind=="tame":
            need(isint(root) and 1<root<p and pow(root,l,p)==1,"tame root")
        else:
            need(root is None,"wild root")
    rs=c["rows"]
    need(type(rs) is list,"rows type")
    seen=[]
    def vec(v):
        return type(v) is list and len(v)==r and all(isint(x) and 0<=x<l for x in v)
    for item in rs:
        need(type(item) is list and len(item)==2,"row shape")
        p,v=item
        need(prime(p) and p<=y and n%p and p not in seen and vec(v),"row identity")
        seen.append(p)
        for k,((kind,q),root) in enumerate(zip(cs,roots)):
            if kind=="tame":
                need(pow(root,v[k],q)==pow(p,(q-1)//l,q),"tame coordinate")
            else:
                z=pow(p,q-1,q*q)
                need(z==1+q*v[k],"wild coordinate")
    if c["kind"]=="full":
        b=c["inverse"]
        need(len(rs)==r and type(b) is list and len(b)==r and all(vec(v) for v in b),"inverse shape")
        a=[x[1] for x in rs]
        for i in range(r):
            for j in range(r):
                need(sum(a[i][k]*b[k][j] for k in range(r))%l==int(i==j),"inverse identity")
        return True
    need(seen==eligible(n,y),"incomplete eligible prime list")
    w=c["witness"]
    need(vec(w) and any(w),"zero/invalid witness")
    for _,v in rs:
        need(sum(x*z for x,z in zip(v,w))%l==0,"not annihilator")
    return False

def reference(n,l,y):
    """Independent direct subgroup closure: no CRT, local coordinates, dlogs, or rank."""
    units=[u for u in range(1,n) if math.gcd(u,n)==1]
    h={pow(u,l,n) for u in units}
    # The set of powers is a subgroup because U(n) is abelian.
    for p in eligible(n,y):
        old=list(h)
        z=p%n
        while z not in h:
            h.update(u*z%n for u in old)
            z=z*p%n
    return len(h)==len(units)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def controls(samples):
    full=next(c for c in samples if c["kind"]=="full" and len(c["roots"])>0)
    fail=next(c for c in samples if c["kind"]=="deficient" and len(c["rows"])>0)
    tests=[]
    def bad(name,c,edit):
        x=copy.deepcopy(c); edit(x); tests.append((name,x,(c["n"],c["ell"],c["y"])))
    bad("inverse bit",full,lambda x:x["inverse"][0].__setitem__(0,(x["inverse"][0][0]+1)%x["ell"]))
    bad("coordinate bit",full,lambda x:x["rows"][0][1].__setitem__(0,(x["rows"][0][1][0]+1)%x["ell"]))
    bad("factor product",full,lambda x:x["factorization"][0].__setitem__(1,x["factorization"][0][1]+1))
    bad("wrong modulus",full,lambda x:x.__setitem__("n",x["n"]+1))
    bad("invalid row prime",full,lambda x:x["rows"][0].__setitem__(0,1))
    bad("zero annihilator",fail,lambda x:x.__setitem__("witness",[0]*len(x["witness"])))
    bad("missing eligible row",fail,lambda x:x["rows"].pop())
    tame=next(c for c in samples if any(root is not None for root in c["roots"]))
    bad("unit tame root",tame,lambda x:x["roots"].__setitem__(next(i for i,v in enumerate(x["roots"]) if v is not None),1))
    rejected=[]
    for name,x,e in tests:
        try:
            check(x,e)
        except ValueError:
            rejected.append(name)
        else:
            raise ValueError("negative control accepted: "+name)
    return rejected

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--out",type=Path,required=True)
    ap.add_argument("--harness-dir",type=Path,required=True)
    args=ap.parse_args()
    args.out.mkdir(parents=True,exist_ok=False)
    cap=512
    cutoffs=(7,13,31,47)
    pairs=[]
    for n in range(3,cap+1):
        # Independent l-list from actual unit count, not the coordinate factors.
        phi=sum(math.gcd(u,n)==1 for u in range(1,n))
        for l,a in factors(phi):
            if l>2:
                pairs.append((n,l))
    samples=[]; summaries=[]
    with (args.out/"certificates.jsonl").open("w") as stream:
        for y in cutoffs:
            req="".join(f"{n} {l}\n" for n,l in pairs)
            binary=args.harness_dir/f"full-{y}"
            result=subprocess.run([str(binary),str(cap)],input=req,text=True,capture_output=True,check=True)
            (args.out/f"cpp-{y}.csv").write_text(result.stdout)
            parsed={}
            for line in result.stdout.splitlines():
                n,l,v,status=map(int,line.split(","))
                need((n,l) not in parsed and v in (0,1) and status in (0,1,2,3),"C++ output")
                parsed[n,l]=(bool(v),status)
            need(set(parsed)==set(pairs),"C++ pair coverage")
            full=0; failed={}; status_by_n={}; wild=0; tame=0; multi=0
            for n,l in pairs:
                c=produce(n,l,y)
                actual=check(c,(n,l,y))
                expected=reference(n,l,y)
                need(actual==expected==parsed[n,l][0],f"rank mismatch n={n}, l={l}, y={y}")
                cs=coordinates(c["factorization"],l)
                wild+=any(k=="wild" for k,p in cs)
                tame+=any(k=="tame" for k,p in cs)
                multi+=len(cs)>1
                if actual: full+=1
                else: failed.setdefault(n,[]).append(l)
                status=parsed[n,l][1]
                need(n not in status_by_n or status_by_n[n]==status,"status disagreement")
                status_by_n[n]=status
                stream.write(json.dumps(c,separators=(",",":"),sort_keys=True)+"\n")
                samples.append(c)
            minimal=[n for n in failed if not any(n%d==0 for d in failed if d<n)]
            need(all(status_by_n[n]==3 for n in minimal),"pruning false negative on minimal obstruction")
            need(all(n in failed for n,s in status_by_n.items() if s==3),"pruning false positive")
            summaries.append({"cutoff":y,"pairs":len(pairs),"full":full,"deficient":len(pairs)-full,
                "deficient_moduli":len(failed),"minimal_moduli":len(minimal),"minimal_list":minimal,
                "wild_pairs":wild,"tame_pairs":tame,"multicoordinate_pairs":multi,
                "cpp_status3":sum(s==3 for s in status_by_n.values()),"cpp_sha256":digest(binary)})
    rejected=controls(samples)
    report={"status":"PASS","cap":cap,"cutoffs":list(cutoffs),"pairs_per_cutoff":len(pairs),
        "total_certificates":len(samples),"comparisons":3*len(samples),"summaries":summaries,
        "negative_controls":rejected,"certificates_sha256":digest(args.out/"certificates.jsonl"),
        "scope":"Bounded exact integer pilot, not Lean verification, external replication, or 100B certificate"}
    (args.out/"verdict.json").write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
    print(json.dumps(report,indent=2,sort_keys=True))
if __name__=="__main__":
    main()
