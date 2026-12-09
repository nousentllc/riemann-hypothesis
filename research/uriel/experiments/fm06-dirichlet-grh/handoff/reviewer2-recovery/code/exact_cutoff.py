"""Directed dyadic Horner cutoff with the proved uniform precision cap.
No floating-point logarithm or transcendental calls. Python reference, not Lean.
"""
from functools import lru_cache
import json, sys, time, collections, random
from pathlib import Path

def ceildiv(a,b): return -(-a//b)
def ceil_log2(n): return (n-1).bit_length()
def precision_cap(b):
    assert b>=2
    return 350_000*b*ceil_log2(6*b)+2*ceil_log2(b)+6

def atanh2(a,d,p):
    assert d>0 and 0<=3*a<=d and p>=1
    S=1<<p; m=ceildiv(p,3); aa=a*a; dd=d*d; L=U=0
    for i in range(m-1,-1,-1):
        L=S//(2*i+1)+(aa*L)//dd
        U=ceildiv(S,2*i+1)+ceildiv(aa*U,dd)
        assert 0<=U-L<4
    lo=2*a*L//d; hi=ceildiv(2*a*U,d)+1
    assert 0<=hi-lo<=8
    return lo,hi
@lru_cache(maxsize=32)
def ln2(p):return atanh2(1,3,p)
def log_rational(a,d,p):
    """ln(a/d) for a>=d>0, returned in units 2**(-p)."""
    assert a>=d>0
    k=a.bit_length()-d.bit_length()
    if a<d<<k:k-=1
    assert k>=0 and d<<k<=a<d<<(k+1)
    z=d<<k; L,U=atanh2(a-z,a+z,p); l,h=ln2(p)
    return L+k*l,U+k*h

def cutoff(n):
    assert n>=2
    b=n.bit_length(); p=32; cap=precision_cap(b)
    while True:
        L,U=log_rational(n,1,p); S2=1<<(2*p)
        assert 0<=L<=U<b*(1<<p)
        assert U-L<=8*b
        lo,hi=2*L*L//S2,2*U*U//S2
        if lo==hi:return lo,p
        if p>=cap:raise AssertionError('quantitative bound violated')
        p=min(2*p,cap)

def main(parent,output):
    old=json.loads((Path(parent)/'results/cutoff_float_vs_exact.json').read_text())['rows']; start=time.monotonic(); counts=collections.Counter(); difficult=[]
    for n,k,_ in old:
        g,p=cutoff(n); assert g==k,(n,k,g); counts[p]+=1
        if p>=128:difficult.append([n,k,p])
    # Additional disjoint test at growing bit lengths, checked with a wider
    # 2p+32 enclosure (not an independent proof of the theorem).
    rng=random.Random(20261208); extra=collections.Counter()
    for bits in (128,256,512,1024,2048,4096,8192):
        for _ in range(32):
            n=(1<<(bits-1))|rng.getrandbits(bits-1); k,p=cutoff(n); l,u=log_rational(n,1,2*p+32); scale=1<<(2*(2*p+32)); assert 2*l*l//scale==k==2*u*u//scale;extra[bits]+=1
    result={'boundary_inputs':len(old),'boundary_floor_matches':len(old),'precision_histogram':dict(sorted(counts.items())),'inputs_needing_at_least_128_bits':difficult,'additional_generated_inputs_by_bits':dict(extra),'generated_inputs_match_wider_enclosure':sum(extra.values()),'seconds':time.monotonic()-start,'scope':'finite implementation tests; uniform bound is a mathematical corollary of Nesterenko-Waldschmidt Theorem 1, not a Lean theorem or measured worst case'}
    Path(output).write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({k:v for k,v in result.items() if k!='inputs_needing_at_least_128_bits'}))
if __name__=='__main__':main(*sys.argv[1:])
