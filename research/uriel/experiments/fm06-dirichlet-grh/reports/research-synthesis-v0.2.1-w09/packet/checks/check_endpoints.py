#!/usr/bin/env python3
"""Independent bounded arithmetic checks and transcription reconciliation.
No Lean, Arb, or large-domain replay. Only standard-library Python.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from pathlib import Path
import csv, json
ROOT=Path(__file__).resolve().parent.parent

def primes(B):
    return [n for n in range(2,B+1) if all(n%d for d in range(2,isqrt(n)+1))]
P=primes(512)

# For 1<=u<=2, log(u)=2 sum_{j>=0} t^(2j+1)/(2j+1), t=(u-1)/(u+1).
# Bound the positive remainder by 2 t^(2N+1)/((2N+1)(1-t^2)).
# All interval arithmetic below is rational; floats are for display only.
N=48
@lru_cache(None)
def unit_log(u):
    t=(u-1)/(u+1); assert 0<=t<=F(1,3)
    lo=2*sum((t**(2*j+1)/ (2*j+1) for j in range(N)),F(0))
    hi=lo+2*t**(2*N+1)/((2*N+1)*(1-t*t))
    return lo,hi
L2=unit_log(F(2))
@lru_cache(None)
def log_interval(x):
    x=F(x); assert x>=1
    k=0
    while x>=2:x/=2;k+=1
    lo,hi=unit_log(x)
    return lo+k*L2[0],hi+k*L2[1]

def directed_checks():
    l3,u3=log_interval(F(3)); c_lo=2/u3**2; c_hi=2/l3**2
    rec=list(csv.DictReader((ROOT/'evidence/records-through-1e11.csv').open()))
    assert len(rec)==24
    for i,row in enumerate(rec):
        n,g=int(row['n']),int(row['G'])
        if i==0:assert (n,g)==(3,2);continue
        assert g*u3**2 < 2*log_interval(F(n))[0]**2
    bands=[(3,3,2),(4,5,3),(6,11,5),(12,19,7),(20,69,13),(70,713,29),(714,22901,71),(22902,10**7,167)]
    for i,(a,b,y) in enumerate(bands):
        if i:assert a==bands[i-1][1]+1 and y*u3**2<2*log_interval(F(a))[0]**2
    p=P[:40]; sums=[F(0)]; ss=[F(0)]
    for q in p:
        lo,hi=log_interval(F(q));sums.append(sums[-1]+lo);ss.append(ss[-1]+hi/(q-1))
    ratios=[]
    for i in range(464,800):
        a,b=F(i,8),F(i+1,8)
        k=max(j for j,s in enumerate(sums) if s<=b);assert k<len(p)
        la=log_interval(a)[0];lb=log_interval(b)[1]
        Al=max(F(0),2*la-F(8,5)-ss[k])
        Bu=max(F(0),2*lb+3+2*k*lb**2/a-2*Al)
        r=(1+Bu/a)**2;assert r<c_lo
        ratios.append((r,i,k))
    r,i,k=max(ratios);assert sums[32]/32>F(100,31)
    L=F(100);l=log_interval(L)[1]
    rt=(1+(2*l+3+F(62,100)*l*l)/L)**2;assert rt<c_lo
    return {'record_endpoints_strict':23,'finite_band_strict':7,'c_display':float((c_lo+c_hi)/2),'tail_cells':len(ratios),'worst_cell':[i/8,(i+1)/8],'worst_ratio_upper_display':float(r),'tail100_ratio_upper_display':float(rt),'primorial32_check':True}


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Assertions required")
    print(json.dumps(directed_checks(),indent=2))
