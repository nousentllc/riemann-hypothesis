#!/usr/bin/env python3
"""Independent W09 middle-cell interval formulation, not an Arb or Lean replay.
Uses elementary mpmath.iv arithmetic, explicit eta tail and derivative errors,
digamma/trigamma integral bounds and zeta reflection. Exact input decimals
transcribed from accepted run 48387299940, job 148601156976. No optimization
of the frozen a, L0, L1. Backend is mpmath's experimental interval context;
this is supplementary numerical evidence, not a formal assurance of the library.
"""
import csv,json,math,mpmath as mp
from hashlib import sha256
import sys
if not __debug__:raise RuntimeError("Assertions required")
from fractions import Fraction as Q
from pathlib import Path
from functools import lru_cache
iv=mp.iv; iv.dps=80;mp.mp.dps=100
R=iv.mpf
ROOT=Path(__file__).resolve().parent.parent
N=104; J=2048;SCALE=10**12
ps=[p for p in range(2,10000) if all(p%d for d in range(2,math.isqrt(p)+1))]
# Turn binary endpoints into exact rational numbers, for reliable outward decimal rounding.
def rat(t):
    s,m,e,b=t;return Q((-1 if s else 1)*m*(2**e),1) if e>=0 else Q((-1 if s else 1)*m,2**(-e))
def low(v):return rat(v._mpi_[0])
def high(v):return rat(v._mpi_[1])
def rr(q):return R(q.numerator)/q.denominator
def enclosure(a,b):
    # exact fraction endpoint to outward interval; construct hull of their binary endpoints
    return iv.make_mpf((rr(a)._mpi_[0],rr(b)._mpi_[1]))
def ceil(q):return -((-q.numerator)//q.denominator)
def floor(q):return q.numerator//q.denominator
def upper(v):return ceil(high(v)*SCALE)
def lower(v):return floor(low(v)*SCALE)
def safe_max(a,b):return enclosure(max(low(a),low(b)),max(high(a),high(b)))
def zeta(s):
    # Euler transform: delta_k(s)=sum (-1)^j binom(k,j)(j+1)^(-s) in [0,1]
    # by positive Laplace integral at every real s>0. eta tail <=2^-N.
    a=[iv.exp(-s*iv.ln(R(j+1))) for j in range(N)]; out=R(0)
    for k in range(N):
        out+=a[0]/(2**(k+1));a=[a[j]-a[j+1] for j in range(len(a)-1)]
    eta=out+enclosure(Q(0),Q(1,2**N));return eta/(1-iv.exp((1-s)*iv.ln(R(2))))
def derivative_bound(s,k):
    # On n>=2, integrate (log t+1)^k t^-s over [n-1,n].
    b=low(s)-1; assert b>0
    return sum(Q(math.comb(k,j)*math.factorial(j))/b**(j+1) for j in range(k+1))
def zetader(s):
    h=Q(1,2**20);H=rr(h);z0=zeta(s);zm=zeta(s-H);zp=zeta(s+H)
    b1=h*h*derivative_bound(s-H,3)/6;b2=h*h*derivative_bound(s-H,4)/12
    z1=(zp-zm)/(2*H)+enclosure(-b1,b1);z2=(zp-2*z0+zm)/(H*H)+enclosure(-b2,b2)
    d=z1/z0;return d,z2/z0-d*d
# digamma: log X -1/X <= psi(X) <= log X; shift by J, sum rational terms.
# trigamma tail between 1/X and 1/X+1/X^2 by decreasing integral test.
def psi_pair(x):
    if high(x)<0:
        a,b=psi_pair(x+1);return a-1/x,b+1/x**2
    assert low(x)>0
    X=x+J; v=iv.ln(X);p=enclosure(low(v-1/X),high(v));q=enclosure(low(1/X),high(1/X+1/X**2))
    for j in range(J):
        z=1/(x+j);p-=z;q+=z*z
    return p,q

def cell(row):
    lo,hi,a=[R(row[k]) for k in ('L0','L1','a')];sig=1+a
    assert low(a)>0 and high(a)<1 and 0<low(lo) and high(lo)<low(hi)
    c=2/iv.ln(R(3))**2;x=c*lo**2;nx=floor(low(x));assert 1<nx<ps[-1] and nx==floor(high(x))==int(row['floor_x']) and nx<low(x) and high(x)<nx+1
    k=int(row['k']);p=math.prod(ps[:k]);assert high(iv.ln(R(p)))<=low(hi) and low(iv.ln(R(p*ps[k])))>high(hi)
    lx=iv.ln(x);K=2*iv.sqrt(x)/(2*a+1);E=iv.exp(-a*lx);cf=K/2+E*lx
    ds,dds=zetader(sig)
    # reflection of zeta at -a, independently avoiding numerical zeta at negative s.
    pg,tg=psi_pair(sig);ang=-iv.pi*a/2;sn=iv.sin(ang);cs=iv.cos(ang)
    dz=iv.ln(2*iv.pi)+iv.pi/2*cs/sn-pg-ds
    ddz=-(iv.pi/2)**2/sn**2+tg+dds
    phi1=R(0);phi2=R(0);costs=[[],[]];coarse=[]
    for p in ps:
        if p>nx:break
        lp=iv.ln(R(p));z=iv.exp(-sig*lp);z1=z/(1-z);z2=z/(1-z)**2
        phi1+=lp*z1;phi2+=lp*lp*z2
        F=lp*((K+E*lx)*z1+E*lp*z2)
        O=lp*((K+E*lx)*z/(1-z*z)+E*lp*z*(1+z*z)/(1-z*z)**2)
        w=[lp*(K+E*(j*lp+lx))*z**j for j in (1,2)]
        j=1;power=p
        while power<=nx:
            h=R(power)/x;v=lp*iv.exp(a*iv.ln(h))*(-iv.ln(h));F+=v
            if j%2:O+=v
            if j<=2:w[j-1]+=v
            j+=1;power*=p
        w1,w2=w;assert low(w2)>0
        # safe unconstrained-vertex bound if comparison ambiguous, endpoint when certified.
        peak=2*w1 if low(w1)>=high(4*w2) else w1+2*w2+w1*w1/(8*w2)
        # qu bounds all phases. qo applies only to quadratic characters.
        # Prime order and odd parity imply order two.
        qu=min(high(2*F),high(peak+2*(F-w1-w2)))
        qo=min(qu,high(2*O))
        f_up=high(F);saving=low(cf*lp)
        costs[0].append(ceil(max(f_up,qu-saving)*SCALE));costs[1].append(ceil(max(f_up,qo-saving)*SCALE));coarse.append(ceil(max(f_up,high(2*F)-saving)*SCALE))
    top=lambda v: R(sum(sorted(v,reverse=True)[:k]))/SCALE
    ztriv=iv.exp(-2*lx)/(2-a)**2/(1-iv.exp(-2*lx));p0,_=psi_pair(sig/2)
    result=[]
    for parity in (0,1):
        u=(parity-a)/2;v=(sig+parity)/2;pu,tu=psi_pair(u);pv,tv=psi_pair(v)
        base=K*(-iv.ln(iv.pi)+1/sig+1/a+p0/2+pv/2-2*phi1)
        base+=E*(ddz+dz*lx+tu/4-tv/4+(-iv.ln(iv.pi)+pu/2+pv/2)*lx+dds-2*phi2+(-ds-2*phi1)*lx)
        base+=ztriv-iv.exp(-parity*lx)/(parity-a)**2
        lhs=x/sig**2-base-cf*hi;paired=lower(lhs-top(costs[0]));refined=lower(lhs-top(costs[parity]));result.append({'parity':parity,'coarse_lower_num':lower(lhs-top(coarse)),'paired_lower_num':paired,'refined_lower_num':refined})
        assert paired>0 and refined>0
    return {'cell':int(row['cell']),'floor_x':nx,'k':k,'margins':result}
if __name__=='__main__':
    path=ROOT/'evidence/middle-exact-inputs.csv'
    assert sha256(path.read_bytes()).hexdigest()=='874b12a740fbb773b646bf2009d233d8540f62e3b6fcb98647adbc7fbb5ee329'
    rows=list(csv.DictReader(path.open()))
    assert len(rows)==12
    pins=ROOT/'evidence/cells.json'
    assert sha256(pins.read_bytes()).hexdigest()=='cd187bf0cc6ae9d63ccc1fe9d7935f74ec41d39329c85fee7d5bc9e021d71927'
    assert [{'L_lo':r['L0'],'L_hi':r['L1'],'a':r['a'],'k':int(r['k'])} for r in rows]==json.loads(pins.read_bytes())
    assert all(r['L1']==s['L0'] for r,s in zip(rows,rows[1:]))
    assert high(R(rows[0]['L0']))<low(iv.ln(R(10000001))) and low(R(rows[-1]['L1']))>58
    result=[]
    for r in rows:
        q=cell(r);result.append(q);print(q,flush=True)
    out={'status':'PASS','library':mp.__version__,'interval_dps':iv.dps,'eta_terms':N,'psi_shift':J,'derivative_step':'2^-20','scale':SCALE,'cells':result,'scope':'Independent interval formulation with explicit series/truncation bounds. Not Arb or Lean replay; numerical backend is mpmath.iv.'}
    assert out==json.loads((ROOT/'evidence/independent-middle.json').read_text())
    print('PASS: all 12 rows and numerical outputs match the v0.2.0 reference')
