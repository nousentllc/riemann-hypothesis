#!/usr/bin/env python3
"""W09: direct Arb formulation for the fixed 27-cell replication.
This rechecks the numerical hypotheses, not the explicit formula itself."""
import argparse,json,hashlib,math
from decimal import Decimal
from pathlib import Path
from zipfile import ZipFile
import flint
from flint import arb as R, acb, arb_series,ctx
SCALE=10**12
def need(ok,msg):
    if not ok:raise ValueError(msg)
def up(v):return int((v*SCALE).upper().ceil().unique_fmpz())
def down(v):return int((v*SCALE).lower().floor().unique_fmpz())
def primes(n):
    s=bytearray(b"\1")*(n+1);s[0]=s[1]=0
    for p in range(2,math.isqrt(n)+1):
        if s[p]:s[p*p::p]=b"\0"*len(s[p*p::p])
    return [p for p in range(2,n+1) if s[p]]
def logder(s):
    v=arb_series([s,1]).zeta()
    d=v[1]/v[0]
    return d,2*v[2]/v[0]-d*d
def psi1(s):
    z=acb(s).polygamma(1)
    need(z.imag.contains(0),"non-real trigamma enclosure")
    return z.real
def cost_row(row,c,ps):
    lo,hi,a=map(lambda k:R(str(row[k])),("L_lo","L_hi","a"))
    need(0<a<1 and 0<lo<hi,"cell domain")
    x=c*lo**2;nx=int(x.floor().unique_fmpz());need(R(nx)<x<R(nx+1),"integer boundary")
    need(nx<ps[-1],"prime sieve bound")
    sig=1+a;lx=x.log();K=2*x.sqrt()/(2*a+1);E=x**(-a);cf=K/2+E*lx
    k=0;prod=1
    for p in ps:
        z=R(prod*p).log()
        if z>hi:break
        need(z<=hi,"ambiguous primorial comparison")
        prod*=p;k+=1
    need(k==row["kmax"],"primorial mismatch")
    phi1=R(0);phi2=R(0);coarse=[];paired=[];quad=[];quad_only=[]
    for p in ps:
        if p>nx:break
        t=R(p);lp=t.log();z=t**(-sig)
        z1=z/(1-z);z2=z/(1-z)**2
        phi1+=lp*z1;phi2+=lp**2*z2
        # Infinite geometric series, including exactly its odd-index terms.
        F=lp*((K+E*lx)*z1+E*lp*z2)
        O=lp*((K+E*lx)*z/(1-z*z)+E*lp*z*(1+z*z)/(1-z*z)**2)
        first=[lp*(K+E*(j*lp+lx))*z**j for j in (1,2)]
        power=p;j=1
        while power<=nx:
            h=R(power)/x
            w=lp*h**a*(-h.log())
            F+=w
            if j%2:O+=w
            if j<=2:first[j-1]+=w
            power*=p;j+=1
        w1,w2=first
        need(w2>0,"positive second coefficient")
        peak=2*w1 if w1>=4*w2 else w1+2*w2+w1*w1/(8*w2)
        # Q bounds every phase for either parity. Qodd below is used only
        # at parity=1 after prime-order reduction forces character order 2.
        # A character of odd prime order has parity=0 and uses Q or 2F.
        Q=(peak+2*(F-w1-w2)).min(2*F)
        QoddParityQuadratic=(2*O).min(Q)
        coarse.append(up(F.max(2*F-cf*lp)))
        paired.append(up(F.max(Q-cf*lp)))
        quad.append(up(F.max(QoddParityQuadratic-cf*lp)))
        quad_only.append(up(F.max(2*O-cf*lp)))
    def top(v):return R(sum(sorted(v,reverse=True)[:k]))/SCALE
    tops=list(map(top,(coarse,paired,quad,quad_only)))
    dz,ddz=logder(-a);ds,dds=logder(sig)
    ztriv=x**(-2)/(2-a)**2/(1-x**(-2));logpi=R.pi().log()
    result=[]
    # parity kappa records chi(-1)=(-1)^kappa, not the parity of its order.
    for parity in (0,1):
        u=(parity-a)/2;v=(sig+parity)/2
        base=K*(-logpi+1/sig+1/a+(sig/2).digamma()/2+v.digamma()/2-2*phi1)
        base+=E*(ddz+dz*lx+psi1(u)/4-psi1(v)/4+
                 (-logpi+u.digamma()/2+v.digamma()/2)*lx+dds-2*phi2+(-ds-2*phi1)*lx)
        base+=ztriv-x**(-parity)/(parity-a)**2
        lhs=x/sig**2-base-cf*hi
        coarse_margin=down(lhs-tops[0]);paired_margin=down(lhs-tops[1])
        parity_margin=down(lhs-tops[2]) if parity==1 else paired_margin
        need(paired_margin>0 and parity_margin>0,"nonpositive paired cell")
        quadratic_only=down(lhs-tops[3]) if parity else None
        need((coarse_margin if parity==0 else quadratic_only)>0,"nonpositive parity sensitivity")
        result.append({"parity":parity,"coarse_lower":coarse_margin,"paired_lower":paired_margin,
                       "prime_order_parity_lower":parity_margin,"quadratic_only_lower":quadratic_only})
    return {"L_lo":str(row["L_lo"]),"L_hi":str(row["L_hi"]),"a":str(row["a"]),"k":k,"floor_x":nx,"margins":result}
