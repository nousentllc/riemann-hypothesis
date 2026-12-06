"""Arb upper bounds for the finite inequalities in Claude's version 2.
The endpoints and a-values are exact input decimals. No project code is imported.
"""
import json
from decimal import Decimal
from math import isqrt
from pathlib import Path
from zipfile import ZipFile
import sys
import flint
from flint import arb as R, acb, arb_series, ctx

SCALE=10**12

def upper_integer(x):
    return int((x*SCALE).upper().ceil().unique_fmpz())

def lower_integer(x):
    return int((x*SCALE).lower().floor().unique_fmpz())

def primes(limit):
    sieve=bytearray([1])*(limit+1)
    for p in range(2,isqrt(limit)+1):
        if sieve[p]:
            sieve[p*p::p]=bytes(len(sieve[p*p::p]))
    return [p for p in range(2,limit+1) if sieve[p]]

def zeta_derivatives(s):
    z=arb_series([s,1]).zeta()
    d=z[1]/z[0]
    return d,2*z[2]/z[0]-d*d

def trigamma(s):
    a=acb(s).polygamma(1)
    assert a.imag.contains(0)
    return a.real

def certificate(row,c,all_primes):
    low,high,a=[R(str(row[k])) for k in ('L_lo','L_hi','a')]
    x=c*low**2
    nx=int(x.floor().unique_fmpz())
    assert R(nx)<x<R(nx+1)
    k=0
    primorial=1
    for p in all_primes:
        nxt=primorial*p
        if R(nxt).log()>high: break
        assert R(nxt).log()<=high
        k+=1
        primorial=nxt
    assert k==row['kmax']
    s=1+a
    ell=x.log()
    K=2*x.sqrt()/(2*a+1)
    E=x**(-a)
    conductor=K/2+E*ell
    F1,F2=R(0),R(0)
    costs=[]
    paired_costs=[]
    for p in all_primes:
        if p>nx: break
        y=R(p); lp=y.log(); v=y**s
        s1=1/(v-1); s2=v*s1*s1
        F1+=lp*s1
        F2+=lp**2*s2
        F=lp*((K+E*ell)*s1+E*lp*s2)
        first_two=[]
        for j in (1,2):
            power=p**j
            weight=(K+E*(j*lp+ell))*y**(-j*s)
            if power<=nx:
                h=R(power)/x
                weight+=h**a*(-h.log())
            first_two.append(lp*weight)
        power=p
        while power<=nx:
            h=R(power)/x
            F+=lp*h**a*(-h.log())
            power*=p
        upper=F.max(2*F-conductor*lp)
        costs.append(upper_integer(upper))
        # Optimize the first two terms jointly in u=cos(theta). Bound the
        # remaining positive terms independently, using 1-cos(j theta)<=2.
        w1,w2=first_two
        first_max=2*w1 if w1>=4*w2 else w1+2*w2+w1*w1/(8*w2)
        delta_q=(first_max+2*(F-w1-w2)).min(2*F)
        paired_costs.append(upper_integer(F.max(delta_q-conductor*lp)))
    top=R(sum(sorted(costs,reverse=True)[:k]))/SCALE
    paired_top=R(sum(sorted(paired_costs,reverse=True)[:k]))/SCALE
    dz,ddz=zeta_derivatives(-a)
    dzs,ddzs=zeta_derivatives(s)
    # Upper bound on the sum over zeta's trivial zeros by a geometric series.
    tzhi=x**(-2)/(2-a)**2/(1-x**(-2))
    pi=R.pi().log()
    margins=[]
    paired_margins=[]
    for parity in (0,1):
        u=(parity-a)/2; v=(s+parity)/2
        B=K*(-pi+1/s+1/a+(s/2).digamma()/2+v.digamma()/2-2*F1)
        B+=E*(ddz+dz*ell+trigamma(u)/4-trigamma(v)/4+
              (-pi+u.digamma()/2+v.digamma()/2)*ell+ddzs-2*F2+(-dzs-2*F1)*ell)
        # Retaining only the first positive trivial-zero term for chi is safe after subtraction.
        B+=tzhi-x**(-parity)/(parity-a)**2
        margin=x/s**2-B-conductor*high-top
        margins.append(lower_integer(margin))
        paired_margins.append(lower_integer(x/s**2-B-conductor*high-paired_top))
    return dict(L_lo=str(row['L_lo']),L_hi=str(row['L_hi']),a=str(row['a']),k=k,
                margin_lower_numerators=margins,paired_margin_lower_numerators=paired_margins)

def main():
    ctx.prec=160
    ctx.cap=3
    with ZipFile(sys.argv[1]) as z:
        rows=json.loads(z.read('bach-notes/thm3/scan_16.1181_100.0000.json'),parse_float=Decimal)['rows']
    assert len(rows)==18 and all(a['L_hi']==b['L_lo'] for a,b in zip(rows,rows[1:]))
    assert R(str(rows[0]['L_lo']))<R(10000001).log() and rows[-1]['L_hi']==100
    c=2/R(3).log()**2
    ps=primes(20000)
    assert c*R(str(rows[-1]['L_hi']))**2<20000
    results=[certificate(r,c,ps) for r in rows]
    assert all(m>0 for row in results for m in row['margin_lower_numerators'])
    assert all(m>0 for row in results for m in row['paired_margin_lower_numerators'])
    # Elementary tail: geometric means of the first k primes increase with k.
    # For L>=100 and k<=31, k/L<=31/100. For k>=32 use log(P_k)/k.
    from math import prod
    log_p32=R(prod(ps[:32])).log()
    assert log_p32/32>R(100)/31
    # Both log(L)/L and (log L)^2/L decrease for L>=100.
    l100=R(100).log()
    tail=(1+(2*l100+3+R(62)/100*l100**2)/100)**2
    assert tail<c
    print(json.dumps(dict(precision_bits=ctx.prec,flint_version=flint.__version__,denominator=SCALE,
                          intervals=results,tail_upper_numerator=upper_integer(tail),
                          c_lower_numerator=lower_integer(c)),indent=2))

if __name__=='__main__':
    main()
