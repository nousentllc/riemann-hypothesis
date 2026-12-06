"""Exact rational enclosures for a three-interval consequence of Bach and LLS."""
import json
from fractions import Fraction as Q
from math import prod
from pathlib import Path


def unit_log(x):
    assert 1 <= x <= 2
    z=(x-1)/(x+1)
    lo=2*sum((z**(2*i+1)/(2*i+1) for i in range(32)),Q())
    return lo,lo+2*z**65/(65*(1-z*z))


def log_bounds(x):
    x=Q(x)
    assert x>=1
    e=x.numerator.bit_length()-x.denominator.bit_length()
    if x<2**e:
        e-=1
    a,b=unit_log(Q(2)); c,d=unit_log(x/(2**e))
    scale=10**16
    lo=(e*a+c)*scale
    hi=(e*b+d)*scale
    return Q(lo.numerator//lo.denominator,scale), Q(-(-hi.numerator//hi.denominator),scale)


def main():
    p=[n for n in range(2,140) if all(n%d for d in range(2,n) if d*d<=n)]
    assert len(p)>=32 and prod(p[:32])>10**50
    sigma=sum((log_bounds(a)[1]/(a-1) for a in p[:31]),Q())
    assert sigma<Q('4.4')
    Llo,Lhi=log_bounds(10**33)
    tlo=log_bounds(Llo)[0]; thi=log_bounds(Lhi)[1]
    L50hi=log_bounds(10**50)[1]
    t50hi=log_bounds(L50hi)[1]
    assert tlo>1 and 2*tlo-Q('1.6')-Q('4.4')>0
    assert 15-2*t50hi>0
    c_lower=2/log_bounds(3)[1]**2
    # Use one full unit in the last printed decimal place as extra margin.
    first=max((Q('1.306')-Q('2.266')/Lhi)**2,(Q('1.303')-Q('1.248')/Lhi)**2)
    middle=(1+(15-2*tlo)/Llo+62*(thi/Llo)**2)**2
    last=Q('1.160')**2
    assert first<c_lower and middle<c_lower and last<c_lower
    out=dict(first_upper=str(first),middle_upper=str(middle),last_upper=str(last),
             c_lower=str(c_lower),first_approx=float(first),middle_approx=float(middle),
             last_approx=float(last),c_lower_approx=float(c_lower),primorial_32=str(prod(p[:32])),
             sum31_upper_approx=float(sigma))
    print(json.dumps(out,indent=2))


if __name__=='__main__':
    main()
