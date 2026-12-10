"""Exact rational logarithm enclosures for the fixed 27-cell table."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt,prod

def need(ok,msg):
    if not ok:raise ValueError(msg)

@lru_cache(None)
def unit_log(x):
    need(1<=x<=2,'unit logarithm domain')
    t=(x-1)/(x+1);N=48
    lo=2*sum((t**(2*j+1)/Q(2*j+1) for j in range(N)),Q(0))
    hi=lo+2*t**(2*N+1)/(Q(2*N+1)*(1-t*t))
    return lo,hi

@lru_cache(None)
def log_interval(n):
    x=Q(n);need(x>=1,'logarithm domain');k=0
    while x>=2:x/=2;k+=1
    lo,hi=unit_log(x);l2,h2=unit_log(Q(2))
    return lo+k*l2,hi+k*h2

def floor(x):return x.numerator//x.denominator
def ceil(x):return -floor(-x)
def decimal_bounds(x,y):return [str(floor(x*10**12)),str(ceil(y*10**12))]

def check(rows,expected_floors):
    ps=[p for p in range(2,200) if all(p%d for d in range(2,isqrt(p)+1))]
    l3,h3=log_interval(3);cells=[]
    need(Q('10.03897')<log_interval(22902)[0],'left overlap')
    need(log_interval(22902)[0]>=Q(10038979521,10**9),'accepted lower endpoint bound')
    need(Q(rows[-1]['L_hi'])>58,'tail overlap')
    for i,(r,y) in enumerate(zip(rows,expected_floors),1):
        lo,hi=Q(r['L_lo']),Q(r['L_hi']);k=r['k']
        need(0<lo<hi and 0<Q(r['a'])<1,'endpoint domain')
        xl=2*lo*lo/(h3*h3);xh=2*lo*lo/(l3*l3)
        need(y<xl<=xh<y+1,'strict integer floor')
        # These coarser rational comparisons are exactly the Lean floor gate.
        need(y*Q(1098612289,10**9)**2<2*lo**2<(y+1)*Q(1098612288,10**9)**2,'Lean input floor')
        product=prod(ps[:k]);next_product=product*ps[k]
        need(log_interval(product)[1]<=hi<log_interval(next_product)[0],'primorial count')
        cells.append(dict(cell=i,cutoff=y,x_bounds_1e12=decimal_bounds(xl,xh),k=k,primorial=product,next_primorial=next_product))
    return dict(status='PASS',method='Exact fractions, 48-term atanh sum with positive geometric remainder',
                log22902_bounds_1e12=decimal_bounds(*log_interval(22902)),cells=cells)
