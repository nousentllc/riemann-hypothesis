from math import gcd, prod
from functools import lru_cache

@lru_cache(None)
def primes_to(n):
    return [p for p in range(2,n+1) if all(p%d for d in range(2,int(p**0.5)+1))]

def g(n,ps):
    phi=sum(gcd(u,n)==1 for u in range(1,n))
    subgroup={1}
    trace=[]
    for p in ps:
        if p>=n or n%p==0 or p in subgroup:
            continue
        initial=subgroup
        grown=set(initial)
        r=p%n
        while r not in initial:
            grown.update((x*r)%n for x in initial)
            r=r*p%n
        subgroup=grown
        trace.append((p,len(grown)))
        if len(grown)==phi: return p,trace
    raise RuntimeError(n)

if __name__=='__main__':
    ps=primes_to(100)
    best=0
    for n in range(3,6091):
        value,trace=g(n,ps)
        if value>best:
            print('RECORD',n,value)
            best=value
        if n in (70,120,714,780,920,1364,2706,6090): print('ROW',n,value,trace)
