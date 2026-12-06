"""Find an odd composite that accepts base two and reaches the actual outer gcd exit at three."""
from math import gcd
from itertools import combinations


def primes_up_to(limit):
    flag=bytearray(b'\x01')*(limit+1)
    flag[:2]=b'\x00\x00'
    for k in range(2,int(limit**.5)+1):
        if flag[k]:flag[k*k::k]=b'\x00'*((limit-k*k)//k+1)
    return [n for n in range(3,limit+1,2) if flag[n]]


def order2(p):
    order=p-1
    q=2;rem=order
    while q*q<=rem:
        if rem%q==0:
            while rem%q==0:rem//=q
            while order%q==0 and pow(2,order//q,p)==1:order//=q
        q+=1
    if rem>1:
        while order%rem==0 and pow(2,order//rem,p)==1:order//=rem
    return order


def search():
    lim=20000
    by_exp=[[] for _ in range(lim+1)]
    for p in primes_up_to(40000):
        if p==3:continue
        o=order2(p)
        if o%4!=2 or o%3==0:continue
        for d in range(o//2,lim+1,o):
            if d%3 and gcd(p,d)==1:by_exp[d].append(p)
    best=None
    for d,ps in enumerate(by_exp):
        if len(ps)<2 or d<=1:continue
        states={3%d:(3,())}
        for p in ps:
            for r,(v,fs) in list(states.items()):
                v2=v*p;r2=v2%d
                if best is not None and v2>=best[0]:continue
                if r2==1:
                    best=(v2,d,(3,*fs,p))
                old=states.get(r2)
                if old is None or v2<old[0]:states[r2]=(v2,(*fs,p))
    if best is None:raise ValueError('No control found')
    return best


if __name__=='__main__':
    print(search())
