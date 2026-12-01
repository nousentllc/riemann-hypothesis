"""Find the first scheduled uniform-budget block after 2048 by exact arithmetic."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from pathlib import Path
import argparse
import csv
import json

NP, MP, P0 = 2000, 1024, 53
PRIMES = [p for p in range(2, NP) if all(p % k for k in range(2, isqrt(p)+1))]


@lru_cache(None)
def logs(n, m):
    e = (n**m).bit_length()-1
    return F(e*6931471803, m*10**10), F((e+1)*6931471808, m*10**10)


@lru_cache(None)
def constants(x):
    r = isqrt(x*4**20)
    s, t = F(r, 2**20), F(r+1, 2**20)
    u, v = logs(x, MP)
    z = F(1,x)
    klo = (s+1+u/2)/(1+z-2/t)
    khi = (t+1+v/2)/(1+z-2/s)
    kl, kh = klo*(1-z)+u/2, khi*(1-z)+v/2
    if x < NP:
        pc = F(0)
        for p in PRIMES:
            if p > x: break
            n = p
            while n <= x:
                pc += logs(p,MP)[0]*(F(1,n)-z)
                n *= p
    else:
        pc = u-2
    es = -F(1,2)*(1-z)*F(11364,10000)-F(57688,200000)*(1-z)+(v+2)*z
    base = x-F(3,20)*t-3*v-3+2*klo*pc-2*klo*es+F(11364,20000)*u-(F(31416,10000)**2/6-F(57688,200000)*u)
    lp,hp=logs(P0,MP)
    bl=u*u/(2*hp)+2*klo/(P0-1)
    bh=v*v/(2*lp)+2*khi/(P0-1)
    small=F(0)
    conditions = 0<lp and bh<=kl and x>=64 and s>0 and s*s<=x<=t*t and 1+z-2/s>0 and u>=0 and pc>=0 and es<=0
    for p in PRIMES:
        if p>=P0: break
        lo,hi=logs(p,MP)
        conditions = conditions and lo>=0 and hi/2<=u
        up=(v-lo/2)**2/2+2*khi*hi/(p-1)
        w=up+max(F(0),up-kl*lo)
        small+=max(F(0),w-bl*lo)
    return conditions,base-small,kh+bh,pc


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('manifest',type=Path)
    p.add_argument('--out',type=Path,required=True)
    args=p.parse_args()
    chunks=json.loads(args.manifest.read_text())['chunks']
    with args.out.open('w',newline='') as out:
        writer=csv.writer(out,lineterminator='\n')
        writer.writerow(['chunk','index','m','w','a','b','x','side_and_static_conditions','positive_uniform_margin'])
        for chunk in chunks:
            a,hi,m,w=int(chunk['lo']),int(chunk['hi_exclusive']),chunk['m'],chunk['w']
            i=0
            while a<hi:
                b=min(hi,a+max(1,a>>w))
                if a>=2050:
                    la,lb=logs(a,m)[0],logs(b,m)[1]
                    x=int(2*la*la)
                    side,intercept,slope,_=constants(x)
                    margin=intercept-slope*lb
                    writer.writerow([chunk['chunk'],i,m,w,a,b,x,int(side and lb>=0),int(margin>0)])
                    if side and lb>=0 and margin>0:
                        print(json.dumps({'chunk':chunk['chunk'],'index':i,'m':m,'w':w,'a':a,'b':b,'x':x,'margin':str(margin)}))
                        return
                a,i=b,i+1
    raise SystemExit('no eligible block')


if __name__=='__main__':
    main()
