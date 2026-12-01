"""Independently check the eight-weight sufficient bound across all scheduled chunk-12 blocks."""
from fractions import Fraction as F
from functools import lru_cache
from math import ceil,isqrt,prod
from pathlib import Path
import csv
import json
from generate_chunk import rows12
from select_block import logs,constants,PRIMES


@lru_cache(None)
def envelope(x):
    r=isqrt(x*4**20);s,t=F(r,2**20),F(r+1,2**20)
    u,v=logs(x,1024);z=F(1,x)
    low=(s+1+u/2)/(1+z-2/t);high=(t+1+v/2)/(1+z-2/s)
    kl=low*(1-z)+u/2;kh=high*(1-z)+v/2
    weights=[]
    for p in PRIMES:
        if p>x:break
        lo,hi=logs(p,1024)
        up=(v-lo/2)**2/2 + 2*high*hi/(p-1)
        weights.append((ceil((up+max(F(0),up-kl*lo))*2**32),p))
    pc=constants(x)[3]
    es=-F(11364,20000)*(1-z)-F(57688,200000)*(1-z)+(v+2)*z
    base=x-F(3,20)*t-3*v-3+2*low*(pc-es)+F(11364,20000)*u-F(31416,10000)**2/6+F(57688,200000)*u
    top=sorted(weights,reverse=True)[:8]
    return sum(w for w,_ in top),base,kh


def main():
    rs=rows12()
    raw=list(csv.reader(Path('envelope-scan.log').open()))
    assert len(raw)==len(rs)
    rows=[]
    for (i,a,b,x,unif),line in zip(rs,raw):
        cost,base,kh=envelope(x);bn=int((base-kh*logs(b,1024)[1])*2**32)
        assert list(map(int,line[:6]))==[i,a,b,x,cost,bn] and line[6:]==['true','true']
        rows.append(dict(index=i,start=a,end_exclusive=b,x=x,uniform=unif,
                         top_eight=cost,budget=bn,margin=bn-cost))
    threshold=prod(PRIMES[:9]);assert threshold>2**27
    good=[r for r in rows if r['margin']>0]
    neg=[r for r in rows if not r['uniform']]
    summary=dict(scanned=len(rs),distinct_prime_threshold=threshold,maximum_modulus=2**27-1,
                 strictly_positive=len(good),positive_among_nonuniform=sum(r['margin']>0 for r in neg),
                 minimum_margin=min(rows,key=lambda r:r['margin']),maximum_margin=max(rows,key=lambda r:r['margin']),
                 evidence='Pinned executable readback compared row by row against exact Python arithmetic. No Lean kernel closure inferred from this comparison.')
    Path('envelope-audit.json').write_text(json.dumps(summary,indent=2)+'\n')
    with Path('envelope.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=rows[0].keys(),lineterminator='\n');w.writeheader();w.writerows(rows)
    print(json.dumps(summary))


if __name__=='__main__':main()
