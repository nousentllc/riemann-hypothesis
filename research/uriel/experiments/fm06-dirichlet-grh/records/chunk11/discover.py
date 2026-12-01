"""Find the exact exceptional moduli and the small-prime divisibility filter for each cutoff."""
from fractions import Fraction as F
from functools import cache
from math import isqrt,prod,ceil,gcd
import csv,json,sys
from pathlib import Path
def main():
    prior=Path(sys.argv[1]).resolve()
    sys.path.insert(0,str(prior))
    from select_block import PRIMES,constants,logs
    from audit_envelope import envelope
    @cache
    def weights(x):
        r=isqrt(x*4**20);s,t=F(r,2**20),F(r+1,2**20)
        u,v=logs(x,1024); z=F(1,x)
        low=(s+1+u/2)/(1+z-2/t); high=(t+1+v/2)/(1+z-2/s)
        kl=low*(1-z)+u/2
        vals=[]
        for p in PRIMES:
            if p>x:break
            l,h=logs(p,1024)
            up=(v-l/2)**2/2+2*high*h/(p-1)
            vals.append(ceil((up+max(F(0),up-kl*l))*2**32))
        assert vals==sorted(vals,reverse=True)
        return vals
    groups={};rows=[];a=2**25
    while a<2**26:
        b=min(2**26,a+max(1,a>>10)); x=int(2*logs(a,1024)[0]**2)
        cap,base,sl=envelope(x); bn=int((base-sl*logs(b,1024)[1])*2**32)
        row=dict(i=len(rows),a=a,b=b,x=x,bn=bn,cap=cap)
        rows.append(row);groups.setdefault(x,[]).append(row);a=b
    ex=[];families=[]
    for x,rs in groups.items():
        vals=weights(x); bn=min(r['bn'] for r in rs);cap=sum(vals[:8]); d=1;n=0
        if cap>=bn:
            for p,w in zip(PRIMES[:8],vals[:8]):
                if cap-w+vals[8]>=bn:break
                d*=p;n+=1
        first,last=rs[0]['a'],rs[-1]['b']
        def cost(q):return sum(w for w,p in zip(vals,PRIMES) if q%p==0)
        candidates=list(range((-first)%d+first,last,d)) if cap>=bn else []
        exceptional=[q for q in candidates if cost(q)>=bn]
        for q in exceptional:
            row=next(r for r in rs if r['a']<=q<r['b'])
            ex.append(dict(q=q,x=x,row=row['i'],cost=cost(q),family_budget=bn,row_budget=row['bn'],true_exception=cost(q)>=row['bn']))
        families.append(dict(x=x,a=first,b=last,n=n,d=d,bn=bn,cap=cap,t=vals[7],t9=vals[8],candidates=len(candidates),exceptions=exceptional))
    for name,rs in [('rows',rows),('families',families),('exceptions',ex)]:
        Path(name+'.json').write_text(json.dumps(rs,indent=2)+'\n')
    print(len(rows),len(families),len(ex),sum(r['true_exception'] for r in ex),sum(r['candidates'] for r in families))
    print([(r['x'],r['n'],r['candidates'],len(r['exceptions'])) for r in families if r['candidates']])
    print(ex[:4])
if __name__=='__main__': main()
