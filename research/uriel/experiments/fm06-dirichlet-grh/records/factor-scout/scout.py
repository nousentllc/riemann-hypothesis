"""Test factor-count budgets across the twelve unclosed original schedules."""
from functools import cache
from fractions import Fraction as F
from math import ceil,isqrt,prod
from pathlib import Path
import csv,json,sys
def main():
    prior,manifest=map(Path,sys.argv[1:3])
    sys.path.insert(0,str(prior.resolve()))
    from select_block import PRIMES,constants,logs
    from audit_envelope import envelope
    @cache
    def weights(x):
        r=isqrt(x*4**20);s,t=F(r,2**20),F(r+1,2**20)
        u,v=logs(x,1024); z=F(1,x)
        low=(s+1+u/2)/(1+z-2/t); high=(t+1+v/2)/(1+z-2/s)
        kl=low*(1-z)+u/2
        values=[]
        for p in PRIMES:
            if p>x:break
            l,h=logs(p,1024)
            up=(v-l/2)**2/2+2*high*h/(p-1)
            values.append(ceil((up+max(F(0),up-kl*l))*2**32))
        return sorted(values,reverse=True), low
    summaries=[]
    with Path('factor-rows.csv').open('w',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(['chunk','row','a','b','x','k','threshold','cap','bn','room'])
        for ch in json.loads(manifest.read_text())['chunks'][:12]:
            idx=int(ch['chunk']); a=int(ch['lo']);end=int(ch['hi_exclusive']);w=int(ch['w'])
            rs=[];i=0
            while a<end:
                b=min(end,a+max(1,a>>w))
                x=int(2*logs(a,1024)[0]**2)
                k=next(n for n in range(1,12) if prod(PRIMES[:n])>=b)-1
                if x >=64:
                    vals,low=weights(x)
                    _,base,slope=envelope(x)
                    bn=int((base-slope*logs(b,1024)[1])*2**32)
                    t=vals[k-1];cap=sum(vals[:k]);room=bn-cap
                else:t=cap=bn=room=None
                rs.append((x,k,room))
                out.writerow([idx,i,a,b,x,k,t,cap,bn,room])
                a=b;i+=1
            eligible=[r[2] for r in rs if r[2] is not None]
            item=dict(chunk=idx,rows=i,small=sum(r[2] is None for r in rs),cutoffs=[min(r[0] for r in rs),max(r[0] for r in rs)],k=sorted({r[1] for r in rs}),positive=sum(v>0 for v in eligible),min_room=min(eligible) if eligible else None)
            summaries.append(item); print(item,flush=True)
    Path('factor-scout.json').write_text(json.dumps(summaries,indent=2)+'\n')
if __name__=='__main__':main()
