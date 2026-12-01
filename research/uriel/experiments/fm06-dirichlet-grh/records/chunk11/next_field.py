"""Test how many actual budget exceptions the preceding field presents to the new lifting method."""
from array import array
from pathlib import Path
from math import gcd,prod
import csv,json,sys
from make_lifts import build
def main():
    sys.path.insert(0,str(Path(sys.argv[1]).resolve()))
    from select_block import PRIMES
    ws={};ex=[];total=0;blocks=0;uniform=0
    for row in csv.reader(Path('observe10.log').open()):
        if row[0]=='W':
            x,p,c=map(int,row[1:]);ws.setdefault(x,[]).append((p,c));continue
        _,i,a,b,x,bn,side,uf=row
        i,a,b,x,bn=map(int,(i,a,b,x,bn))
        assert i==blocks and side=='true' and b==min(2**25,a+max(1,a>>10)) and a==2**24+total
        uniform+=int(uf=='true');blocks+=1
        vals=array('Q',[0])*(b-a)
        for p,c in ws[x]:
            for j in range((-a)%p,b-a,p): vals[j]+=c
        for j,c in enumerate(vals):
            if c>=bn:
                q=a+j;stages=build(q,x,PRIMES)
                for s in stages:
                    m,n=s['m'],s['n']
                    products=[prod(w) for w in s['words']]
                    assert all(all(p<=x and gcd(p,q)==1 and p in PRIMES for p in w) for w in s['words'])
                    assert all(v%m==1%m for v in products)
                    assert {v%n for v in products}=={k for k in range(n) if gcd(k,n)==1}
                ex.append(dict(row=i,q=q,cutoff=x,integer_charge=c,budget=bn,stages=stages))
        total+=len(vals)
    assert total==2**24
    Path('chunk10-frontier.json').write_text(json.dumps(dict(status='Executable exception survey and witness inputs; see NextLifts.log for separately checked fallback proofs',original_blocks=blocks,
          moduli=total,uniform_passes=uniform,exception_count=len(ex),exceptions=ex),separators=(',',':'))+'\n')
    print(blocks,total,uniform,len(ex))
if __name__=='__main__':main()
