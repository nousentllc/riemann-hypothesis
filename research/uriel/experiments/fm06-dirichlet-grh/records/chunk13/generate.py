"""Generate logarithm-bin certificates from the original 835-block schedule."""
import argparse
import csv
import hashlib
import json
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import sys

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--prior',type=Path,required=True)
    p.add_argument('--scout',type=Path,required=True)
    args=p.parse_args()
    sys.path.insert(0,str(args.prior.resolve()))
    from select_block import constants,logs
    frozen=list(csv.DictReader(args.scout.open()))
    assert len(frozen)==835
    edges=[]
    a=2**27
    for i,r in enumerate(frozen):
        b=min(2**100,a+max(1,a>>4))
        assert (int(r['index']),int(r['a']),int(r['b']))==(i,a,b)
        edges.extend([(a,139686483),(139686483,b)] if i==0 else [(a,b)])
        a=b
    assert a==2**100 and len(edges)==836
    def bit(n):return (n**1024).bit_length()-1
    literals=[]
    with Path('rows.csv').open('w',newline='') as f:
        wr=csv.writer(f,lineterminator='\n')
        wr.writerow(['row','a','b','left_bin','right_bin','x','x_bin','pc_lower','lower_margin'])
        for i,(a,b) in enumerate(edges):
            la=logs(a,1024)[0];lb=logs(b,1024)[1];x=int(2*la*la)
            side,base,slope,pc=constants(x)
            low=(F(497632,100000) if x<705 else F(498345,100000)) if x<2000 else logs(x,1024)[0]-2
            s=isqrt(x*4**20);s1,s2=F(s,2**20),F(s+1,2**20)
            k=(s1+1+logs(x,1024)[0]/2)/(1+F(1,x)-2/s2)
            margin=base-slope*lb+2*k*(low-pc)
            assert side and low<=pc and margin>0,(i,x,margin)
            aa,bb,xx=bit(a),bit(b),bit(x)
            wr.writerow((i,a,b,aa,bb,x,xx,low,margin))
            literals.append(f'⟨{b}, {aa}, {bb}, {x}, {xx}⟩')
    pre=['import Row13','namespace FM06.C13','set_option maxRecDepth 60000','set_option maxHeartbeats 10000000']
    lines=pre.copy()
    for i in range(2):
        lines += [f'def split{i} : Row := {literals[i]}',f'theorem splitCheck{i} : valid {edges[i][0]} split{i} = true := by decide +kernel']
    Path('SplitData.lean').write_text('\n'.join(lines+['end FM06.C13'])+'\n')
    batches=[]
    for g,start in enumerate(range(2,len(edges),120)):
        module=f'Cert13_{g}'
        lines=pre.copy()
        for j in range(start,min(len(edges),start+120),10):
            end=min(len(edges),j+10)
            lines+=[f'def rows{j} : List Row := ['+', '.join(literals[j:end])+']',
                    f'theorem check{j} : walk {edges[j][0]} {edges[end-1][1]} rows{j} = true := by decide +kernel']
            batches.append([j,end,edges[j][0],edges[end-1][1],module])
        Path(module+'.lean').write_text('\n'.join(lines+['end FM06.C13'])+'\n')
    Path('batches.json').write_text(json.dumps(batches,indent=2)+'\n')
if __name__=='__main__':main()
