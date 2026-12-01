"""Retain the failed one-anchor bound on the two canonical rows where it loses positivity."""
import argparse
import csv
from fractions import Fraction
import json
from math import isqrt
from pathlib import Path
import sys

def main():
    p=argparse.ArgumentParser()
    p.add_argument('prior',type=Path)
    args=p.parse_args()
    sys.path.insert(0,str(args.prior.resolve()))
    from select_block import constants,logs
    fixed=constants(700)[-1]
    checked=0
    failures=[]
    for row in csv.DictReader(Path('rows.csv').open()):
        x=int(row['x'])
        if x>=2000:continue
        checked+=1
        s=isqrt(x*4**20)
        lower,upper=Fraction(s,2**20),Fraction(s+1,2**20)
        k=(lower+1+logs(x,1024)[0]/2)/(1+Fraction(1,x)-2/upper)
        side,base,slope,pc=constants(x)
        margin=base-slope*logs(int(row['b']),1024)[1]+2*k*(fixed-pc)
        if not side or margin<=0:
            failures.append({'row':int(row['row']),'x':x,'margin':str(margin)})
    assert [r['x'] for r in failures]==[705,709]
    Path('one-anchor-control.json').write_text(json.dumps({'source_anchor':'cesLo 700','small_rows_checked':checked,'failed':failures},indent=2)+'\n')
if __name__=='__main__':main()
