"""Independently check every modulus against the observed row and cutoff budgets."""
import argparse
from array import array
from pathlib import Path
import json


def replay(chunk):
    inputs=json.loads(Path(f'survey{chunk}.json').read_text())
    hits=[]
    pooled=[]
    maxima=[]
    count=0
    for fam in inputs:
        a,b=fam['a'],fam['b']
        cost=array('Q',[0])*(b-a)
        for p,charge in fam['weights']:
            for offset in range((-a)%p,b-a,p):
                cost[offset]+=charge
        found=[]
        for row in fam['rows']:
            start,end,cap=row['a'],row['b'],row['budget']
            greatest=0
            for offset in range(start-a,end-a):
                score=cost[offset]
                greatest=max(greatest,score)
                if score>fam['budget']:
                    found.append(a+offset)
                if score>=cap:
                    hits.append([row['i'],a+offset,score,cap])
            maxima.append([row['i'],greatest])
            count+=end-start
        assert sorted(found)==sorted({v['q'] for v in fam['hits']})
        pooled.extend([fam['x'],q] for q in found)
    assert count==inputs[-1]['b']-inputs[0]['a']
    expected=sorted({(h['row'],h['q'],h['cost'],h['row_budget']) for fam in inputs for h in fam['hits']
                     if h['cost']>=h['row_budget']})
    assert list(map(tuple,hits))==expected
    record=dict(chunk=chunk,coverage=count,original_blocks=len(maxima),row_exceptions=hits,
                pooled_exceptions=pooled,row_maxima=maxima)
    Path(f'exhaustive{chunk}.json').write_text(json.dumps(record,separators=(',',':'))+'\n')
    print(chunk,count,len(maxima),len(pooled),len(hits),flush=True)


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('chunks',type=int,nargs='+')
    for c in cli.parse_args().chunks:
        replay(c)


if __name__=='__main__':
    main()
