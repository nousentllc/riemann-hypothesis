"""Measure the next native field and locate its first uniform-budget obstruction."""
import csv
import json
from pathlib import Path
from select_block import logs, constants

def main():
    a=2**27
    end=2**100
    failing=[]
    count=0
    with Path('scout13.csv').open('w',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(['index','a','b','x','side_conditions','uniform_margin_num','uniform_margin_den'])
        while a<end:
            b=min(end,a+max(1,a>>4))
            lo,hi=logs(a,1024)[0],logs(b,1024)[1]
            x=int(2*lo*lo)
            side,base,slope,_=constants(x)
            margin=base-slope*hi
            out.writerow([count,a,b,x,side,margin.numerator,margin.denominator])
            if not (side and margin>0):
                failing.append(count)
            count+=1
            a=b
    # Bisect the first scheduled block using exact integer endpoints and the pinned precision.
    a=2**27
    b=a+(a>>4)
    x=int(2*logs(a,1024)[0]**2)
    side,base,slope,_=constants(x)
    assert side and slope>0
    passes=lambda j: base-slope*logs(j,1024)[1]>0
    l,r=a,b
    assert passes(l) and not passes(r)
    while l+1<r:
        m=(l+r)//2
        if passes(m):
            l=m
        else:
            r=m
    assert passes(l) and not passes(l+1)
    x2=int(2*logs(l,1024)[0]**2)
    side2,b2,s2,_=constants(x2)
    result={'scheduled_blocks':count,'failing_indices':failing,'other_blocks_uniform':count-len(failing),
            'first_block':[a,b],'last_passing_integer_endpoint_from_first_anchor':l,
            'first_failing_endpoint':l+1,'two_piece_second_interval_passes':bool(side2 and b2-s2*logs(b,1024)[1]>0)}
    observations=list(csv.reader(Path('Observe13.log').open())) if Path('Observe13.log').exists() else None
    if observations is not None:
        expected=list(csv.DictReader(Path('scout13.csv').open()))
        assert len(observations)==len(expected)+3
        for r,obs in zip(expected,observations):
            assert obs==[r['a'],r['b'],r['x'],r['side_conditions'].lower(),
                         str(int(r['uniform_margin_num'])>0).lower()]
        assert observations[-3:]==[['split',str(a),str(l),str(x),'true','true'],
            ['split',str(a),str(l+1),str(x),'true','false'],
            ['split',str(l),str(b),str(x2),'true','true']]
        result['matched_upstream_observations']=len(observations)
    Path('scout13.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result)
if __name__=='__main__':
    main()
