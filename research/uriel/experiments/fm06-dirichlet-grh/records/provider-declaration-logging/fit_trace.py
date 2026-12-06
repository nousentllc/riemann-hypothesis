"""Locate transitions in the sampled footprint, then read the associated event markers.

Time is cumulative process CPU, memory is GiB. Minimize residuals for a flat
plateau followed by two increasing straight lines, requiring the lines to
intersect inside their respective split brackets. Failure to find such a fit
is a valid outcome. The fit is descriptive, not a causal model.
"""
import argparse
from bisect import bisect_left
import json
from math import inf, sqrt
from pathlib import Path

from analyze import last_marker, read_samples


def fit(rows, step):
    points = []
    for r in rows:
        if not points or r['cpu'] >= points[-1][0] + step:
            points.append((r['cpu'], r['rss'] + r['swap']))
    if len(points) < 12:
        return None
    x0, y0 = points[0]
    totals = [(0.,) * 5]
    for x,y in points:
        t,v = x-x0,y-y0
        totals.append(tuple(a+b for a,b in zip(totals[-1],(t,v,t*t,t*v,v*v))))

    def segment(i,j,flat=False):
        n=j-i
        st,sv,stt,stv,svv=(a-b for a,b in zip(totals[j],totals[i]))
        cov=stv-st*sv/n
        b=0 if flat else cov/(stt-st*st/n)
        return y0+sv/n-b*(x0+st/n),b,max(0,svv-sv*sv/n-b*cov)

    n=len(points)
    best=one=None
    for i in range(3,n-5):
        p,_,s0=segment(0,i,True)
        a,b,s1=segment(i,n)
        if b>0 and points[i-1][0]<=(p-a)/b<=points[i][0]:
            one=min(one if one is not None else inf,s0+s1)
        for j in range(i+3,n-2):
            a,b,s1=segment(i,j)
            d,e,s2=segment(j,n)
            if not 0<b<e:
                continue
            t1,t2=(p-a)/b,(a-d)/(e-b)
            if points[i-1][0]<=t1<=points[i][0] and points[j-1][0]<=t2<=points[j][0]:
                case=s0+s1+s2,p,t1,b,t2,e
                if best is None or case<best:
                    best=case
    if best is None:
        return None
    sse,p,t1,b,t2,e=best
    return dict(samples=n,spacing_cpu_s=step,plateau_gib=p,ramp_cpu=t1,
                slow_mib_per_cpu_s=1024*b,switch_cpu=t2,fast_mib_per_cpu_s=1024*e,
                rms_gib=sqrt(sse/n),single_change_rms_gib=None if one is None else sqrt(one/n))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('results',type=Path)
    parser.add_argument('--floor',type=float,default=4000)
    args=parser.parse_args()
    records=read_samples(args.results/'samples.csv')
    rows=[r for r in records if r['cpu']>args.floor]
    fits=[]
    with (args.results/'events.ndjson').open('rb') as events:
        for step in (10,20,30):
            curve=fit(rows,step)
            if curve is None:
                fits.append(dict(spacing_cpu_s=step,disposition='no interior fit'))
                continue
            for key in ('ramp_cpu','switch_cpu'):
                i=bisect_left([r['cpu'] for r in records],curve[key])
                left,right=records[i-1],records[i]
                curve[key+'_bracket']=dict(first=left,last=right,
                    first_marker=last_marker(events,left['lo']), last_marker=last_marker(events,right['hi']),
                    unchanged_offset=left['lo']==right['hi'])
            fits.append(curve)
    print(json.dumps(dict(fit_floor_cpu_s=args.floor,fits=fits),indent=2,allow_nan=False))


if __name__=='__main__':
    main()
