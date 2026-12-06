"""Relate observed memory changes to the declaration events on this provider run."""
import argparse
import bisect
import csv
import json
from pathlib import Path
from statistics import median

GIB = 2**30


def read_samples(path):
    with path.open() as handle:
        return [dict(cpu=float(r['cpu_s']), utc=r['utc'], wall=float(r['monotonic_s']),
                     rss=int(r['rss_bytes'])/GIB, swap=int(r['swap_bytes'])/GIB,
                     lo=int(r['log_before']), hi=int(r['log_after']))
                for r in csv.DictReader(handle)]


def last_marker(events, offset):
    if not offset:
        return None
    size = min(offset, 2048)
    while True:
        events.seek(offset-size)
        block=events.read(size)
        lines=block.splitlines(keepends=True)
        if offset != size:
            lines=lines[1:]
        complete=[s for s in lines if s.endswith(b'\n')]
        if complete:
            return json.loads(complete[-1])
        if size==offset:
            return None
        size=min(offset, size*2)


def describe_window(rows, i, j, events):
    a, b=rows[i],rows[j]
    start=last_marker(events, a['lo'])
    end=last_marker(events,b['hi'])
    seconds=b['cpu']-a['cpu']
    gain=b['rss']-a['rss']
    return dict(first=a,last=b,cpu_delta=seconds,rss_delta_gib=gain,
                rate_mib_per_cpu_s=gain*1024/seconds if seconds>0 else None,
                first_event=start,last_event=end,same_flushed_offset=(a['lo']==b['hi']))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('results', type=Path)
    args=parser.parse_args()
    rows=read_samples(args.results/'samples.csv')
    clock=[r['cpu'] for r in rows]
    events=(args.results/'events.ndjson').open('rb')
    end=events.seek(0,2)
    rows=[r for r in rows if r['hi']<=end]
    clock=clock[:len(rows)]
    if not rows:
        raise ValueError('No paired observations yet')
    # Consecutive samples with an identical observed byte count establish a
    # call bracket independently of the logger and sampler clock origins.
    longest=[]
    begin=0
    for i in range(1,len(rows)+1):
        if i==len(rows) or rows[i]['hi']!=rows[begin]['lo']:
            if i-begin>=2 and rows[begin]['hi']==rows[begin]['lo']:
                gain=rows[i-1]['rss']-rows[begin]['rss']
                if gain>0.25:
                    longest.append((gain,begin,i-1))
            begin=i
    top=[describe_window(rows,i,j,events) for _,i,j in sorted(longest,reverse=True)[:8]]
    v=dict(samples=len(rows),first=rows[0],last=rows[-1],max_rss_gib=max(r['rss'] for r in rows),
           max_swap_gib=max(r['swap'] for r in rows),last_marker=last_marker(events,rows[-1]['hi']),
           largest_rss_gains_at_unchanged_offset=top)
    # Show a coarse trajectory, including parse, without assuming that the
    # historical CPU-time landmarks transfer to the N2D or to this binary.
    v['cpu_bins']=[]
    start=int(clock[0]//120)*120
    for bound in range(start,int(clock[-1])+1,120):
        a,b=bisect.bisect_left(clock,bound),bisect.bisect_left(clock,bound+120)
        if b>a:
            v['cpu_bins'].append(dict(cpu_bin_start=bound,median_rss_gib=median(r['rss'] for r in rows[a:b]),
                                      first_offset=rows[a]['lo'],last_offset=rows[b-1]['hi']))
    print(json.dumps(v,indent=2,allow_nan=False))


if __name__=='__main__':
    main()
