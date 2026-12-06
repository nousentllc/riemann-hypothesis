"""Validate event ordering independently of the samples and summarize group durations."""
from collections import Counter
import heapq
import json
from pathlib import Path


def verify(path):
    counts=Counter()
    longest=[]
    active=None
    last_time=0
    start_time=None
    offset=0
    with path.open('rb') as reader:
        for n,line in enumerate(reader,1):
            event=json.loads(line)
            phase=event['phase']
            clock=event['monotonic_ms']
            assert clock>=last_time,(n,'nonmonotonic event')
            if start_time is None:
                assert phase=='parse-start'
                start_time=clock
            counts[phase]+=1
            if phase=='enter':
                assert active is None and counts['parse-end']==1,(n,'unexpected enter')
                active=dict(monotonic_ms=clock, offset=offset,names=event['names'])
            elif phase=='leave':
                assert active and event['names']==active['names'],(n,'unmatched leave')
                duration=clock-active['monotonic_ms']
                # Sequence number breaks ties without ordering dictionaries.
                item=(duration,n,active['names'],active['monotonic_ms'],clock)
                if len(longest)<6:
                    heapq.heappush(longest,item)
                elif item>longest[0]:
                    heapq.heapreplace(longest,item)
                active=None
            else:
                assert active is None,(n,'unexpected phase during call')
            last_time=clock
            offset+=len(line)
    return dict(events=sum(counts.values()),counts=counts,bytes=offset,
                first_monotonic_ms=start_time,last_monotonic_ms=last_time,
                pending_entry=active,
                longest_completed=[dict(duration_ms=x[0],end_event_number=x[1],names=x[2],
                                        start_monotonic_ms=x[3],end_monotonic_ms=x[4])
                                   for x in sorted(longest,reverse=True)])


if __name__=='__main__':
    import sys
    print(json.dumps(verify(Path(sys.argv[1])),indent=2,allow_nan=False))
