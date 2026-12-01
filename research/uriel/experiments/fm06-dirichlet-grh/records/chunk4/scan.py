"""Find compact prospective divisor certificates against the pinned executable's budgets."""
import argparse
from collections import defaultdict
import csv
from functools import cache
import json
from pathlib import Path
import sys

RANGES = {
    1:(2**17, 2**18), 2:(2**18, 2**19), 3:(2**19, 2**20), 4:(2**20, 2**21),
    5:(2**21, 3*2**20), 6:(3*2**20, 2**22), 7:(2**22, 6*2**20),
    8:(6*2**20, 2**23), 9:(2**23, 2**24), 10:(2**24, 2**25),
}


def read(chunk, logs):
    """Parse all rows and weights and independently check the original endpoints."""
    weights = {}
    rows = defaultdict(list)
    lo, hi = RANGES[chunk]
    start = lo
    n = 0
    with Path(f'Observe{chunk}.log').open() as f:
        for tag, *parts in csv.reader(f):
            if tag == 'W':
                x, p, charge = map(int, parts)
                weights.setdefault(x, []).append((p, charge))
                continue
            assert tag == 'R'
            i, a, b, x, budget = map(int, parts[:5])
            assert (i, a, b) == (n, start, min(hi, start+max(1, start>>10)))
            assert int(2*logs(a,1024)[0]**2)==x and parts[5]=='true'
            rows[x].append(dict(i=i, a=a, b=b, x=x, budget=budget, uniform=parts[6]=='true'))
            n += 1
            start = b
    assert start == hi
    for entries in weights.values():
        assert all(c>=d for (_,c),(_,d) in zip(entries,entries[1:]))
    return rows, weights


def shortlist(table, a, b, budget, cardinal):
    nodes = 0
    candidates = []
    @cache
    def capacity(i,k):
        t=table[i+k][1] if i+k<len(table) else 0
        return k*t+sum(max(0,c-t) for _,c in table[i:])

    def visit(i,k,d,acc):
        nonlocal nodes
        nodes+=1
        if acc+capacity(i,k)<=budget:
            return
        first=(a+d-1)//d
        last=(b-1)//d
        if last-first<1 or not k or i==len(table):
            candidates.extend(d*z for z in range(first,last+1))
            return
        p,c=table[i]
        visit(i+1,k-1,d*p,acc+c)
        visit(i+1,k,d,acc)
    visit(0,cardinal,1,0)
    return candidates,nodes,len(candidates)


def factors(q):
    out=[]
    for p in range(2,q+1):
        if p*p>q:
            break
        powers=1
        while q%p==0:
            powers*=p
            q//=p
        if powers>1:
            out.append(powers)
    if q>1:
        out.append(q)
    return out


def survey(chunk, logs, envelope):
    rows,table=read(chunk, logs)
    fams=[]
    for x,rs in rows.items():
        a,b=rs[0]['a'],rs[-1]['b']
        _,c,s=envelope(x)
        assert all(r['budget']==int((c-s*logs(r['b'],1024)[1])*2**32) for r in rs)
        budget=min(r['budget'] for r in rs)-1
        cardinal=8
        ws=table[x]
        cand,nodes,visits=shortlist(ws,a,b,budget,cardinal)
        hits=[]
        for q in cand:
            score=sum(w for p,w in ws if q%p==0)
            if score<=budget:
                continue
            r=next(e for e in rs if e['a']<=q<e['b'])
            hits.append(dict(q=q,x=x,row=r['i'],cost=score,row_budget=r['budget'],
                             factors=factors(q)))
        fams.append(dict(x=x,a=a,b=b,budget=budget,rows=rs,weights=ws,
                         candidates=len(set(cand)),visits=visits,nodes=nodes,hits=hits))
    f=Path(f'survey{chunk}.json')
    f.write_text(json.dumps(fams,separators=(',',':'))+'\n')
    hits=list({z['q']:z for y in fams for z in y['hits']}.values())
    print(chunk,len(fams),sum(len(y['rows']) for y in fams),sum(y['candidates'] for y in fams),
          len(hits),sum(z['cost']>=z['row_budget'] for z in hits),
          max((max(z['factors']) for z in hits),default=1),flush=True)


def main():
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('uniform',type=Path)
    args.add_argument('chunks',type=int,nargs='+')
    a=args.parse_args()
    sys.path.insert(0,str(a.uniform.resolve()))
    from select_block import logs
    from audit_envelope import envelope
    for chunk in a.chunks:
        survey(chunk,logs,envelope)


if __name__=='__main__':
    main()
