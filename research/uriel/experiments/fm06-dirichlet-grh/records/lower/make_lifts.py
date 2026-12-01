"""Construct smooth multipliers for each successive prime-power CRT projection."""
from math import gcd,prod
from pathlib import Path
import json,sys

def build(q,x,small):
    parts=[];rest=q
    for p in small:
        n=1
        while rest%p==0:rest//=p;n*=p
        if n>1:parts.append(n)
    assert rest==1
    allowed=[p for p in small if p<=x and gcd(p,q)==1]
    m=1; stages=[]
    for n in parts:
        units={i for i in range(n) if gcd(i,n)==1}
        words={1:[]};k=1
        while set(words)!=units:
            z=1+k*m;k+=1
            if z%n not in units or z%n in words or gcd(q,z)>1:continue
            w=[];v=z
            for p in allowed:
                while v%p==0:w.append(p);v//=p
                if v==1:break
            if v==1:words[z%n]=w
            if k>2000000:raise ValueError((q,m,n))
        ws=[words[i] for i in sorted(words)]
        stages.append(dict(m=m,n=n,words=ws))
        m*=n
    assert m==q
    return stages

def main():
    sys.path.insert(0,str(Path(sys.argv[1]).resolve()))
    from select_block import PRIMES
    future=len(sys.argv)>2 and sys.argv[2]=='--next'
    namespace='FM06.C10Pilot' if future else 'FM06.C11'
    out=['import UnitLift','namespace '+namespace,'open FM06.Search Ankeny.Checker','set_option maxRecDepth 100000','set_option maxHeartbeats 10000000']
    registry=[]
    entries=(json.loads(Path('chunk10-frontier.json').read_text())['exceptions'] if future
             else json.loads(Path('exceptions.json').read_text()))
    for row in entries:
        q,x=row['q'],row['cutoff' if future else 'x']; stages=row['stages'] if future else build(q,x,PRIMES)
        registry.append(dict(q=q,x=x,stages=stages))
        ps=sorted({p for z in stages for w in z['words'] for p in w})
        out.extend([f'namespace Q{q}',f'def allowed : List Nat := {ps}',f'abbrev gs := gensFor {q} {x} {q}',
            'theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)',
            f'theorem level1 : Covers {q} gs 1 := initial_cover _ _'])
        for z in stages:
            m,n,ws=z['m'],z['n'],z['words']
            out.extend([f'def words{m} : List (List Nat) := {ws}',f'theorem level{m*n} : Covers {q} gs {m*n} :=',
              f'  enlarge (n:={n}) (ws:=words{m}) level{m} ok (by decide) (by decide) (by decide) (by decide +kernel)'])
        out.extend([f'theorem fallback : checkGen {q} {x} = true := check_of_cover (by decide) level{q}',f'#print axioms fallback',f'end Q{q}'])
    out.append('end '+namespace)
    Path('NextLifts.lean' if future else 'Fallback11.lean').write_text('\n'.join(out)+'\n')
    if future:return
    Path('lifts.json').write_text(json.dumps(registry,indent=2)+'\n')
if __name__=='__main__':main()
