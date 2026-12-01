"""Generate candidate exact arithmetic and the canonical block partition for upstream chunk 12."""
import csv
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from render import literal
from select_block import PRIMES, logs, constants


def source(name, lines):
    Path(name+'.lean').write_text('\n'.join(lines)+'\n')


def preamble(imports, name):
    return [*(f'import {m}' for m in imports),f'namespace {name}','open LLS.Check W03Uniform W03Analytic',
            'set_option maxRecDepth 100000','set_option maxHeartbeats 12000000',
            'set_option exponentiation.threshold 100000']


def prime_data(cap):
    primes=[p for p in PRIMES if p<=cap]
    ns='W03Uniform.Tables'
    s=preamble(['FastLogs'],ns)
    es=', '.join(f'({p},{literal(logs(p,1024)[0])})' for p in primes)
    s.extend([f'def primes : List Nat := {primes}',f'def entries : List (Nat × Rat) := [{es}]',
        f'theorem primes_eq : primesL.filter (· ≤ {cap}) = primes := by',
        f'  rw [primes_bounded {cap} (by decide)]','  decide +kernel'])
    for p in primes:
        k=(p**1024).bit_length()-1;r=literal(logs(p,1024)[0])
        s.extend([f'theorem l{p} : logLo {p} MP = {r} :=',
                  f'  certified_log {p} {k} {r} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)'])
    tail='rfl'
    for p in reversed(primes):tail=f'certified_entry l{p} ({tail})'
    s.extend(['theorem entries_eq : logEntries primes = entries :=',f'  {tail}',f'end {ns}'])
    source('FastPrimeTable',s)


def cesaro(x,cap):
    ns=f'W03Uniform.C{x}'
    s=preamble(['FastPrimeTable'],ns)
    s.append('open W03Uniform.Tables')
    vals=[F(0)]*(x+1)
    for p in PRIMES:
        if p>x:break
        n=p
        while n<=x:
            vals[n]=logs(p,1024)[0]*(F(1,n)-F(1,x))
            n*=p
    def part(i,n):
        name=f's_{i}_{n}';val=literal(sum(vals[i:i+n],F(0)))
        start=f'theorem {name} : terms {x} entries {i} {n} = {val} := by'
        if n<=32:s.extend([start,'  decide +kernel'])
        else:
            k=n//2;u,v=part(i,k),part(i+k,n-k)
            s.extend([start,f'  rw [terms_split {x} entries {i} {k} {n-k}, {u}, {v}]','  decide +kernel'])
        return name
    root=part(0,x+1)
    pc=literal(sum(vals,F(0)))
    s.extend([f'theorem cesaro : cesLo {x} = {pc} := by',
              f'  rw [ces_terms_cap {x} {cap} (by decide), primes_eq, entries_eq]',f'  exact {root}',f'end {ns}'])
    source(f'Ces{x}',s)


def rows12():
    rows=[]
    with Path('chunk-scan.log').open() as f:
        for raw in csv.reader(f):
            i,a,b,x=map(int,raw[:4])
            conditions,intercept,slope,_=constants(x)
            verdict=conditions and intercept-slope*logs(b,1024)[1]>0
            assert i==len(rows) and a==(rows[-1][2] if rows else 2**26)
            assert b==min(2**27,a+max(1,a>>10)) and x==int(2*logs(a,1024)[0]**2)
            assert raw[4]=='true' and verdict==(raw[5]=='true')
            rows.append((i,a,b,x,verdict))
    assert len(rows)==711 and rows[-1][2]==2**27
    return rows


def main():
    rows=rows12()
    xs=sorted({x for _,_,_,x,ok in rows if ok})
    cap=max(xs)
    prime_data(cap)
    for x in xs:cesaro(x,cap)


if __name__=='__main__':
    main()
