"""Cross-check seed words by running a separate work-list traversal on every local modulus."""
import argparse
from collections import deque
import json
from math import gcd, prod
from pathlib import Path
import sys


def reachable(modulus, residues):
    marked={1}
    queue=deque([1])
    while queue:
        x=queue.popleft()
        for seed in residues:
            y=(x*seed)%modulus
            if y not in marked:
                marked.add(y)
                queue.append(y)
    return marked


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('uniform',type=Path)
    cli.add_argument('chunks',type=int,nargs='+')
    a=cli.parse_args()
    sys.path.insert(0,str(a.uniform.resolve()))
    from select_block import PRIMES
    prime_set=set(PRIMES)
    results={}
    for c in a.chunks:
        records=json.loads(Path(f'seeds{c}.json').read_text())
        stages=0; seeds=0; all_units=0
        for row in records:
            q,x=row['q'],row['x']
            m=1
            for st in row['stages']:
                n=st['n']
                assert gcd(m,n)==1 and st['m']==m
                products=[]
                for w in st['words']:
                    assert all(p in prime_set and p<=x and gcd(p,q)==1 for p in w)
                    p=prod(w)
                    assert p%m==1%m and gcd(p,q)==1
                    products.append(p%n)
                want={i for i in range(n) if gcd(i,n)==1}
                assert reachable(n,products)==want,(q,m,n)
                m*=n;stages+=1;seeds+=len(products);all_units+=len(want)
            assert m==q
        results[str(c)]=dict(moduli=len(records),stages=stages,seed_words=seeds,one_word_per_unit=all_units)
        print(c,len(records),stages,seeds,all_units,flush=True)
    Path('seed-crosscheck.json').write_text(json.dumps(results,indent=2)+'\n')


if __name__=='__main__':
    main()
