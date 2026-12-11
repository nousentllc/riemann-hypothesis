"""Independent exhaustive controls for the published fixed-modulus null formulas."""
from fractions import Fraction as Q
from itertools import product
from math import comb, gcd, prod
import json


def group_rank(n):
    a = n
    exponent2 = 0
    while a % 2 == 0:
        a //= 2
        exponent2 += 1
    r = int(exponent2 >= 2) + int(exponent2 >= 3)
    p = 3
    while p*p <= a:
        if a % p == 0:
            r += 1
            while a % p == 0:
                a //= p
        p += 2
    return r + int(a > 1)


def main():
    for n in range(3,2001):
        units = [x for x in range(1,n) if gcd(x,n)==1]
        squares = {u*u % n for u in units}
        assert len(units) == len(squares) * (1 << group_rank(n))
    cases = []
    for r in range(5):
        for k in range(5):
            trials = (1<<r)**k
            full = first = pairs = 0
            for images in product(range(1<<r), repeat=k):
                surviving = sum(all((u & x).bit_count()%2==0 for x in images)
                                for u in range(1,1<<r))
                full += surviving == 0
                first += surviving
                pairs += comb(surviving,2)
            probability = prod((1-Q(1,2**(k-i))) for i in range(r)) if k>=r else 0
            assert Q(full,trials) == probability
            assert Q(first,trials) == Q((1<<r)-1, 1<<k)
            assert Q(pairs,trials) == Q(comb((1<<r)-1,2), 1<<(2*k))
            cases.append({'r':r,'k':k,'trials':trials,'full_count':full,
                          'sum_survivors':first, 'sum_unordered_pairs':pairs})
    print(json.dumps({'status':'PASS','unit_rank_moduli':[3,2000],
                      'matrix_configurations':sum(x['trials'] for x in cases),
                      'cases':cases},indent=2))


if __name__ == '__main__':
    main()
