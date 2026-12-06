"""Check two examples of lifting witnesses for an index-two subgroup. Python standard library."""
from fractions import Fraction
from math import gcd, isqrt
import json


def log_enclosure(t, terms=16):
    """Enclose log((1+t)/(1-t)) with exact rationals for 0 <= t <= 1/3."""
    if not 0 <= t <= Fraction(1, 3):
        raise ValueError("Series argument outside the stated range")
    partial = 2 * sum(t ** (2*j + 1) / (2*j + 1) for j in range(terms))
    tail = 2 * t ** (2*terms + 1) / ((2*terms + 1) * (1 - t*t))
    return partial, partial + tail


def cutoff(n):
    k = n.bit_length() - 1
    a, b = log_enclosure(Fraction(1, 3))
    c, d = log_enclosure(Fraction(n - 2**k, n + 2**k))
    low, high = 2 * (k*a + c)**2, 2 * (k*b + d)**2
    if int(low) != int(high):
        raise ArithmeticError("Could not separate the cutoff from an integer")
    return int(low)


def check(p, q):
    for prime in (p, q):
        if prime < 3 or any(prime % d == 0 for d in range(2, isqrt(prime) + 1)):
            raise ValueError("Distinct odd primes required")
    if p == q:
        raise ValueError("Distinct odd primes required")
    n = p*q
    bound = cutoff(n)
    squares = {m: {k*k % m for k in range(1, m)} for m in (p, q)}
    least_nr = {m: next(k for k in range(1, m) if k not in squares[m]) for m in (p, q)}

    def symbol(x, prime):
        s = 0 if x % prime == 0 else (1 if x % prime in squares[prime] else -1)
        if pow(x, (prime-1)//2, prime) != s % prime:
            raise ArithmeticError("Euler criterion disagrees with square enumeration")
        return s

    product = {x: symbol(x, p)*symbol(x, q) for x in range(1, bound+1)}
    witnesses = [x for x in product if product[x] == -1]
    preserving = {m: [x for x in witnesses if x % m == least_nr[m]] for m in (p, q)}
    first_outside = next(x for x in product if product[x] != 1)
    return dict(modulus=n, primes=[p, q], cutoff=bound, least_local_nonresidues=least_nr,
                first_outside=first_outside, factor=gcd(n, first_outside),
                first_unit_outside=min(witnesses), witnesses_fixing_either_local_nonresidue=preserving,
                all_bounded_inputs_with_a_fixed_local_nonresidue={
                    m: list(range(least_nr[m], bound+1, m)) for m in (p, q)})


def main():
    a, b = check(7,17), check(37,32507)
    expected = [(45,7,11,{7:[38],17:[37]}), (392,37,41,{37:[],32507:[]})]
    for item, criterion in zip([a,b], expected):
        values = (item["cutoff"], item["first_outside"], item["first_unit_outside"],
                  item["witnesses_fixing_either_local_nonresidue"])
        if values != criterion:
            raise ValueError("Reproduced values differ")
    print(json.dumps([a,b],indent=2))


if __name__ == "__main__":
    main()
