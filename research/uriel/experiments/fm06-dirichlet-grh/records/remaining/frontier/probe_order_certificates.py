"""Measure smaller subgroup certificates on the existing local prime-power seed data."""
import argparse
from collections import Counter
from functools import cache
from math import gcd, prod
import json
from pathlib import Path


@cache
def prime_divisors(n):
    divisors = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            divisors.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        divisors.append(n)
    return tuple(divisors)


def screen(stage):
    n = stage["n"]
    pp, = prime_divisors(n)
    order = n-n//pp
    words = stage["words"]
    residues = [prod(w) % n for w in words]
    assert all(gcd(r,n)==1 for r in residues)
    if pp == 2 and n >= 8:
        half = order//2
        checks = 0
        for i,r in enumerate(residues):
            checks += 1
            if pow(r,half//2,n)==1:
                continue
            checks += 1
            if pow(r,half,n)!=1:
                continue
            for j,s in enumerate(residues):
                if s%8 not in (1,r%8):
                    return "even_index_two", checks, (i,j)
        return "open", checks, ()
    used = []
    checks = 0
    for p in prime_divisors(order):
        for i,r in enumerate(residues):
            checks += 1
            if pow(r,order//p,n)!=1:
                used.append(i)
                break
        else:
            return "open", checks, tuple(used)
    return "order_divisors", checks, tuple(used)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("seed_directory",type=Path)
    p.add_argument("output",type=Path)
    args = p.parse_args()
    results = {}
    for chunk in range(1,8):
        rows = json.loads((args.seed_directory/f"seeds{chunk}.json").read_text())
        counts = Counter()
        controls = []
        for row in rows:
            for stage in row["stages"]:
                q,n,m=row["q"],stage["n"],stage["m"]
                assert n>1 and q%n==0 and gcd(n,m)==1
                assert all(gcd(prod(w),q)==1 and prod(w)%m==1%m for w in stage["words"])
                method,checks,words=screen(stage)
                counts[method] += 1
                counts["pow_mod_calls"] += checks
                pp, = prime_divisors(n)
                counts["unit_count_times_seed_count"] += (n-n//pp) * len(stage["words"])
                counts["max_prime_power"] = max(n, counts["max_prime_power"])
                if method=="open" or n==529:
                    controls.append(dict(q=q,m=m,n=n,method=method,pow_mod_calls=checks,word_indices=words))
        assert sum(counts[k] for k in ("even_index_two","order_divisors","open"))==sum(len(r["stages"]) for r in rows)
        results[str(chunk)] = {"counts":dict(sorted(counts.items())),"controls":controls}
    args.output.write_text(json.dumps(results,indent=2)+"\n")
    for k,row in results.items():
        print(k,row["counts"],flush=True)


if __name__=="__main__":
    main()
