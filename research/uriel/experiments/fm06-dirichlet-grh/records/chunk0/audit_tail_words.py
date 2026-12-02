"""Enumerate the local unit groups in the final tranche as a numerical control."""

import argparse
from collections import deque
from hashlib import sha256
import json
from math import gcd, isqrt, prod
from pathlib import Path


def is_prime(value):
    return value >= 2 and all(value % d for d in range(2, isqrt(value) + 1))


def is_prime_power(value):
    if value < 2:
        return False
    prime = next((d for d in range(2, isqrt(value) + 1) if value % d == 0), value)
    while value % prime == 0:
        value //= prime
    return value == 1


def generated(modulus, residues):
    seen = {1}
    waiting = deque(seen)
    while waiting:
        rez = waiting.popleft()
        for g in residues:
            neighbor = rez * g % modulus
            if neighbor not in seen:
                seen.add(neighbor)
                waiting.append(neighbor)
    return seen


def audit(witness_path):
    blob = witness_path.read_bytes()
    witnesses = json.loads(blob)
    stage_count = 0
    largest = None
    for witness in witnesses:
        q, cut = witness["q"], witness["x"]
        prefix = 1
        for stage in witness["stages"]:
            m, n, words = stage["m"], stage["n"], stage["words"]
            assert m == prefix and gcd(m, n) == 1 and is_prime_power(n)
            assert all(is_prime(g) and g <= cut and g < q and gcd(g, q) == 1
                       for word in words for g in word)
            values = [prod(word) for word in words]
            assert all((value - 1) % m == 0 for value in values)
            full = {r for r in range(n) if gcd(r, n) == 1}
            assert generated(n, [value % n for value in values]) == full, (q, m, n)
            if largest is None or n > largest["n"]:
                largest = dict(q=q, n=n, method=stage["method"], unit_count=len(full),
                               size_with_all_words_removed=len(generated(n, [])))
            stage_count += 1
            prefix *= n
        assert prefix == q
    assert largest["size_with_all_words_removed"] < largest["unit_count"]
    return dict(witness_sha256=sha256(blob).hexdigest(), modulus_count=len(witnesses),
                stages_with_full_local_generation=stage_count, largest_stage_negative_control=largest)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("witnesses", type=Path)
    print(json.dumps(audit(cli.parse_args().witnesses), indent=2))
