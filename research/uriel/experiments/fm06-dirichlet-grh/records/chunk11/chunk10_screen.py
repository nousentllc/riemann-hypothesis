"""Count exact divisibility cases for a future chunk 10 Lean proof."""
import argparse
import csv
from collections import defaultdict
import hashlib
import json
from math import prod
from pathlib import Path


def load(readback):
    weights = defaultdict(list)
    rows = defaultdict(list)
    with readback.open() as src:
        for tag, *data in csv.reader(src):
            if tag == 'W':
                x, p, charge = map(int, data)
                weights[x].append((p, charge))
            else:
                i, a, b, x, budget = map(int, data[:5])
                rows[x].append((a, b, budget))
    assert sum(map(len, rows.values())) == 711
    assert prod([2, 3, 5, 7, 11, 13, 17, 19, 23]) > 2**25
    return rows, weights


def screen(rows, weights, limit):
    counts = defaultdict(int)
    candidates = set()
    over_pooled = set()
    over_actual = set()
    for x, blocks in rows.items():
        table = weights[x]
        assert all(c >= d for (_, c), (_, d) in zip(table, table[1:]))
        lo, hi = blocks[0][0], blocks[-1][1]
        budget = min(b[2] for b in blocks)
        def visit(i, used, divisor, accumulated, omissions):
            counts['nodes'] += 1
            remaining = 8-used
            cap = accumulated + sum(c for _, c in table[i:i+remaining])
            if cap < budget:
                counts['budget_leaves'] += 1
                return
            start = lo + (-lo) % divisor
            multiples = range(start, hi, divisor)
            if len(multiples) <= limit or remaining == 0 or i == len(table):
                counts['enumeration_leaves'] += 1
                counts['multiple_visits_before_exclusions'] += len(multiples)
                for q in multiples:
                    if any(q % p == 0 for p in omissions):
                        continue
                    assert q not in candidates
                    candidates.add(q)
                    cost = sum(c for p, c in table if q % p == 0)
                    if cost >= budget:
                        over_pooled.add(q)
                        actual = next(b for a, upper, b in blocks if a <= q < upper)
                        if cost >= actual:
                            over_actual.add(q)
                return
            p, c = table[i]
            visit(i+1, used+1, divisor*p, accumulated+c, omissions)
            visit(i+1, used, divisor, accumulated, omissions+(p,))
        visit(0, 0, 1, 0, ())
    return dict(limit=limit, **counts, candidate_moduli=len(candidates),
                above_family_budget=sorted(over_pooled), at_or_above_row_budget=sorted(over_actual))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('readback', type=Path)
    cli.add_argument('frontier', type=Path)
    cli.add_argument('out', type=Path)
    a = cli.parse_args()
    rows, weights = load(a.readback)
    expected = sorted(e['q'] for e in json.loads(a.frontier.read_text())['exceptions'])
    runs = [screen(rows, weights, n) for n in [1, 4, 16, 64, 256]]
    assert all(v['at_or_above_row_budget'] == expected for v in runs)
    result = dict(scope='Exploratory integer enumeration on the pinned executable readback. The chunk 10 proof is open.',
                  readback_sha256=hashlib.sha256(a.readback.read_bytes()).hexdigest(),
                  exhaustive_survey_sha256=hashlib.sha256(a.frontier.read_bytes()).hexdigest(),
                  distinct_cutoffs=len(rows), runs=runs)
    a.out.write_text(json.dumps(result, indent=2)+'\n')
    for v in runs:
        print(v['limit'], v['nodes'], v['candidate_moduli'], len(v['above_family_budget']), len(v['at_or_above_row_budget']))


if __name__ == '__main__':
    main()
