"""Identify record-aligned intervals; every unmatched byte is retained literally."""
import argparse
import bisect
import collections
from pathlib import Path


def records(path):
    with path.open() as handle:
        for line in handle:
            key, row, offset = line.split()
            yield key, int(row), int(offset)


def make_plan(base, target, target_bytes):
    candidates = collections.defaultdict(list)
    for key, row, offset in records(base):
        candidates[key].append((row, offset))
    previous = (0, 0, 0, 0)
    plan = []
    for key, row, offset in records(target):
        if offset >= target_bytes:
            break
        matches = candidates.get(key, [])
        if not matches:
            continue
        pr, po, br, bo = previous
        if row <= pr:
            continue
        expected = br + row - pr
        index = bisect.bisect_left(matches, (expected, -1))
        matched = matches[index] if index < len(matches) and matches[index][0] == expected else None
        if matched is None:
            if len(matches) != 1:
                continue
            matched = matches[0]
        base_row, base_offset = matched
        if offset > po:
            if base_row == expected:
                plan.append(('P', po, offset, bo, base_offset))
            else:
                plan.append(('L', po, offset, 0, 0))
        previous = row, offset, base_row, base_offset
    if previous[1] < target_bytes:
        plan.append(('L', previous[1], target_bytes, 0, 0))
    if not plan:
        raise ValueError('Empty input')
    merged = [plan[0]]
    for kind, start, end, left, right in plan[1:]:
        old, lo, hi, a, b = merged[-1]
        if start != hi:
            raise ValueError('Uncovered byte range')
        if kind == old and (kind == 'L' or left == b):
            merged[-1] = old, lo, end, a, right
        else:
            merged.append((kind, start, end, left, right))
    return merged


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('base', type=Path)
    parser.add_argument('target', type=Path)
    parser.add_argument('bytes', type=int)
    parser.add_argument('out', type=Path)
    args = parser.parse_args()
    plan = make_plan(args.base, args.target, args.bytes)
    args.out.write_text(''.join(' '.join(map(str, row))+'\n' for row in plan))
    literal = sum(hi-lo for kind,lo,hi,_,_ in plan if kind == 'L')
    print(f'{len(plan)} intervals; {literal:,} literal bytes of {args.bytes:,}')


if __name__ == '__main__':
    main()
