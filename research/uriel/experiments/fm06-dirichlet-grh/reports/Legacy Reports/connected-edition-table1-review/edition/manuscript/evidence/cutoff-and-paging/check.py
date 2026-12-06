"""Recompute the cutoff and paging results from the bundled evidence. Requires Python 3.11+."""
import argparse
import csv
import hashlib
import json
import math
from collections import Counter
from datetime import datetime
from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING
from functools import lru_cache
from pathlib import Path
from statistics import correlation


@lru_cache(None)
def enclosure(n):
    # Decimal.ln rounds to nearest (ties to even). Its neighbors enclose the true log.
    with localcontext() as ctx:
        ctx.prec = 80
        logn = Decimal(n).ln()
        low, high = logn.next_minus(), logn.next_plus()
        ctx.rounding = ROUND_FLOOR
        lower = 2 * low * low
        ctx.rounding = ROUND_CEILING
        upper = 2 * high * high
    return lower, upper


def above(n, threshold):
    lower, upper = enclosure(n)
    if lower > threshold:
        return True
    if upper < threshold:
        return False
    raise ArithmeticError(f"Inconclusive enclosure at {n} against {threshold}")


def fail_interval(j, a):
    # Floats next to a power of two have different spacings on the two sides.
    with localcontext() as ctx:
        ctx.prec = 100
        prev = Decimal.from_float(math.nextafter(float(j), -math.inf))
        half = (Decimal(j) + prev) / 2
    assert above(a, Decimal(j)) and not above(a - 1, Decimal(j))
    # Find the first input rounded up to j, by exponential bracketing and bisection.
    hi = a
    step = 1
    while hi - step >= 2 and above(hi - step, half):
        step *= 2
    lo = max(1, hi - step)
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if above(mid, half):
            hi = mid
        else:
            lo = mid
    assert above(hi, half)
    if hi > 2:
        assert not above(hi - 1, half)
    return hi, a


def summarize_cutoffs(rows, survey, csv_path):
    failures = []
    boundary = set()
    ranks = []
    high_counts = Counter()
    levels_after_filter = []
    nearest_loggaps = []
    transition_logn = []
    corrected_asymmetry = []
    for row in rows:
        j, a, b = (int(row[k]) for k in ("level", "first_at_or_above", "last_below"))
        assert a == b + 1
        boundary.update((a,b))
        start, stop = fail_interval(j,a)
        if a >= 4:
            levels_after_filter.append(a)
            xa = sum(enclosure(a))/2
            xb = sum(enclosure(b))/2
            u = float((xa-j)/(xa-xb))
            ranks.append((min(u,1-u),j,a if u < 0.5 else b,a,u))
            nearest_loggaps.append(math.log(float(min(xa-j, j-xb))))
            transition_logn.append(math.log(a))
            high_counts[len(str(a))-1] += (start < stop)
        if j & (j-1) == 0:
            corrected_asymmetry.append(j)
        if start < stop:
            failures.append((j,start,stop))
    limit = 2**64
    assert int(enclosure(limit)[0]) == int(enclosure(limit)[1]) == int(rows[-1]["level"])
    assert int(float(enclosure(limit)[0])) == int(enclosure(limit)[0])
    assert all(end <= start for (_,_,end),(_,start,_) in zip(failures,failures[1:]))
    classify=Counter()
    errors=[]
    boundary.update([2, limit])
    assert boundary == set(survey)
    for n in sorted(boundary):
        low,high=enclosure(n)
        assert int(low)==int(high) and float(low)==float(high)
        exact=int(low)
        assert exact == survey[n]
        ideal=int(float(low))-exact
        host=int(2*math.log(n)**2)-exact
        classify[ideal,host]+=1
        if ideal: errors.append(n)
    intervals=[{'j':j,'start':a,'stop':b,'count':b-a} for j,a,b in failures]
    if csv_path:
        with csv_path.open('w',newline='') as f:
            w=csv.DictWriter(f,fieldnames=list(intervals[0]));w.writeheader();w.writerows(intervals)
    error_inputs = set(errors)
    ranks.sort()
    positions=sorted(row[4] for row in ranks)
    D=max(max((i+1)/len(positions)-x,x-i/len(positions)) for i,x in enumerate(positions))
    examples=[96685482341217,8569357659484690477,13372804019132971549]
    return dict(level_rows=len(rows),distinct_transitions=len({int(r['first_at_or_above']) for r in rows}),
                review_rows=len(ranks),review_distinct_locations=len(set(levels_after_filter)),stress_inputs=sum(classify.values()),
                ideal_host_errors={str(k):v for k,v in sorted(classify.items())},ideal_total_stress_errors=len(errors),
                first_ideal_error=errors[0],first_odd_ideal_error=next(n for n in errors if n%2),
                by_decade=dict(sorted(high_counts.items())),affected_levels=len(failures),
                all_integer_failures=sum(x['count'] for x in intervals),all_odd_failures=sum(b//2-a//2 for j,a,b in failures),
                largest_failure_interval=max(intervals,key=lambda x:x['count']),last_boundary_without_ideal_error=max(n for n in levels_after_filter if n-1 not in error_inputs),
                KS_D=D,log_gap_correlation=correlation(nearest_loggaps,transition_logn),smallest_normalized_gap=ranks[0],featured_normalized_ranks={str(n):next((i+1 for i,v in enumerate(ranks) if v[2]==n or v[3]==n),None) for n in examples},
                pow2_levels_checked=corrected_asymmetry)


def summarize_paging(pages,zram,mem):
    assert {x['pid'] for x in pages}=={68634}
    def seconds(x):return datetime.fromisoformat(x['utc']).timestamp()
    def device(x,stat):return sum(v[stat] for k,v in x['io'].items() if k.startswith('zram'))
    def delta(stat):return device(pages[-1],stat)-device(pages[0],stat)
    assert all(device(x,'rbytes')<=device(y,'rbytes') for x,y in zip(pages,pages[1:]))
    assert {x['ticks_per_second'] for x in pages}=={100}
    user,system=[(pages[-1][k]-pages[0][k])/100 for k in ['user_ticks','system_ticks']]
    peaks=max(int(r['worker_swap_bytes']) for r in mem if r['pid']=='68634' and r['worker_swap_bytes'])
    ratios=[]
    for x in zram:
        orig=sum(v['original_bytes'] for v in x['devices'].values())
        stored=sum(v['physical_bytes'] for v in x['devices'].values())
        if orig > 5*(2**30):
            ratios.append((x['utc'],orig,orig/stored))
    early,peak=ratios[0],max(ratios,key=lambda x:x[1])
    return dict(samples=len(pages),wall_hours=(seconds(pages[-1])-seconds(pages[0]))/3600,
                user_s=user,system_s=system,system_fraction=system/(user+system),
                read_gib=delta('rbytes')/2**30,written_gib=delta('wbytes')/2**30,
                read_ops=delta('rios'),fault_delta=pages[-1]['major_faults']-pages[0]['major_faults'],
                sampled_process_swap_gib=peaks/2**30,aggregate_ratio=delta('rbytes')/peaks,
                pre_window_system_fraction=pages[0]['system_ticks']/(pages[0]['system_ticks']+pages[0]['user_ticks']),
                user_seconds_per_wall_second=[(y['user_ticks']-x['user_ticks'])/100/(seconds(y)-seconds(x)) for x,y in zip(pages[::40],pages[40::40])],
                first_compression=early,compression_at_peak_original=peak)


def main():
    if not __debug__:
        raise RuntimeError("Run without Python optimization to enable all boundary checks.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--intervals", type=Path, help="Write the nonempty intervals as a CSV.")
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    paths = {
        "transition_map": here.parent / "transition-map.csv",
        "paging": here / "stock-paging.jsonl",
        "zram": here / "stock-compressed-swap.jsonl",
        "memory": here.parent / "runaway" / "application-memory.csv",
        "lean_boundary_survey": here.parent / "unlimited-survey.stdout",
    }

    def csv_rows(path):
        with path.open(newline="") as stream:
            return list(csv.DictReader(stream))

    def json_rows(path):
        with path.open() as stream:
            return [json.loads(line) for line in stream]

    with paths["lean_boundary_survey"].open(newline="") as stream:
        survey = {int(n): int(floor) for n, precision, floor in csv.reader(stream)}
    with localcontext() as ctx:
        ctx.prec = 70
        cutoffs = summarize_cutoffs(csv_rows(paths["transition_map"]), survey, args.intervals)
    paging = summarize_paging(json_rows(paths["paging"]), json_rows(paths["zram"]), csv_rows(paths["memory"]))
    inputs = {key: hashlib.sha256(path.read_bytes()).hexdigest() for key, path in paths.items()}
    print(json.dumps({"inputs": inputs, "cutoffs": cutoffs, "paging": paging}, indent=2))


if __name__ == "__main__":
    main()
