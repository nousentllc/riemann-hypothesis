"""Independently fit continuous straight segments to the two Iowa process traces.

Run in any directory: python3 audit_memory.py. Only the standard library is used.
The input hashes and external fit are checked before results are printed as JSON.
"""
import csv
import hashlib
import json
import math
import statistics
from functools import lru_cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
GIB = 2**30


def read_json(name):
    return json.loads((HERE / name).read_text())


def samples(name, filename):
    with (HERE / filename).open(newline="") as handle:
        raw = list(csv.DictReader(handle))
    if name == "bach_miller":
        raw = [r for r in raw if r["pid"] == "68634"]
        assert all(r["worker"] == "leanchecker" and r["target"] == "three-axiom.ndjson" for r in raw)
        rss, swap, scale = "rss_bytes", "worker_swap_bytes", GIB
    else:
        rss, swap, scale = "rss_gib", "swap_gib", 1
    pairs = []
    for r in raw:
        if r[rss] and r[swap] and r["cpu_seconds"]:
            pairs.append((float(r["cpu_seconds"]), float(r[rss])/scale, float(r[swap])/scale))
    return sorted(pairs), len(raw), max(float(r["cpu_seconds"]) for r in raw if r["cpu_seconds"])


def fit(rows, cap, cpu_floor=4000):
    pts = [(c, rss+swap) for c, rss, swap in rows if c > cpu_floor and rss+swap < cap]
    n = len(pts)

    @lru_cache(None)
    def segment(lo, hi, flat=False):
        # Center the coordinates to avoid cancellation on long plateaus.
        points = pts[lo:hi]
        x = statistics.fmean(t for t, _ in points)
        y = statistics.fmean(v for _, v in points)
        slope = 0 if flat else sum((t-x)*(v-y) for t,v in points)/sum((t-x)**2 for t,_ in points)
        intercept = y-slope*x
        sse = sum(((v-y)-slope*(t-x))**2 for t,v in points)
        return intercept, slope, sse

    best = None
    single = None
    for i in range(3, n-2):
        p, _, s0 = segment(0, i, True)
        a, b, err = segment(i, n)
        if b > 0 and pts[i-1][0] <= (p-a)/b <= pts[i][0]:
            single = min(single or math.inf, s0+err)
        for j in range(i+3, n-2):
            a,b,s1 = segment(i,j)
            d,e,s2 = segment(j,n)
            if not 0 < b < e:
                continue
            t1,t2 = (p-a)/b,(a-d)/(e-b)
            if pts[i-1][0] <= t1 <= pts[i][0] and pts[j-1][0] <= t2 <= pts[j][0]:
                candidate = (s0+s1+s2,p,t1,b,t2,e)
                if best is None or candidate < best:
                    best = candidate
    if best is None or single is None:
        raise ValueError(f"No interior fit for cap {cap}")
    sse,p,t1,b,t2,e = best
    return dict(n=n, plateau=p, ramp_cpu=t1, ramp_mib=b*1024, switch_cpu=t2,
                fast_mib=e*1024, ramp_gain_gib=b*(t2-t1), rms=math.sqrt(sse/n),
                one_knot_rms=math.sqrt(single/n), max_swap_in_fit=max(
                    sw for c,r,sw in rows if c>cpu_floor and r+sw<cap))


def main():
    ref = read_json("reviewer-fit.json")
    out = {"units":"GiB; rates in MiB per cumulative process CPU second","streams":{}}
    for label in ("provider","bach_miller","sutherland"):
        record = ref["inputs"][label]
        filename = Path(record["path"]).name
        assert hashlib.sha256((HERE/filename).read_bytes()).hexdigest() == record["sha256"]
        if label == "sutherland":
            continue
        rows, total, last_cpu = samples(label, filename)
        checks = {str(cap):fit(rows,cap) for cap in (150,175,200)}
        chosen = checks["200"]
        expected = ref["fits"][label]
        for ours, theirs in (("ramp_cpu","ramp_start_cpu_s"),("switch_cpu","switch_cpu_s"),
                             ("ramp_mib","ramp_rate_mib_s"),("fast_mib","fast_rate_mib_s"),
                             ("plateau","plateau_gib"),("rms","rms_gib")):
            assert abs(chosen[ours]-expected[theirs]) < 0.005, (label,ours)
        assert chosen["n"] == expected["n_samples_fit"]
        c,r,s = max(rows, key=lambda row: row[1]+row[2])
        out["streams"][label]=dict(raw_rows=total, paired_rows=len(rows), last_logged_cpu=last_cpu,
            highest_regular_paired=dict(cpu=c,rss=r,swap=s,total=r+s), fits_by_cap=checks)
        if label == "bach_miller":
            late = [(c, r+s) for c,r,s in rows if s > 30]
            late_slope = statistics.linear_regression(*zip(*late)).slope*1024
            assert abs(late_slope-ref["bach_miller_swap_era"]["growth_mib_per_cpu_s"]) < 1e-6
            out["bach_miller_swap_above_30_gib"] = dict(samples=len(late),
                first_cpu=late[0][0], last_cpu=late[-1][0], mib_per_cpu_second=late_slope)
    handoff = read_json("stock-handoff.json")
    peak = (handoff["resident_bytes"]+handoff["swapped_bytes"])/GIB
    out["handoff"] = dict(utc=handoff["utc"],total=peak,peak_rss=handoff["peak_resident_bytes"]/GIB)
    mit = read_json("sutherland-stock.json")["measurements"]
    out["mit"] = dict(delta_peak_kib=mit["default"]["peak_rss_kib"]-mit["tuned"]["peak_rss_kib"],
                      elapsed_ratio=mit["default"]["wall_seconds"]/mit["tuned"]["wall_seconds"],
                      iowa_logical_to_mit_resident=peak/mit["tuned"]["peak_rss_gib"])
    p = out["streams"]["provider"]["fits_by_cap"]["200"]
    out["additional_cpu_to_512_at_unchanged_rate"] = (512-p["plateau"]-p["ramp_gain_gib"])*1024/p["fast_mib"]
    print(json.dumps(out,indent=2,allow_nan=False))


if __name__ == "__main__":
    main()
