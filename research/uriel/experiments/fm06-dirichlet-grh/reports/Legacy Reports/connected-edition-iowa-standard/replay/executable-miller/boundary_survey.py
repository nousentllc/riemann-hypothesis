"""Certify each floor jump through 2^64 with adjacent exact rational evaluations in Python and Lean."""
import csv
from decimal import Decimal, localcontext
from functools import lru_cache
import importlib.util
from math import log
from time import monotonic

from check_export import WORK, OUT, LEAN_BIN, measure, digest, record
from compare import ADAPTER


def main():
    started=monotonic()
    spec=importlib.util.spec_from_file_location("adapter",ADAPTER)
    a=importlib.util.module_from_spec(spec); spec.loader.exec_module(a)
    @lru_cache(maxsize=None)
    def certified(n):
        v,proof=a.exact_bach_cutoff(n)
        return v,proof["terms"]
    stop=1<<64
    top=certified(stop)[0]
    rows=[]
    endpoints={2,stop}
    with localcontext() as ctx:
        ctx.prec=100
        for j in range(1,top+1):
            # This approximate inverse only seeds a search. Both adjacent integer inputs must
            # subsequently satisfy independently computed, rationally certified inequalities.
            n=max(2,int((Decimal(j)/2).sqrt().exp()))
            while certified(n)[0]<j:n+=1
            while n>2 and certified(n-1)[0]>=j:n-=1
            if n>stop or n<=2:raise ValueError((j,n))
            l,lm=certified(n-1);r,rm=certified(n)
            if not l<j<=r:raise ValueError((j,l,r))
            endpoints.update([n-1,n])
            rows.append((j,n-1,l,lm,n,r,rm))
    sorted_n=sorted(endpoints)
    inputs=WORK/"transition-inputs.txt"
    inputs.write_text("".join(f"{n}\n" for n in sorted_n))
    csvout=OUT/"transition-map.csv"
    with csvout.open("w",newline="") as f:
        w=csv.writer(f,lineterminator="\n")
        w.writerow(["level","last_below","floor_below","terms_below","first_at_or_above","floor_above","terms_above"])
        w.writerows(rows)
    measure("boundary-reference",[LEAN_BIN/"lean","-j1","--run","BoundaryReplay.lean","boundaries"])
    expected=[f"{n},{certified(n)[1]},{certified(n)[0]}" for n in sorted_n]
    raw=OUT/"boundary-reference.stdout"
    if raw.read_text().splitlines()!=expected:raise ValueError("Lean did not reproduce every cutoff and precision")
    diffs=[]
    for n in sorted_n:
        floor,terms=certified(n)
        floating=int(2*log(n)**2)
        if floating!=floor:diffs.append([n,floor,floating])
    both={sign:sum((v[2]>v[1]) if sign=="higher" else (v[2]<v[1]) for v in diffs) for sign in ["higher","lower"]}
    if any(abs(v[2]-v[1])!=1 for v in diffs):raise ValueError("Unexpected floating-point difference")
    record("boundary-summary",dict(first_modulus=2,last_modulus=stop,integer_levels=top,
        distinct_transitions=len({r[4] for r in rows}),distinct_inputs=len(sorted_n),mismatches=0,
        map_sha256=digest(csvout),lean_rows_sha256=digest(raw),input_sha256=digest(inputs),
        adapter_sha256=digest(ADAPTER),elapsed_seconds=monotonic()-started,
        terms_histogram={str(m):sum(certified(n)[1]==m for n in sorted_n) for m in sorted({certified(n)[1] for n in sorted_n})},
        floating_counterfactual_counts=both,first_lower=next((v for v in diffs if v[2]<v[1]),None),
        first_odd_lower=next((v for v in diffs if v[0]%2 and v[2]<v[1]),None),
        first_higher=next((v for v in diffs if v[2]>v[1]),None),
        scope="Each positive integer floor level attained or crossed through the stated endpoint; adjacent bracketing inputs; no enumeration of the interiors."))

if __name__=="__main__":main()
