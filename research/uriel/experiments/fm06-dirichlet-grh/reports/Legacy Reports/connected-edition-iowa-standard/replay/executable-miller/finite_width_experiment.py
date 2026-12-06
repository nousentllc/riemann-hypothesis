"""Locate the exact integer bit-exponent thresholds, without constructing astronomical inputs."""
import hashlib
import importlib.util
import json
from fractions import Fraction
from math import isqrt
from pathlib import Path
from time import monotonic

from compare import ADAPTER
from check_export import digest

DIR=Path(__file__).resolve().parent
def rational_hash(x):
    raw=(hex(x.numerator)+"/"+hex(x.denominator)).encode("ascii")
    return hashlib.sha256(raw).hexdigest()

def run():
    spec=importlib.util.spec_from_file_location("adapter",ADAPTER)
    adapter=importlib.util.module_from_spec(spec); spec.loader.exec_module(adapter)
    begin=monotonic()
    rows=[]
    for m in (1,8,16,32,64,128,256,512,1024):
        lower=sum((Fraction(2,(2*j+1)*3**(2*j+1)) for j in range(m)),Fraction())
        error=Fraction(3,4*(2*m+1)*9**m)
        width=2*((lower+error)**2-lower**2)
        k=isqrt((width.denominator-1)//width.numerator)+1
        if not (k-1)**2*width<1<=k*k*width:raise ValueError(m)
        # n=2 has exponent one and t=0. Its actual Python endpoints give ln(2) alone.
        if adapter.log_interval(2,m)!=(lower,lower+error):raise ValueError("Adapter endpoints differ")
        rows.append(dict(terms=m,coefficient_sha256=rational_hash(width),scale_exponent=k,
                         exponent_digits=len(str(k)),previous_width_lt_one=True,width_ge_one=True))
    if max(x["scale_exponent"] for x in rows)>33*3**1024:raise ValueError("Uniform bound")
    cases=[]
    k8=next(x['scale_exponent'] for x in rows if x['terms']==8)
    for k in (6,1000,k8-1,k8,k8+1):
        for extra in (0,1):
            n=(1<<k)+extra
            lo,hi=adapter.log_interval(n,8)
            left,right=(2*lo*lo).__floor__(),(2*hi*hi).__floor__()
            width=2*(hi**2-lo**2)
            if k>=k8 and (width<1 or left==right):raise ValueError("Width control")
            try:
                candidate=adapter.exact_bach_cutoff(n,max_terms=8)[0]
            except ArithmeticError:candidate=None
            if candidate!=(left if left==right else None):raise ValueError("Explicit cap behavior")
            cases.append(dict(n_expression=f"2^{k}+{extra}",k=k,lower_floor=left,upper_floor=right,
                              width_ge_one=width>=1,returned=candidate))
    dest=DIR/"finite-width-results.json"
    dest.write_text(json.dumps(dict(encoding="SHA-256 of ASCII hex numerator, slash, hex denominator",
        adapter_sha256=digest(ADAPTER),elapsed_seconds=monotonic()-begin,thresholds=rows,cases=cases,
        convenient_sufficient_exponent=33*3**1024),indent=2)+"\n")
if __name__=="__main__":run()
