"""Cross-check the two exact endpoints, precision failures and full exact-mode decision bits."""
from collections import Counter
from fractions import Fraction
from math import isqrt
import importlib.util

from compare import ADAPTER
from check_export import WORK, LEAN_BIN, OUT, measure, digest, record


def main():
    spec=importlib.util.spec_from_file_location("fm06_adapter", ADAPTER)
    adapter=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(adapter)
    measure("cutoff-comparison",[LEAN_BIN/"lean","-j1","--run","CompareCutoff.lean"])
    logfile=OUT/"cutoff-comparison.stdout"
    floors={}
    results={}
    reasons=Counter()
    for line in logfile.read_text().splitlines():
        kind,*fields=line.split(",")
        if kind=="floor":
            ns,ks,ms,ln,ld,un,ud,value=fields
            n,k,m=map(int,(ns,ks,ms))
            if (n,m) in floors or k!=n.bit_length()-1:raise ValueError(line)
            le,ue=Fraction(int(ln),int(ld)),Fraction(int(un),int(ud))
            lo,hi=adapter.log_interval(n,m)
            fl,fu=(2*lo*lo).__floor__(),(2*hi*hi).__floor__()
            expected=str(fl) if fl==fu else "none"
            if (lo,hi,expected)!=(le,ue,value):raise ValueError(line)
            floors[n,m]=value
        elif kind=="adapter":
            ns,value=fields
            n=int(ns)
            outcome=adapter.miller(n)
            independent=n>=2 and all(n%d!=0 for d in range(2,isqrt(n)+1))
            if n in results or value!=str(independent).lower() or outcome["accept"]!=independent:
                raise ValueError(line)
            results[n]=independent
            reasons[outcome["reason"]]+=1
        else:raise ValueError(line)
    boundary=[1246274,1834358,3795237,4053633]
    floor_n=[2,3,4,5,7,8,9,15,16,17,31,32,33,127,128,129,255,256,257,561,2047,*boundary,2**127-1]
    if set(floors)!={(n,m) for n in floor_n for m in [1,8,16]}:raise ValueError("Floor coverage")
    if set(results)!=set(range(513))|{561,1105,1729,2047,3277,4033,65537,*boundary,3215031751}:raise ValueError("Application coverage")
    for n in boundary:
        if floors[n,8]!="none" or floors[n,16]=="none":raise ValueError("Boundary precision control")
        try:adapter.exact_bach_cutoff(n,max_terms=8)
        except ArithmeticError:pass
        else:raise ValueError("Expected explicit precision failure")
    record("cutoff-comparison-summary",dict(adapter_sha256=digest(ADAPTER),output_sha256=digest(logfile),
        rational_intervals=len(floors),rational_endpoints=2*len(floors),unresolved_one_step=sum(v=="none" for v in floors.values()),
        precision_controls=[dict(n=n,terms_failed=8,terms_accepted=16,cutoff=int(floors[n,16])) for n in boundary],
        complete_inputs=len(results),primes=sum(results.values()),python_reasons=dict(reasons),mismatches=0))


if __name__=="__main__":
    main()
