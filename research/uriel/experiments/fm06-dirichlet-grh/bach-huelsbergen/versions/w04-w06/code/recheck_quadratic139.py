#!/usr/bin/env python3
"""Independent exact endpoint checks; the input list must come from the full quadratic wheel search."""
import csv,json,math,time,sys
from pathlib import Path
from sympy import kronecker_symbol,primerange
from endpoint_and_wheel_controls import index_check,isfund
from statistical_audit import prime_threshold
p=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/'receipts'
start=time.monotonic();B=10**11;Y=139;out=[];ns=set()
rows=list(csv.DictReader((p/'quadratic-1e11-candidates.csv').open()));assert len(rows)==144
for r in rows:
 D=int(r['signed_D']);assert isfund(D)
 N=abs(D)*math.prod(int(q) for q in primerange(2,Y+1) if kronecker_symbol(D,q)==-1)
 if N<=B:out.append({'D':D,'N139':N});ns.update(range(N,B+1,N))
assert len(out)==9 and len(ns)==11
fresh=list(csv.DictReader((p/'quadratic-1e11-y139-candidates.csv').open()));assert {(int(x['signed_D']),int(x['N_y'])) for x in fresh}=={(x['D'],x['N139']) for x in out}
results=[]
for n in sorted(ns):
 a=index_check(n);g,_,_=prime_threshold(n);assert g==a['G'] and g>Y;results.append(a);print(n,g,a['index_before'],flush=True)
(p/'quadratic139-exact-endpoints.json').write_text(json.dumps({'bound':B,'cutoff':Y,'source_characters':len(rows),'survivors':out,'distinct_moduli':len(ns),'endpoint_checks':results,'seconds':time.monotonic()-start},indent=2)+'\n')
