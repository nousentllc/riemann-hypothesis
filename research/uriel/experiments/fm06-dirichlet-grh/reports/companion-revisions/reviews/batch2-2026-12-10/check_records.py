"""Compare independent exact record output with the archived prefix; prove bound margins by rational enclosures."""
from fractions import Fraction as F
from pathlib import Path
import csv, json, sys
records, expected = map(Path, sys.argv[1:3])
a=list(csv.DictReader(records.open())); b=[r for r in csv.DictReader(expected.open()) if int(r['n'])<=10000]; assert a==b
# log(q)=2 sum t^(2j+1)/(2j+1), t=(q-1)/(q+1). For q in [1,2], t<=1/3.
def bracket(q,N=24):
 t=(q-1)/(q+1);s=2*sum((t**(2*j+1)/F(2*j+1) for j in range(N)),F(0));return s,s+2*t**(2*N+1)/(F(2*N+1)*(1-t*t))
def logn(n):
 k=n.bit_length()-1;l,u=bracket(F(2));a,b=bracket(F(n,2**k));return k*l+a,k*u+b
lo3,hi3=logn(3);checks=[]
assert a[0]=={'n':'3','G':'2'}
for r in a[1:]:
 n,g=int(r['n']),int(r['G']);l,u=logn(n)
 margin=2*l*l-g*hi3*hi3;assert margin>0;checks.append(dict(n=n,G=g,positive_rational_margin_lower=float(margin)))
print(json.dumps({'record_count':len(a),'archive_prefix_equal':True,'strict_record_endpoint_checks':checks,'scope':'All n=3..10000 checked by direct group closure. Monotonicity of bound and the record plateaux transfer strict bounds to every n>3 in this domain. This is ordinary exact arithmetic, not Lean certification.'},indent=2))
