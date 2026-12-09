#!/usr/bin/env python3
import json,re,sys
from pathlib import Path
from sympy import factorint
P=Path(sys.argv[1]);OLD=Path(sys.argv[2]);rows=(P/'harmonic-factorization.csv').read_text().splitlines();assert (P/'harmonic-factorization.status').read_text().strip()=='0'
for r in rows:
 a,x,*f=r.split(',');got={int(k):int(v) for k,v in (z.split(':') for z in f)};assert got==factorint(int(x)),(r,got)
parse=lambda s:{(int(n),int(l)) for n,l in re.findall(r'OBSTRUCTION n=(\d+) ell=(\d+)',s)}
new=parse((P/'harmonic-positive.log').read_text());old=parse(OLD.read_text());assert new==old,(len(new),len(old),new^old);covered={n for m,l in new for n in range(m,20001,m)};assert len(covered)==1378
obj={'factorization_controls':len(rows),'anchor_moduli':len({x.split(',')[0] for x in rows}),'all_match_sympy':True,'positive_control_cutoff':7,'minimal_candidate_hits':len(new),'induced_failure_moduli':len(covered),'identical_parent_positive_control':True};(P/'harmonic-controls.json').write_text(json.dumps(obj,indent=2)+'\n');print(obj)
