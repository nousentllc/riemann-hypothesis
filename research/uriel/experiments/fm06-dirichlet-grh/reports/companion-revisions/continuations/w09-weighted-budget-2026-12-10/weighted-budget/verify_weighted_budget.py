#!/usr/bin/env python3
"""W09 alternative weighted-budget terminal certificate. Standard-library only.
Verifies an exact integer dual upper bound conditional on the archived real cost
and parity lower enclosures, not their transcendental soundness. No sorting
is needed to validate a supplied multiplier. Does not run Lean or replay proofs.
"""
import argparse, csv, hashlib, json, math, re
from pathlib import Path
from fractions import Fraction as Q

S = 10**6
D = S*S
CAP = 31
ARCHIVE_SHA = '93853047e4dfc75e744da9cf8641f8ccd8a079244ce88faf4cf469436f250406'
INPUT_SHA = '874b12a740fbb773b646bf2009d233d8540f62e3b6fcb98647adbc7fbb5ee329'

def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def require(ok, message):
    if not ok: raise ValueError(message)
def floor(x): return x.numerator // x.denominator
def ceil(x): return -floor(-x)
def log_lower(p):
    # For r=min(p,31), r=2^q t, t in [1,2), log 2 >= 2/3,
    # log t >= 2(t-1)/(t+1). Both are first positive atanh terms.
    r=min(p,CAP); q=r.bit_length()-1; a=1<<q
    return Q(2*q,3)+Q(2*(r-a),r+a)
def weight(p): return floor(S*log_lower(p))
def primes_to(y):
    flags=bytearray(b'\x01')*(y+1); flags[:2]=b'\x00\x00'
    for p in range(2,math.isqrt(y)+1):
        if flags[p]: flags[p*p:y+1:p]=b'\x00'*((y-p*p)//p+1)
    return [p for p in range(2,y+1) if flags[p]]
def choose_multiplier(costs,U):
    # Exploratory discovery only; the verification below trusts no optimizer.
    remaining=U
    for c,w in sorted(costs,key=lambda a:Q(a[0],a[1]),reverse=True):
        if remaining<=w: return round(Q(c,w))
        remaining-=w
    return 0

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('bundle',type=Path,help='Extracted, verified v0.4.0 archive root')
    ap.add_argument('--output',type=Path,required=True)
    ap.add_argument('--fixed',type=Path,help='Verify supplied multiplier receipt without optimizing')
    args=ap.parse_args(); b=args.bundle.resolve()
    inp=b/'numerical/evidence/middle-exact-inputs.csv'
    require(sha(inp)==INPUT_SHA,'wrong exact input table')
    accepted=b/'accepted-inputs/w09/evidence/middle-exact-inputs.csv'
    require(sha(accepted)==INPUT_SHA,'accepted input mismatch')
    interface=b/'accepted-inputs/w09/evidence/accepted-c5ae/interfaces/W09GlobalEnvelope.lean'
    fields={int(i):(lo,hi,int(y)) for i,lo,hi,y in re.findall(r'cell(\d+) : ∀ n : ℕ, ([0-9.]+)≤Real\.log \(n:ℝ\) → Real\.log \(n:ℝ\)≤([0-9.]+) → ¬ generationFails n (\d+)',interface.read_text())}
    table=list(csv.DictReader(inp.open())); require(len(table)==12 and len(fields)==12,'cell count')
    fixed=json.loads(args.fixed.read_text()) if args.fixed else None
    weights=[{'prime':p,'weight_num':weight(p),'exact_lower':str(log_lower(p))} for p in primes_to(CAP)]
    require(len(weights)==11 and all(x['weight_num']>0 for x in weights),'weight table')
    results=[]; count=0
    for row in table:
        i=int(row['cell']); p=b/f'numerical/directed-integer-certificate/cell-{i:02d}.json'
        d=json.loads(p.read_text()); y=int(row['floor_x']); upper=Q(row['L1']); U=ceil(S*upper)
        require(fields[i]==(row['L0'],row['L1'],y),'literal Lean field mismatch')
        require(d['cell']==i and d['natural_cutoff']==y and d['scale']==D and all(d[t]==row[t] for t in ('L0','L1','a')),'frozen cell mismatch')
        require([x['prime'] for x in d['costs']]==primes_to(y),'incomplete or duplicate prime list')
        costs=[(int(x['cost_upper_num']),weight(x['prime'])) for x in d['costs']]
        require(all(c>=0 and w>0 for c,w in costs),'invalid cost or lower weight')
        # If log(m) <= L1 and each p in J divides m, sum log(p) <= log(m).
        # Then sum weight(p) <= S*L1 <= U, assuming the elementary log lemma.
        # For ANY lambda >= 0, c <= lambda*w + max(0,c-lambda*w).
        # Exact scaled dual: A=lambda*U+sum(max(0,c-lambda*w)).
        if fixed:
            f=fixed['cells'][i-1]; require(f['cell']==i and f['input_sha256']==sha(p),'wrong certificate pin'); L=f['lambda_num']
        else: L=choose_multiplier(costs,U)
        require(isinstance(L,int) and L>=0,'negative multiplier')
        excess=sum(max(0,c-L*w) for c,w in costs); A=L*U+excess
        require([m['parity'] for m in d['margins']]==[0,1],'parity ordering')
        lhs=[int(m['lhs_lower_num']) for m in d['margins']]
        gaps=[v-A for v in lhs]; require(min(gaps)>0,f'cell {i}: nonpositive gap')
        count+=len(costs)
        record={'cell':i,'cutoff':y,'prime_count':len(costs),'input_sha256':sha(p),'lambda_num':L,'budget_upper_num':U,'excess_num':excess,'weighted_upper_num':A,'even_lhs_lower_num':lhs[0],'odd_lhs_lower_num':lhs[1],'even_margin_num':gaps[0],'odd_margin_num':gaps[1],'original_cardinality_upper_num':d['threshold_sum_num']}
        if fixed: require(record==f,f'cell {i}: receipt mismatch')
        results.append(record)
    require(count==2728,'cost row count')
    out={'status':'PASS_EXACT_TERMINAL_ARITHMETIC','source_archive_sha256':ARCHIVE_SHA,'input_sha256':INPUT_SHA,'interface_sha256':sha(interface),'cost_scale':D,'weight_scale':S,'multiplier_scale':S,'prime_weight_cap':CAP,'weight_table':weights,'prime_cost_rows':count,'cells':results,'min_even_margin_num':min(r['even_margin_num'] for r in results),'min_odd_margin_num':min(r['odd_margin_num'] for r in results),'scope':'Alternative deterministic weighted log-budget certificate using existing v0.4 real enclosures; conditional on their soundness and the stated elementary log bound. No analytic proof or Lean acceptance asserted.'}
    if fixed: require(out==fixed,'full receipt mismatch')
    args.output.write_text(json.dumps(out,indent=2)+'\n')
    print('PASS: 12 cells, 24 positive margins,',count,'cost rows; min even',out['min_even_margin_num']/D,'min odd',out['min_odd_margin_num']/D)

if __name__=='__main__': main()
