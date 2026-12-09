"""Audit closed coverage and generate strict-record table and report inputs.
The 10^9 predecessor is an independently checked input, not rerun here.
"""
import csv,json,math
from pathlib import Path
import mpmath as mp
from sympy import prime
R=Path(__file__).resolve().parent.parent;P=R/'receipts'

def rows(p):return list(csv.DictReader(p.open()))
def coverage(name,start,end):
    assert (P/(name+'.status')).read_text().strip()=='0'
    d=sorted(rows(P/(name+'.csv')),key=lambda r:int(r['first']))
    nxt=start;tot={k:0 for k in ['shape_excluded','incompatible','tested','odd_obstructions','ell_tests']}
    for r in d:
        a,b=int(r['first']),int(r['last']);assert a==nxt and b>=a;nxt=b+1
        assert sum(int(r[k]) for k in list(tot)[:4])==b-a+1
        for k in tot:tot[k]+=int(r[k])
    assert nxt==end+1 and tot['odd_obstructions']==0
    return dict(first=start,last=end,moduli=end-start+1,blocks=len(d),**tot)

def main():
    a=coverage('odd-extension',10**9+1,3356929784)
    b=coverage('odd64-extension',3356929785,10**10)
    totals={k:a[k]+b[k] for k in ['moduli','blocks','shape_excluded','incompatible','tested','odd_obstructions','ell_tests']}
    assert totals['moduli']==9*10**9
    for name in ['campaign-controls','endpoint-controls','quadratic-1e10','quadratic-original-tail','statistical']:
        assert (P/(name+'.status')).read_text().strip()=='0',name
    # The baseline summary has exact counts and zero failures; preserve it in the package.
    old=rows(R/'inputs/source/source-verified-replacement-table.csv')
    old=[(int(r['n']),int(r['G'])) for r in old];assert len(old)==19 and old[-1]==(313114620,127)
    tail=rows(P/'extended-quadratic-tail.csv');m=127;extension=[]
    for r in tail:
        n,g=int(r['n']),int(r['G']);assert int(r['index_at'])==1 and int(r['index_before'])==2
        if g>m:extension.append((n,g));m=g
    assert extension==[(2710139064,131),(3356929784,139)] and len(tail)==14
    assert rows(P/'quadratic-1e10-minima.csv')[-1]['min_obstruction']=='none'
    mp.mp.dps=100
    allr=[]
    for n,g in old+extension:
        a1=mp.mpf(g)*mp.log(2)/(mp.log(n)*mp.log(mp.log(n)));ap=mp.mpf(g)/int(prime(n.bit_length()-1))
        allr.append(dict(n=n,G=g,a_n_6dp=f'{float(a1):.6f}',a_prime_n_6dp=f'{float(ap):.6f}',source='predecessor' if n<=10**9 else 'W04'))
    with (P/'records-through-1e10.csv').open('w') as f:w=csv.DictWriter(f,fieldnames=list(allr[0]));w.writeheader();w.writerows(allr)
    obj=dict(domain=[3,10**10],strict_record_count=len(allr),new_records=[dict(n=n,G=g) for n,g in extension],maximum=139,quad_characters_at_127=9,moduli_G_gt127=len(tail),odd_runs=[a,b],odd_totals=totals,scope='All-order computational record certification, not full threshold enumeration or a Lean theorem. Relies on source-verified predecessor through 10^9.')
    (P/'record-extension-summary.json').write_text(json.dumps(obj,indent=2)+'\n')
    (R/'extension-abstract.tex').write_text('We certify exactly 21 strict records through $10^{10}$, with two new record locations $2{,}710{,}139{,}064$ and $3{,}356{,}929{,}784$ at thresholds 131 and 139. The quadratic search reaches $10^{11}$, while all-order certification stops at $10^{10}$.')
    fmt=lambda n:f'{n:,}'
    lines=[r'\begin{center}\small\begin{tabular}{lrrr}\toprule',r'Run & Shape excluded & Order incompatible & Rank tested\\\midrule']
    for name,o in [('32-bit',a),('64-bit',b),('Combined',totals)]:lines.append(f'{name} & {fmt(o["shape_excluded"])} & {fmt(o["incompatible"])} & {fmt(o["tested"])}'+r'\\')
    lines += [r'\bottomrule\end{tabular}\end{center}',f'The two successful runs cover exactly {fmt(totals["moduli"])} consecutive moduli, from $10^9+1$ through $10^{{10}}$, with {fmt(totals["ell_tests"])} order tests and zero failures. Their block receipts were sorted, checked for gaps and overlaps, and independently summed. The predecessor gives $G(n)\\le127$ through $10^9$. Hence no odd-order minimal obstruction at cutoff 127 occurs anywhere in $3\\le n\\le10^{{10}}$. By the inverse identity every modulus in that domain having $G>127$ must arise from the nine quadratic candidates. All fourteen distinct multiples have been evaluated exactly. The two new record endpoints are therefore global strict records in the stated domain, not merely local discriminant examples.',r'\begin{center}\begin{tabular}{rrr}\toprule',r'Record modulus & $G(n)$ & Preceding index\\\midrule',r'313,114,620&127&2\\',r'2,710,139,064&131&2\\',r'3,356,929,784&139&2\\\bottomrule\end{tabular}\end{center}',r'The complete strict-record count through $10^{10}$ is 21, and the maximum is 139. The last value is also attained at $5{,}526{,}454{,}902$ and $6{,}713{,}859{,}568$; these are not strict records. The complete 21-row list and ancillary normalizations are supplied as CSV. The larger quadratic frontier does not exclude higher-order obstructions above $10^{10}$.']
    (R/'extension-results.tex').write_text('\n'.join(lines)+'\n');print(json.dumps(obj,indent=2))
if __name__=='__main__':main()
