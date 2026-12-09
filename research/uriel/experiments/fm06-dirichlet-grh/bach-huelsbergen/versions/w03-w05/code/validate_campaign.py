"""Independent positive control and tail reconstruction."""
import csv,json,re,subprocess,tempfile,time
from pathlib import Path
from collections import defaultdict
from sympy import kronecker_symbol,primerange
import statistical_audit as sa
from endpoint_and_wheel_controls import index_check
ROOT=Path(__file__).resolve().parent.parent

def mutation(out):
    b=20000;y=7;src=(ROOT/'code/odd_obstruction64.cpp').read_text()
    src,n=re.subn(r'constexpr std::array<U,31>P=\{[^}]+\};','constexpr std::array<U,4>P={2,3,5,7};',src);assert n==1
    src,n=re.subn(r'p>127\)',r'p>7)',src);assert n==1
    with tempfile.TemporaryDirectory() as td:
        td=Path(td);s=td/'mut.cpp';s.write_text(src);exe=td/'mut'
        subprocess.run(['g++','-O3','-std=c++17','-pthread',str(s),'-o',str(exe)],check=True)
        res=subprocess.run([str(exe),'3',str(b),'2',str(out/'odd-positive-control.csv')],capture_output=True,text=True)
        (out/'odd-positive-control.log').write_text(res.stdout+res.stderr);assert res.returncode==1
    minimal=[int(n) for n in re.findall(r'OBSTRUCTION n=(\d+)',res.stdout)]
    assert minimal and re.search(r'done=19998 .*odd_obstructions=[1-9]',res.stdout)
    pred=set(n for m in minimal for n in range(m,b+1,m))
    actual=set(n for n in range(3,b+1) if max([v for l,v in sa.prime_threshold(n)[1].items() if l!=2],default=0)>y)
    assert pred==actual,(len(pred),len(actual),sorted(pred^actual)[:20])
    return dict(cutoff=y,range=[3,b],candidate_obstruction_moduli=len(minimal),union_of_multiples=len(pred),direct_odd_threshold_obstructions=len(actual),agreement=True)

def reconstruct(path,B):
    obs=defaultdict(list)
    for r in csv.DictReader(path.open()):
        D,m=int(r['signed_D']),int(r['N_y'])
        for n in range(m,B+1,m):
            g=next(int(p) for p in primerange(2,10001) if n%int(p) and kronecker_symbol(D,p)==-1)
            obs[n].append((D,g))
    return obs

def main():
    out=ROOT/'receipts';t=time.monotonic();m=mutation(out);print('positive-control',m,flush=True)
    tail=reconstruct(out/'quadratic-original-tail-candidates.csv',10**9)
    actual={int(r['n']):int(r['G']) for r in csv.DictReader((ROOT/'inputs/parent/high-tail.csv').open())}
    assert len(tail)==190 and {n:max(g for d,g in v) for n,v in tail.items()}==actual
    assert all(len(v)==1 for v in tail.values());print('original tail reproduced',len(tail),flush=True)
    obs=reconstruct(out/'quadratic-1e10-candidates.csv',10**10);rows=[]
    for n,v in sorted(obs.items()):
        g=max(g for d,g in v);r=index_check(n);assert r['G']==g and sa.prime_threshold(n)[0]==g
        rows.append({'n':n,'G':g,'index_before':r['index_before'],'index_at':1,'D_at_127':';'.join(str(d) for d,g in v),'D_final':';'.join(str(d) for d,g in v if g==r['G'])})
    with (out/'extended-quadratic-tail.csv').open('w') as f:w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
    obs11=reconstruct(out/'quadratic-1e11-candidates.csv',10**11)
    obj={'odd_positive_control':m,'original_tail':{'moduli':len(tail),'all_thresholds_match':True,'unique_character_at_97':True},'extended_quadratic_tail':{'cap':10**10,'moduli':len(rows),'all_exact_HNF_checks_match':True,'max_G':max(r['G'] for r in rows),'rows':rows},'quadratic_tail_1e11':{'moduli':len(obs11),'max_quadratic_threshold':max(g for v in obs11.values() for d,g in v)},'seconds':time.monotonic()-t}
    (out/'campaign-controls.json').write_text(json.dumps(obj,indent=2)+'\n');print(json.dumps({k:v for k,v in obj.items() if k!='extended_quadratic_tail'},indent=2))
if __name__=='__main__':main()
