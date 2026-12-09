"""Independent full cyclic-lattice HNF checks; brute fundamental-discriminant pilot.
All intervals in the pilot are inclusive. Main search is performed by quadratic_conductor.cpp.
"""
import csv,json,math,sys,time
from pathlib import Path
from sympy import factorint,primitive_root,primerange,Matrix,kronecker_symbol
from sympy.matrices.normalforms import hermite_normal_form
from sympy.ntheory.residue_ntheory import discrete_log
import statistical_audit as sa

def index_check(n,bound=600):
    f=sa.factor(n); coords=[]
    for p,e in f.items():
        m=p**e
        if p==2:
            if e>=2:coords.append((2,m,-1,'sign'))
            if e>=3:coords.append((2**(e-2),m,5,'five'))
        else:
            o=(p-1)*p**(e-1);g=int(primitive_root(m));assert pow(g,o,m)==1 and all(pow(g,o//l,m)!=1 for l in sa.factor(o));coords.append((o,m,g,'odd'))
    mat=Matrix.diag(*[x[0] for x in coords]);previous=math.prod(x[0] for x in coords)
    for p in primerange(2,bound+1):
        p=int(p)
        if n%p==0:continue
        vals=[]
        for o,m,g,t in coords:
            sg=int(p%4==3);a=(-p if sg else p)%m if t=='five' else p%m
            if t=='sign':vals.append(sg);continue
            j=int(discrete_log(m,a,g));assert pow(g,j,m)==a;vals.append(j)
        mat=hermite_normal_form(mat.row_join(Matrix(vals)));idx=abs(int(mat.det()))
        if idx==1:return dict(n=n,G=p,index_before=previous,index_at=idx,factors=f,quadratic_characters=sa.char_witness(n,p,f))
        previous=idx
    raise RuntimeError(('not generated',n))

def isfund(D):
    if D in (0,1):return False
    if D%4==1:d=D
    elif D%4==0 and (D//4)%4 in (2,3):d=D//4
    else:return False
    return all(e==1 for e in factorint(abs(d)).values())

def pilot(B,y):
    ans={}
    for D in range(-B,B+1):
        if not isfund(D):continue
        cost=abs(D)
        for p in primerange(2,y+1):
            if kronecker_symbol(D,p)==-1:cost*=int(p)
            if cost>B:break
        if cost<=B:ans[D]=cost
    return ans

def main(outdir):
    out=Path(outdir);start=time.monotonic();got=pilot(20000,19)
    rows=list(csv.DictReader((out/'quadratic-pilot-candidates.csv').open()));expected={int(r['signed_D']):int(r['N_y']) for r in rows};assert got==expected,(len(got),len(expected),got.keys()^expected.keys())
    qs=list(csv.DictReader((out/'quadratic-1e11-candidates.csv').open()));mins=list(csv.DictReader((out/'quadratic-1e11-minima.csv').open()));ns=set(int(r['N_y']) for r in qs if int(r['N_y'])<=10**10);ns|={int(r['min_obstruction']) for r in mins if r['min_obstruction']!='none'}
    ans=[]
    for n in sorted(ns):
        r=index_check(n);g,t,_=sa.prime_threshold(n);assert r['G']==g;ans.append(r);print(n,g,r['index_before'],r['quadratic_characters'],flush=True)
    # Cross-check complete conductor lists from 1e10 and 1e11 at common cap.
    small=list(csv.DictReader((out/'quadratic-1e10-candidates.csv').open()));assert {int(r['signed_D']):int(r['N_y']) for r in small}=={int(r['signed_D']):int(r['N_y']) for r in qs if int(r['N_y'])<=10**10}
    # Recompute all large survivors by independent exact Kronecker symbol and fundamental test.
    for r in qs:
        D=int(r['signed_D']);assert isfund(D);n=abs(D)*math.prod(int(p) for p in primerange(2,128) if kronecker_symbol(D,p)==-1);assert n==int(r['N_y']);assert n<=10**11
        hit=next(int(p) for p in primerange(131,10001) if kronecker_symbol(D,p)==-1);assert hit==int(r['next_nonresidue'])
    rec={'brute_pilot':{'B':20000,'y':19,'fundamental_survivors':len(got),'identical_sets':True},'cross_cap_consistency':True,'all_1e11_survivors_rechecked':len(qs),'point_checks':ans,'seconds':time.monotonic()-start}
    (out/'endpoint-controls.json').write_text(json.dumps(rec,indent=2)+'\n')
if __name__=='__main__':main(sys.argv[1])
