"""Check both sides of each printed threshold by integral Smith normal form."""
import csv
import math
from pathlib import Path
from sympy import Matrix, ZZ, discrete_log, factorint, primerange, primitive_root
from sympy.matrices.normalforms import smith_normal_form

def coordinates(n, primes):
    orders=[]
    rows=[]
    for p,k in factorint(n).items():
        m=p**k
        if p==2:
            if k==1:
                continue
            signs=[int(a%4==3) for a in primes]
            orders.append(2)
            rows.append(signs)
            if k>=3:
                orders.append(2**(k-2))
                rows.append([int(discrete_log(m,(-a if sign else a)%m,5)) for a,sign in zip(primes,signs)])
        else:
            orders.append((p-1)*(m//p))
            g=primitive_root(m)
            rows.append([int(discrete_log(m,a%m,g)) for a in primes])
    return Matrix.diag(*orders),Matrix(rows)

def index(diagonal,columns):
    s=smith_normal_form(diagonal.row_join(columns),domain=ZZ)
    return abs(math.prod(int(s[i,i]) for i in range(diagonal.rows)))

def main():
    folder=Path(__file__).resolve().parent
    with (folder/'printed.csv').open() as src, (folder/'printed-check.csv').open('w',newline='') as out:
        w=csv.writer(out)
        w.writerow(['n','G_printed','index_of_subgroup_before','index_of_subgroup_including','matches'])
        for r in csv.DictReader(src):
            n,g=int(r['n']),int(r['G_printed'])
            primes=[int(p) for p in primerange(2,g+1) if n%p]
            assert primes[-1]==g
            diag,cols=coordinates(n,primes)
            before=index(diag,cols[:,:-1])
            after=index(diag,cols)
            w.writerow([n,g,before,after,before>1 and after==1])
            print(n,g,before,after)

if __name__=='__main__':
    main()
