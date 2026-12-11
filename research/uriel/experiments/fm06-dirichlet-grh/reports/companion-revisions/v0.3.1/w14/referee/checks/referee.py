"""Independent arithmetic and timing audit. Call with FROZEN_W14 DIRECT_GRAPH_CSV.
Requires Python 3 and SymPy. Never writes to the frozen source.
"""
import csv
import hashlib
import itertools
import json
import math
import statistics
import sys
from collections import Counter
from decimal import Decimal
from fractions import Fraction as F
from pathlib import Path

import sympy
from sympy import Matrix, diag, discrete_log, divisors, factorint, kronecker_symbol, primerange, primitive_root
from sympy.matrices.normalforms import hermite_normal_form


def read(path):
    with open(path) as stream:
        return list(csv.DictReader(stream))


def local_cyclic_coordinates(n):
    """The CRT chart for full cyclic unit factors; no prime-order rank test."""
    moduli, orders, coordinates = [], [], []
    for p, e in factorint(n).items():
        q = p**e
        if p == 2:
            if e == 1:
                continue
            moduli.append(q)
            orders.append(2)
            coordinates.append(lambda a: int(a % 4 == 3))
            if e >= 3:
                moduli.append(q)
                orders.append(2**(e-2))
                coordinates.append(lambda a, q=q: int(discrete_log(q, (-a if a%4==3 else a) % q, 5)))
        else:
            g = int(primitive_root(q))
            m = (p-1)*p**(e-1)
            # Verify the CRT chart generator has full order.
            assert pow(g, m, q)==1 and all(pow(g,m//ell,q)!=1 for ell in factorint(m))
            moduli.append(q)
            orders.append(m)
            def local(a, q=q, g=g):
                j = int(discrete_log(q,a%q,g))
                assert pow(g,j,q)==a%q
                return j
            coordinates.append(local)
    return orders, lambda a: tuple(func(a) for func in coordinates)


def pointwise(records):
    rows=[]
    for n,g in records:
        orders, coords=local_cyclic_coordinates(n)
        basis=diag(*orders)
        for p in primerange(2,g):
            if n%p:
                basis=hermite_normal_form(basis.row_join(Matrix(coords(p))))
        before=int(abs(basis.det()))
        after=int(abs(hermite_normal_form(basis.row_join(Matrix(coords(g)))).det()))
        assert n%g and before>1 and after==1
        rows.append({'n':n,'G':g,'index_before':before,'index_at':after})
    return rows


def character_costs(data, cap=300, cuts=(2,3,5,7,13,19)):
    """Enumerate all homomorphisms to each F_l, test primitive by all proper divisor kernels."""
    predicted={y:set() for y in cuts}
    primitive=Counter()
    counts=Counter()
    wheel_count=0
    router_branches=Counter()
    for n in range(3,cap+1):
        orders,coord=local_cyclic_coordinates(n)
        units=[a for a in range(1,n) if math.gcd(a,n)==1]
        coords={a:coord(a) for a in units}
        for ell in factorint(len(units)):
            choices=[range(ell) if order%ell==0 else (0,) for order in orders]
            prim=0
            for coeff in itertools.product(*choices):
                if not any(coeff):
                    continue
                values={a:sum(c*x for c,x in zip(coeff,v))%ell for a,v in coords.items()}
                # A character comes from d exactly when it is trivial on the reduction kernel.
                if any(all(values[a]==0 for a in units if (a-1)%d==0) for d in divisors(n) if d<n):
                    continue
                prim+=1
                for y in cuts:
                    c=n*math.prod(p for p in primerange(2,y+1) if n%p and values[p%n]!=0)
                    predicted[y].update(range(c,cap+1,c))
                    if ell>2:
                        cost_factors=factorint(c)
                        sq=[p for p,e in cost_factors.items() if e>=2]
                        assert all(e<=2 for e in cost_factors.values())
                        assert not sq or sq==[ell]
                        large=[p for p in cost_factors if p>y and p!=ell] if sq else [p for p in cost_factors if p>y]
                        if sq:
                            assert not any((p-1)%ell for p in large)
                            branch="single_square"
                        elif large:
                            assert math.gcd(*(p-1 for p in large))%ell==0
                            branch="squarefree_large"
                        else:
                            assert any((p-1)%ell==0 for p in cost_factors)
                            branch="squarefree_small"
                        router_branches[branch]+=1
            if ell>2:
                wild=0
                tame=0
                valid=True
                for p,e in factorint(n).items():
                    if p==ell and e==2:
                        wild=1
                    elif p!=ell and e==1 and (p-1)%ell==0:
                        tame+=1
                    else:
                        valid=False
                expected=(ell-1)**(wild+tame) if valid else 0
                assert prim==expected
                counts['odd_conductor_order_pairs']+=1
            if prim:
                primitive[ell]+=prim
        # Verify the prefix whenever its prime set is a subset of p<=y.
        for D in (-n,n):
            d=D//4 if D%4==0 else D
            if not ((D%4==1 or (D%4==0 and d%4 in (2,3))) and all(e==1 for e in factorint(abs(d)).values())):
                continue
            for y in cuts:
                signs={p:int(kronecker_symbol(D,p)) for p in primerange(2,y+1)}
                prefix=math.prod(p for p in (2,3,5,7) if p<=y and signs[p]==-1)
                full=math.prod(p for p in signs if signs[p]==-1)
                assert full%prefix==0
                wheel_count+=1
    testing={}
    for y in cuts:
        actual={n for n in range(3,cap+1) if int(data[n]['G'])>y}
        assert actual==predicted[y]
        testing[y]=len(actual)
    d=-3
    c=abs(d)*2
    kp=math.prod(p for p in (2,5) if kronecker_symbol(d,p)==-1)
    assert c==6 and abs(d)*kp==30
    return {'ambient_range':[3,cap],'cutoffs':list(cuts),'failed_generation_moduli':testing,
            'primitive_characters_by_order':dict(primitive),'odd_conductor_order_pairs':counts['odd_conductor_order_pairs'],
            'odd_router_checks_by_branch':dict(router_branches),'valid_wheel_prefix_checks':wheel_count,
            'outside_cutoff_control':{'D':d,'y':2,'W':40,'selected_primes':[2,5],'cost':c,'absolute_D_times_prefix':abs(d)*kp}}


def log_series(x,terms=40):
    # x in [1,2], log(x)=2 atanh(t). Bound tail by a geometric series.
    t=(x-1)/(x+1)
    lo=2*sum(t**(2*j+1)/(2*j+1) for j in range(terms))
    return lo,lo+2*t**(2*terms+1)/((2*terms+1)*(1-t*t))


def log_bounds(n):
    e=n.bit_length()-1
    a,b=log_series(F(2))
    x,y=log_series(F(n,2**e))
    return e*a+x,e*b+y


def endpoint_checks(records,bands,mid):
    a,b=log_bounds(3)
    assert F(1098612288,10**9)<a<b<F(1098612289,10**9)
    strict=[]
    for n,y in bands[1:]+records[1:]:
        l,_=log_bounds(n)
        slack=2*l*l-y*b*b
        assert slack>0
        # Rigorous downward decimal lower bound, eight places.
        strict.append([n,y,int(slack*10**8)])
    cells=[]
    for r in mid:
        l,u=F(r['log_lower']),F(r['log_upper'])
        y=int(r['cutoff'])
        assert l<u
        if cells:
            assert l==F(cells[-1]['U'])
        assert y*b*b<2*l*l<(y+1)*a*a
        cells.append({'L':r['log_lower'],'U':r['log_upper'],'floor':y})
    assert log_bounds(10000000)[1]<F(cells[0]['L'])<log_bounds(10000001)[0]
    assert F(cells[-1]['U'])>58
    return {'strict_slack_floor_times_1e8':strict,'columns':['n','y','floor(1e8 * rigorous lower bound for 2 ln(n)^2 - y ln(3)^2)'],
            'n3':'symbolic equality','middle_cells':cells,'first_L_between_log_10M_and_log_10Mplus1':True,
            'last_U_exceeds_58':True,'series_terms_per_range_reduced_log':40}


def benchmark(trials):
    groups={}
    for r in trials:
        key=(int(r['cutoff']),int(r['start']),r['checker'])
        groups.setdefault(key,[]).append(r)
    res=[]
    for k,rows in sorted(groups.items()):
        assert sorted(int(r['trial']) for r in rows)==[1,2,3]
        assert all(int(r['end'])-int(r['start'])==512 for r in rows)
        good=[r for r in rows if int(r['exit'])==0 and r['audit_pass']=='true']
        assert all(int(r['exit'])==124 and r['audit_pass']=='false' for r in rows if r not in good)
        median_cpu=statistics.median(Decimal(r['user_s'])+Decimal(r['sys_s']) for r in good) if len(good)==3 else None
        res.append({'y':k[0],'start':k[1],'checker':k[2],'complete':len(good),'n':len(rows),
                    'median_cpu_s':str(median_cpu) if median_cpu is not None else None})
    assert sorted(x['complete'] for x in res if x['checker']=='reference')==[0,0,1,3,3,3]
    assert [x['complete'] for x in res if x['checker']=='optimized']==[3]*6
    return res


def main(w14,graph):
    data={int(r['n']):r for r in read(graph)}
    assert sorted(data)==list(range(3,22902))
    bands=[(3,2),(4,3),(6,5),(12,7),(20,13),(70,29),(714,71),(22902,167)]
    records=[(int(r['n']),int(r['G'])) for r in read(w14/'evidence/records-through-1e11.csv')]
    direct=[]
    pairs=Counter()
    previous=0
    for n,r in data.items():
        g=int(r['G'])
        if g>previous:
            direct.append((n,g))
            previous=g
        assert g<=max(y for lo,y in bands if lo<=n)
        if n<=20000:
            phi=int(r['units'])
            for ell in factorint(phi):
                if ell%2:
                    for y in (13,139):
                        index=phi//int(r['h'+str(y)])
                        pairs[(y,'deficient' if index%ell==0 else 'full')]+=1
    assert direct==[t for t in records if t[0]<=22901]
    assert pairs=={(13,'full'):40893,(13,'deficient'):117,(139,'full'):41010}
    prefix9=[(int(r['n']),int(r['G'])) for r in read(w14/'evidence/records-through-1e9-published.csv')]
    assert len(records)==24 and prefix9==records[:19]
    old=records[:]
    # A monotone table may omit a record, or insert a fabricated tie as a record.
    assert old[:4]+old[5:10]!=direct
    assert int(data[8]['G'])==int(data[6]['G'])==5 and (8,5) not in direct
    results={'status':'PASS','sympy_version':sympy.__version__,'python_version':sys.version.split()[0],
             'direct_subgroup_Cayley':{'moduli':len(data),'direct_records_through_22901':direct,
                                       'records_through_10000':[t for t in direct if t[0]<=10000],
                                       'ties_rejected_example':[8,5],'all_seven_small_bands_pass':True,
                                       'graph_csv_sha256':hashlib.sha256(graph.read_bytes()).hexdigest(),
                                       'odd_order_results_through_20000':{f'{y}_{a}':v for (y,a),v in pairs.items()}},
             'pointwise_lattice_indices':pointwise(records),'primitive_characters':character_costs(data),
             'endpoint_arithmetic':endpoint_checks(records,bands,read(w14/'evidence/middle-premises.csv')),
             'B2':benchmark(read(w14/'evidence/stage-b2-trials.csv'))}
    print(json.dumps(results,indent=2))
if __name__=='__main__':
    main(Path(sys.argv[1]),Path(sys.argv[2]))
