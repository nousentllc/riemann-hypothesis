"""Deterministic finite checks for Post-Sernau Dirichlet GRH v1."""
import json
import math
import platform
from fractions import Fraction
from pathlib import Path

import numpy as np

SCALES = (10_000, 100_000, 1_000_000)
PAIR_SCALES = (100, 1_000, *SCALES)
C2 = 0.660161815846869573927812110014555778
C = math.log(2)/3 + 2*math.log(3)/3 - 2*(math.lgamma(1/3)-math.lgamma(2/3))


def chi3(n):
    return (0, 1, -1)[n % 3]


def chi(n):
    return (0, 1, 0, 0, 0, -1)[n % 6]


def sieve(limit):
    mu = [0] * (limit + 1)
    mu[1] = 1
    composite = bytearray(limit + 1)
    primes = []
    weights = [0.0] * (limit + 1)
    for n in range(2, limit + 1):
        if not composite[n]:
            primes.append(n)
            mu[n] = -1
            power = n
            while power <= limit:
                weights[power] = math.log(n)
                power *= n
        for p in primes:
            if n*p > limit:
                break
            composite[n*p] = 1
            if n % p == 0:
                break
            mu[n*p] = -mu[n]
    return mu, primes, weights


def pairs(x, weights):
    # On one unit interval each weighted residue sum is affine in 1/x.
    residue_a = [0.0]*3
    residue_b = [0.0]*3
    integrals = [[], [], []]
    diagonal = []
    for n in range(1, x):
        residue = n % 3
        if residue and weights[n]:
            residue_a[residue] += weights[n]
            residue_b[residue] += n*weights[n]
            diagonal.append(weights[n]**2*(1-n/x)**3/(3*n))
        u, v = 1/(n+1), 1/n
        interval = [0.0]*3
        for t, factor in ((u, 1), ((u+v)/2, 4), (v, 1)):
            s1, s2 = (residue_a[a]-t*residue_b[a] for a in (1, 2))
            interval[0] += factor*(s1-s2)**2
            interval[1] += factor*(s1*s1+s2*s2)
            interval[2] += factor*2*s1*s2
        for series, value in zip(integrals, interval):
            series.append((v-u)*value/6)
    energy, same_diagonal, opposite = map(math.fsum, integrals)
    diag = math.fsum(diagonal)
    same = same_diagonal-diag
    assert math.isclose(energy, diag+same-opposite, abs_tol=1e-8)
    if x <= 1_000:
        gap_terms = [[], []]
        support = [n for n in range(1,x) if chi3(n) and weights[n]]
        for h in range(1,x):
            for n in support:
                m = n+h
                if m >= x:
                    break
                if not chi3(m) or not weights[m]:
                    continue
                u, v = 1/x, 1/m
                t = (u+v)/2
                kernel = (v-u)*((1-n*u)*(1-m*u)+4*(1-n*t)*(1-m*t))/6
                gap_terms[bool(h%3)].append(2*weights[n]*weights[m]*kernel)
        assert math.isclose(math.fsum(gap_terms[0]), same, abs_tol=1e-9)
        assert math.isclose(math.fsum(gap_terms[1]), opposite, abs_tol=1e-9)
    return dict(X=x, energy=energy, diagonal=diag, same=same, opposite=opposite)


def model(limit, primes):
    g = [0.0]*(limit//2+1)
    g[1] = 1.0
    for p in primes:
        if p >= len(g):
            break
        if p < 5:
            continue
        for d in range((len(g)-1)//p, 0, -1):
            if g[d]:
                g[d*p] = g[d]/(p-2)
    divsum = [0.0]*len(g)
    for d, c in enumerate(g[1:], 1):
        if c:
            for j in range(d,len(g),d):
                divsum[j] += c
    rows = []
    for x in PAIR_SCALES:
        groups = [[], [], []]
        total = []
        for m in range(1,x//2+1):
            h = 2*m
            u = h/x
            base = 2*C2*divsum[m]*(2 if h%3 == 0 else 1)
            w = (1-u)**2*(2+u)/6
            groups[h%3].append(base*x*w)
            integral = math.log(x/h)/3-(1-u)/2+(1-u**3)/18
            total.append((1 if h%3 == 0 else -1)*2*base*integral)
        rows.append(dict(X=x, integrated_offdiag=math.fsum(total),
                         pointwise_groups=list(map(math.fsum,groups))))
    return rows


def exact_controls():
    eta = Fraction(1,16)
    for q in (30,210):
        for h in range(q):
            pairs = [(n,n+h) for n in range(q)
                     if math.gcd(n,q)==math.gcd(n+h,q)==1]
            exact = sum(((1+eta*chi3(n))*(1+eta*chi3(m)) for n,m in pairs),Fraction())
            assert exact == len(pairs)*(1+(1 if h%3==0 else -1)*eta**2)
    # The signed singular-series prefix formula with C2 factored out.
    g = [Fraction()] * 501
    g[1] = Fraction(1)
    for p in range(5,501):
        if any(p%d == 0 for d in range(2,math.isqrt(p)+1)):
            continue
        for d in range(500//p,0,-1):
            if g[d]:
                g[d*p] = g[d]/(p-2)
    prefix = Fraction()
    for m in range(1,501):
        prefix += (2 if m%3==0 else -1)*sum(
            (g[d] for d in range(1,m+1) if m%d==0),Fraction()
        )
        expected = -sum((g[d]*(m//d%3) for d in range(1,m+1)),Fraction())
        assert prefix == expected and prefix <= 0
    return dict(crt_gap_classes=[30,210], signed_model_prefix_through=1000)


def b_num(x, step):
    n = x//step
    a, b = (n+5)//6, (n+1)//6
    return x*(a-b)-step*(a+3*a*(a-1)-5*b-3*b*(b-1))


def periodic(y):
    r = y % 6
    if r < 1:
        return -2*r/3
    if r < 5:
        return r/3-1
    return 4-2*r/3


def make_prefixes(twisted, limit):
    count, primitive = [0]*(limit+1), [0]*(limit+1)
    a, b = [0.0]*(limit+1), [0.0]*(limit+1)
    for n in range(1,limit+1):
        count[n] = count[n-1]+twisted[n]
        primitive[n] = primitive[n-1]+count[n-1]
        term = chi(n)*math.log(n)
        a[n], b[n] = a[n-1]+term, b[n-1]+n*term
    return count, primitive, a, b


def direct_odd(weights, x):
    return math.fsum(weights[n]*chi(n)*(1-n/x) for n in range(1,x))


def divisor_row(x, twisted, weights, prefix):
    counts, integral, a, b = prefix
    cutoff = math.isqrt(x)
    def inner(d):
        n = x//d
        return a[n]-d/x*b[n]
    short = math.fsum(twisted[d]*inner(d) for d in range(1,cutoff+1))
    long = math.fsum(twisted[d]*inner(d) for d in range(cutoff+1,x//5+1))
    terms = []
    for m in range(5,x//cutoff+1):
        if not chi(m):
            continue
        q,r = divmod(x,m)
        v = r/m
        area = integral[q]-integral[cutoff]+v*counts[q]-counts[cutoff]*(q-cutoff+v)
        terms.append(chi(m)*math.log(m)*m/x*area)
    replay_long = math.fsum(terms)
    assert math.isclose(replay_long,long,abs_tol=1e-8)
    odd = direct_odd(weights,x)
    assert math.isclose(short+long,odd,abs_tol=1e-8)
    for k in (1,5,7,25,cutoff,x):
        total = sum(twisted[d]*b_num(x,k*d) for d in range(1,x//k+1))
        assert total == x-k
    return dict(x=x,D=cutoff,short=short,long=long,independent_long=replay_long,odd=odd)


def single_compensation(x, twisted, weights, prefix):
    _, _, a, b = prefix
    kbase = math.isqrt(x)
    u = [(k,weights[k]*chi(k)) for k in range(1,kbase) if weights[k] and chi(k)]
    u.append((kbase,1.5*C-math.fsum(t for _,t in u)))
    explicit = math.fsum(t*(1-k/x) for k,t in u)
    dmax = (x-1)//kbase
    residue = math.fsum(twisted[d]*(a[x//d]-d/x*b[x//d]-C) for d in range(1,dmax+1))
    cut = math.isqrt(math.isqrt(x**3))
    def block(low, high):
        return -math.fsum(twisted[d]*coef*(b_num(x,d*k)/x-2/3)
                          for d in range(1,dmax+1) if twisted[d]
                          for k,coef in u if low < d*k <= high)
    low, high, top = block(0,cut), block(cut,x), block((x-1)//2,x)
    assert math.isclose(explicit+residue+low+high,direct_odd(weights,x),abs_tol=1e-8)
    return dict(x=x,K=kbase,explicit=explicit,residue=residue,low=low,high=high,top=top)


def fixed_box(scale, twisted, weights, prefix):
    _, _, a, b = prefix
    kbase = math.isqrt(scale)
    dmax = 2*scale//kbase
    u = np.array([weights[k]*chi(k) if k<kbase else 0.0 for k in range(2*kbase)])
    u[kbase:] = (1.5*C-u[:kbase].sum())/kbase
    coefs = np.zeros(dmax*(2*kbase-1)+1)
    for d in range(1,dmax+1):
        if twisted[d]:
            coefs[d::d][:2*kbase-1] += twisted[d]*u[1:]
    indices = np.flatnonzero(coefs)
    values = coefs[indices]
    table = []
    cut = integer_fifth_root(scale**4)
    for x in (scale,3*scale//2,2*scale):
        explicit = math.fsum(u[k]*(1-k/x) for k in range(1,len(u)))
        residue = math.fsum(twisted[d]*(a[x//d]-d/x*b[x//d]-C) for d in range(1,dmax+1))
        r = np.remainder(x/indices,6)
        p = np.where(r<1,-2*r/3,np.where(r<5,r/3-1,4-2*r/3))
        sums = -indices/x*values*p
        low,high = np.sum(sums[indices<=cut]),np.sum(sums[indices>cut])
        odd = direct_odd(weights,x)
        assert math.isclose(explicit+residue+low+high,odd,abs_tol=1e-8)
        table.append(dict(X=scale,x=x,cut=cut,explicit=explicit,residue=residue,
                          low=float(low),high=float(high),odd=odd))
    high = indices>cut
    amps = indices[high]*values[high]/scale
    frequency = math.pi*scale/(3*indices[high])
    def energy(order, amplitude):
        points, w = np.polynomial.legendre.leggauss(order)
        r = (points+3)/2
        v = np.array([np.sum(amplitude*np.exp(1j*frequency*t)) for t in r])
        return float(np.sum(w*np.abs(v)**2/r**4)/(2*scale))
    e32,e64 = energy(32,amps),energy(64,amps)
    assert math.isclose(e32,e64,rel_tol=1e-10,abs_tol=1e-12)
    diag = float(np.sum(amps**2)*7/(24*scale))
    return table,dict(X=scale,count=int(high.sum()),q32=e32,q64=e64,diagonal=diag,
                      off_diagonal=e64-diag,magnitude_control=energy(32,np.abs(amps)))


def integer_fifth_root(n):
    a,b = 0,1 << ((n.bit_length()+4)//5)
    while a+1<b:
        mid = (a+b)//2
        if mid**5 <= n:
            a = mid
        else:
            b = mid
    return b if b**5<=n else a


def main():
    limit = 2*max(SCALES)
    mu, primes, weights = sieve(limit)
    twisted = [v*chi(n) for n,v in enumerate(mu)]
    prefix = make_prefixes(twisted,limit)
    pair = [pairs(x,weights) for x in PAIR_SCALES]
    model_rows = model(max(SCALES),primes)
    actual = [0.0]*3
    running = [0.0]*3
    x=max(SCALES)
    for n in range(1,x):
        value=weights[n]*(1-n/x)
        if value and chi3(n):
            for h in range(3):
                actual[h]+=value*running[(n-h)%3]
            running[n%3]+=value
    residuals = [a-b for a,b in zip(actual,model_rows[-1]['pointwise_groups'])]
    boxes, harmonics = [], []
    for scale in SCALES:
        table,harm = fixed_box(scale,twisted,weights,prefix)
        boxes.extend(table)
        harmonics.append(harm)
    for y in (0,0.4,1,1.5,2,5,5.8,6,50.25):
        finite=-6/math.pi**2*math.fsum(math.sin(math.pi*h/3)*math.sin(math.pi*h*y/3)/h**2
                                     for h in range(1,50001))
        assert abs(periodic(y)-finite)<2e-5
    result = dict(python=platform.python_version(),numpy=np.__version__,scales=SCALES,
                  exact_controls=exact_controls(),pairs=pair,model=model_rows,
                  pointwise_gap_residuals=dict(x=x,actual=actual,residuals=residuals),
                  divisors=[divisor_row(x,twisted,weights,prefix) for x in SCALES],
                  single_compensation=[single_compensation(x,twisted,weights,prefix) for x in SCALES],
                  fixed_boxes=boxes,harmonics=harmonics)
    Path("replay-results.json").write_text(json.dumps(result,indent=2)+"\n")
    for row in harmonics:
        print(f"X={row['X']} energy={row['q64']:.9f} offdiag={row['off_diagonal']:+.9f}")


if __name__ == "__main__":
    main()
