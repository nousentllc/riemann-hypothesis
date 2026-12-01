"""Local research implementation; positive verdicts depend on the witness-bound hypothesis."""

def log_interval(n, terms):
    from fractions import Fraction
    if n < 1 or terms < 1:
        raise ValueError('n and terms must be positive')
    def series(t):
        total = Fraction(0)
        power = t
        for j in range(terms):
            total += 2 * power / (2*j+1)
            power *= t*t
        return total, total + 2*power / ((2*terms+1)*(1-t*t))
    k = n.bit_length()-1
    a,b = series(Fraction(1,3))
    c,d = series(Fraction(n-(1<<k), n+(1<<k)))
    return k*a+c, k*b+d


def exact_bach_cutoff(n, max_terms=1024):
    if n < 2:
        return 0, {'terms':0}
    terms=8
    while terms <= max_terms:
        lo,hi=log_interval(n,terms)
        lower,upper=2*lo*lo,2*hi*hi
        a,b=lower.numerator//lower.denominator,upper.numerator//upper.denominator
        if a==b:
            return a, {'terms':terms,'encoding':'hex numerator and denominator',
                       'lower':[hex(lower.numerator),hex(lower.denominator)],
                       'upper':[hex(upper.numerator),hex(upper.denominator)]}
        terms *= 2
    raise ArithmeticError('Exact floor unresolved within precision budget; no substituted cutoff')


def strong_probable_prime(n,a):
    from math import gcd
    if n < 3 or n%2 == 0 or not 1 <= a < n:
        raise ValueError('Requires odd n >= 3 and 1 <= a < n')
    if gcd(n,a)!=1:
        return False
    d=n-1
    s=0
    while d%2==0:
        d//=2
        s+=1
    x=pow(a,d,n)
    if x==1 or x==n-1:
        return True
    for _ in range(s-1):
        x=x*x%n
        if x==n-1:
            return True
    return False


def miller(n, cutoff_mode='exact'):
    from math import gcd
    if type(n) is not int or n < 0:
        raise ValueError('Input must be a natural number')
    if cutoff_mode not in ('exact','bit_length_square'):
        raise ValueError('Unknown cutoff mode')
    if n < 2:
        return {'n':n,'accept':False,'reason':'below_two'}
    if n==2:
        return {'n':n,'accept':True,'reason':'two'}
    if n%2==0:
        return {'n':n,'accept':False,'reason':'even','factor':2}
    if cutoff_mode=='exact':
        bound,cert=exact_bach_cutoff(n)
    else:
        bound,cert=n.bit_length()**2,{'formula':'bit_length(n)^2'}
    last=min(n-1,bound)
    for a in range(2,last+1):
        g=gcd(a,n)
        if g>1:
            return {'n':n,'accept':False,'reason':'gcd','base':a,'factor':g,'cutoff':bound}
        if not strong_probable_prime(n,a):
            return {'n':n,'accept':False,'reason':'strong_witness','base':a,'cutoff':bound}
    return {'n':n,'accept':True,'reason':'conditional_on_witness_bound','cutoff':bound,'tested_through':last,'rounding_certificate':cert}


def main():
    import argparse,json
    p=argparse.ArgumentParser()
    p.add_argument('n',type=int)
    p.add_argument('--cutoff',choices=['exact','bit_length_square'],default='exact')
    a=p.parse_args()
    print(json.dumps(miller(a.n,a.cutoff),indent=2))

if __name__=='__main__':
    main()
