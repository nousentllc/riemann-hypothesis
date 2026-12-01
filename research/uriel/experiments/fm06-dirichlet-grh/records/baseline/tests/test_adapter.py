def main():
    import sys,pathlib,json,time,math
    from decimal import Decimal,localcontext
    sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]/'scripts'))
    from miller_adapter import miller,exact_bach_cutoff,strong_probable_prime,log_interval
    t=time.perf_counter(); cpu=time.process_time()
    limit=10000
    sieve=bytearray(b'\x01')*(limit+1); sieve[:2]=b'\x00\x00'
    for p in range(2,math.isqrt(limit)+1):
        if sieve[p]:
            for n in range(p*p,limit+1,p): sieve[n]=0
    for n in range(limit+1):
        for mode in ['exact','bit_length_square']:
            assert miller(n,mode)['accept']==bool(sieve[n]),(n,mode)
    cases=[561,1105,1729,2047,1373653,25326001,3215031751,341550071728321]
    for n in cases: assert not miller(n)['accept'],n
    primes=[3,97,7919,2147483647,1000000007]
    for n in primes: assert miller(n)['accept'],n
    samples=[2,3,4,7,8,9,15,16,17,9999,10**99+289,10**999+7]
    with localcontext() as ctx:
        ctx.prec=150
        for n in samples:
            b,cert=exact_bach_cutoff(n)
            lo,hi=log_interval(n,cert['terms'])
            ref=Decimal(n).ln()
            assert Decimal(lo.numerator)/Decimal(lo.denominator) <= ref <= Decimal(hi.numerator)/Decimal(hi.denominator)
            assert b==int(2*ref*ref)
    for n in range(3,100,2):
        d=n-1;s=0
        while d%2==0: d//=2;s+=1
        for a in range(1,n):
            ref=pow(a,d,n)==1 or any(pow(a,(1<<r)*d,n)==n-1 for r in range(s))
            assert strong_probable_prime(n,a)==ref,(n,a)
    r={'status':'passed','sieve_range':[0,limit],'cutoff_modes':2,'number_verdicts':2*(limit+1),'adversarial_composites':cases,'prime_controls':primes,'rounding_controls':samples,'wall_seconds':time.perf_counter()-t,'core_seconds':time.process_time()-cpu,'scope':'finite Python tests, not Lean proof or general primality certification'}
    out=pathlib.Path(__file__).resolve().parents[1]/'logs/adapter-tests.json'
    out.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))

if __name__=='__main__':
    main()
