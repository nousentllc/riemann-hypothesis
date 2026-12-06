"""Finite integer-only search for an odd composite violating the proposed half constant."""
import hashlib
import json
from math import isqrt
from pathlib import Path

def survey(limit):
    prime = bytearray([1]) * (limit+1)
    prime[:2] = bytes(2)
    for p in range(2, isqrt(limit)+1):
        if prime[p]:
            prime[p*p::p] = bytes((limit-p*p)//p+1)
    checked = 0
    unresolved = []
    histogram = {}
    for n in range(3,limit+1,2):
        if prime[n]:
            continue
        checked += 1
        d = n-1
        s = 0
        while d%2==0:
            d//=2
            s+=1
        # k ln(2) <= ln(n) and 69/100 < ln(2) (Real.log_two_gt_d9).
        k = n.bit_length()-1
        budget = 4761*k*k//20000
        for a in range(2,budget+1):
            x=pow(a,d,n)
            if x==1:
                continue
            for _ in range(s):
                if x==n-1:
                    break
                x=x*x%n
            else:
                histogram[a]=histogram.get(a,0)+1
                break
        else:
            unresolved.append(n)
    return dict(inclusive_limit=limit,odd_composites_checked=checked,least_witness_counts=histogram,
                unresolved_with_conservative_lower_cutoff=unresolved,method='sieve; natural bases, no gcd prefilter; floor(4761*(bit_length(n)-1)^2/20000)',
                script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())

if __name__=='__main__':
    output=survey(1_000_000)
    assert sum(output['least_witness_counts'].values())+len(output['unresolved_with_conservative_lower_cutoff'])==output['odd_composites_checked']
    Path(__file__).with_name('half-survey.json').write_text(json.dumps(output,indent=2)+'\n')
