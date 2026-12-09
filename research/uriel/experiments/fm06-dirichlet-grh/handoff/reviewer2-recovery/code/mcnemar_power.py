"""Prospective exact conditional McNemar power; no experimental outcomes."""
from scipy.stats import binom
import json
from pathlib import Path

def power(n,p10,p01,alpha=.05):
    q=p10+p01; r=p10/q
    total=0.
    for d in range(1,n+1):
        # two-sided exact binomial test under p=.5
        lo=int(binom.ppf(alpha/2,d,.5))
        if binom.cdf(lo,d,.5)>alpha/2:lo-=1
        if lo>=0:
            total+=binom.pmf(d,n,q)*(binom.cdf(lo,d,r)+binom.sf(d-lo-1,d,r))
    return total
rows=[dict(n=n,p_B_wrong_C_right=a,p_C_wrong_B_right=b,power=power(n,a,b)) for n in [180,240,300,360,480] for a,b in [(.20,.10),(.15,.10),(.25,.15)]]
print(json.dumps({'assumptions':'independent families, paired outcomes, exact two-sided McNemar alpha=.05; planning not observed outcomes','rows':rows},indent=2))
