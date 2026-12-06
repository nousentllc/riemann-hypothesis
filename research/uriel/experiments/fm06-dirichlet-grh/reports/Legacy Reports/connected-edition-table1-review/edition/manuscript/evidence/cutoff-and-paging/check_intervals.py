"""Validate the reported cutoff error intervals using integer arithmetic for every logarithm bound."""
import csv
import json
from functools import lru_cache
from pathlib import Path
import sys

SCALE = 1 << 192
TERMS = 64


def up(n, d):
    return (n+d-1)//d


def log_ratio(tn, td):
    """Enclose log((1+t)/(1-t)), scaled by SCALE, for 0 <= t=tn/td <= 1/3."""
    assert 0 <= 3*tn <= td
    low, high = tn*SCALE//td, up(tn*SCALE,td)
    t2low, t2high = low*low//SCALE, up(high*high,SCALE)
    sumlow = sumhigh = 0
    for i in range(TERMS):
        sumlow += low//(2*i+1)
        sumhigh += up(high,2*i+1)
        low = low*t2low//SCALE
        high = up(high*t2high,SCALE)
    # Remaining terms <= t^(2N+1) / ((2N+1)*(1-t^2)); 1/(1-t^2) <= 9/8.
    tail = up(9*high,8*(2*TERMS+1))
    return 2*sumlow, 2*(sumhigh+tail)


LOG2 = log_ratio(1,3)


@lru_cache(None)
def square_bounds(n):
    k = n.bit_length()-1
    power = 1 << k
    lo, hi = log_ratio(n-power,n+power)
    lo += k*LOG2[0]
    hi += k*LOG2[1]
    return 2*lo*lo,2*hi*hi  # units of SCALE squared


def check_crossing(n, num, den):
    assert square_bounds(n-1)[1]*den < num*SCALE**2 < square_bounds(n)[0]*den, n


def main():
    if not __debug__:
        raise RuntimeError("Run without Python optimization to enable all boundary checks.")
    with Path(sys.argv[1]).open() as f:
        levels=list(csv.DictReader(f))
    with Path(sys.argv[2]).open() as f:
        reported=list(csv.DictReader(f))
    blocks={int(r['j']):(int(r['start']),int(r['stop'])) for r in reported}
    assert len(blocks)==len(reported)
    assert all(int(row["count"]) == int(row["stop"]) - int(row["start"]) for row in reported)
    assert [int(r['level']) for r in levels]==list(range(1,3936))
    total = odd = measured = 0
    laststop=2
    for row in levels:
        j=int(row['level'])
        a=int(row['first_at_or_above'])
        assert a == 1+int(row['last_below'])
        # At powers of two, the preceding float is in the smaller binade.
        exponent = (j-1).bit_length()-1 if j>1 else -1
        denominator=1 << (53-exponent)
        midpoint_numerator=j*denominator-1
        start,stop=blocks.get(j,(a,a))
        assert 2 <= start <= stop == a <= 2**64
        check_crossing(a,j,1)
        check_crossing(start,midpoint_numerator,denominator)
        if stop>start:
            assert laststop<=start
            laststop=stop
            measured+=1
            total+=stop-start
            odd+=stop//2-start//2
    assert set(blocks)<=set(range(1,3936)) and measured==len(blocks)
    next_level=3936
    denominator=1 << (53-((next_level-1).bit_length()-1))
    assert square_bounds(2**64)[1]*denominator < (next_level*denominator-1)*SCALE**2
    print(json.dumps(dict(levels_checked=len(levels),nonempty_intervals=measured,
                          misfloored_integer_inputs=total,misfloored_odd_inputs=odd,
                          upper_endpoint=2**64,series_terms=TERMS,scale_bits=192),indent=2))


if __name__=='__main__':
    main()
