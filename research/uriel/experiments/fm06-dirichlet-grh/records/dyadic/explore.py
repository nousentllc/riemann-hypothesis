"""Exact pointwise schedule and adaptive endpoint search from the pinned budget."""
import csv
from fractions import Fraction as F
from pathlib import Path
from select_block import constants

LOW = F(6931471803, 10**10)
HIGH = F(6931471808, 10**10)

def row(i):
    x = int(2*(i*LOW)**2)
    side, base, slope, _ = constants(x)
    assert side and slope > 0
    # Strict positivity requires j < base/(slope*HIGH) - 1/64.
    cutoff = base/(slope*HIGH) - F(1,64)
    limit = -((-cutoff.numerator)//cutoff.denominator)-1
    def margin(j):
        return base-slope*(j+F(1,64))*HIGH
    assert margin(limit)>0 and margin(limit+1)<=0
    return x, limit, margin

def main():
    spans = []
    least = None
    anchor = 100
    with Path('schedule.csv').open('w', newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['left_exponent','x','margin_numerator','margin_denominator','last_passing_dyadic_exponent'])
        for i in range(100,2500):
            x,limit,m=row(i)
            v=m(i+1)
            assert v>0
            least=min(least,(v,i)) if least else (v,i)
            w.writerow([i,x,v.numerator,v.denominator,limit])
            if i==anchor:
                end=min(2500,limit)
                spans.append((i,end,limit,float(m(end)),float(m(limit+1))))
                anchor=end
    assert anchor==2500
    with Path('cover.csv').open('w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['left_exponent','right_exponent','last_passing','margin_approx','first_failure_margin_approx'])
        w.writerows(spans)
    print(len(spans),spans,'least scheduled margin',least[1],float(least[0]))

if __name__=='__main__':
    main()
