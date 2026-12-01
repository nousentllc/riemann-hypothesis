"""Cross-check fresh primary selection receipts against the recorded ordered candidate scan."""
import csv
import json
from fractions import Fraction
from pathlib import Path
from render import observations
from select_block import constants, logs


def main():
    with Path('scan.csv').open() as f:
        rows=list(csv.DictReader(f))
    actual=[line.split() for line in Path('scan-rows.log').read_text().splitlines() if line.startswith('row ')]
    assert len(actual)==len(rows)
    for row,line in zip(rows,actual):
        assert line[1:6]==[row[k] for k in ('chunk','index','a','b','x')]
        assert line[6] in ('true','false')
        assert (line[6]=='true')==(row['side_and_static_conditions']=='1' and row['positive_uniform_margin']=='1')
    passing=[r for r in rows if r['side_and_static_conditions']=='1' and r['positive_uniform_margin']=='1']
    assert passing==[rows[-1]] and int(rows[0]['a'])==2050
    assert all(a['b']==b['a'] for a,b in zip(rows,rows[1:]))
    last=rows[-1]
    target=json.loads(Path('target.json').read_text())
    keys=('chunk','index','a','b','x')
    assert all(int(last[k])==target[k] for k in keys)
    line=Path('pinned-scan.log').read_text().splitlines()[-1].split()
    assert line[0]=='first' and list(map(int,line[1:]))==[target[k] for k in keys]+[len(rows)]
    obs=observations(Path('observe.log').read_text())
    margins={int(a):Fraction(int(n),int(d)) for a,n,d in (line.split() for line in Path('margins.log').read_text().splitlines())}
    summary=[]
    for r in rows[-2:]:
        a,b,x,m=(int(r[k]) for k in ('a','b','x','m'))
        ok,intercept,slope,pc=constants(x)
        margin=intercept-slope*logs(b,m)[1]
        assert margins[a]==margin
        assert obs[a]['x']==x and obs[a]['Pc']==pc and obs[a]['Lb']==logs(b,m)[1]
        summary.append(dict(a=a,b=b,x=x,shared_side=ok,exact_margin=str(margin),positive=margin>0))
    assert [r['positive'] for r in summary]==[False,True]
    assert Fraction(target['margin'])==Fraction(summary[-1]['exact_margin'])
    print(json.dumps(dict(scanned=len(rows),preceding_nonpassing=len(rows)-1,
                          selector_agreement=True,row_by_row_agreement=len(actual),pinned_margin_agreement=True,last_two=summary),indent=2))


if __name__=='__main__':
    main()
