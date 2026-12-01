"""Cross-check every modulus from the pinned Lean executable's integer weights and budgets."""
import csv,json,sys,time
from pathlib import Path
from array import array
def main():
    start=time.monotonic()
    data={}; found=[]; maxima=[];count=0;uniform=0
    expected=json.loads(Path('rows.json').read_text())
    for rec in csv.reader(Path('observe.log').open()):
        if rec[0]=='W':
            x,p,w=map(int,rec[1:]);data.setdefault(x,[]).append((p,w));continue
        assert rec[0]=='R'
        i,a,b,x,budget=map(int,rec[1:6])
        assert all(expected[i][k]==v for k,v in zip(('i','a','b','x','bn'),(i,a,b,x,budget))) and rec[6]=='true'
        uniform+=int(rec[7]=='true')
        costs=array('Q',[0])*(b-a)
        for p,w in data[x]:
            for j in range((-a)%p,b-a,p):costs[j]+=w
        top=max(costs)
        for j,cost in enumerate(costs):
            if cost>=budget:found.append([i,a+j,x,cost,budget])
        count+=len(costs)
        maxima.append([i,a,b,x,budget,top,a+costs.index(top)])
    assert len(maxima)==711 and count==2**25
    assert found==[[e['row'],e['q'],e['x'],e['cost'],e['row_budget']] for e in json.loads(Path('exceptions.json').read_text()) if e['true_exception']]
    with Path('row-maxima.csv').open('w',newline='') as f:
        out=csv.writer(f,lineterminator='\n');out.writerow(['row','a','b','x','budget','largest_divisor_cost','first_maximizer']);out.writerows(maxima)
    Path('exhaustive.json').write_text(json.dumps(dict(moduli=count,blocks=len(maxima),uniform_passes=uniform,
        exhaustive_exceptions=found,wall_seconds=time.monotonic()-start),indent=2)+'\n')
if __name__=='__main__':main()
