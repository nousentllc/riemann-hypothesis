"""Fresh bounded reviewer reconstruction. Alternative character-weighted models are exploratory, not frozen."""
import csv, json, math, sys, time
from pathlib import Path
import numpy as np
root=Path(sys.argv[1]); A,B=2000000001,3000000000
start=time.monotonic(); hist=list(csv.DictReader((root/'evidence/decomposition.csv').open()))
raw=np.loadtxt(root/'evidence/prospective/new-prefix.csv',delimiter=',',skiprows=1,dtype=np.int64)
D,C=raw.T; assert len(np.unique(D))==len(D); assert np.all((C>0)&(C<=B)&(C%abs(D)==0));
# independently recompute every supplied prefix cost, using residue lookup and Euler's criterion.
ps=[p for p in range(2,114) if all(p%d for d in range(2,math.isqrt(p)+1))]
def neg(D,p):
 if p==2:return (D%8==3)|(D%8==5)
 nonres=np.array([pow(i,(p-1)//2,p)==p-1 for i in range(p)])
 return nonres[D%p]
c=abs(D).copy()
for p in ps:
 if p>47:break
 c[neg(D,p)]*=p
assert np.array_equal(c,C)
# Explicit incidence expansion, rather than group-by-cost prediction algorithm.
lo=(A+C-1)//C; num=B//C-lo+1;assert np.all(num>0)
idx=np.repeat(np.arange(len(D)),num);offs=np.arange(len(idx))-np.repeat(np.cumsum(num)-num,num)
n=(lo[idx]+offs)*C[idx]; d=D[idx];j=np.array([len(str(abs(int(x))))-1 for x in D],dtype=np.int8)[idx];old=C[idx]<=2_000_000_000
# Two original models (M2-refit/M3); two predeclared reviewer diagnostics, same support with character-weighted hazards.
# Character-weighting deliberately changes estimand of rate; may be worse for incidence predictions.
models=np.ones((4,len(n)));survive=np.ones(len(n),dtype=bool);res=[]
for p in ps:
 if p<=47:continue
 rows=[r for r in hist if int(r['prime'])==p]
 r0=[r for r in rows if r['stratum']=='all']
 def rate(rr,h,e):return (sum(int(r[h]) for r in rr)+1)/(sum(int(r[e]) for r in rr)+2)
 pool=rate(r0,'surviving_eligible','eligible_incidences'); cp=rate(r0,'positive_conductors','exposed_conductors')
 def shrink(h,e,r):return (h+32*r)/(e+32)
 strat=[];cs=[]
 for k in range(10):
  rr=[r for r in rows if r['stratum']=='magnitude_decade' and int(r['level'])==k]
  sums=lambda field:sum(int(r[field]) for r in rr)
  strat.append(shrink(sums('surviving_eligible'),sums('eligible_incidences'),pool));cs.append(shrink(sums('positive_conductors'),sums('exposed_conductors'),cp))
 eligible=n%p!=0
 models[0,eligible]*=pool;models[1,eligible]*=np.array(strat)[j[eligible]];models[2,eligible]*=cp;models[3,eligible]*=np.array(cs)[j[eligible]]
 survive &= (~eligible)|(~neg(d,p))
 if p in (67,79,97,113):
  by={}
  for label,mask in [('all',np.ones(len(n),dtype=bool)),('old',old),('new',~old)]:
   a=survive&mask;pred=models[:,mask].sum(axis=1).tolist(); obs=int(a.sum()); by[label]={'observed':obs,'distinct_moduli':len(np.unique(n[a])),'distinct_characters':len(np.unique(d[a])),'predictions':pred,'abs_errors':[abs(q-obs) for q in pred]}
  res.append({'cutoff':p,'support':by})
print(json.dumps({'scope':'Exact supplied-prefix check; no independent proof of prefix completeness. Alternative character-weighted hazards are post-outcome exploratory comparators.','model_order':['M2_refit','M3_magnitude','reviewer_char_pooled','reviewer_char_magnitude'],'prefix_characters':len(D),'absolute_conductors':len(np.unique(abs(D))),'prefix_incidences':len(n),'old_incidences':int(old.sum()),'old_characters':int((C<=2_000_000_000).sum()),'results':res,'elapsed_s':time.monotonic()-start},indent=2))
