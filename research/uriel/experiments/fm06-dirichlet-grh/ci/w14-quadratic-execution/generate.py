#!/usr/bin/env python3
"""Generate a fixed complete wheel cover and kernel-only proof declarations.
Python is a source producer; Lean checks the sign masks, all arithmetic and
the exact coverage theorem. No producer-supplied survivor list is trusted."""
import sys,json,hashlib
from pathlib import Path
BANDS=[(3,3,2,8),(4,5,3,24),(6,11,5,120),(12,19,7,840),
       (20,69,13,840),(70,713,29,840),(714,22901,71,9240),
       (22902,10000000,97,120120)]
def primes(y):
    return [p for p in range(2,y+1) if all(p%d for d in range(2,int(p**.5)+1))]
def mask(p,s):
    P=8 if p==2 else p
    sq={z*z%p for z in range(p)}
    return sum(1<<a for a in range(P) if ((s*a%8 in (3,5)) if p==2 else (s*a%p not in sq)))
def fmt(ps):
    return "["+",".join(f"⟨{p},{mask(p,1)},{mask(p,-1)}⟩" for p in ps)+"]"
def header():
    return ["import QuadraticFast","namespace FM06.QuadraticExecution",
        "open FM06.QuadraticFast FM06.SignedEnumerator","set_option maxHeartbeats 0",
        "set_option maxRecDepth 100000"]
def make(job,out):
    L=header();roots=[]; plan=[]
    def theorem(name,statement,proof,executable=False):
        L.append(f"theorem {name} {statement} := by\n  "+proof.replace("\n","\n  "))
        roots.append({"name":"FM06.QuadraticExecution."+name,"no_choice":executable})
    def declare(name,expr):
        L.append(f"def {name} : List SignTable := {expr}")
        roots.append({"name":"FM06.QuadraticExecution."+name,"no_choice":True})
    if job=="pilot":
        targets=[(i,0,W) for i,(A,B,y,W) in enumerate(BANDS[:7])]
        targets += [(7,0,32),(7,60000,60032),(7,120088,120120)]
    else:
        k=int(job)
        if not 0<=k<16: raise ValueError(job)
        targets=[(7,120120*k//16,120120*(k+1)//16)]
    for i,lo,hi in targets:
        A,B,y,W=BANDS[i];tag=f"b{i+1}_{lo}_{hi}"
        ps=[p for p in primes(y) if W%(8 if p==2 else p)==0]
        ts=[p for p in primes(y) if p not in ps]
        declare(tag+"ps",fmt(ps));declare(tag+"ts",fmt(ts))
        # Bool all avoids classical finite-universal decision instances.
        theorem(tag+"pcheck",f": ({tag}ps).all tableCheck = true","decide +kernel",True)
        theorem(tag+"tcheck",f": ({tag}ts).all tableCheck = true","decide +kernel",True)
        theorem(tag+"period",f": (({tag}ps).map SignTable.p).all (fun q => decide (signPeriod q ∣ {W})) = true","decide +kernel",True)
        theorem(tag+"primeList",f": ({tag}ps.map SignTable.p ++ {tag}ts.map SignTable.p) = {str(ps+ts)}","rfl",True)
        # Check all finite prime choices using exact primality proof, not a numerical list hash.
        theorem(tag+"primeComplete",f"(p : ℕ) : p ∈ ({tag}ps.map SignTable.p ++ {tag}ts.map SignTable.p) ↔ p.Prime ∧ p ≤ {y}",
          f"by_cases h : p ≤ {y}\n· interval_cases p <;> decide\n· have hnot : p ∉ ({tag}ps.map SignTable.p ++ {tag}ts.map SignTable.p) := by\n    simp [{tag}ps,{tag}ts,SignTable.p] at ⊢\n    omega\n  simp [hnot,h]")
        theorem(tag+"nodup",f": ({tag}ps.map SignTable.p ++ {tag}ts.map SignTable.p).Nodup","decide +kernel",True)
        shards=[]
        for a in range(lo,hi,32):
            b=min(a+32,hi); name=tag+f"_s{a}"
            theorem(name,f": shardPass {W} {A} {B} {tag}ps {tag}ts {a} {b} = true","decide +kernel",True)
            shards.append((a,b,name))
        # Exact proof-producing interval tree; no inference from number of shards.
        # Each leaf supplies its actual theorem and both endpoint inequalities.
        def cover_tree(ss,indent=0):
            if len(ss)==1:
                a,b,n=ss[0]
                return f"exact ⟨{a},{b},by omega,by omega,{n}⟩"
            m=len(ss)//2; pivot=ss[m][0]
            a=cover_tree(ss[:m]);b=cover_tree(ss[m:])
            return f"by_cases hcut : r < {pivot}\n· "+a.replace("\n","\n  ")+"\n· "+b.replace("\n","\n  ")
        theorem(tag+"cover",f"(r : ℕ) (hlo : {lo} ≤ r) (hhi : r < {hi}) : ∃ a b, a ≤ r ∧ r < b ∧ shardPass {W} {A} {B} {tag}ps {tag}ts a b = true",cover_tree(shards))
        if lo==0 and hi==W:
            theorem(tag+"empty",f": acceptedCandidates {W} {A} {B} ({tag}ps.map SignTable.p) ({tag}ts.map SignTable.p) fundamentalBit = []",
              f"apply coveredShardsEmpty {tag}ps {tag}ts (by decide)\n· exact List.all_eq_true.mp {tag}pcheck\n· exact List.all_eq_true.mp {tag}tcheck\n· intro q hq\n  exact of_decide_eq_true (List.all_eq_true.mp {tag}period q hq)\n· intro r hr\n  exact {tag}cover r (by omega) hr")
        plan.append({"band":i+1,"A":A,"B":B,"y":y,"W":W,"lo":lo,"hi":hi,"prefix":ps,"tail":ts,"tag":tag,"shards":[[a,b,n] for a,b,n in shards]})
    if job=="pilot":
        # Positive control in the actual fast checker, plus exact reference
        # witness facts. Avoid full reference squarefree scan of 5M.
        A,B,y,W=BANDS[-1];ps=[p for p in primes(89) if W%(8 if p==2 else p)==0];ts=[p for p in primes(89) if p not in ps]
        declare("controlps",fmt(ps));declare("controlts",fmt(ts))
        res=5053620%W
        theorem("controlShape",": fastFundamental true 5053620 = true","decide +kernel",True)
        theorem("controlBudget",f": withinBand true 5053620 {A} {B} controlts (5053620*tableSupp true {res} controlps)=true","decide +kernel",True)
        theorem("controlReject",f": residuePass {W} {A} {B} controlps controlts true {res}=false","decide +kernel",True)
        # A one-bit corruption must fail the checked mask predicate.
        theorem("corruptMask",": tableCheck ⟨2,0,0⟩=false","decide +kernel",True)
    for root in roots: L.append("#print axioms "+root["name"])
    L.append("end FM06.QuadraticExecution")
    module="QuadPilot" if job=="pilot" else f"QuadGroup{int(job):02d}"
    (out/(module+".lean")).write_text("\n\n".join(L)+"\n")
    (out/"plan.json").write_text(json.dumps({"job":job,"module":module,"targets":plan,"roots":roots},indent=2)+"\n")
if __name__=="__main__":
    make(sys.argv[1],Path(sys.argv[2]))
