"""Emit one exact divisor certificate per cutoff, then link its original scheduled rows."""
from fractions import Fraction as F
from pathlib import Path
from math import isqrt,ceil
import sys,json

def main():
    prior=Path(sys.argv[1]).resolve();sys.path.insert(0,str(prior))
    from select_block import logs,constants,PRIMES
    from render import literal
    rows=json.loads(Path('rows.json').read_text())
    fams=json.loads(Path('families.json').read_text())
    pre=['open LLS.Check W03Uniform W03Analytic','set_option maxRecDepth 100000','set_option maxHeartbeats 12000000','set_option exponentiation.threshold 2048']
    for fam in fams:
        x,A,B,bn,t,cap,n,D,t9=(fam[k] for k in ['x','a','b','bn','t','cap','n','d','t9'])
        rs=[r for r in rows if r['x']==x];low,high=logs(x,1024)
        rt=isqrt(x*4**20);pc=constants(x)[-1]
        data=', '.join([str(x)]+[literal(f) for f in [F(rt,2**20),F(rt+1,2**20),low,high,F(0),F(0),pc]])
        s=['import SieveBridge',f'import C11Sum{x}']
        if fam['exceptions']:s.append('import Fallback11')
        s += [f'namespace FM06.C11.N{x}',*pre,f'def base : BD := ⟨{data}⟩',
             f'def anchor := endpoints base 0 {literal(logs(B,1024)[1])}',
             f'theorem core_eq : coreData {x} = base := by',
             f'  unfold coreData; simp only [show {x}<NP by decide,ite_true,Sum{x}.cesaro]',
             '  unfold base; congr 1 <;> decide +kernel',
             'theorem side : sideOK anchor = true := by decide +kernel',
             'theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel',
             'theorem weights_ok : wListOK anchor = true := by',
             '  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel',
             f'theorem room : (({bn-1}+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel']
        if n:
            z=F(1,x);lo,hi=F(rt,2**20),F(rt+1,2**20)
            k1=(lo+1+low/2)/(1+z-2/hi);k2=(hi+1+high/2)/(1+z-2/lo)
            kl=k1*(1-z)+low/2;ws=[]
            for p in PRIMES:
                if p>x:break
                l,h=logs(p,1024);up=(high-l/2)**2/2+2*k2*h/(p-1)
                ws.append((p,ceil((up+max(0,up-kl*l))*2**32)))
            s+=['def ws : List (Nat × Nat) := ['+', '.join(f'({p},{w})' for p,w in ws)+']',
                'theorem wt : wList anchor = ws := by rw [table anchor (by decide)]; decide +kernel']
        s += [f'theorem family (q : Nat) (lo : {A}≤q) (hi : q<{B}) :',
              f'    sumDiv q (wList anchor) 0 ≤ {bn-1} ∨ Ankeny.Checker.checkGen q {x}=true := by']
        if not n:
            s+=['  apply Or.inl',f'  apply (divisor_bound anchor {t} (by omega) (by omega)).trans',
                '  rw [excess_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel']
        else:
            s+=['  have cnt := selected_count anchor (q:=q) (by omega) (by omega)','  rw [wt] at cnt ⊢']
            acc=1
            for p in PRIMES[:n]:
                s+=[f'  by_cases h{p} : {p} ∣ q','  swap',f'  · exact Or.inl ((omit_bound ws {t9} cnt h{p}).trans (by decide +kernel))']
                if acc==1: prev=f'h{p}';acc=p;continue
                s +=[f'  have d{acc*p} : {acc*p} ∣ q := (show Nat.Coprime {acc} {p} by decide).mul_dvd_of_dvd_of_dvd {prev} h{p}']
                acc*=p;prev=f'd{acc}'
            start=A//D;stop=(B-1)//D;ex=fam['exceptions']
            condition=' || '.join(['decide (sumDiv z ws 0 ≤ '+str(bn-1)+')']+[f'(z == {e})' for e in ex])
            s += [f'  obtain ⟨k,rfl⟩ := {prev}',f'  have hk : {start}≤k ∧ k≤{stop} := by omega',
                f'  let j : Fin {stop-start+1} := ⟨k-{start},by omega⟩',
                f'  have tab : ∀ i : Fin {stop-start+1}, let z := {D}*(i.val+{start});',
                f'      (decide (z < {A}) || decide ({B} ≤ z) || {condition})=true := by decide +kernel',
                '  have test := tab j',f'  have eq : j.val+{start}=k := by dsimp [j]; omega',
                '  dsimp only at test','  rw [eq] at test',
                '  simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at test']
            s += ['  simp only [Nat.not_lt.mpr lo,Nat.not_le_of_lt hi,false_or,or_self] at test']
            if ex:
                assert len(ex)==1
                s += ['  rcases test with pass | eqQ','  · exact .inl pass',
                      f'  · apply Or.inr; rw [eqQ]; exact Q{ex[0]}.fallback']
            else:
                s+=['  exact .inl test']
        for r in rs:
            i,a,b=r['i'],r['a'],r['b'];la,lb=literal(logs(a,1024)[0]),literal(logs(b,1024)[1])
            s+=[f'theorem b{i} : blockOK 1024 {a} {b} = true := by',
                f'  have ha : logLo {a} 1024 = {la} := lo_bits (certified_bits _ _ {(a**1024).bit_length()-1} (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)',
                f'  have hb : logHi {b} 1024 = {lb} := hi_bits (certified_bits _ _ {(b**1024).bit_length()-1} (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)',
                f'  have hd := mkBD_endpoints (x:={x}) ha hb (by decide +kernel); rw [core_eq] at hd',
                '  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)',
                '    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))']
        s+=[f'end FM06.C11.N{x}']
        Path(f'Family{x}.lean').write_text('\n'.join(s)+'\n')
    s=['import Controls11',*(f'import Family{f["x"]}' for f in fams),'import ChunkTools','namespace FM06.C11',*pre,
       'theorem push {p : Nat × Nat} {xs : BlockList} (h : blockOK 1024 p.1 p.2 = true) (ht : accepted 1024 xs) : accepted 1024 (p::xs) := by',
       '  intro z hz; rcases List.mem_cons.mp hz with rfl|hm; exact h; exact ht z hm',
       'theorem join {xs ys : BlockList} (a : accepted 1024 xs) (b : accepted 1024 ys) : accepted 1024 (xs++ys) := by',
       '  intro z hz; exact (List.mem_append.mp hz).elim (a z) (b z)']
    names=[]
    for j,f in enumerate(fams):
        rs=[r for r in rows if r['x']==f['x']]
        s +=[f'def part{j} : BlockList := ['+', '.join(f"({r['a']},{r['b']})" for r in rs)+']',
             f'theorem partOK{j} : accepted 1024 part{j} :=']
        pr='(by intro z hz; simp at hz)'
        for r in reversed(rs):pr=f"(push (p:=({r['a']},{r['b']})) N{r['x']}.b{r['i']} {pr})"
        s+=['  '+pr];names.append(f'part{j}')
    def tree(xs,op):
        if len(xs)==1:return xs[0]
        k=len(xs)//2;return op(tree(xs[:k],op),tree(xs[k:],op))
    s+=['def schedule : BlockList := '+tree(names,lambda a,b:f'({a} ++ {b})'),
        'theorem all_blocks : accepted 1024 schedule := '+tree([iv.replace('part','partOK') for iv in names],lambda a,b:f'(join {a} {b})'),
        'theorem row_count : schedule.length = 711 := by decide +kernel',
        'theorem chunk11 : checkChunk 1024 10 (2^25) (2^26) = true :=',
        '  chunk_of_linked _ _ _ _ schedule (by decide) (by decide) (by decide +kernel) all_blocks (by rw [row_count]; decide)',
        'theorem chunk11_sound : ∀ q : Nat, 2^25 ≤ q → q < 2^26 → LLS.Good2 q := checkChunk_sound chunk11',
        '#check chunk11','#check chunk11_sound','#print axioms all_blocks','#print axioms row_count','#print axioms chunk11','#print axioms chunk11_sound','end FM06.C11']
    Path('Closed11.lean').write_text('\n'.join(s)+'\n')
if __name__=='__main__':main()
