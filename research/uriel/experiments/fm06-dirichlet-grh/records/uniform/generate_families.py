"""Generate shared endpoint comparisons, closed uniform proofs and the exact residual chunk statement."""
from fractions import Fraction as F
from itertools import groupby
from math import isqrt
from pathlib import Path
import json
from generate_chunk import preamble, source, rows12
from select_block import logs, constants
from render import literal


def endpoint_proofs(rows):
    pts=sorted({v for _,a,b,_,ok in rows if ok for v in (a,b)})
    s=preamble(['FastLogs'],'W03Uniform.Points')
    for p in pts:
        k=(p**1024).bit_length()-1
        s.extend([f'theorem e{p} : (({p} : Nat)^1024).log2 = {k} :=',
                  f'  certified_bits {p} 1024 {k} (by decide +kernel) (by decide +kernel) (by decide +kernel)'])
    s.append('end W03Uniform.Points');source('EndpointBits',s)


def families(rows):
    xs=sorted({x for _,_,_,x,ok in rows if ok})
    s=preamble(['EndpointBits','FamilyTools',*(f'Ces{x}' for x in xs)],'W03Uniform.Families')
    for x in xs:
        yes=[r for r in rows if r[-1] and r[3]==x]
        ub=literal(logs(yes[-1][2],1024)[1]);r=isqrt(x*4**20)
        data=', '.join([str(x)]+[literal(a) for a in (F(r,2**20),F(r+1,2**20),*logs(x,1024),F(0),F(0),constants(x)[-1])])
        s.extend([f'namespace N{x}',f'def base : BD := ⟨{data}⟩',
                  f'def anchor := endpoints base 0 {ub}',
                  f'theorem core_eq : coreData {x} = base := by',
                  '  unfold coreData',f'  simp only [show {x} < NP by decide, ite_true, C{x}.cesaro]',
                  '  unfold base','  congr 1 <;> decide +kernel',
                  'theorem side : sideOK anchor = true := by decide +kernel',
                  'theorem positive : unifOK anchor = true := by',
                  '  unfold unifOK','  rw [small_primes]','  decide +kernel',
                  'theorem slope_nn : 0 ≤ slope anchor := by decide +kernel'])
        for i,a,b,_,_ in yes:
            lo,hi=literal(logs(a,1024)[0]),literal(logs(b,1024)[1])
            s.extend([f'theorem b{i} : blockOK 1024 {a} {b} = true := by',
              f'  have ha : logLo {a} 1024 = {lo} := lo_bits Points.e{a} (by decide +kernel)',
              f'  have hb : logHi {b} 1024 = {hi} := hi_bits Points.e{b} (by decide +kernel)',
              f'  have hd := mkBD_endpoints (x := {x}) ha hb (by decide +kernel)',
              '  rw [core_eq] at hd',
              f'  apply via_uniform (d := endpoints anchor {lo} {hi}) hd (by decide +kernel) (by decide +kernel) (by decide)',
              f'  · exact move_side anchor _ _ side (by decide +kernel)',
              f'  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)'])
        s.append(f'end N{x}')
    s.append('end W03Uniform.Families');source('AllFamilies',s)


def literal_list(rows):
    return '['+', '.join(f'({a},{b})' for _,a,b,_,_ in rows)+']'


def reduction(rows):
    pos=[r for r in rows if r[-1]]
    neg=[r for r in rows if not r[-1]]
    runs=[list(g) for k,g in groupby(rows,key=lambda r:r[-1]) if k]
    s=preamble(['AllFamilies','ChunkTools'],'W03Uniform.Chunk12')
    names=[]; positives=[]; negatives=[]
    for valid,section in groupby(rows,key=lambda r:r[-1]):
        rs=list(section);group=positives if valid else negatives
        name=('run' if valid else 'openPart')+str(len(group))
        s.append(f'def {name} : BlockList := '+literal_list(rs))
        names.append(name);group.append(name)
    s.extend(['def ready : BlockList := '+' ++ '.join(positives),
              'def remaining : BlockList := '+' ++ '.join(negatives),
              'def schedule : BlockList := '+' ++ '.join(names),
              'def granted (p : Nat × Nat) := blockOK 1024 p.1 p.2 = true'])
    # A chain of explicit cons proofs avoids searching inside the full schedule for any block.
    s.extend(['theorem cons_ok {p : Nat × Nat} {xs : BlockList} (h : granted p) (ht : accepted 1024 xs) :',
              '    accepted 1024 (p::xs) := by','  intro q hq','  rcases List.mem_cons.mp hq with rfl | hm',
              '  · exact h','  · exact ht q hm',
              'theorem empty_ok : accepted 1024 [] := by intro p h; simp at h'])
    def chain(rs):
        tail='empty_ok'
        for i,a,b,x,_ in reversed(rs):tail=f'cons_ok (p := ({a},{b})) Families.N{x}.b{i} ({tail})'
        return tail
    s.extend(['theorem append_ok {xs ys : BlockList} (h : accepted 1024 xs) (k : accepted 1024 ys) :',
              '    accepted 1024 (xs ++ ys) := by','  intro p hp',
              '  rcases List.mem_append.mp hp with h₁ | h₂','  · exact h p h₁','  · exact k p h₂'])
    for j,rs in enumerate(runs):
        a,b=rs[0][1],rs[-1][2]
        s.extend([f'theorem run{j}_blocks : accepted 1024 run{j} :=','  '+chain(rs),
                  f'theorem run{j}_ok : checkChunk 1024 10 {a} {b} = true :=',
                  f'  chunk_of_linked _ _ _ _ run{j} (by decide) (by decide) (by decide +kernel)',
                  f'    run{j}_blocks (by decide +kernel)',
                  f'theorem run{j}_sound : ∀ q : Nat, {a} ≤ q → q < {b} → LLS.Good2 q :=',
                  f'  checkChunk_sound run{j}_ok'])
    comb="run0_blocks"
    for j in range(1,len(runs)):comb=f"append_ok ({comb}) run{j}_blocks"
    s.extend(['theorem ready_ok : accepted 1024 ready :=','  '+comb,
              'theorem left_or_ready (p : Nat × Nat) (hp : p ∈ schedule) : p ∈ remaining ∨ p ∈ ready := by',
              '  simp only [schedule, remaining, ready, List.mem_append] at hp ⊢','  tauto',
              'theorem reduced (rest : accepted 1024 remaining) : checkChunk 1024 10 (2^26) (2^27) = true := by',
              '  apply chunk_of_linked _ _ _ _ schedule (by decide) (by decide) (by decide +kernel) _ (by decide +kernel)',
              '  intro p hp','  rcases left_or_ready p hp with h | h','  · exact rest p h','  · exact ready_ok p h',
              '#check reduced','#print axioms reduced','#print axioms ready_ok'])
    for j in range(len(runs)):s.extend([f'#check run{j}_sound',f'#print axioms run{j}_ok',f'#print axioms run{j}_sound'])
    s.append('end W03Uniform.Chunk12')
    source('ChunkProgress',s)
    def summarize(rs):return dict(start=rs[0][1],end_exclusive=rs[-1][2],first_index=rs[0][0],
                                  last_index=rs[-1][0],blocks=len(rs),moduli=rs[-1][2]-rs[0][1])
    summary=dict(scheduled=len(rows),uniform_positive=len(pos),remaining=len(neg),
                 covered_moduli=sum(r[2]-r[1] for r in pos),whole_moduli=2**26,
                 runs=[summarize(rs) for rs in runs],cutoffs=sorted({r[3] for r in pos}))
    Path('chunk-plan.json').write_text(json.dumps(summary,indent=2)+'\n')


def main():
    rows=rows12()
    endpoint_proofs(rows);families(rows);reduction(rows)


if __name__=='__main__':main()
