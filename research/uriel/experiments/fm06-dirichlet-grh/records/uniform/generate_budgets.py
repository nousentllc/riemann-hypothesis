"""Emit exact eight-factor certificates for the remaining blocks of the original chunk."""
from fractions import Fraction as F
from math import isqrt,ceil
from pathlib import Path
from itertools import groupby
from generate_chunk import preamble,source,rows12,cesaro
from select_block import logs,constants,PRIMES
from audit_envelope import envelope
from render import literal


def weight_data():
    ns='W03Uniform.WeightData'
    s=preamble(['WeightTable'],ns)
    ps=[p for p in PRIMES if p<=700]
    es=', '.join(f'⟨{p},{literal(logs(p,1024)[0])},{literal(logs(p,1024)[1])}⟩' for p in ps)
    s.append(f'def entries : List PE := [{es}]')
    for p in ps:
        k=(p**1024).bit_length()-1
        s.extend([f'theorem hi{p} : logHi {p} MP = {literal(logs(p,1024)[1])} :=',
                  f'  hi_bits (certified_bits {p} MP {k} (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)'])
    tail='rfl'
    for p in reversed(ps):tail=f'pe_cons Tables.l{p} hi{p} ({tail})'
    s.extend(['theorem table_eq : (primesL.filter (· ≤ 700)).map mkPE = entries := by',
              '  rw [Tables.primes_eq]','  exact '+tail,f'end {ns}'])
    source('WeightData',s)


def remainder_bits(rows):
    ns='W03Uniform.CapPoints'
    pts=sorted({p for _,a,b,_,ok in rows if not ok for p in (a,b)})
    s=preamble(['FastLogs'],ns)
    for n in pts:
        k=(n**1024).bit_length()-1
        s.extend([f'theorem e{n} : (({n}:Nat)^1024).log2 = {k} :=',
                  f'  certified_bits {n} 1024 {k} (by decide +kernel) (by decide +kernel) (by decide +kernel)'])
    s.append(f'end {ns}');source('RemainderBits',s)


def threshold_for(x):
    r=isqrt(x*4**20);s,t=F(r,2**20),F(r+1,2**20)
    u,v=logs(x,1024);z=F(1,x);loK=(s+1+u/2)/(1+z-2/t);hiK=(t+1+v/2)/(1+z-2/s)
    kl=loK*(1-z)+u/2
    vals=[]
    for p in PRIMES:
        if p>x:break
        l,h=logs(p,1024);up=(v-l/2)**2/2+2*hiK*h/(p-1)
        vals.append(ceil((up+max(0,up-kl*l))*2**32))
    vals.sort(reverse=True)
    cap,_,_=envelope(x);threshold=vals[7]
    assert threshold*8+sum(max(0,w-threshold) for w in vals)==cap
    return threshold,cap


def budget_families(rows):
    left=[r for r in rows if not r[-1]]
    xs=sorted({r[3] for r in left});batches=[]
    for off in range(0,len(xs),7):
        group=xs[off:off+7];module=f'BudgetBatch{off//7}';batches.append(module)
        ns='W03Uniform.Budgets'
        s=preamble(['BudgetBridge','WeightData','RemainderBits',*(f'Ces{x}' for x in group)],ns)
        for x in group:
            if x<688:cesaro(x,700)
            rs=[r for r in left if r[3]==x]
            ub=literal(logs(rs[-1][2],1024)[1]);r=isqrt(x*4**20);t,cap=threshold_for(x)
            data=', '.join([str(x)]+[literal(a) for a in (F(r,2**20),F(r+1,2**20),*logs(x,1024),F(0),F(0),constants(x)[-1])])
            s.extend([f'namespace N{x}',f'def base : BD := ⟨{data}⟩',f'def anchor := endpoints base 0 {ub}',
                      f'theorem core_eq : coreData {x} = base := by',
                      '  unfold coreData',f'  simp only [show {x} < NP by decide, ite_true, C{x}.cesaro]',
                      '  unfold base','  congr 1 <;> decide +kernel',
                      'theorem side : sideOK anchor = true := by decide +kernel',
                      'theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel',
                      'theorem weight_ok : wListOK anchor = true := by',
                      '  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]','  decide +kernel',
                      f'theorem ceiling_cost : 8*{t} + excess anchor {t} ≤ {cap} := by',
                      '  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]','  decide +kernel',
                      f'theorem budget_room : (({cap}+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel'])
            for i,a,b,_,_ in rs:
                lo,hi=literal(logs(a,1024)[0]),literal(logs(b,1024)[1])
                s.extend([f'theorem b{i} : blockOK 1024 {a} {b} = true := by',
                          f'  have ha : logLo {a} 1024 = {lo} := lo_bits CapPoints.e{a} (by decide +kernel)',
                          f'  have hb : logHi {b} 1024 = {hi} := hi_bits CapPoints.e{b} (by decide +kernel)',
                          f'  have hd := mkBD_endpoints (x := {x}) ha hb (by decide +kernel)',
                          '  rw [core_eq] at hd',
                          f'  exact via_cap (t := {t}) (cap := {cap}) anchor hd (by decide) (by decide) (by decide)',
                          '    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)',
                          '    (by decide) weight_ok positive_k ceiling_cost budget_room'])
            s.append(f'end N{x}')
        s.append(f'end {ns}');source(module,s)
    return batches


def full(rows,batches):
    ns='W03Uniform.Chunk12'
    s=preamble(['ChunkProgress',*batches],ns)
    j=0
    for valid,section in groupby(rows,key=lambda r:r[-1]):
        if valid:continue
        rs=list(section)
        # Split lengthy cons chains for predictable elaboration, retaining definitional list identities.
        blocksize=24
        groups=[rs[i:i+blocksize] for i in range(0,len(rs),blocksize)]
        for k,grp in enumerate(groups):
            pairs=', '.join(f'({a},{b})' for _,a,b,_,_ in grp)
            tail='empty_ok'
            for i,a,b,x,_ in reversed(grp):
                tail=f'cons_ok (p := ({a},{b})) Budgets.N{x}.b{i} ({tail})'
            s.extend([f'def part{j}_{k} : BlockList := [{pairs}]',f'theorem ok{j}_{k} : accepted 1024 part{j}_{k} :=','  '+tail])
        chain=f'ok{j}_0'
        for k in range(1,len(groups)):chain=f'append_ok ({chain}) ok{j}_{k}'
        pieces=' ++ '.join(f'part{j}_{k}' for k in range(len(groups)))
        s.extend([f'theorem openPart{j}_ok : accepted 1024 openPart{j} := by',f'  change accepted 1024 ({pieces})','  exact '+chain])
        j+=1
    chain='openPart0_ok'
    for k in range(1,j):chain=f'append_ok ({chain}) openPart{k}_ok'
    s.extend(['theorem remaining_ok : accepted 1024 remaining :=','  '+chain,
              'theorem chunk12_ok : checkChunk 1024 10 (2^26) (2^27) = true := reduced remaining_ok',
              'theorem chunk12_sound : ∀ q : Nat, 2^26 ≤ q → q < 2^27 → LLS.Good2 q := checkChunk_sound chunk12_ok',
              '#check chunk12_ok','#check chunk12_sound','#print axioms remaining_ok','#print axioms chunk12_ok',
              '#print axioms chunk12_sound',f'end {ns}']);source('FullChunk',s)


def main():
    rows=rows12()
    weight_data();remainder_bits(rows)
    full(rows,budget_families(rows))


if __name__=='__main__':main()
