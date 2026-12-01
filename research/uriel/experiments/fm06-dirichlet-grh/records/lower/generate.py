"""Render reusable divisor and generator certificates for original upstream schedules."""
import argparse
from collections import defaultdict
from contextlib import chdir
from fractions import Fraction as F
import json
from math import isqrt
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from make_lifts import build
from scan import RANGES

OPTIONS = ['open LLS.Check W03Uniform W03Analytic',
           'set_option maxRecDepth 100000','set_option maxHeartbeats 20000000',
           'set_option exponentiation.threshold 2048']


def source(name, lines):
    Path(name+'.lean').write_text('\n'.join(lines)+'\n')


def bare(lines):
    return [s for s in lines if not s.startswith('import ')]


def vector(weights):
    return '['+', '.join(f'({p},{c})' for p,c in weights)+']'


def sum_namespace(chunk, x):
    return f'FM06.LowerSum{x}' if chunk == 10 else f'FM06.LowerSum{chunk}_{x}'


def gen_sums(chunk, cutoffs, cesaro):
    files={}
    for x in cutoffs:
        with TemporaryDirectory() as tmp, chdir(tmp):
            cesaro(x,700)
            s=Path(f'Ces{x}.lean').read_text()
            files[x]=bare(s.replace(f'W03Uniform.C{x}',sum_namespace(chunk,x)).splitlines())
    return files


def lift_module(chunk, fams, existing, primes, slow, seed):
    namespace=f'FM06.Lower.C{chunk}'
    out=['import SeedLift' if seed else ('import UnitLift' if slow else 'import FastLift')]
    if existing:
        out.append('import NextLifts')
    out+=[f'namespace {namespace}', 'open FM06.Search Ankeny.Checker',
          *OPTIONS]
    data={}
    known={v['q']:v['stages'] for v in json.loads(Path(f'seeds{chunk}.json').read_text())} if seed else {}
    for row in {z['q']:z for f in fams for z in f['hits']}.values():
        q,x=row['q'],row['x']
        if q in existing:
            assert x==existing[q]
            continue
        ss=known[q] if seed else build(q,x,primes)
        data[str(q)]=ss
        ps=sorted({p for s in ss for w in s['words'] for p in w})
        out += [f'namespace Q{q}', f'def allowed : List Nat := {ps}',
                f'abbrev gs := gensFor {q} {x} {q}',
                'theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)',
                f'theorem level1 : Covers {q} gs 1 := initial_cover _ _']
        enlarge='enlarge_seeds' if seed else ('enlarge' if slow else 'enlarge_residue')
        for stage in ss:
            m,n,ws=stage['m'],stage['n'],stage['words']
            out += [f'def words{m} : List (List Nat) := {ws}',
                    f'theorem level{m*n} : Covers {q} gs {m*n} :=',
                    f'  {enlarge} (n:={n}) (ws:=words{m}) level{m} ok (by decide) (by decide) (by decide) (by decide +kernel)']
        out += [f'theorem fallback : checkGen {q} {x} = true := check_of_cover (by decide) level{q}',
                '#print axioms fallback', f'end Q{q}']
    out.append(f'end {namespace}')
    source(f'LowerLift{chunk}',out)
    Path(f'lifts{chunk}.json').write_text(json.dumps(data,separators=(',',':'))+'\n')


def familysrc(chunk,fam,existing,logs,constants,lit,packed):
    x,a,b,budget=(fam[k] for k in ['x','a','b','budget'])
    low,high=logs(x,1024)
    rt=isqrt(x*4**20)
    pc=constants(x)[-1]
    data=', '.join([str(x)]+[lit(f) for f in [F(rt,2**20),F(rt+1,2**20),low,high,F(0),F(0),pc]])
    ns=f'FM06.Lower.C{chunk}.N{x}'
    out=[f'namespace {ns}',*OPTIONS,'open FM06.C11',
         f'def base : BD := ⟨{data}⟩',
         f'def anchor : BD := endpoints base 0 {lit(logs(b,1024)[1])}',
         f'theorem core_eq : coreData {x} = base := by',
         f'  unfold coreData; simp only [show {x}<NP by decide,ite_true,{sum_namespace(chunk,x)}.cesaro]',
         '  unfold base; congr 1 <;> decide +kernel',
         'theorem side : sideOK anchor = true := by decide +kernel',
         'theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel',
         'theorem weights_ok : wListOK anchor = true := by',
         '  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel',
         f'theorem room : (({budget}+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel',
         'def weights : List (Nat × Nat) := '+vector(fam['weights']),
         'theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel',
         f'theorem candidates_eq : FM06.FiniteSieve.bad {a} {b} {budget} 8 weights = {[z["q"] for z in fam["hits"]]} := by decide +kernel',
         f'theorem family (q : Nat) (lo : {a}≤q) (hi : q<{b}) :',
         f'    sumDiv q (wList anchor) 0 ≤ {budget} ∨ Ankeny.Checker.checkGen q {x}=true := by',
         '  have cnt := selected_count anchor (q:=q) (by omega) (by omega)',
         '  rw [same_weights] at cnt ⊢',
         f'  rcases FM06.FiniteSieve.passes_or_mem (budget:={budget}) weights lo hi cnt with good | bad',
         '  · exact .inl good',
         '  · rw [candidates_eq] at bad']
    hits=[z['q'] for z in fam['hits']]
    if not hits:
        out+=['    simp at bad']
    else:
        out+=['    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad',
              '    apply Or.inr',
              '    rcases bad with ' + ' | '.join('rfl' for _ in hits)]
        for q in hits:
            fallback=(f'FM06.C10Pilot.Q{q}.fallback' if q in existing else f'Q{q}.fallback')
            out+=[f'    · exact {fallback}']
    if packed:
        data=', '.join(f"⟨{r['a']},{r['b']},{(r['a']**1024).bit_length()-1},{(r['b']**1024).bit_length()-1}⟩" for r in fam['rows'])
        out += [f'def rowData : List FM06.LowerRows.Row := [{data}]',
                f'theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor {a} {b}) = true := by decide +kernel',
                'def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair',
                'theorem all_blocks : accepted 1024 blocks :=',
                '  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)',
                '    weights_ok positiveK room rowDataOK family']
    else:
        for row in fam['rows']:
            i,l,u=row['i'],row['a'],row['b']
            out += [f'theorem b{i} : blockOK 1024 {l} {u} = true := by',
                    f'  have ha : logLo {l} 1024 = {lit(logs(l,1024)[0])} := lo_bits (certified_bits _ _ {(l**1024).bit_length()-1} (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)',
                    f'  have hb : logHi {u} 1024 = {lit(logs(u,1024)[1])} := hi_bits (certified_bits _ _ {(u**1024).bit_length()-1} (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)',
                    f'  have hd := mkBD_endpoints (x:={x}) ha hb (by decide +kernel); rw [core_eq] at hd',
                    '  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)',
                    '    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))']
    out+=['end '+ns]
    return out


def balanced(xs, f):
    if len(xs)==1:
        return xs[0]
    mid=len(xs)//2
    return f(balanced(xs[:mid],f),balanced(xs[mid:],f))


def schedule(chunk, fams, modules, packed):
    a,b=RANGES[chunk]
    ns=f'FM06.Lower.C{chunk}'
    out=[*(f'import {m}' for m in modules),'import ChunkTools',f'namespace {ns}',*OPTIONS,
         'theorem push {p : Nat × Nat} {xs : BlockList} (h : blockOK 1024 p.1 p.2 = true) (ht : accepted 1024 xs) : accepted 1024 (p::xs) := by',
         '  intro z hz; rcases List.mem_cons.mp hz with rfl|hm; exact h; exact ht z hm',
         'theorem join {xs ys : BlockList} (a : accepted 1024 xs) (b : accepted 1024 ys) : accepted 1024 (xs++ys) := by',
         '  intro z hz; exact (List.mem_append.mp hz).elim (a z) (b z)']
    names=[]
    num=0
    for j,f in enumerate(fams):
        rs=f['rows'];x=f['x'];num+=len(rs)
        if packed:
            out += [f'def part{j} : BlockList := N{x}.blocks',
                    f'theorem partOK{j} : accepted 1024 part{j} := N{x}.all_blocks']
        else:
            s=', '.join(f"({r['a']},{r['b']})" for r in rs)
            out += [f'def part{j} : BlockList := [{s}]',f'theorem partOK{j} : accepted 1024 part{j} :=']
            proof='(by intro z hz; simp at hz)'
            for r in reversed(rs):
                proof=f"(push (p:=({r['a']},{r['b']})) N{x}.b{r['i']} {proof})"
            out.append('  '+proof)
        names.append(f'part{j}')
    out += ['def schedule : BlockList := '+balanced(names,lambda x,y:f'({x} ++ {y})'),
            'theorem all_blocks : accepted 1024 schedule := '+balanced([v.replace('part','partOK') for v in names],lambda x,y:f'(join {x} {y})'),
            f'theorem row_count : schedule.length = {num} := by decide +kernel',
            f'theorem closed : checkChunk 1024 10 {a} {b} = true :=',
            '  chunk_of_linked _ _ _ _ schedule (by decide) (by decide) (by decide +kernel) all_blocks (by rw [row_count]; decide)',
            f'theorem sound : ∀ q : Nat, {a} ≤ q → q < {b} → LLS.Good2 q := checkChunk_sound closed',
            '#check closed','#check sound','#print axioms all_blocks','#print axioms row_count',
            '#print axioms closed','#print axioms sound','end '+ns]
    source(f'LowerClosed{chunk}',out)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('uniform',type=Path)
    ap.add_argument('pilot',type=Path)
    ap.add_argument('chunks',type=int,nargs='+')
    ap.add_argument('--batch',type=int,default=4)
    ap.add_argument('--packed',action='store_true')
    ap.add_argument('--prefix',default=None)
    ap.add_argument('--families-only',action='store_true')
    ap.add_argument('--seed-lift',action='store_true')
    ap.add_argument('--slow-lift',action='store_true')
    args=ap.parse_args()
    sys.path.insert(0,str(args.uniform.resolve()))
    from select_block import logs, constants, PRIMES
    from generate_chunk import cesaro
    from render import literal
    pilot={r['q']:r['cutoff'] for r in json.loads(args.pilot.read_text())['exceptions']}
    for chunk in args.chunks:
        fams=json.loads(Path(f'survey{chunk}.json').read_text())
        already=pilot if chunk==10 else {}
        if not args.families_only:
            lift_module(chunk,fams,already,PRIMES,args.slow_lift or chunk==10,args.seed_lift)
        sums=gen_sums(chunk,[f['x'] for f in fams],cesaro)
        modules=[]
        for i in range(0,len(fams),args.batch):
            fs=fams[i:i+args.batch]
            prefix=args.prefix or ('PackedFamily' if args.packed else 'LowerFamily')
            name=f'{prefix}{chunk}_{i//args.batch:02}'
            text=['import CaseSieve','import FastPrimeTable',f'import LowerLift{chunk}']
            if args.packed:
                text.append('import FamilyRows')
            for f in fs:
                text+=sums[f['x']]+familysrc(chunk,f,already,logs,constants,literal,args.packed)
            source(name,text)
            modules.append(name)
        schedule(chunk,fams,modules,args.packed)
        print(chunk,len(fams),len(modules),len({z['q'] for f in fams for z in f['hits']}),flush=True)


if __name__=='__main__':
    main()
