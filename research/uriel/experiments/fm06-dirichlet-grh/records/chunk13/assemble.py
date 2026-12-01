"""Join all 834 canonical suffix blocks and both independent first-block proofs."""
from pathlib import Path
import sys,json

ROOTS=['split_left','split_right','after_split_fails','unsplit_uniform_fails','suffix','split_range','original_first','chunk13','chunk13_sound']

def main():
    prior=Path(sys.argv[1]).resolve()
    sys.path.insert(0,str(prior))
    from select_block import logs
    from render import literal
    batches=json.loads(Path('batches.json').read_text())
    mod=['import Route13','import Fallback13','import SplitData']+['import '+m for m in sorted({r[4] for r in batches})]
    mod+=['namespace FM06.C13','open LLS.Check FM06.Dyadic W03Uniform',
          'set_option exponentiation.threshold 4096','set_option maxRecDepth 60000',
          'theorem split_left : UniformBlock 134217728 139686483 := valid_sound (a := 134217728) (r := split0) splitCheck0',
          'theorem split_right : UniformBlock 139686483 142606336 := valid_sound (a := 139686483) (r := split1) splitCheck1']
    for name,b in [('after_split_fails',139686484),('unsplit_uniform_fails',142606336)]:
        a=2**27;lo=literal(logs(a,1024)[0]);hi=literal(logs(b,1024)[1])
        mod += [f'theorem {name} : unifOK (mkBD 1024 {a} {b}) = false := by',
            f'  have ha : logLo {a} 1024 = {lo} := lo_bits (certified_bits {a} 1024 27648 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)',
            f'  have hb : logHi {b} 1024 = {hi} := hi_bits (certified_bits {b} 1024 {(b**1024).bit_length()-1} (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)',
            '  have hd := mkBD_endpoints (x := 700) ha hb (by decide +kernel)',
            '  rw [Families.N700.core_eq] at hd','  rw [hd, test_eq]',
            '  change (_ && decide (0 < FM06.Dyadic.margin _)) = false',
            '  rw [margin_tab]','  have hn : ¬ 0 < marginTab (endpoints Families.N700.base '+lo+' '+hi+') := by decide +kernel',
            '  simp only [hn,decide_false,Bool.and_false]']
    for j,k,a,b,_ in batches:
        mod.append(f'private theorem section{j} : Route UniformBlock {a} {b} {k-j} := fromWalk rows{j} check{j}')
    def combine(xs):
        if len(xs)==1:return f'section{xs[0][0]}'
        n=len(xs)//2
        return f'(join {combine(xs[:n])} {combine(xs[n:])})'
    mod+=['theorem suffix : Route UniformBlock 142606336 hi 834 := '+combine(batches),
          'theorem suffix_ok : checkChunk 1024 4 142606336 hi = true := chunk_route (project suffix) (by decide) (by decide +kernel)',
          'theorem split_range (q : Nat) (lo : 2^27 ≤ q) (up : q < 2^100) : LLS.Good2 q := by',
          '  by_cases h : q < 139686483',
          '  · exact blockOK_sound 1024 _ _ (by decide) (by decide) split_left.2 q lo h',
          '  by_cases k : q < 142606336',
          '  · exact blockOK_sound 1024 _ _ (by decide) (by decide) split_right.2 q (by omega) k',
          '  exact checkChunk_sound suffix_ok q (by omega) up',
          'theorem chunk13 : checkChunk 1024 4 (2^27) (2^100) = true := by',
          '  have h : Route edge (2^27) hi 835 := .step (by decide +kernel) (by decide +kernel) original_first (project suffix)',
          '  exact chunk_route h (by decide) (by decide +kernel)',
          'theorem chunk13_sound : ∀ q : Nat, 2^27 ≤ q → q < 2^100 → LLS.Good2 q := checkChunk_sound chunk13']
    for name in ROOTS:
        mod+=['#check '+name,'#print axioms '+name]
    Path('Closed13.lean').write_text('\n'.join(mod+['end FM06.C13'])+'\n')
if __name__=='__main__':main()
