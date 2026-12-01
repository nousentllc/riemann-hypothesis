"""Generate negative controls for the actual budget and the uniform test on both fallback rows."""
from pathlib import Path
import json,sys
def main():
    sys.path.insert(0,str(Path(sys.argv[1]).resolve()))
    from select_block import logs
    from render import literal
    rows=json.loads(Path('rows.json').read_text())
    out=['import Family603','import Family610','import PrimeTable','namespace FM06.C11','open W03Uniform LLS.Check FM06.Dyadic','set_option maxRecDepth 80000','set_option maxHeartbeats 12000000']
    for exc in json.loads(Path('exceptions.json').read_text()):
        r=rows[exc['row']];a,b,x,q,bn,c=r['a'],r['b'],r['x'],exc['q'],r['bn'],exc['cost']
        lo,hi=literal(logs(a,1024)[0]),literal(logs(b,1024)[1]);d=f'endpoints N{x}.base {lo} {hi}'
        out += [f'theorem control{q} : let d := mkBD 1024 {a} {b};',
            f'    unifOK d = false ∧ (Bq d*(SC : Rat)).floor.toNat = {bn} ∧ sumDiv {q} (wList d) 0 = {c} ∧ {bn} ≤ {c} := by',
            '  dsimp only',
            f'  have la : logLo {a} 1024 = {lo} := lo_bits (certified_bits _ _ {(a**1024).bit_length()-1} (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)',
            f'  have lb : logHi {b} 1024 = {hi} := hi_bits (certified_bits _ _ {(b**1024).bit_length()-1} (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)',
            f'  have hd := mkBD_endpoints (x:={x}) la lb (by decide +kernel); rw [N{x}.core_eq] at hd',
            '  rw [hd]','  refine ⟨?_,by decide +kernel,?_,by decide⟩',
            '  · rw [test_eq]','    change (_ && decide (0 < FM06.Dyadic.margin _)) = false','    rw [margin_tab]',
            f'    have neg : ¬ 0 < marginTab ({d}) := by decide +kernel',
            '    simp only [neg,decide_false,Bool.and_false]',
            f'  · change sumDiv {q} (wList N{x}.anchor) 0 = _',f'    rw [N{x}.wt]; decide +kernel',f'#print axioms control{q}']
    Path('Controls11.lean').write_text('\n'.join(out+['end FM06.C11'])+'\n')
if __name__=='__main__':main()
