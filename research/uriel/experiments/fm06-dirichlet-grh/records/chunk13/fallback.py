"""Specialize the prior eight-prime proof to the actual nine-prime product and the first block."""
from pathlib import Path
import sys,json

def main():
    prior=Path(sys.argv[1]).resolve()
    sys.path.insert(0,str(prior))
    from select_block import logs
    from generate_budgets import threshold_for
    from audit_envelope import envelope
    from render import literal
    a,b=2**27,142606336
    t,cap=threshold_for(700)
    _,base,k=envelope(700)
    bn=int((base-k*logs(b,1024)[1])*2**32)
    assert cap<bn
    Path('divisor-budget.json').write_text(json.dumps(dict(a=a,b=b,x=700,t=t,cap=cap,budget=bn,room=bn-cap),indent=2)+'\n')
    old=(prior/'EightFactors.lean').read_text()
    proof=old[old.index('theorem at_most_eight'):old.index('end W03Uniform')].replace('q < 2^27','q < 223092870').replace('theorem at_most_eight','theorem eight')
    old=(prior/'CapBridge.lean').read_text()
    cap_lemma=old[old.index('theorem divisor_bound'):old.index('theorem allQ_of_range')].replace('q < 2^27','q < 223092870').replace('at_most_eight hpos','eight hpos').replace('theorem divisor_bound','theorem capBound')
    text='import BudgetBridge\nimport WeightData\nimport AllFamilies\nnamespace FM06.C13\nopen W03Uniform W03Analytic LLS.Check\n'+proof+cap_lemma
    lo,hi=literal(logs(a,1024)[0]),literal(logs(b,1024)[1])
    text+=f'''set_option maxRecDepth 80000
set_option maxHeartbeats 10000000
def originalData := endpoints Families.N700.base {lo} {hi}
theorem original_first : blockOK 1024 {a} {b} = true := by
  let d := originalData
  have ha : logLo {a} 1024 = {lo} :=
    lo_bits (certified_bits {a} 1024 {(a**1024).bit_length()-1} (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi {b} 1024 = {hi} :=
    hi_bits (certified_bits {b} 1024 {(b**1024).bit_length()-1} (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x := 700) ha hb (by decide +kernel)
  rw [Families.N700.core_eq] at hd
  have cost : 8*{t} + excess d {t} ≤ {cap} := by
    rw [excess_entries, slice_entries d.x (by decide), WeightData.table_eq]
    decide +kernel
  have weights : wListOK d = true := by
    rw [ok_entries, slice_entries d.x (by decide), WeightData.table_eq]
    decide +kernel
  apply via_divisors {a} {b} d {bn} (wList d) hd (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide) weights (by decide +kernel) (by decide +kernel) rfl
  apply allQ_of_range
  intro q lo up
  apply decide_eq_true
  exact ((capBound d {t} (by omega) (by omega)).trans cost).trans_lt (by decide)
#print axioms original_first
end FM06.C13
'''
    Path('Fallback13.lean').write_text(text)
if __name__=='__main__':main()
