"""Emit closed logarithm witnesses and a shared 15-prime table."""
from pathlib import Path
from select_block import PRIMES

def main():
    primes=[p for p in PRIMES if p<=53]
    s=['import Data','import Boundary','namespace FM06.Dyadic','open LLS.Check',
       'set_option maxRecDepth 60000']
    for p in primes:
        e=(p**1024).bit_length()-1
        s += [f'theorem bit{p} : ({p}^MP : Nat).log2 = {e} := certify_bit (by decide +kernel) (by decide +kernel) (by decide +kernel)']
    def pe(p):
        e=(p**1024).bit_length()-1
        return f'⟨{p}, lowerBit {e}, upperBit {e}⟩'
    s += ['def entries : List PE := ['+', '.join(pe(p) for p in primes[:-1])+']',
          'theorem entries_ok : ps.map mkPE = entries := by',
          '  simp only [ps, entries, List.map_cons, List.map_nil, mkPE, logLo, logHi, lowerBit, upperBit, '+', '.join('bit'+str(p) for p in primes[:-1])+']']
    e=(53**1024).bit_length()-1
    s += [f'def l53 := lowerBit {e}',f'def h53 := upperBit {e}',
          'theorem l53_ok : logLo P0 MP = l53 := by unfold logLo P0 l53 lowerBit; rw [bit53]',
          'theorem h53_ok : logHi P0 MP = h53 := by unfold logHi P0 h53 upperBit; rw [bit53]']
    s += ['''
def staticTab (d : BD) : Bool :=
  decide (0 < l53) && decide (betHi d.x d.s1 d.s2 d.l2 l53 P0 ≤ k1 d.x d.s1 d.s2 d.l1) &&
  entries.all (peOK d)
theorem static_tab (d : BD) : static d = staticTab d := by
  unfold static staticTab
  rw [← entries_ok, List.all_map, l53_ok]
  rfl

def marginTab (d : BD) : Rat :=
  let bl := betLo d.x d.s1 d.s2 d.l1 h53 P0
  Bq d - betHi d.x d.s1 d.s2 d.l2 l53 P0*d.Lb -
    (entries.map fun e => pos (wOf d e - bl*e.lo)).sum
theorem margin_tab (d : BD) : margin d = marginTab d := by
  unfold margin marginTab
  simp only [← entries_ok, List.map_map, l53_ok, h53_ok]
  rfl

theorem slope_tab (d : BD) : slope d =
    k2 d.x d.s1 d.s2 d.l2 + betHi d.x d.s1 d.s2 d.l2 l53 P0 := by
  unfold slope
  rw [l53_ok]
end FM06.Dyadic''']
    Path('PrimeTable.lean').write_text('\n'.join(s)+'\n')

if __name__=='__main__':
    main()
