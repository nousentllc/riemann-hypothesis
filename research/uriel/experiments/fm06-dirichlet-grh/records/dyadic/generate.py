"""Emit the checked threshold at each anchor and join the resulting windows."""
import csv
from pathlib import Path
from explore import LOW

def main():
    rows=list(csv.DictReader(Path('cover.csv').open()))
    lines=['''import PrimeTable
namespace FM06.Dyadic
open LLS.Check
set_option maxRecDepth 60000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 4096
abbrev Window (i j : Nat) := ∀ q : Nat, 2^i ≤ q → q < 2^j → LLS.Good2 q

theorem join {i j k : Nat} (h : Window i j) (t : Window j k) : Window i k := by
  intro q hl hu
  rcases lt_or_ge q (2^j) with before | after
  · exact h q hl before
  · exact t q after hu

theorem window {i j t : Nat}
    (h : ∀ j, blockOK 64 (2^i) (2^j) = true ↔ j ≤ t) (hl : 3 ≤ 2^i) (hu : j ≤ t) :
    Window i j := blockOK_sound 64 (2^i) (2^j) (by decide) hl ((h j).2 hu)
''']
    chain=''
    for row in rows:
        i=int(row['left_exponent'])
        t=int(row['last_passing'])
        x=int(2*(i*LOW)**2)
        e=(x**1024).bit_length()-1
        lines += [f'private theorem data{i} (j : Nat) : point {i} j = witness {i} j {x} {e} :=',
                  f'  point_witness (i := {i}) (x := {x}) (e := {e}) (by decide +kernel) (by decide +kernel)',
                  '    (certify_bit (by decide +kernel) (by decide +kernel) (by decide +kernel)) j',
                  f'theorem threshold{i} (j : Nat) : blockOK 64 (2^{i}) (2^j) = true ↔ j ≤ {t} := by',
                  '  apply boundary',
                  f'  · simp only [fixed, data{i}, static_tab, slope_tab]',
                  '    decide +kernel',
                  f'  · rw [data{i}, margin_tab]',
                  '    decide +kernel',
                  f'  · rw [data{i}, margin_tab]',
                  '    decide +kernel',
                  f'private theorem w{i} : Window {i} {t} := window threshold{i} (by decide +kernel) (by decide)']
        chain=f'join ({chain}) w{i}' if chain else f'w{i}'
    lines += [f'theorem extended : Window 100 {t} := {chain}',
              'theorem whole : Window 100 2500 := by',
              '  intro q lo hi',
              f'  exact extended q lo (Nat.lt_of_lt_of_le hi (by decide +kernel : 2^2500 ≤ 2^{t}))',
              '#check whole','#print axioms whole','#print axioms extended']
    lines += ['#print axioms threshold'+r['left_exponent'] for r in rows]
    lines+=['end FM06.Dyadic']
    Path('Cover.lean').write_text('\n'.join(lines)+'\n')

if __name__=='__main__':
    main()
