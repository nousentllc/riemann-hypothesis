"""Emit a finite cover and first-failure controls for Lean to check against LLS."""
import csv
from pathlib import Path

def main():
    rows = list(csv.DictReader(Path('cover.csv').open()))
    header = '''import Dyadic
import LLS.Bach2.Sound
namespace FM06.Dyadic
open LLS.Check
set_option maxRecDepth 60000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 4096

abbrev Window (i j : Nat) := ∀ q : Nat, 2^i ≤ q → q < 2^j → LLS.Good2 q

theorem window_of_check {i j : Nat} (h : checked i j = true) (hl : 3 ≤ 2^i) : Window i j :=
  blockOK_sound 64 (2^i) (2^j) (by decide) hl (block h)

theorem join {i j k : Nat} (h : Window i j) (t : Window j k) : Window i k := by
  intro q hl hu
  rcases lt_or_ge q (2^j) with before | after
  · exact h q hl before
  · exact t q after hu

theorem rejected {i j : Nat} (hx : NP ≤ (point i j).x) (h64 : 64 ≤ (point i j).x)
    (h : test (point i j) = false) : blockOK 64 (2^i) (2^j) = false := by
  unfold blockOK
  rw [point_eq, test_eq, h]
  simp [Nat.not_lt.mpr hx, Nat.not_lt.mpr h64]
'''
    lines=[header]
    chain=''
    for row in rows:
        i=int(row['left_exponent'])
        j=int(row['right_exponent'])
        lim=int(row['last_passing'])
        lines += [f'theorem w{i} : Window {i} {j} := window_of_check (by decide +kernel) (by decide +kernel)']
        if lim!=j:
            lines += [f'theorem extended{i} : blockOK 64 (2^{i}) (2^{lim}) = true := block (by decide +kernel : checked {i} {lim} = true)']
        lines += [f'theorem fail{i} : blockOK 64 (2^{i}) (2^{lim+1}) = false :=',
                  f'  rejected (i := {i}) (j := {lim+1}) (by decide +kernel) (by decide +kernel) (by decide +kernel)']
        chain=f'join ({chain}) w{i}' if chain else f'w{i}'
    lines += [f'theorem whole : Window 100 2500 := {chain}', '#check whole','#print axioms whole','end FM06.Dyadic']
    Path('Cover.lean').write_text('\n'.join(lines)+'\n')

if __name__=='__main__':
    main()
