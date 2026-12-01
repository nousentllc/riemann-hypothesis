import Data
namespace FM06.Dyadic.Arithmetic
open LLS.Check
-- Definitionally equal to the small table and evaluator in the semantic proof.
def entries : List PE := [⟨2, lowerBit 1024, upperBit 1024⟩, ⟨3, lowerBit 1623, upperBit 1623⟩, ⟨5, lowerBit 2377, upperBit 2377⟩, ⟨7, lowerBit 2874, upperBit 2874⟩, ⟨11, lowerBit 3542, upperBit 3542⟩, ⟨13, lowerBit 3789, upperBit 3789⟩, ⟨17, lowerBit 4185, upperBit 4185⟩, ⟨19, lowerBit 4349, upperBit 4349⟩, ⟨23, lowerBit 4632, upperBit 4632⟩, ⟨29, lowerBit 4974, upperBit 4974⟩, ⟨31, lowerBit 5073, upperBit 5073⟩, ⟨37, lowerBit 5334, upperBit 5334⟩, ⟨41, lowerBit 5486, upperBit 5486⟩, ⟨43, lowerBit 5556, upperBit 5556⟩, ⟨47, lowerBit 5687, upperBit 5687⟩]
def l53 := lowerBit 5865
def h53 := upperBit 5865
def staticTab (d : BD) : Bool :=
  decide (0 < l53) && decide (betHi d.x d.s1 d.s2 d.l2 l53 P0 ≤ k1 d.x d.s1 d.s2 d.l1) &&
  entries.all (peOK d)

def marginTab (d : BD) : Rat :=
  let bl := betLo d.x d.s1 d.s2 d.l1 h53 P0
  Bq d - betHi d.x d.s1 d.s2 d.l2 l53 P0*d.Lb -
    (entries.map fun e => pos (wOf d e - bl*e.lo)).sum

abbrev Row := Nat × Nat

-- A row supplies the floor and logarithm bin. The kernel checks both witnesses.
def valid (i : Nat) (row : Row) : Bool :=
  let x := row.1
  let e := row.2
  let d := witness i (i+1) x e
  decide ((2*low i*low i).floor.toNat = x) && decide (NP ≤ x) &&
  decide (x^MP ≠ 0) && decide (2^e ≤ x^MP) && decide (x^MP < 2^(e+1)) &&
  decide (0 ≤ d.La) && decide ((x : Rat) ≤ 2*d.La*d.La) && decide (64 ≤ x) &&
  sideOK d && staticTab d && decide (0 < marginTab d)


def walk : Nat → List Row → Bool
  | _, [] => true
  | i, r::rs => valid i r && walk (i+1) rs


end FM06.Dyadic.Arithmetic
