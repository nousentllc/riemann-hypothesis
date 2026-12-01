import Chunk0CRT
import OrderPrimitive

namespace FM06.Chunk0.CRT
open Ankeny.Checker FM06.Search

theorem lift_from_reaches {q m n : Nat} {gs allowed : List Nat} {words : List (List Nat)}
    (old : Covers q gs m) (sub : allowed ⊆ gs) (dn : n ∣ q) (hn : 1 < n)
    (cop : m.Coprime n) (valid : wordsOK q m allowed words = true)
    (coverage : reachesAll n (words.map fun w => w.prod % n) = true) :
    Covers q gs (m*n) := by
  apply enlarge_seeds old sub dn hn cop (ws := words)
  change (wordsOK q m allowed words && reachesAll n (words.map fun w => w.prod % n)) = true
  exact Bool.and_eq_true_iff.mpr ⟨valid, coverage⟩

theorem closeN_succ_right (q : Nat) (gs : List Nat) (n state : Nat) :
    closeN q gs (n + 1) state = sweep q gs (closeN q gs n state) := by
  induction n generalizing state with
  | zero => rfl
  | succ n ih =>
    change closeN q gs (n + 1) (sweep q gs state) =
      sweep q gs (closeN q gs n (sweep q gs state))
    exact ih _

#print axioms lift_from_reaches
#print axioms closeN_succ_right
end FM06.Chunk0.CRT
