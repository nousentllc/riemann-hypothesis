import Chunk0.TailCheck
import SeedLift

namespace FM06.Chunk0.CRT
open Ankeny.Checker FM06.Search LLS.Check

def budgetMisses (a b budget : Nat) (weights : List (Nat × Nat)) : List Nat :=
  (List.range' a (b-a)).filter fun q => decide (budget < sumDiv q weights 0)

theorem passes_or_mem {a b budget q : Nat} (weights : List (Nat × Nat))
    (lo : a ≤ q) (hi : q < b) :
    sumDiv q weights 0 ≤ budget ∨ q ∈ budgetMisses a b budget weights := by
  by_cases h : sumDiv q weights 0 ≤ budget
  · exact Or.inl h
  · apply Or.inr
    simp only [budgetMisses, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
    exact ⟨⟨lo, by omega⟩, Nat.lt_of_not_ge h⟩

theorem permitted {q x : Nat} {allowed : List Nat} (hx : x < 300)
    (checked : allowed.all ((candsB q x).take q).contains = true) :
    allowed ⊆ gensFor q x q := by
  rw [gensFor_lt300 q hx]
  intro p hp
  exact List.contains_iff_mem.mp (List.all_eq_true.mp checked p hp)

def wordsOK (q m : Nat) (allowed : List Nat) (words : List (List Nat)) : Bool :=
  words.all fun word => word.all (fun p => decide (p ∈ allowed)) &&
    decide (word.prod.Coprime q) && decide (word.prod % m = 1 % m)

theorem enlarge_with_mask {q m n rounds : Nat} {gs allowed : List Nat} {words : List (List Nat)}
    (old : Covers q gs m) (sub : allowed ⊆ gs) (dn : n ∣ q) (hn : 1 < n)
    (cop : m.Coprime n) (valid : wordsOK q m allowed words = true)
    (coverage : maskOK n (words.map fun w => w.prod % n) rounds = true) :
    Covers q gs (m*n) := by
  apply enlarge_seeds old sub dn hn cop (ws := words)
  change (wordsOK q m allowed words && reachesAll n (words.map fun w => w.prod % n)) = true
  exact Bool.and_eq_true_iff.mpr ⟨valid, reachesAll_of_maskOK hn _ rounds coverage⟩

#print axioms permitted
#print axioms enlarge_with_mask
#print axioms passes_or_mem
end FM06.Chunk0.CRT
