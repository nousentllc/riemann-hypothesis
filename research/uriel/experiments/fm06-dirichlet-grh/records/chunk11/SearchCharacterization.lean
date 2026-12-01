import BFSComplete
namespace FM06.Search
open Ankeny.Checker

/-- Exact criterion for the pinned executable search, for any list of multipliers. -/
theorem reaches_iff_closed {q : Nat} (hq : 1 < q) (gs : List Nat) :
    reachesAll q gs = true ↔
      ∀ P : Nat → Prop, P 1 → (∀ i, P i → ∀ g ∈ gs, P (i*g%q)) →
        ∀ i, i < q → Nat.Coprime i q → P i := by
  refine ⟨?_,reaches_of_closed hq⟩
  intro searched P one mul i bound unit
  have init : Inv P ((Array.replicate q false).setIfInBounds 1 true,[1]) := by
    constructor
    · intro j marked_j
      rcases marked_setIfInBounds _ _ _ marked_j with rfl|prev
      · exact one
      · by_cases hj : j < q <;> simp [marked,hj] at prev
    · intro j member
      simpa [List.mem_singleton.mp member] using one
  have good := inv_bfs q gs P (fun i g hi hg => mul i hi g hg) (q+1) _ _ init
  unfold reachesAll at searched
  have bit := List.all_eq_true.mp searched i (List.mem_range.mpr bound)
  exact good i (by simpa [unit.gcd_eq_one] using bit)

#check reaches_iff_closed
#print axioms reaches_iff_closed
end FM06.Search
