import Ces700
import Ces705
import LLS.Bach2.Sound
namespace FM06.C13
open LLS.Check

private theorem lambda_nn (n : Nat) : 0 ≤ lamLo n := by
  rw [W03Analytic.lam_from]
  unfold W03Analytic.lamFrom
  split
  · split
    · unfold logLo lg2lo
      positivity
    · exact le_rfl
  · exact le_rfl

private def term (x n : Nat) : Rat :=
  lamLo n * (1 / (n : Rat) * (1 - (n : Rat)/(x : Rat)))

private theorem term_mono {x y : Nat} (hx : 0 < x) (h : x ≤ y) (n : Nat) :
    term x n ≤ term y n := by
  unfold term
  apply mul_le_mul_of_nonneg_left _ (lambda_nn n)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hx) (by exact_mod_cast h)) _

private theorem term_nn {y n : Nat} (hy : 0 < y) (hn : n ≤ y) : 0 ≤ term y n := by
  unfold term
  apply mul_nonneg (lambda_nn n)
  apply mul_nonneg (by positivity)
  exact sub_nonneg.mpr ((div_le_one (by exact_mod_cast hy : 0 < (y : Rat))).2 (by exact_mod_cast hn))

theorem ces_mono {x y : Nat} (hx : 0 < x) (h : x ≤ y) : cesLo x ≤ cesLo y := by
  change ((List.range (x+1)).map (term x)).sum ≤ ((List.range (y+1)).map (term y)).sum
  have cut : y+1=x+1+(y-x) := by omega
  rw [cut,@List.range_add (x+1) (y-x),List.map_append,List.sum_append]
  apply le_add_of_le_of_nonneg
  · have cmp (l : List Nat) : (l.map (term x)).sum ≤ (l.map (term y)).sum := by
      induction l with
      | nil => exact le_rfl
      | cons n ns ih => exact add_le_add (term_mono hx h n) ih
    exact cmp _
  · apply List.sum_nonneg
    intro z hz
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hn
    have := List.mem_range.mp hi
    exact term_nn (by omega) (by omega)

theorem lower700 : (497632/100000 : Rat) ≤ cesLo 700 := by
  rw [W03Uniform.C700.cesaro]
  decide +kernel
theorem lower705 : (498345/100000 : Rat) ≤ cesLo 705 := by
  rw [W03Uniform.C705.cesaro]
  decide +kernel
end FM06.C13
