import LLS.Bach2.Sound
import ApiGenerators

namespace W03Block8
open LLS.Check
open Ankeny.Checker

theorem log_lower : logLo 8 1024 = (20794415409 / 10000000000 : Rat) := by
  unfold logLo lg2lo
  rw [show (8 : Nat) ^ 1024 = 2 ^ (3 * 1024) by rw [pow_mul]; rfl, Nat.log2_two_pow]
  norm_num

theorem block_threshold : (mkBD 1024 8 9).x = 8 := by
  change (2 * logLo 8 1024 * logLo 8 1024).floor.toNat = 8
  rw [log_lower]
  decide +kernel

private def primeCandidate (g : Nat) : Bool :=
  2 ≤ g && (List.range' 2 (g - 2)).all fun d => g % d != 0
private def admissible (g : Nat) : Bool := g ≤ 8 && g < 8 && Nat.gcd g 8 == 1

theorem first_candidates : gensFor 8 8 3 = [3,5,7] := by
  change (((List.range 2000).filter primeCandidate).filter admissible).take 3 = _
  rw [List.filter_filter, show (2000 : Nat) = 8 + 1992 by decide, List.range_add, List.filter_append]
  have suffix : (((List.range 1992).map (8 + ·)).filter
      (fun g => admissible g && primeCandidate g)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro g hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    simp [admissible, show ¬ 8+i < 8 by omega]
  rw [suffix, List.append_nil]
  decide +kernel

theorem checker_generation : checkGen 8 8 = true := by
  unfold checkGen
  rw [first_candidates]
  have first : reachesAll 8 [3,5,7] = true := by rfl
  rw [first]
  simp

theorem block8 : blockOK 1024 8 9 = true := by
  have hLa : (mkBD 1024 8 9).La = (20794415409 / 10000000000 : Rat) := log_lower
  simp only [blockOK, block_threshold, hLa, show (8:Nat) < 64 by decide, if_true]
  have ha : decide (0 ≤ (20794415409 / 10000000000 : Rat)) = true := by decide +kernel
  have hb : decide ((8 : Rat) ≤ 2 * (20794415409 / 10000000000 : Rat) *
      (20794415409 / 10000000000 : Rat)) = true := by decide +kernel
  simp [ha, hb, allQ, checker_generation]

theorem interval_sound : ∀ q : Nat, 8 ≤ q → q < 9 → LLS.Good2 q :=
  blockOK_sound 1024 8 9 (by decide) (by decide) block8

theorem generated_by_api_witness : Subgroup.closure (smallUnits 8 8) = ⊤ := by
  apply closure_eq_top_of_reachesAll 8 8 [3,5] _ api_generators8
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> norm_num

#print axioms block8
#print axioms interval_sound
#print axioms generated_by_api_witness
end W03Block8
