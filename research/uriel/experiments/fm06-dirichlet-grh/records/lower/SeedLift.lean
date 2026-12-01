import UnitLift
import SearchCharacterization

namespace FM06.Search
open Ankeny.Checker

def seedOK (q m n : Nat) (allowed : List Nat) (ws : List (List Nat)) : Bool :=
  ws.all (fun w => w.all (fun p => decide (p ∈ allowed)) &&
    decide (w.prod.Coprime q) && decide (w.prod % m = 1 % m)) &&
  reachesAll n (ws.map fun w => w.prod % n)

theorem words_of_seeds {q m n : Nat} {allowed : List Nat} {ws : List (List Nat)}
    (hn : 1<n) (ok : seedOK q m n allowed ws = true)
    (r : Nat) (small : r<n) (cop : Nat.Coprime r n) :
    ∃ w : List Nat, w ⊆ allowed ∧ w.prod.Coprime q ∧ w.prod ≡ 1 [MOD m] ∧ w.prod % n = r := by
  simp only [seedOK, Bool.and_eq_true, List.all_eq_true] at ok
  let P : Nat → Prop := fun i =>
    ∃ w : List Nat, w ⊆ allowed ∧ w.prod.Coprime q ∧ w.prod ≡ 1 [MOD m] ∧ w.prod % n = i
  refine (reaches_iff_closed hn _).mp ok.2 P ?_ ?_ r small cop
  · exact ⟨[], by simp, by simp, by rfl, by simp [Nat.mod_eq_of_lt hn]⟩
  · intro i hi g hg
    obtain ⟨u, hu, cu, mu, eu⟩ := hi
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hg
    have h := ok.1 v hv
    simp only [decide_eq_true_eq] at h
    refine ⟨u++v, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with l | k
      · exact hu l
      · exact h.1.1 p k
    · simpa using cu.mul_left h.1.2
    · rw [List.prod_append]
      have mv : v.prod ≡ 1 [MOD m] := h.2
      simpa using mu.mul mv
    · rw [List.prod_append, ← eu, Nat.mod_mul_mod, Nat.mul_mod_mod]

theorem enlarge_seeds {q m n : Nat} {gs allowed : List Nat} {ws : List (List Nat)}
    (old : Covers q gs m) (sub : allowed ⊆ gs) (dn : n ∣ q) (hn : 1<n)
    (cop : m.Coprime n) (ok : seedOK q m n allowed ws = true) : Covers q gs (m*n) := by
  intro a ha
  obtain ⟨w, hw, wcop, wm⟩ := old a ha
  let : NeZero n := ⟨by omega⟩
  let u := ZMod.unitOfCoprime w.prod (wcop.of_dvd_right dn)
  let v := ZMod.unitOfCoprime a (ha.of_dvd_right dn)
  let y : (ZMod n)ˣ := u⁻¹ * v
  obtain ⟨z, hz, cz, mz, ez⟩ := words_of_seeds hn ok (y : ZMod n).val
    (ZMod.val_lt _) (ZMod.val_coe_unit_coprime y)
  have zc : (z.prod : ZMod n) = (y : ZMod n) := by
    calc
      (z.prod : ZMod n) = ((z.prod % n : Nat) : ZMod n) := (ZMod.natCast_mod _ _).symm
      _ = (((y : ZMod n).val : Nat) : ZMod n) := congrArg (fun t : Nat => (t : ZMod n)) ez
      _ = (y : ZMod n) := ZMod.natCast_zmod_val _
  have vn : (w.prod*z.prod) ≡ a [MOD n] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul, zc]
    change ((u*y : (ZMod n)ˣ) : ZMod n) = (v : ZMod n)
    simp [y]
  exact ⟨w++z, by
    intro p hp
    rcases List.mem_append.mp hp with l|r
    · exact hw l
    · exact sub (hz r), by simpa using wcop.mul_left cz, by
    rw [List.prod_append]
    exact (Nat.modEq_and_modEq_iff_modEq_mul cop).1 ⟨by simpa using wm.mul mz, vn⟩⟩

#print axioms enlarge_seeds
end FM06.Search
