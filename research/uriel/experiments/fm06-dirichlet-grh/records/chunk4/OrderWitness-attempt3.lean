import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Algebra.Group.Subgroup.Finite
import Lean.Elab.Tactic.Omega

namespace FM06.OrderWitness

variable {G : Type*} [Group G] [Finite G]

/-- One failed power test for each prime divisor forces a subgroup to have the full order. -/
theorem subgroup_eq_top_of_prime_tests (H : Subgroup G)
    (tests : ∀ p : ℕ, p.Prime → p ∣ Nat.card G →
      ∃ g ∈ H, g ^ (Nat.card G / p) ≠ 1) : H = ⊤ := by
  apply H.eq_top_of_card_eq
  by_contra h
  obtain ⟨p, hp, hpG, hpH⟩ :=
    Nat.exists_prime_and_dvd_and_dvd_div H.card_subgroup_dvd_card h
  obtain ⟨g, hg, htest⟩ := tests p hp hpG
  let x : H := ⟨g, hg⟩
  have hx := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard x).trans hpH)
  exact htest (congrArg (fun t : H => (t : G)) hx)

/-- An index-two cyclic subgroup and one further member force a subgroup to be full. -/
theorem subgroup_eq_top_of_half_order (H : Subgroup G) {g h : G}
    (hg : g ∈ H) (hh : h ∈ H) (outside : h ∉ Subgroup.zpowers g)
    (hcard : Nat.card G = 2 * orderOf g) : H = ⊤ := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have sub : Subgroup.zpowers g ≤ H := Subgroup.zpowers_le.mpr hg
  have strict : Subgroup.zpowers g < H := lt_of_le_of_ne sub (fun eq => outside (eq ▸ hh))
  have hlt := Subgroup.card_lt_of_lt strict
  have hpow : Nat.card (Subgroup.zpowers g) = orderOf g := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_zpowers
  rw [hpow] at hlt
  have upper := Nat.card_pos (α := G)
  have hd := H.card_subgroup_dvd_card
  obtain ⟨k, hk⟩ := hd
  have kpos : k ≠ 0 := by
    intro hzero
    simp [hzero] at hk
    omega
  have kval : k = 1 := by
    by_contra hne
    have : 2 ≤ k := by omega
    have hmul := Nat.mul_le_mul_left (Nat.card H) this
    omega
  apply H.eq_top_of_card_eq
  simpa [kval] using hk.symm

#print axioms subgroup_eq_top_of_prime_tests
#print axioms subgroup_eq_top_of_half_order

end FM06.OrderWitness
