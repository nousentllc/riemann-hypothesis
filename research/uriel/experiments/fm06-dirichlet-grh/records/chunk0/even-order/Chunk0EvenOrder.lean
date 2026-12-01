import Chunk0Stage
import Mathlib.Algebra.Group.Submonoid.Membership

namespace FM06.Chunk0.CRT
open Ankeny.Checker FM06.Search

/-- A power-of-two order test and a distinct residue modulo four certify two generators. -/
theorem reaches_of_half_order_tests {n a b k : ℕ} [NeZero n] (large : 1 < n)
    {gs : List ℕ} (aMem : a ∈ gs) (bMem : b ∈ gs)
    (aCop : a.Coprime n) (bCop : b.Coprime n) (div4 : 4 ∣ n)
    (aMod : a % 4 = 1) (bMod : b % 4 ≠ 1)
    (card : Nat.card (ZMod n)ˣ = 2 * 2 ^ (k + 1))
    (powerOne : a ^ (2 ^ (k + 1)) % n = 1 % n)
    (powerDifferent : a ^ (2 ^ k) % n ≠ 1 % n) :
    reachesAll n gs = true := by
  let g := ZMod.unitOfCoprime a aCop
  let h := ZMod.unitOfCoprime b bCop
  have powMod (j : ℕ) : g ^ j = 1 ↔ a ^ j % n = 1 % n := by
    rw [← ZMod.natCast_eq_natCast_iff' (a ^ j) 1 n]
    constructor
    · intro eq
      simpa [g] using congrArg (fun t : (ZMod n)ˣ => (t : ZMod n)) eq
    · intro eq
      apply Units.ext
      simpa [g] using eq
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have halfOrder : orderOf g = 2 ^ (k + 1) :=
    orderOf_eq_prime_pow (fun eq => powerDifferent ((powMod _).mp eq)) ((powMod _).mpr powerOne)
  have outside : h ∉ Subgroup.zpowers g := by
    intro member
    obtain ⟨j, hj⟩ := mem_powers_iff_mem_zpowers.mpr member
    have castEq : (((a ^ j : ℕ) : ℕ) : ZMod n) = (b : ZMod n) := by
      simpa [g, h] using congrArg (fun t : (ZMod n)ˣ => (t : ZMod n)) hj
    have eqMod4 := ((ZMod.natCast_eq_natCast_iff _ _ _).mp castEq).of_dvd div4
    have powMod4 : a ^ j ≡ 1 [MOD 4] := by
      have am : a ≡ 1 [MOD 4] := aMod
      simpa only [one_pow] using am.pow j
    exact bMod (eqMod4.symm.trans powMod4)
  let letters : Set (ZMod n)ˣ := {g, h}
  have top : Subgroup.closure letters = ⊤ := by
    apply FM06.OrderWitness.subgroup_eq_top_of_half_order _ (g := g) (h := h)
    · exact Subgroup.subset_closure (by simp [letters])
    · exact Subgroup.subset_closure (by simp [letters])
    · exact outside
    · rw [halfOrder]
      exact card
  have closure : Submonoid.closure letters = ⊤ := by
    rw [← Subgroup.closure_toSubmonoid_of_finite, top]
    rfl
  apply (reaches_iff_closed large gs).2
  intro P one step i hi iCop
  let target := ZMod.unitOfCoprime i iCop
  have targetVal : (target : ZMod n).val = i := by
    simpa [target] using ZMod.val_natCast_of_lt hi
  rw [← targetVal]
  apply Submonoid.induction_of_closure_eq_top_right
    (motive := fun y : (ZMod n)ˣ => P (y : ZMod n).val) closure target
  · simpa [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt large] using one
  · intro x y hy ih
    simp only [letters, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · simpa [g, ZMod.val_mul, ZMod.val_natCast, Nat.mul_mod_mod] using
        step ((x : ZMod n).val) ih a aMem
    · simpa [h, ZMod.val_mul, ZMod.val_natCast, Nat.mul_mod_mod] using
        step ((x : ZMod n).val) ih b bMem

#print axioms reaches_of_half_order_tests
end FM06.Chunk0.CRT
