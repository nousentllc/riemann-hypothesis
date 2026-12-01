import OrderWitness
import Mathlib.Data.Nat.Totient
import SearchCharacterization

namespace FM06.OrderWitness
open Ankeny.Checker

theorem reaches_of_primitive_tests {n a : ℕ} [NeZero n] (large : 1 < n) {gs : List ℕ}
    (available : a ∈ gs) (cop : a.Coprime n)
    (cert : ∀ p : ℕ, p.Prime → p ∣ Nat.card (ZMod n)ˣ →
      a ^ (Nat.card (ZMod n)ˣ / p) % n ≠ 1 % n) : reachesAll n gs = true := by
  let g := ZMod.unitOfCoprime a cop
  have full : Subgroup.zpowers g = ⊤ := by
    apply subgroup_eq_top_of_prime_tests
    intro p hp hpG
    refine ⟨g, Subgroup.mem_zpowers _, ?_⟩
    intro eq
    let k := Nat.card (ZMod n)ˣ / p
    have he : (((a^k : ℕ) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
      simpa [g,k] using congrArg (fun x : (ZMod n)ˣ => (x : ZMod n)) eq
    exact cert p hp hpG ((ZMod.natCast_eq_natCast_iff _ _ _).mp he)
  apply (FM06.Search.reaches_iff_closed (q:=n) large gs).2
  intro P one step i hi unit
  let v := ZMod.unitOfCoprime i unit
  have inGroup : v ∈ Subgroup.zpowers g := by
    rw [full]
    exact Subgroup.mem_top v
  obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr inGroup
  have hc : (((a^k : ℕ) : ℕ) : ZMod n) = (i : ZMod n) := by
    simpa [g,v] using congrArg (fun x : (ZMod n)ˣ => (x : ZMod n)) hk
  have reduced := (ZMod.natCast_eq_natCast_iff _ _ _).mp hc
  change a^k % n = i % n at reduced
  have hmod := reduced.trans (Nat.mod_eq_of_lt hi)
  have allP (j : ℕ) : P (a^j % n) := by
    induction j with
    | zero => simpa [Nat.mod_eq_of_lt large] using one
    | succ j ih =>
      have hs := step _ ih a available
      simpa only [Nat.mod_mul_mod, pow_succ] using hs
  exact hmod ▸ allP k

#print axioms reaches_of_primitive_tests
end FM06.OrderWitness
