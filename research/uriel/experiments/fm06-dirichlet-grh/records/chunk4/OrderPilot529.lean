import OrderWitness
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.SpecificGroups.Cyclic

namespace FM06.OrderWitness

set_option maxRecDepth 100000
set_option exponentiation.threshold 4096

def unit529 : (ZMod 529)ˣ := ZMod.unitOfCoprime (43 * 127) (by decide)

private theorem unit529_ne (k : ℕ)
    (h : ((43 * 127 : ℕ)^k) % 529 ≠ 1 % 529) : unit529 ^ k ≠ 1 := by
  intro e
  have he : ((((43 * 127 : ℕ)^k) : ℕ) : ZMod 529) = ((1 : ℕ) : ZMod 529) := by
    simpa [unit529] using congrArg (fun u : (ZMod 529)ˣ => (u : ZMod 529)) e
  exact h ((ZMod.natCast_eq_natCast_iff _ _ _).mp he)

private theorem card529 : Nat.card (ZMod 529)ˣ = 506 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (23 ^ (1 + 1)) = 506
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 23)]
  decide

theorem fullAt529 : Subgroup.zpowers unit529 = ⊤ := by
  apply subgroup_eq_top_of_prime_tests
  rw [card529]
  intro p hp hd
  refine ⟨unit529, Subgroup.mem_zpowers _, ?_⟩
  have hf : p ∣ 2 * (11 * 23) := hd
  rcases hp.dvd_mul.mp hf with h2 | h
  · have e := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp h2
    subst p
    exact unit529_ne 253 (by decide +kernel)
  · rcases hp.dvd_mul.mp h with h11 | h23
    · have e := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)).mp h11
      subst p
      exact unit529_ne 46 (by decide +kernel)
    · have e := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23)).mp h23
      subst p
      exact unit529_ne 22 (by decide +kernel)

#print axioms fullAt529
end FM06.OrderWitness
