import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Algebra.Group.Subgroup.Basic

namespace FM06.PrimeWitness

private theorem unit_mem_of_factors {q : ℕ} (H : Subgroup (ZMod q)ˣ) (a : ℕ) :
    ∀ (h : a.Coprime q), 0 < a →
      (∀ p : ℕ, p.Prime → p ∣ a → ∀ hp : p.Coprime q, ZMod.unitOfCoprime p hp ∈ H) →
      ZMod.unitOfCoprime a h ∈ H := by
  induction a using Nat.recOnMul with
  | zero => intro _ ha; exact (Nat.lt_irrefl _ ha).elim
  | one =>
    intro h _ _
    have h1 : ZMod.unitOfCoprime 1 h = (1 : (ZMod q)ˣ) := by
      apply Units.ext
      simp [ZMod.coe_unitOfCoprime]
    rw [h1]
    exact H.one_mem
  | prime p pp => intro h _ allp; exact allp p pp (dvd_refl p) h
  | mul a b ia ib =>
    intro h hab allp
    obtain ⟨ha, hb⟩ := Nat.coprime_mul_iff_left.mp h
    have pa : 0 < a := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hab)
    have pb : 0 < b := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hab)
    have eq : ZMod.unitOfCoprime (a*b) h = ZMod.unitOfCoprime a ha * ZMod.unitOfCoprime b hb := by
      apply Units.ext
      simp [ZMod.coe_unitOfCoprime]
    rw [eq]
    exact H.mul_mem (ia ha pa (fun p pp hd => allp p pp (hd.trans (dvd_mul_right a b))))
      (ib hb pb (fun p pp hd => allp p pp (hd.trans (dvd_mul_left b a))))

/-- Extract a prime divisor of the particular positive witness, under the same modulus. -/
theorem prime_factor_outside {q a : ℕ} (H : Subgroup (ZMod q)ˣ) (h : a.Coprime q)
    (ha : 0 < a) (hout : ZMod.unitOfCoprime a h ∉ H) :
    ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ ∃ hp : p.Coprime q, ZMod.unitOfCoprime p hp ∉ H := by
  by_contra bad
  apply hout
  apply unit_mem_of_factors H a h ha
  intro p pp hd hp
  by_contra hnot
  exact bad ⟨p, pp, hd, hp, hnot⟩

/-- The two witness domains give the same answer for every integer cutoff and nonzero modulus. -/
theorem bounded_unit_iff_coprime_prime (q : ℕ) [NeZero q] (H : Subgroup (ZMod q)ˣ) (B : ℕ) :
    (∃ u : (ZMod q)ˣ, u ∉ H ∧ (u : ZMod q).val ≤ B) ↔
    ∃ p : ℕ, p.Prime ∧ ∃ hp : p.Coprime q, p ≤ B ∧ ZMod.unitOfCoprime p hp ∉ H := by
  constructor
  · rintro ⟨u, hout, hB⟩
    let a := (u : ZMod q).val
    have hc : a.Coprime q := ZMod.val_coe_unit_coprime u
    have hu : ZMod.unitOfCoprime a hc = u := Units.ext (ZMod.natCast_zmod_val _)
    have ha : 0 < a := by
      by_contra! hz
      have z : a = 0 := Nat.eq_zero_of_le_zero hz
      have hq : q = 1 := by simpa [z] using hc
      subst q
      exact hout (Subsingleton.elim u 1 ▸ H.one_mem)
    obtain ⟨p, pp, hd, hp, outside⟩ := prime_factor_outside H hc ha (hu ▸ hout)
    exact ⟨p, pp, hp, (Nat.le_of_dvd ha hd).trans hB, outside⟩
  · rintro ⟨p, _, hp, hB, outside⟩
    refine ⟨ZMod.unitOfCoprime p hp, outside, ?_⟩
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    exact (Nat.mod_le p q).trans hB

#print axioms bounded_unit_iff_coprime_prime
#print axioms prime_factor_outside
end FM06.PrimeWitness
