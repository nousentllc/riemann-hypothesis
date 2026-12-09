import Mathlib

/- W07: local conductor-reduction obligations.
   The wild prime-power root-lifting premise is explicit and remains separate. -/
namespace FM06.Conductor

lemma unitValuePowOne {n l : ℕ} (χ : DirichletCharacter ℂ n)
    (hχ : χ ^ l = 1) (u : (ZMod n)ˣ) :
    χ.toUnitHom u ^ l = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom,
    ← MulChar.pow_apply_coe, hχ, MulChar.one_apply_coe, Units.val_one]

theorem reductionKernelCard (n d : ℕ) [NeZero n] [NeZero d] (hd : d ∣ n) :
    Nat.card (ZMod.unitsMap hd).ker = n.totient / d.totient := by
  classical
  have hncard : Nat.card (ZMod n)ˣ = n.totient := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hdcard : Nat.card (ZMod d)ˣ = d.totient := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (ZMod.unitsMap hd).ker
  have he := Nat.card_congr
    (QuotientGroup.quotientKerEquivOfSurjective (ZMod.unitsMap hd)
      (ZMod.unitsMap_surjective hd)).toEquiv
  rw [hncard, he, hdcard] at h
  rw [h, Nat.mul_div_cancel_left _ (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d)))]

theorem factorsThroughOfCoprimeKernel {n d l : ℕ} [NeZero n]
    (χ : DirichletCharacter ℂ n) (hd : d ∣ n) (hχ : χ ^ l = 1)
    (hc : l.Coprime (Nat.card (ZMod.unitsMap hd).ker)) :
    χ.FactorsThrough d := by
  apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).2
  intro u hu
  have h1 : orderOf (χ.toUnitHom u) ∣ l :=
    orderOf_dvd_of_pow_eq_one (unitValuePowOne χ hχ u)
  have h2 : orderOf (χ.toUnitHom u) ∣ Nat.card (ZMod.unitsMap hd).ker :=
    dvd_trans (orderOf_map_dvd χ.toUnitHom u) ((ZMod.unitsMap hd).ker.orderOf_dvd_natCard hu)
  have h3 := Nat.dvd_gcd h1 h2
  rw [hc.gcd_eq_one] at h3
  exact MonoidHom.mem_ker.mpr (orderOf_eq_one_iff.mp (Nat.dvd_one.mp h3))

theorem primitiveProperReduction {n d l : ℕ} [NeZero n] [NeZero d]
    (χ : DirichletCharacter ℂ n) (hl : l.Prime) (hχ : χ ^ l = 1)
    (hp : χ.IsPrimitive) (hd : d ∣ n) (hlt : d < n) :
    l ∣ n.totient / d.totient := by
  by_contra hn
  have hc : l.Coprime (Nat.card (ZMod.unitsMap hd).ker) := by
    rw [reductionKernelCard n d hd]
    exact hl.coprime_iff_not_dvd.mpr hn
  have hf := factorsThroughOfCoprimeKernel χ hd hχ hc
  have hcond := χ.conductor_dvd_of_mem_conductorSet (show d ∈ χ.conductorSet from hf)
  have he : χ.conductor = n := hp
  rw [he] at hcond
  exact (not_le_of_gt hlt) (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne d)) hcond)

theorem primitivePrimeStep {p m l : ℕ} [NeZero (p*m)] [NeZero m]
    (χ : DirichletCharacter ℂ (p*m)) (hp : p.Prime) (hl : l.Prime)
    (hχ : χ ^ l = 1) (hprim : χ.IsPrimitive) :
    (p ∣ m ∧ l = p) ∨ (¬ p ∣ m ∧ l ∣ p-1) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hlt : m < p*m := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hm
  have h := primitiveProperReduction χ hl hχ hprim (dvd_mul_left m p) hlt
  by_cases hpm : p ∣ m
  · rw [Nat.totient_mul_of_prime_of_dvd hp hpm,
        Nat.mul_div_cancel _ (Nat.totient_pos.mpr hm)] at h
    exact Or.inl ⟨hpm, (Nat.prime_dvd_prime_iff_eq hl hp).mp h⟩
  · rw [Nat.totient_mul_of_prime_of_not_dvd hp hpm,
        Nat.mul_div_cancel _ (Nat.totient_pos.mpr hm)] at h
    exact Or.inr ⟨hpm, h⟩

/-- The exact abstract bridge for a wild-prime lowering step.
    Proving the root-lifting premise for the arithmetic reduction is separate. -/
theorem factorsThroughOfPowerKernel {n d l : ℕ} [NeZero n]
    (χ : DirichletCharacter ℂ n) (hd : d ∣ n) (hχ : χ ^ l = 1)
    (hroot : ∀ u ∈ (ZMod.unitsMap hd).ker, ∃ v : (ZMod n)ˣ, v ^ l = u) :
    χ.FactorsThrough d := by
  apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).2
  intro u hu
  obtain ⟨v, hv⟩ := hroot u hu
  apply MonoidHom.mem_ker.mpr
  rw [← hv, map_pow]
  exact unitValuePowOne χ hχ v

#print axioms unitValuePowOne
#print axioms reductionKernelCard
#print axioms factorsThroughOfCoprimeKernel
#print axioms primitiveProperReduction
#print axioms primitivePrimeStep
#print axioms factorsThroughOfPowerKernel

end FM06.Conductor
