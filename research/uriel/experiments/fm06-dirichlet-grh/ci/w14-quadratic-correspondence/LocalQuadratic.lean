import Mathlib

namespace FM06.QuadraticLocal
open MulChar

theorem unitSign {n : ℕ} (χ : DirichletCharacter ℂ n)
    (hχ : χ ^ 2 = 1) (u : (ZMod n)ˣ) :
    χ (u : ZMod n) = 1 ∨ χ (u : ZMod n) = -1 := by
  have hs : χ (u : ZMod n) ^ 2 = 1 := by
    rw [← MulChar.pow_apply_coe, hχ, MulChar.one_apply_coe]
  exact sq_eq_one_iff.mp hs

/-- Nontrivial quadratic characters of a cyclic unit group agree on a generator. -/
theorem cyclicQuadraticUnique {n : ℕ} [IsCyclic (ZMod n)ˣ]
    (χ ψ : DirichletCharacter ℂ n)
    (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1)
    (hnχ : χ ≠ 1) (hnψ : ψ ≠ 1) : χ = ψ := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := (ZMod n)ˣ)
  have negAtGen (η : DirichletCharacter ℂ n) (hη : η ^ 2 = 1)
      (hne : η ≠ 1) : η (g : ZMod n) = -1 := by
    rcases unitSign η hη g with h | h
    · exfalso
      apply hne
      apply (DirichletCharacter.toUnitHom_inj η (1 : DirichletCharacter ℂ n)).mp
      apply (MonoidHom.eq_iff_eq_on_generator hg _ _).mpr
      apply Units.ext
      simp only [MulChar.coe_toUnitHom, MulChar.one_apply_coe, h]
    · exact h
  apply (DirichletCharacter.toUnitHom_inj χ ψ).mp
  apply (MonoidHom.eq_iff_eq_on_generator hg _ _).mpr
  apply Units.ext
  simp only [MulChar.coe_toUnitHom, negAtGen χ hχ hnχ, negAtGen ψ hψ hnψ]

/-- Identification with the existing finite-field quadratic character. -/
theorem oddPrimeQuadraticClassified (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    (hχ : χ ^ 2 = 1) (hne : χ ≠ 1) :
    χ = (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) := by
  letI : IsCyclic (ZMod p)ˣ := by
    simpa only [pow_one] using ZMod.isCyclic_units_of_prime_pow p hp hp2 1
  have hc : ringChar (ZMod p) ≠ 2 := (ringChar_zmod_n p).substr hp2
  apply cyclicQuadraticUnique χ _ hχ
  · exact ((quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)).sq_eq_one
  · exact hne
  · intro he
    obtain ⟨u,hu⟩ := quadraticChar_exists_neg_one' (F := ZMod p) hc
    have heval := congrArg (fun η : DirichletCharacter ℂ p => η (u : ZMod p)) he
    rw [MulChar.one_apply_coe] at heval
    change ((quadraticChar (ZMod p) (u : ZMod p) : ℤ) : ℂ) = 1 at heval
    rw [hu] at heval
    norm_num at heval

theorem unitsFourCases (u : (ZMod 4)ˣ) :
    (u : ZMod 4) = 1 ∨ (u : ZMod 4) = 3 := by
  exact (by decide : ∀ a : (ZMod 4)ˣ,
    (a : ZMod 4) = 1 ∨ (a : ZMod 4) = 3) u

theorem unitsEightCases (u : (ZMod 8)ˣ) :
    (u : ZMod 8) = 1 ∨ (u : ZMod 8) = 3 ∨
    (u : ZMod 8) = 5 ∨ (u : ZMod 8) = 7 := by
  exact (by decide : ∀ a : (ZMod 8)ˣ,
    (a : ZMod 8) = 1 ∨ (a : ZMod 8) = 3 ∨
    (a : ZMod 8) = 5 ∨ (a : ZMod 8) = 7) u

theorem modFourDetermined (χ ψ : DirichletCharacter ℂ 4)
    (h3 : χ 3 = ψ 3) : χ = ψ := by
  apply MulChar.ext
  intro u
  rcases unitsFourCases u with h | h
  · simp [h]
  · simpa only [h] using h3

theorem modEightDetermined (χ ψ : DirichletCharacter ℂ 8)
    (h3 : χ 3 = ψ 3) (h5 : χ 5 = ψ 5) : χ = ψ := by
  apply MulChar.ext
  intro u
  rcases unitsEightCases u with h | h | h | h
  · simp [h]
  · simpa only [h] using h3
  · simpa only [h] using h5
  · rw [h, show (7 : ZMod 8) = 3 * 5 by decide, map_mul, map_mul, h3, h5]

theorem modFourThreeNegative (χ : DirichletCharacter ℂ 4)
    (hχ : χ ^ 2 = 1) (hne : χ ≠ 1) : χ 3 = -1 := by
  let u : (ZMod 4)ˣ := ⟨3,3,by decide,by decide⟩
  have hs := unitSign χ hχ u
  change χ 3 = 1 ∨ χ 3 = -1 at hs
  rcases hs with h | h
  · exfalso
    apply hne
    apply modFourDetermined χ 1
    rw [h]
    exact (MulChar.one_apply_coe u).symm
  · exact h

theorem modFourClassified (χ : DirichletCharacter ℂ 4)
    (hχ : χ ^ 2 = 1) (hne : χ ≠ 1) :
    χ = ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) := by
  apply modFourDetermined
  rw [modFourThreeNegative χ hχ hne]
  change (-1 : ℂ) = ((ZMod.χ₄ (3 : ZMod 4) : ℤ) : ℂ)
  rw [show ZMod.χ₄ (3 : ZMod 4) = -1 by decide]
  norm_num

theorem kernelEightCases (u : (ZMod 8)ˣ)
    (hu : ZMod.cast (u : ZMod 8) = (1 : ZMod 4)) :
    (u : ZMod 8) = 1 ∨ (u : ZMod 8) = 5 := by
  rcases unitsEightCases u with h | h | h | h
  · exact Or.inl h
  · rw [h] at hu
    exact False.elim ((by decide : ZMod.cast (3 : ZMod 8) ≠ (1 : ZMod 4)) hu)
  · exact Or.inr h
  · rw [h] at hu
    exact False.elim ((by decide : ZMod.cast (7 : ZMod 8) ≠ (1 : ZMod 4)) hu)

theorem primitiveEightFiveNegative (χ : DirichletCharacter ℂ 8)
    (hχ : χ ^ 2 = 1) (hp : χ.IsPrimitive) : χ 5 = -1 := by
  let v : (ZMod 8)ˣ := ⟨5,5,by decide,by decide⟩
  have hs := unitSign χ hχ v
  change χ 5 = 1 ∨ χ 5 = -1 at hs
  rcases hs with h | h
  · exfalso
    have hd : 4 ∣ 8 := by decide
    have hf : χ.FactorsThrough 4 :=
      (DirichletCharacter.factorsThrough_iff_ker_unitsMap (χ := χ) hd).mpr (by
        intro u hu
        have hu' := congrArg (fun w : (ZMod 4)ˣ => (w : ZMod 4))
          (MonoidHom.mem_ker.mp hu)
        have hc : ZMod.cast (u : ZMod 8) = (1 : ZMod 4) := by
          simpa only [ZMod.unitsMap_val, Units.val_one] using hu'
        apply MonoidHom.mem_ker.mpr
        apply Units.ext
        rw [MulChar.coe_toUnitHom, Units.val_one]
        rcases kernelEightCases u hc with he | he
        · simp [he]
        · rw [he,h])
    have hdiv := χ.conductor_dvd_of_mem_conductorSet
      (show 4 ∈ χ.conductorSet from hf)
    rw [show χ.conductor = 8 from hp] at hdiv
    norm_num at hdiv
  · exact h

/-- Necessary classification at primitive level eight, with exact named Mathlib characters. -/
theorem modEightClassified (χ : DirichletCharacter ℂ 8)
    (hχ : χ ^ 2 = 1) (hp : χ.IsPrimitive) :
    χ = ZMod.χ₈.ringHomComp (Int.castRingHom ℂ) ∨
    χ = ZMod.χ₈'.ringHomComp (Int.castRingHom ℂ) := by
  let v : (ZMod 8)ˣ := ⟨3,3,by decide,by decide⟩
  have h5 := primitiveEightFiveNegative χ hχ hp
  have hs := unitSign χ hχ v
  change χ 3 = 1 ∨ χ 3 = -1 at hs
  rcases hs with h3 | h3
  · right
    apply modEightDetermined
    · rw [h3]
      change (1 : ℂ) = ((ZMod.χ₈' (3 : ZMod 8) : ℤ) : ℂ)
      rw [show ZMod.χ₈' (3 : ZMod 8) = 1 by decide]
      norm_num
    · rw [h5]
      change (-1 : ℂ) = ((ZMod.χ₈' (5 : ZMod 8) : ℤ) : ℂ)
      rw [show ZMod.χ₈' (5 : ZMod 8) = -1 by decide]
      norm_num
  · left
    apply modEightDetermined
    · rw [h3]
      change (-1 : ℂ) = ((ZMod.χ₈ (3 : ZMod 8) : ℤ) : ℂ)
      rw [show ZMod.χ₈ (3 : ZMod 8) = -1 by decide]
      norm_num
    · rw [h5]
      change (-1 : ℂ) = ((ZMod.χ₈ (5 : ZMod 8) : ℤ) : ℂ)
      rw [show ZMod.χ₈ (5 : ZMod 8) = -1 by decide]
      norm_num

#print axioms unitSign
#print axioms cyclicQuadraticUnique
#print axioms oddPrimeQuadraticClassified
#print axioms unitsFourCases
#print axioms unitsEightCases
#print axioms modFourDetermined
#print axioms modEightDetermined
#print axioms modFourThreeNegative
#print axioms modFourClassified
#print axioms kernelEightCases
#print axioms primitiveEightFiveNegative
#print axioms modEightClassified
end FM06.QuadraticLocal
