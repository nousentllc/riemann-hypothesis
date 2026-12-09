import FM06.PrimeOrder

/-! Source-level proof candidate, NOT yet elaborated or kernel-checked.
Separates the finite arithmetic product lemma, fixed-character equivalence,
and conductor induction. No extra premise or native computation is introduced.
-/

namespace FM06.Obstruction
open scoped BigOperators

/-- Pairwise distinct primes that do not divide f can be multiplied together
with f in a divisibility test. -/
theorem cost_product_dvd_iff (f n : ℕ) (s : Finset ℕ)
    (hp : ∀ p ∈ s, Nat.Prime p) (hnf : ∀ p ∈ s, ¬ p ∣ f) :
    f * (∏ p ∈ s, p) ∣ n ↔ f ∣ n ∧ ∀ p ∈ s, p ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp' : p.Prime := hp p (Finset.mem_insert_self _ _)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hf' : ∀ q ∈ s, ¬ q ∣ f := fun q hq => hnf q (Finset.mem_insert_of_mem hq)
    have hnp : ¬ p ∣ f := hnf p (Finset.mem_insert_self _ _)
    have hprod : ¬ p ∣ ∏ q ∈ s, q := by
      intro hh
      obtain ⟨q, hq, hd⟩ := (hp'.prime.dvd_finsetProd_iff id).mp hh
      have he : p = q := (Nat.prime_dvd_prime_iff_eq hp' (hs' q hq)).mp hd
      exact hps (he.symm ▸ hq)
    have hcop : p.Coprime (f * ∏ q ∈ s, q) :=
      hp'.coprime_iff_not_dvd.mpr (hp'.not_dvd_mul hnp hprod)
    have he : f * (∏ q ∈ insert p s, q) = p * (f * ∏ q ∈ s, q) := by
      rw [Finset.prod_insert hps]
      ac_rfl
    rw [he]
    constructor
    · rintro ⟨k, hk⟩
      have hr : f * (∏ q ∈ s, q) ∣ n := ⟨p*k, by rw [hk]; ac_rfl⟩
      have hd : p ∣ n := ⟨(f * ∏ q ∈ s, q)*k, by rw [hk]; ac_rfl⟩
      obtain ⟨hf, hs⟩ := (ih hs' hf').mp hr
      refine ⟨hf, ?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hd
      · exact hs q hq
    · rintro ⟨hf, hq⟩
      have hr : f * (∏ q ∈ s, q) ∣ n :=
        (ih hs' hf').mpr ⟨hf, fun q h => hq q (Finset.mem_insert_of_mem h)⟩
      exact hcop.mul_dvd_of_dvd_of_dvd (hq p (Finset.mem_insert_self _ _)) hr

/-- The nonzero and nonidentity prime values are the primes that must be suppressed. -/
noncomputable def suppressed (f y : ℕ) (χ : DirichletCharacter ℂ f) : Finset ℕ := by
  classical
  exact (Finset.range (y+1)).filter
    (fun p => p.Prime ∧ χ (p : ZMod f) ≠ 0 ∧ χ (p : ZMod f) ≠ 1)

noncomputable def obstructionCost (f y : ℕ) (χ : DirichletCharacter ℂ f) : ℕ :=
  f * ∏ p ∈ suppressed f y χ, p

lemma mem_suppressed_iff {f y p : ℕ} {χ : DirichletCharacter ℂ f} :
    p ∈ suppressed f y χ ↔ p.Prime ∧ p ≤ y ∧
      χ (p : ZMod f) ≠ 0 ∧ χ (p : ZMod f) ≠ 1 := by
  classical
  simp only [suppressed, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  tauto

/-- For f | n, divisibility by the cost exactly matches triviality at the
eligible primes. This lemma does not require the character to be primitive. -/
theorem cost_iff_trivial_on_eligible {f n y : ℕ} (χ : DirichletCharacter ℂ f)
    (hf : f ∣ n) :
    obstructionCost f y χ ∣ n ↔
      ∀ p : ℕ, p.Prime → p ≤ y → p.Coprime n → χ (p : ZMod f) = 1 := by
  classical
  let s := suppressed f y χ
  have hp : ∀ p ∈ s, p.Prime := fun _ h => (mem_suppressed_iff.mp h).1
  have hnf : ∀ p ∈ s, ¬ p ∣ f := by
    intro p h
    have hz := (mem_suppressed_iff.mp h).2.2.1
    have hu : IsUnit (p : ZMod f) := MulChar.apply_ne_zero_iff.mp hz
    exact (hp p h).coprime_iff_not_dvd.mp ((ZMod.isUnit_iff_coprime p f).mp hu)
  change f * (∏ p ∈ s, p) ∣ n ↔ _
  rw [cost_product_dvd_iff f n s hp hnf]
  constructor
  · rintro ⟨_, hd⟩ p hprime hy hc
    by_contra hn
    have hu : IsUnit (p : ZMod f) :=
      (ZMod.isUnit_iff_coprime p f).mpr (hc.coprime_dvd_right hf)
    have hz : χ (p : ZMod f) ≠ 0 := MulChar.apply_ne_zero_iff.mpr hu
    exact (hprime.coprime_iff_not_dvd.mp hc)
      (hd p (mem_suppressed_iff.mpr ⟨hprime, hy, hz, hn⟩))
  · intro ht
    refine ⟨hf, ?_⟩
    intro p hm
    obtain ⟨hprime, hy, _, hne⟩ := mem_suppressed_iff.mp hm
    by_contra hd
    exact hne (ht p hprime hy (hprime.coprime_iff_not_dvd.mpr hd))

lemma changeLevel_at_coprime_nat {f n : ℕ} (χ : DirichletCharacter ℂ f)
    (hf : f ∣ n) (p : ℕ) (hc : p.Coprime n) :
    DirichletCharacter.changeLevel hf χ (p : ZMod n) = χ (p : ZMod f) := by
  simpa only [Int.cast_natCast] using
    DirichletCharacter.changeLevel_eq_cast_of_dvd' χ hf (a := (p : ℤ)) hc.isCoprime

/-- Inverse obstruction theorem: all failed moduli are multiples of costs
of primitive prime-order characters. The computational enumeration is a
separate obligation: this theorem alone proves no finite record table. -/
theorem fails_iff_primitiveCost (n y : ℕ) [NeZero n] :
    generationFails n y ↔
      ∃ (f ℓ : ℕ) (χ : DirichletCharacter ℂ f),
        f ≠ 0 ∧ ℓ.Prime ∧ χ.IsPrimitive ∧ orderOf χ = ℓ ∧
        obstructionCost f y χ ∣ n := by
  rw [fails_iff_primeOrder]
  constructor
  · rintro ⟨ℓ, ψ, hℓ, ho, hψ⟩
    have hf := ψ.conductor_dvd_level
    have hchg := ψ.changeLevel_primitiveCharacter
    have hinj := DirichletCharacter.changeLevel_injective (R := ℂ) hf
    have ho' : orderOf ψ.primitiveCharacter = ℓ := by
      calc
        orderOf ψ.primitiveCharacter = orderOf (DirichletCharacter.changeLevel hf ψ.primitiveCharacter) :=
          (orderOf_injective _ hinj _).symm
        _ = ℓ := by rw [hchg, ho]
    refine ⟨ψ.conductor, ℓ, ψ.primitiveCharacter, ψ.conductor_ne_zero, hℓ,
      ψ.primitiveCharacter_isPrimitive, ho', ?_⟩
    apply (cost_iff_trivial_on_eligible ψ.primitiveCharacter hf).mpr
    intro p hp hy hc
    rw [← changeLevel_at_coprime_nat ψ.primitiveCharacter hf p hc, hchg]
    exact hψ p hp hy hc
  · rintro ⟨f, ℓ, χ, hf0, hℓ, _, ho, hd⟩
    have hf : f ∣ n := dvd_trans (show f ∣ obstructionCost f y χ from
      ⟨∏ p ∈ suppressed f y χ, p, rfl⟩) hd
    let ψ := DirichletCharacter.changeLevel hf χ
    have hinj := DirichletCharacter.changeLevel_injective (R := ℂ) hf
    have ho' : orderOf ψ = ℓ := (orderOf_injective _ hinj χ).trans ho
    refine ⟨ℓ, ψ, hℓ, ho', ?_⟩
    intro p hp hy hc
    change DirichletCharacter.changeLevel hf χ (p : ZMod n) = 1
    rw [changeLevel_at_coprime_nat χ hf p hc]
    exact (cost_iff_trivial_on_eligible χ hf).mp hd p hp hy hc

#print axioms cost_product_dvd_iff
#print axioms cost_iff_trivial_on_eligible
#print axioms fails_iff_primitiveCost

end FM06.Obstruction
