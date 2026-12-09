import FM06.InverseObstruction
import ConductorReduction

/-! W11: connect W06 inverse obstruction to the independently replayed W07
conductor classification. No claim about correctness of the C++ enumeration
or the 100-billion record table is made by the conditional final theorem. -/
namespace FM06.Certificate
open FM06.Obstruction FM06.Conductor
open scoped BigOperators

/-- A prime divisor of a product of distinct prime factors belongs to that set. -/
theorem primeDvdPrimeProduct {s : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (hs : ∀ q ∈ s, Nat.Prime q)
    (hd : p ∣ ∏ q ∈ s, q) : p ∈ s := by
  obtain ⟨q, hq, hdq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd
  have he := (Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp hdq
  exact he.symm ▸ hq

theorem squarefreePrimeProduct (s : Finset ℕ) (hs : ∀ q ∈ s, Nat.Prime q) :
    Squarefree (∏ q ∈ s, q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self _ _)
    have hs' : ∀ q ∈ s, Nat.Prime q :=
      fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s, q) := hp.coprime_iff_not_dvd.mpr
      (fun hd => hps (primeDvdPrimeProduct hp hs' hd))
    rw [Finset.prod_insert hps, Nat.squarefree_mul hcop]
    exact ⟨hp.prime.squarefree, ih hs'⟩

theorem suppressionPrimeProductSquarefree {f y : ℕ} (χ : DirichletCharacter ℂ f) :
    Squarefree (∏ p ∈ suppressed f y χ, p) :=
  squarefreePrimeProduct _ (fun _ h => (mem_suppressed_iff.mp h).1)

theorem suppressedNotDvdConductor {f y p : ℕ} (χ : DirichletCharacter ℂ f)
    (h : p ∈ suppressed f y χ) : ¬ p ∣ f := by
  obtain ⟨hp, _, hz, _⟩ := mem_suppressed_iff.mp h
  exact hp.coprime_iff_not_dvd.mp
    ((ZMod.isUnit_iff_coprime p f).mp (MulChar.apply_ne_zero_iff.mp hz))

/-- Suppression does not increase the valuation of a conductor prime. -/
theorem powDvdCostIffOfDvdConductor {f y p : ℕ} (χ : DirichletCharacter ℂ f)
    (hp : p.Prime) (hf : p ∣ f) (a : ℕ) :
    p ^ a ∣ obstructionCost f y χ ↔ p ^ a ∣ f := by
  have hs : ∀ q ∈ suppressed f y χ, Nat.Prime q :=
    fun _ h => (mem_suppressed_iff.mp h).1
  have hc : p.Coprime (∏ q ∈ suppressed f y χ, q) :=
    hp.coprime_iff_not_dvd.mpr (fun hd =>
      suppressedNotDvdConductor χ (primeDvdPrimeProduct hp hs hd) hf)
  change p ^ a ∣ f * (∏ q ∈ suppressed f y χ, q) ↔ _
  exact (hc.pow_left a).dvd_mul_right

/-- A squared prime in the minimal modulus must already divide the conductor twice. -/
theorem squareDvdCostIff {f y p : ℕ} (χ : DirichletCharacter ℂ f) (hp : p.Prime) :
    p ^ 2 ∣ obstructionCost f y χ ↔ p ^ 2 ∣ f := by
  by_cases hf : p ∣ f
  · exact powDvdCostIffOfDvdConductor χ hp hf 2
  · constructor
    · intro hd
      have hc : (p ^ 2).Coprime f := (hp.coprime_iff_not_dvd.mpr hf).pow_left 2
      have hprod : p ^ 2 ∣ ∏ q ∈ suppressed f y χ, q :=
        hc.dvd_mul_left.mp (show p ^ 2 ∣ f * ∏ q ∈ suppressed f y χ, q from hd)
      exact False.elim ((Nat.squarefree_iff_prime_squarefree.mp
        (suppressionPrimeProductSquarefree χ)) p hp (by simpa only [pow_two] using hprod))
    · intro hd
      exact dvd_trans hd (show f ∣ obstructionCost f y χ from dvd_mul_right _ _)

/-- No prime above the suppression cutoff can enter the cost via suppression. -/
theorem largePrimeDvdCost {f y p : ℕ} (χ : DirichletCharacter ℂ f)
    (hp : p.Prime) (hy : y < p) (hd : p ∣ obstructionCost f y χ) : p ∣ f := by
  rcases hp.dvd_mul.mp (show p ∣ f * ∏ q ∈ suppressed f y χ, q from hd) with h | h
  · exact h
  · have hm := primeDvdPrimeProduct hp
      (fun q hq => (mem_suppressed_iff.mp hq).1) h
    exact False.elim ((not_le_of_gt hy) (mem_suppressed_iff.mp hm).2.1)

/-- Any square in an odd-order primitive obstruction cost is the wild square;
    higher exponents cannot occur. -/
theorem squareDvdCostForcesWild {f y l p : ℕ} [NeZero f]
    (χ : DirichletCharacter ℂ f) (hl : l.Prime) (hl3 : 3 ≤ l)
    (ho : orderOf χ = l) (hprim : χ.IsPrimitive) (hp : p.Prime)
    (hs : p ^ 2 ∣ obstructionCost f y χ) :
    p = l ∧ ¬ p ^ 3 ∣ obstructionCost f y χ := by
  have hsq : p ^ 2 ∣ f := (squareDvdCostIff χ hp).mp hs
  have hpf : p ∣ f := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hsq
  have hχ : χ ^ l = 1 := by rw [← ho]; exact pow_orderOf_eq_one χ
  rcases primitivePrimeDivisorShape χ hl hl3 hχ hprim p hp hpf with
    ⟨_, _, hnot⟩ | ⟨he, _, hcube⟩
  · exact False.elim (hnot hsq)
  · exact ⟨he, fun h => hcube ((powDvdCostIffOfDvdConductor χ hp hpf 3).mp h)⟩

theorem oddPrimitiveCostGeThree {f y l : ℕ} [NeZero f]
    (χ : DirichletCharacter ℂ f) (hl : l.Prime) (hl3 : 3 ≤ l)
    (ho : orderOf χ = l) (hprim : χ.IsPrimitive) : 3 ≤ obstructionCost f y χ := by
  obtain ⟨hf1, hshape⟩ := exactOddPrimeConductorNecessary χ hl hl3 ho hprim
  have hf2 : f ≠ 2 := by
    intro he
    have hd : 2 ∣ f := by rw [he]
    rcases hshape 2 Nat.prime_two hd with ⟨_, h, _⟩ | ⟨h, _, _⟩
    · have hle := Nat.le_of_dvd (by decide : 0 < 2 - 1) h
      omega
    · omega
  have hf0 := NeZero.ne f
  have hf3 : 3 ≤ f := by omega
  have hpos : 0 < ∏ p ∈ suppressed f y χ, p :=
    Finset.prod_pos (fun p hp => (mem_suppressed_iff.mp hp).1.pos)
  have hmpos : 0 < obstructionCost f y χ :=
    Nat.mul_pos (Nat.pos_of_ne_zero hf0) hpos
  exact le_trans hf3 (Nat.le_of_dvd hmpos
    (show f ∣ obstructionCost f y χ from dvd_mul_right _ _))

/-- Necessary conditions mirrored by Work::check in odd_harmonic.cpp.
The gcd test is expressed pointwise, before integer implementation equivalence. -/
structure OddMinimalCandidate (m y l : ℕ) : Prop where
  primeOrder : l.Prime
  oddOrder : 3 ≤ l
  notFour : ¬ 4 ∣ m
  noCube : ∀ p : ℕ, p.Prime → ¬ p ^ 3 ∣ m
  onlyWildSquare : ∀ p : ℕ, p.Prime → p ^ 2 ∣ m → p = l
  largeTame : ∀ p : ℕ, p.Prime → p ∣ m → y < p → ¬ p ^ 2 ∣ m → l ∣ p - 1
  orderSource : (∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ m) ∨
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ l ∣ p - 1

/-- Soundness of the mathematical odd-order candidate filters. -/
theorem oddPrimitiveCostCandidate {f y l : ℕ} [NeZero f]
    (χ : DirichletCharacter ℂ f) (hl : l.Prime) (hl3 : 3 ≤ l)
    (ho : orderOf χ = l) (hprim : χ.IsPrimitive) :
    OddMinimalCandidate (obstructionCost f y χ) y l := by
  obtain ⟨hf1, hshape⟩ := exactOddPrimeConductorNecessary χ hl hl3 ho hprim
  have hsquare (p : ℕ) (hp : p.Prime) (hs : p ^ 2 ∣ obstructionCost f y χ) :=
    squareDvdCostForcesWild χ hl hl3 ho hprim hp hs
  refine ⟨hl, hl3, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have he := (hsquare 2 Nat.prime_two (by simpa using h)).1
    omega
  · intro p hp hcube
    have hsq : p ^ 2 ∣ obstructionCost f y χ :=
      dvd_trans (show p ^ 2 ∣ p ^ 3 from ⟨p, by rw [show 3 = 2 + 1 by decide, pow_succ]⟩) hcube
    exact (hsquare p hp hsq).2 hcube
  · exact fun p hp hs => (hsquare p hp hs).1
  · intro p hp hm hy hsq
    have hf := largePrimeDvdCost χ hp hy hm
    rcases hshape p hp hf with ⟨_, hd, _⟩ | ⟨_, hs, _⟩
    · exact hd
    · exact False.elim (hsq ((squareDvdCostIff χ hp).mpr hs))
  · obtain ⟨p, hp, hf⟩ := Nat.exists_prime_and_dvd hf1
    rcases hshape p hp hf with ⟨_, hd, _⟩ | ⟨_, hs, _⟩
    · exact Or.inr ⟨p, hp, dvd_trans hf
        (show f ∣ obstructionCost f y χ from dvd_mul_right _ _), hd⟩
    · exact Or.inl ⟨p, hp, (squareDvdCostIff χ hp).mpr hs⟩

/-- Formal composition theorem. The two explicit premises are the finite
quadratic and odd-order certificate obligations, not axioms or asserted results. -/
theorem boundedGenerationFromCostChecks (B n y : ℕ) [NeZero n] (hn : n ≤ B)
    (hquad : ∀ f (χ : DirichletCharacter ℂ f), f ≠ 0 → χ.IsPrimitive →
      orderOf χ = 2 → ¬ obstructionCost f y χ ∣ n)
    (hodd : ∀ m l, 3 ≤ m → m ≤ B → OddMinimalCandidate m y l →
      ∀ f (χ : DirichletCharacter ℂ f), f ≠ 0 → χ.IsPrimitive →
        orderOf χ = l → obstructionCost f y χ ≠ m) :
    ¬ generationFails n y := by
  intro hfail
  obtain ⟨f, l, χ, hf, hl, hprim, ho, hd⟩ :=
    (fails_iff_primitiveCost n y).mp hfail
  by_cases h2 : l = 2
  · exact hquad f χ hf hprim (ho.trans h2) hd
  · have hl2 := hl.two_le
    have hl3 : 3 ≤ l := by omega
    letI : NeZero f := ⟨hf⟩
    have hm3 := oddPrimitiveCostGeThree (y := y) χ hl hl3 ho hprim
    have hmB := le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) hd) hn
    have hc := oddPrimitiveCostCandidate (y := y) χ hl hl3 ho hprim
    exact hodd (obstructionCost f y χ) l hm3 hmB hc f χ hf hprim ho rfl

#print axioms primeDvdPrimeProduct
#print axioms squarefreePrimeProduct
#print axioms suppressionPrimeProductSquarefree
#print axioms suppressedNotDvdConductor
#print axioms powDvdCostIffOfDvdConductor
#print axioms squareDvdCostIff
#print axioms largePrimeDvdCost
#print axioms squareDvdCostForcesWild
#print axioms oddPrimitiveCostGeThree
#print axioms oddPrimitiveCostCandidate
#print axioms boundedGenerationFromCostChecks

end FM06.Certificate
