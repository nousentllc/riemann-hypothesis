module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

/-!
# Finite threshold and conductor-saving aggregation

These are algebraic lemmas, independent of the analytic explicit formula.
`sum_le_threshold` avoids trusting a sort or a claim that the selected threshold
is optimal. The charged set must be a subset of the supplied finite universe.
In the intended W09 application, that universe contains the primes p < x;
larger primes have already been relaxed into the analytic baseline.

No theorem in this file asserts that a certificate bounds an analytic quantity,
that an obstruction has the required cardinality, or that GRH implies a middle
cell. Those inputs remain explicit at the point where this lemma is applied.
-/

public section

namespace FM06.W09.ThresholdEnvelope

open scoped BigOperators

/-- A finite subset with at most k entries is bounded by any nonnegative
threshold plus all positive excesses in its containing universe. -/
theorem sum_le_threshold {ι : Type*} (s u : Finset ι) (a : ι → ℝ)
    (threshold : ℝ) (k : ℕ) (hsub : s ⊆ u) (hcard : s.card ≤ k)
    (hthreshold : 0 ≤ threshold) :
    ∑ i ∈ s, a i ≤
      (k : ℝ) * threshold + ∑ i ∈ u, max 0 (a i - threshold) := by
  have hpoint (i : ι) : a i ≤ max 0 (a i - threshold) + threshold := by
    calc
      a i = (a i - threshold) + threshold := (sub_add_cancel _ _).symm
      _ ≤ max 0 (a i - threshold) + threshold :=
        add_le_add (le_max_right _ _) (le_refl threshold)
  have hextend :
      ∑ i ∈ s, max 0 (a i - threshold) ≤
        ∑ i ∈ u, max 0 (a i - threshold) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => le_max_left 0 (a i - threshold))
  have hcardCast : (s.card : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hcard
  calc
    ∑ i ∈ s, a i ≤ ∑ i ∈ s, (max 0 (a i - threshold) + threshold) :=
      Finset.sum_le_sum (fun i _ => hpoint i)
    _ = (∑ i ∈ s, max 0 (a i - threshold)) + (s.card : ℝ) * threshold := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (∑ i ∈ u, max 0 (a i - threshold)) + (k : ℝ) * threshold :=
      add_le_add hextend (mul_le_mul_of_nonneg_right hcardCast hthreshold)
    _ = (k : ℝ) * threshold + ∑ i ∈ u, max 0 (a i - threshold) := add_comm _ _

/-- Pointwise certified upper costs can be substituted before aggregation. -/
theorem sum_le_threshold_of_upper {ι : Type*} (s u : Finset ι)
    (a upper : ι → ℝ) (threshold : ℝ) (k : ℕ)
    (hsub : s ⊆ u) (hcard : s.card ≤ k) (hthreshold : 0 ≤ threshold)
    (hupper : ∀ i ∈ u, a i ≤ upper i) :
    ∑ i ∈ s, a i ≤
      (k : ℝ) * threshold + ∑ i ∈ u, max 0 (upper i - threshold) := by
  exact (Finset.sum_le_sum (fun i hi => hupper i (hsub hi))).trans
    (sum_le_threshold s u upper threshold k hsub hcard hthreshold)

/-- A strict certified envelope contradicts the analytic lower bound supplied
by an obstruction. The analytic premise is explicit and is not proved here. -/
theorem no_obstruction_of_strict_threshold {ι : Type*} (s u : Finset ι)
    (a upper : ι → ℝ) (threshold lower : ℝ) (k : ℕ)
    (hsub : s ⊆ u) (hcard : s.card ≤ k) (hthreshold : 0 ≤ threshold)
    (hupper : ∀ i ∈ u, a i ≤ upper i)
    (hlower : lower ≤ ∑ i ∈ s, a i)
    (hstrict : (k : ℝ) * threshold + ∑ i ∈ u, max 0 (upper i - threshold) < lower) :
    False := by
  exact (not_lt_of_ge (hlower.trans
    (sum_le_threshold_of_upper s u a upper threshold k hsub hcard hthreshold hupper))) hstrict

/-- Algebraic effect of conductor saving before finite threshold aggregation.
In the intended application, `saved i = c_f * log i`, `conductor = c_f * log f`,
and `modulus = c_f * log n`. The accepted conductor-saving theorem supplies
`hsaving`; the two disjoint sets are conductor and suppressed primes below x. -/
theorem conductor_defect_le_union {ι : Type*} [DecidableEq ι]
    (conductorPrimes suppressed : Finset ι) (fCost qCost saved : ι → ℝ)
    (conductor modulus : ℝ) (hdisjoint : Disjoint conductorPrimes suppressed)
    (hsaving : conductor ≤ modulus - ∑ i ∈ suppressed, saved i) :
    conductor + (∑ i ∈ conductorPrimes, fCost i) + (∑ i ∈ suppressed, qCost i) ≤
      modulus + ∑ i ∈ conductorPrimes ∪ suppressed, max (fCost i) (qCost i - saved i) := by
  let cost : ι → ℝ := fun i => max (fCost i) (qCost i - saved i)
  have hf : ∑ i ∈ conductorPrimes, fCost i ≤ ∑ i ∈ conductorPrimes, cost i :=
    Finset.sum_le_sum (fun i _ => le_max_left _ _)
  have hq : ∑ i ∈ suppressed, (qCost i - saved i) ≤ ∑ i ∈ suppressed, cost i :=
    Finset.sum_le_sum (fun i _ => le_max_right _ _)
  calc
    conductor + (∑ i ∈ conductorPrimes, fCost i) + (∑ i ∈ suppressed, qCost i)
        ≤ (modulus - ∑ i ∈ suppressed, saved i) +
            (∑ i ∈ conductorPrimes, fCost i) + (∑ i ∈ suppressed, qCost i) :=
      add_le_add (add_le_add hsaving (le_refl _)) (le_refl _)
    _ = modulus + ((∑ i ∈ conductorPrimes, fCost i) +
          ∑ i ∈ suppressed, (qCost i - saved i)) := by
      rw [Finset.sum_sub_distrib]
      simp only [sub_eq_add_neg, add_left_comm, add_comm]
    _ ≤ modulus + ((∑ i ∈ conductorPrimes, cost i) + ∑ i ∈ suppressed, cost i) :=
      add_le_add (le_refl modulus) (add_le_add hf hq)
    _ = modulus + ∑ i ∈ conductorPrimes ∪ suppressed, max (fCost i) (qCost i - saved i) := by
      rw [Finset.sum_union hdisjoint]

/-- Composes the conductor-saving algebra with a finite threshold certificate.
Every mathematical input which still needs a W09 analytic or arithmetic proof
appears in the hypotheses. -/
theorem conductor_defect_le_threshold {ι : Type*} [DecidableEq ι]
    (conductorPrimes suppressed universeSet : Finset ι)
    (fCost qCost saved upper : ι → ℝ) (conductor modulus threshold : ℝ) (k : ℕ)
    (hdisjoint : Disjoint conductorPrimes suppressed)
    (hsaving : conductor ≤ modulus - ∑ i ∈ suppressed, saved i)
    (hsub : conductorPrimes ∪ suppressed ⊆ universeSet)
    (hcard : (conductorPrimes ∪ suppressed).card ≤ k)
    (hthreshold : 0 ≤ threshold)
    (hupper : ∀ i ∈ universeSet, max (fCost i) (qCost i - saved i) ≤ upper i) :
    conductor + (∑ i ∈ conductorPrimes, fCost i) + (∑ i ∈ suppressed, qCost i) ≤
      modulus + ((k : ℝ) * threshold + ∑ i ∈ universeSet, max 0 (upper i - threshold)) := by
  exact (conductor_defect_le_union conductorPrimes suppressed fCost qCost saved
      conductor modulus hdisjoint hsaving).trans
    (add_le_add (le_refl modulus)
      (sum_le_threshold_of_upper (conductorPrimes ∪ suppressed) universeSet
        (fun i => max (fCost i) (qCost i - saved i)) upper threshold k
        hsub hcard hthreshold hupper))

end FM06.W09.ThresholdEnvelope

#print axioms FM06.W09.ThresholdEnvelope.sum_le_threshold
#print axioms FM06.W09.ThresholdEnvelope.sum_le_threshold_of_upper
#print axioms FM06.W09.ThresholdEnvelope.no_obstruction_of_strict_threshold
#print axioms FM06.W09.ThresholdEnvelope.conductor_defect_le_union
#print axioms FM06.W09.ThresholdEnvelope.conductor_defect_le_threshold
