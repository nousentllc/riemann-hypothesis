import RepresentationSymbols
import FM06.InverseObstruction

namespace FM06.QuadraticCost
open FM06.Obstruction FM06.QuadraticRepresentation FM06.SignedEnumerator FM06.QuadraticSemantics

/-- With torsion two, a nonzero, nonidentity value is precisely minus one. -/
theorem quadraticSuppressedValue {f : ℕ} (χ : DirichletCharacter ℂ f)
    (ht : χ^2=1) (p : ℕ) :
    (χ (p : ZMod f) ≠ 0 ∧ χ (p : ZMod f) ≠ 1) ↔ χ (p : ZMod f) = -1 := by
  have hq : χ.IsQuadratic := MulChar.isQuadratic_iff_sq_eq_one.mpr ht
  rcases hq (p : ZMod f) with h | h | h <;> norm_num [h]

theorem suppressionListProduct (s : Bool) (f : ℕ) (ps : List ℕ) :
    suppression s f ps = (ps.map (fun p => if negativeBit s f p then p else 1)).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [suppression,ih]

/-- Exact binding to W06's actual cost, not a duplicate definition.
    A complete duplicate-free prime list is an explicit premise. -/
theorem costEquality {f y : ℕ} (χ : DirichletCharacter ℂ f)
    (ht : χ^2=1) (s : Bool) (ps : List ℕ) (hn : ps.Nodup)
    (hps : ∀ p, p ∈ ps ↔ p.Prime ∧ p≤y)
    (hr : ∀ (q : ℕ) (hq : q.Prime), χ (q : ZMod f) =
      (primeSymbol (signedInteger s f) q hq : ℂ)) :
    obstructionCost f y χ = f * suppression s f ps := by
  classical
  let g : ℕ → ℕ := fun p => if negativeBit s f p then p else 1
  have hs : suppressed f y χ = ps.toFinset.filter (fun p => negativeBit s f p = true) := by
    ext p
    simp only [mem_suppressed_iff,Finset.mem_filter,List.mem_toFinset,hps]
    by_cases hp : p.Prime
    · have he : (χ (p : ZMod f) ≠ 0 ∧ χ (p : ZMod f) ≠ 1) ↔
          negativeBit s f p = true := by
        rw [quadraticSuppressedValue χ ht p,hr p hp,signBitSymbol s f p hp]
        norm_cast
      simp only [hp,true_and,he]
    · simp [hp]
  unfold obstructionCost
  rw [hs,Finset.prod_filter]
  congr 1
  have hprod := List.prod_toFinset g hn
  rw [suppressionListProduct]
  simpa [g] using hprod

/-- The actual arithmetic exclusion consumes a representation, not its converse.
    This gate does not assert that a huge list has been evaluated by Lean. -/
theorem representedCostExcluded {f y W A B n : ℕ} (χ : DirichletCharacter ℂ f)
    (ht : χ^2=1) (hf : 0<f) (hn : 0<n) (hnA : A≤n) (hnB : n≤B)
    (s : Bool) (hfund : fundamentalBit s f=true)
    (hr : ∀ (q : ℕ) (hq : q.Prime), χ (q : ZMod f) =
      (primeSymbol (signedInteger s f) q hq : ℂ))
    (ps ts : List ℕ) (hnd : (ps++ts).Nodup)
    (hps : ∀ p, p∈ps++ts ↔ p.Prime ∧ p≤y)
    (hW : 0<W) (hper : ∀ p∈ps, signPeriod p ∣ W)
    (hempty : acceptedCandidates W A B ps ts fundamentalBit=[]) :
    ¬ obstructionCost f y χ ∣ n := by
  intro hd
  have hcost := costEquality χ ht s (ps++ts) hnd hps hr
  rw [hcost] at hd
  have hpp : ∀ p∈ps, 0<p := fun p hp =>
    ((hps p).mp (List.mem_append.mpr (Or.inl hp))).1.pos
  have htt : ∀ p∈ts, 0<p := fun p hp =>
    ((hps p).mp (List.mem_append.mpr (Or.inr hp))).1.pos
  have hc : 0 < f * suppression s f (ps++ts) :=
    Nat.mul_pos hf (suppressionPositive s f _ (fun p hp => ((hps p).mp hp).1.pos))
  have hle := (Nat.le_of_dvd hn hd).trans hnB
  obtain ⟨k,hk⟩ := hd
  have hb : ∃ j : ℕ, A ≤ j*(f*suppression s f (ps++ts)) ∧
      j*(f*suppression s f (ps++ts)) ≤ B := by
    refine ⟨k,?_,?_⟩
    · rw [mul_comm k,← hk]; exact hnA
    · rw [mul_comm k,← hk]; exact hnB
  exact emptyExcludes hf hW hpp htt hper hfund hle hb hempty

#print axioms quadraticSuppressedValue
#print axioms suppressionListProduct
#print axioms costEquality
#print axioms representedCostExcluded
end FM06.QuadraticCost
