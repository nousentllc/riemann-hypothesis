import QuadraticGlobal
import QuadraticCost
import QuadraticBridge

namespace FM06.QuadraticIntegration
open FM06.Obstruction FM06.Quadratic FM06.QuadraticRepresentation FM06.QuadraticGlobal
  FM06.QuadraticCost FM06.SignedEnumerator FM06.QuadraticSemantics FM06.Raw

/-- Discharge the conductor restrictions from the earlier accepted W14E theorem. -/
theorem primitiveQuadraticRepresentation {f : ℕ} [NeZero f]
    (χ : DirichletCharacter ℂ f) (hp : χ.IsPrimitive) (ho : orderOf χ=2) :
    ∃ s : Bool, fundamentalBit s f=true ∧
      ∀ (q : ℕ) (hq : q.Prime), χ (q : ZMod f) =
        (primeSymbol (signedInteger s f) q hq : ℂ) := by
  have ht : χ^2=1 := by rw [← ho]; exact pow_orderOf_eq_one χ
  obtain ⟨hf,he,h16,hodd⟩ := quadraticConductorNecessary χ ho hp
  exact globalRepresentation χ hp ht hf he (by simpa using h16) hodd

/-- A failure at a larger cutoff implies a failure at a smaller cutoff.
    Reuse the actual W06 cost-divisibility equivalence. -/
theorem costAtSmallerCutoff {f n y Y : ℕ} (χ : DirichletCharacter ℂ f)
    (hy : y≤Y) (hd : obstructionCost f Y χ ∣ n) :
    obstructionCost f y χ ∣ n := by
  have hf : f ∣ n := dvd_trans (show f ∣ obstructionCost f Y χ from
    dvd_mul_right _ _) hd
  apply (cost_iff_trivial_on_eligible χ hf).mpr
  intro p hp hpy hc
  exact (cost_iff_trivial_on_eligible χ hf).mp hd p hp (hpy.trans hy) hc

/-- The accepted signed-wheel theorem now excludes actual primitive quadratic
    characters, provided the reference empty-list premise is proved. -/
theorem primitiveQuadraticCostExcluded {f y W A B n : ℕ} [NeZero f]
    (χ : DirichletCharacter ℂ f) (hp : χ.IsPrimitive) (ho : orderOf χ=2)
    (hn : 0<n) (hnA : A≤n) (hnB : n≤B)
    (ps ts : List ℕ) (hnd : (ps++ts).Nodup)
    (hps : ∀ p, p∈ps++ts ↔ p.Prime ∧ p≤y)
    (hW : 0<W) (hper : ∀ p∈ps, signPeriod p ∣ W)
    (hempty : acceptedCandidates W A B ps ts fundamentalBit=[]) :
    ¬ obstructionCost f y χ ∣ n := by
  have ht : χ^2=1 := by rw [← ho]; exact pow_orderOf_eq_one χ
  obtain ⟨s,hfund,hr⟩ := primitiveQuadraticRepresentation χ hp ho
  exact representedCostExcluded χ ht (Nat.pos_of_ne_zero (NeZero.ne f))
    hn hnA hnB s hfund hr ps ts hnd hps hW hper hempty

/-- One all-order certificate interface. The quadratic branch may use
    a smaller cutoff; the odd branch retains the larger cutoff. -/
theorem boundedGenerationFromWheelAndRaw {W A B n y Y : ℕ} [NeZero n]
    (hnA : A≤n) (hnB : n≤B) (hy : y≤Y)
    (ps ts : List ℕ) (hnd : (ps++ts).Nodup)
    (hps : ∀ p, p∈ps++ts ↔ p.Prime ∧ p≤y)
    (hW : 0<W) (hper : ∀ p∈ps, signPeriod p ∣ W)
    (hempty : acceptedCandidates W A B ps ts fundamentalBit=[])
    (fs : ℕ → Factors) (cs : ℕ → ℕ → RankData)
    (hodd : rawIntervalCheck B Y fs cs=true) :
    ¬ generationFails n Y := by
  apply boundedGenerationFromRawCertificates B n Y hnB fs cs hodd
  intro f χ hf hp ho hd
  letI : NeZero f := ⟨hf⟩
  exact primitiveQuadraticCostExcluded χ hp ho
    (Nat.pos_of_ne_zero (NeZero.ne n)) hnA hnB ps ts hnd hps hW hper hempty
    (costAtSmallerCutoff χ hy hd)

#print axioms primitiveQuadraticRepresentation
#print axioms costAtSmallerCutoff
#print axioms primitiveQuadraticCostExcluded
#print axioms boundedGenerationFromWheelAndRaw
end FM06.QuadraticIntegration
