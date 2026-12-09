import Interpretation
import RawArithmetic

/-! The noncomputable mathematical interpretation is confined to proofs.
The executable acceptance bit is defined entirely in RawArithmetic. -/
namespace FM06.Raw
open FM06.Obstruction FM06.Conductor FM06.Certificate FM06.Coordinates FM06.Interpretation

theorem primeBitSpec (p : ℕ) : primeBit p = true ↔ p.Prime := by
  rw [Nat.prime_def_lt']
  simp only [primeBit, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp,?_⟩
    intro d hd hlt
    have hh := h d hlt
    simpa only [if_neg (not_lt.mpr hd), decide_eq_true_eq] using hh
  · rintro ⟨hp,h⟩
    refine ⟨hp,?_⟩
    intro d hlt
    by_cases hd : d < 2
    · simp [hd]
    · simp [hd,h d (Nat.le_of_not_gt hd) hlt]

theorem nodupBitSpec (ks : List ℕ) : nodupBit ks = true ↔ ks.Nodup := by
  induction ks with
  | nil => simp [nodupBit]
  | cons k ks ih => simp [nodupBit,ih,List.nodup_cons]

theorem rawPowReference (b e m : ℕ) : rawPow b e m = certificateModPow b e m := by
  unfold rawPow certificateModPow
  rw [← Nat.cast_pow, ZMod.val_natCast]

theorem rawFactorSpec (n : ℕ) (f : Factors) :
    rawFactorCheck n f = true ↔
      f.keys.Nodup ∧ (∀ p ∈ f.keys, p.Prime ∧ 0 < f.exponent p) ∧
      (f.keys.map (fun p => p ^ f.exponent p)).prod = n := by
  simp only [rawFactorCheck, Bool.and_eq_true, nodupBitSpec, decide_eq_true_eq,
    List.all_eq_true, primeBitSpec, beq_iff_eq]

noncomputable def interpretFactors (f : Factors) : ℕ →₀ ℕ :=
  Finsupp.onFinset f.keys.toFinset
    (fun p => if p ∈ f.keys then f.exponent p else 0)
    (by
      intro p hp
      by_cases h : p ∈ f.keys
      · exact List.mem_toFinset.mpr h
      · simp [h] at hp)

theorem interpretExponent (f : Factors) {p : ℕ} (hp : p ∈ f.keys) :
    interpretFactors f p = f.exponent p := by
  simp [interpretFactors, hp]

theorem interpretSupport (f : Factors)
    (h : ∀ p ∈ f.keys, 0 < f.exponent p) :
    (interpretFactors f).support = f.keys.toFinset := by
  ext p
  rw [Finsupp.mem_support_iff]
  by_cases hp : p ∈ f.keys
  · simp [interpretFactors, hp, (Nat.ne_of_gt (h p hp))]
  · simp [interpretFactors, hp]

theorem rawFactorSound {n : ℕ} {f : Factors} (h : rawFactorCheck n f = true) :
    interpretFactors f = n.factorization := by
  obtain ⟨hnodup,hp,hprod⟩ := (rawFactorSpec n f).mp h
  have hsup := interpretSupport f (fun p h => (hp p h).2)
  apply factorizationCertificate
  · intro p h
    rw [hsup] at h
    exact (hp p (List.mem_toFinset.mp h)).1
  · rw [Finsupp.prod, hsup]
    calc
      _ = ∏ p ∈ f.keys.toFinset, p ^ f.exponent p :=
        Finset.prod_congr rfl (fun p hp => by rw [interpretExponent f (List.mem_toFinset.mp hp)])
      _ = (f.keys.map (fun p => p ^ f.exponent p)).prod :=
        List.prod_toFinset _ hnodup
      _ = n := hprod

theorem rawActiveSet {n l : ℕ} {f : Factors} (h : rawFactorCheck n f = true) :
    (rawActive f l).toFinset = activeFactorSet (interpretFactors f) l := by
  obtain ⟨_,hp,_⟩ := (rawFactorSpec n f).mp h
  have hsup := interpretSupport f (fun p h => (hp p h).2)
  ext p
  rw [List.mem_toFinset, rawActive, List.mem_filter, activeFactorSet,
    Finset.mem_filter, hsup, List.mem_toFinset, decide_eq_true_eq]
  constructor
  · rintro ⟨hm,ha⟩
    exact ⟨hm, by simpa only [interpretExponent f hm] using ha⟩
  · rintro ⟨hm,ha⟩
    exact ⟨hm, by simpa only [interpretExponent f hm] using ha⟩

def interpretRank (c : RankData) : FullRankData :=
  ⟨c.root,c.label,c.entry,c.inverse⟩

theorem rawRootSpec (p l r : ℕ) :
    rawRoot p l r = true ↔ RootResidueValid p l r := by
  simp only [rawRoot, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    rawPowReference, RootResidueValid]

theorem rawRootGuardSpec (p l r : ℕ) :
    rawRootGuard p l r = true ↔ (l ∣ p-1 → RootResidueValid p l r) := by
  by_cases h : l ∣ p-1 <;> simp [rawRootGuard,h,rawRootSpec]

theorem rawRowSpec (p l r b k : ℕ) :
    rawRow p l r b k = true ↔ ArithmeticRowValid p l r b k := by
  by_cases h : l ∣ p-1 <;> simp [rawRow,ArithmeticRowValid,h,rawPowReference]

theorem rawFullSpec (n l y : ℕ) (f : Factors) (c : RankData) :
    rawFullCheck n l y f c = true ↔
    3 ≤ n ∧ l.Prime ∧ 3 ≤ l ∧ rawFactorCheck n f = true ∧
    (∀ p ∈ rawActive f l, l ∣ p-1 → RootResidueValid p l (c.root p)) ∧
    (∀ i ∈ rawActive f l, (c.label i).Prime ∧ c.label i ≤ y ∧
      Nat.gcd (c.label i) n = 1 ∧
      ∀ p ∈ rawActive f l, c.entry i p < l ∧
        ArithmeticRowValid p l (c.root p) (c.label i) (c.entry i p)) ∧
    (∀ i ∈ rawActive f l, ∀ j ∈ rawActive f l, c.inverse i j < l ∧
      rawDot (rawActive f l) c i j % l = (if i = j then 1 else 0)) := by
  simp only [rawFullCheck, rawRows, rawInverse, Bool.and_eq_true, decide_eq_true_eq,
    primeBitSpec,List.all_eq_true,rawRootGuardSpec,rawRowSpec,beq_iff_eq]

/-- Equivalence to the original verified mathematical predicate for a
    validated list representation, including every coordinate and inverse check. -/
theorem rawFullEquiv {n l y : ℕ} (f : Factors) (c : RankData)
    (hfac : rawFactorCheck n f = true) :
    rawFullCheck n l y f c = true ↔
      FullCertificateValid n l y (interpretFactors f) (interpretRank c) := by
  obtain ⟨hnodup,hp,hprod⟩ := (rawFactorSpec n f).mp hfac
  have hsup := interpretSupport f (fun p h => (hp p h).2)
  have hp' : ∀ p ∈ (interpretFactors f).support, p.Prime := by
    intro p h
    rw [hsup] at h
    exact (hp p (List.mem_toFinset.mp h)).1
  have hprod' : (interpretFactors f).prod (· ^ ·) = n := by
    rw [Finsupp.prod, hsup]
    calc
      _ = ∏ p ∈ f.keys.toFinset, p ^ f.exponent p :=
        Finset.prod_congr rfl (fun p hp => by rw [interpretExponent f (List.mem_toFinset.mp hp)])
      _ = (f.keys.map (fun p => p ^ f.exponent p)).prod := List.prod_toFinset _ hnodup
      _ = n := hprod
  have hm (p : ℕ) : p ∈ rawActive f l ↔ p ∈ activeFactorSet (interpretFactors f) l := by
    rw [← rawActiveSet (l:=l) hfac, List.mem_toFinset]
  have hs (i j : ℕ) : rawDot (rawActive f l) c i j =
      ∑ k ∈ activeFactorSet (interpretFactors f) l, c.entry i k * c.inverse k j := by
    unfold rawDot
    rw [← rawActiveSet (l:=l) hfac]
    exact (List.sum_toFinset _ (hnodup.filter _)).symm
  constructor
  · intro h
    obtain ⟨hn,hl,hl3,_,hr,he,hi⟩ := (rawFullSpec n l y f c).mp h
    refine ⟨hn,hl,hl3,hp',hprod',?_,?_,?_⟩
    · intro p h
      exact hr p ((hm p).mpr h)
    · intro i h
      obtain ⟨hprime,hy,hg,hrow⟩ := he i ((hm i).mpr h)
      exact ⟨hprime,hy,hg,fun p h => hrow p ((hm p).mpr h)⟩
    · intro i h j h'
      obtain ⟨hb,hmul⟩ := hi i ((hm i).mpr h) j ((hm j).mpr h')
      exact ⟨hb,by rw [hs] at hmul; exact hmul⟩
  · intro h
    obtain ⟨hn,hl,hl3,_,_,hr,he,hi⟩ := h
    apply (rawFullSpec n l y f c).mpr
    refine ⟨hn,hl,hl3,hfac,?_,?_,?_⟩
    · intro p h
      exact hr p ((hm p).mp h)
    · intro i h
      obtain ⟨hprime,hy,hg,hrow⟩ := he i ((hm i).mp h)
      exact ⟨hprime,hy,hg,fun p h => hrow p ((hm p).mp h)⟩
    · intro i h j h'
      obtain ⟨hb,hmul⟩ := hi i ((hm i).mp h) j ((hm j).mp h')
      exact ⟨hb,by rw [hs]; exact hmul⟩

theorem rawFullSound {n l y : ℕ} (f : Factors) (c : RankData)
    (h : rawFullCheck n l y f c = true) :
    ¬ ∃ ψ : DirichletCharacter ℂ n, orderOf ψ = l ∧
      ∀ u ∈ smallPrimeUnits n y, ψ u = 1 := by
  have hf := ((rawFullSpec n l y f c).mp h).2.2.2.1
  have hv := (rawFullEquiv f c hf).mp h
  exact fullCertificateCheckSound _ _ (show fullCertificateCheck n l y
    (interpretFactors f) (interpretRank c) = true from decide_eq_true hv)

theorem rawIntervalFactor {B y : ℕ} {fs : ℕ → Factors}
    {cs : ℕ → ℕ → RankData} (h : rawIntervalCheck B y fs cs = true)
    {m : ℕ} (hm : 3 ≤ m) (hB : m ≤ B) :
    rawFactorCheck m (fs m) = true := by
  unfold rawIntervalCheck at h
  have h' := List.all_eq_true.mp h m (List.mem_range.mpr (by omega))
  simp only [if_neg (not_lt.mpr hm), Bool.and_eq_true] at h'
  exact h'.1

theorem rawIntervalPair {B y : ℕ} {fs : ℕ → Factors}
    {cs : ℕ → ℕ → RankData} (h : rawIntervalCheck B y fs cs = true)
    {m l : ℕ} (hm : 3 ≤ m) (hB : m ≤ B) (hl : l ≤ m)
    (hr : rawRelevant (fs m) l = true) :
    rawFullCheck m l y (fs m) (cs m l) = true := by
  unfold rawIntervalCheck at h
  have h' := List.all_eq_true.mp h m (List.mem_range.mpr (by omega))
  simp only [if_neg (not_lt.mpr hm), Bool.and_eq_true] at h'
  have hh := List.all_eq_true.mp h'.2 l (List.mem_range.mpr (by omega))
  simpa [hr] using hh

/-- Every genuine odd minimal obstruction is retained by the conservative
    active-order route. -/
theorem rawCandidateRelevant {m l y : ℕ} {f : Factors} (hm : 3 ≤ m)
    (hc : OddMinimalCandidate m y l) (hf : rawFactorCheck m f = true) :
    l ≤ m ∧ rawRelevant f l = true := by
  have hfac := rawFactorSound hf
  have hsupport := interpretSupport f (fun p hp => (((rawFactorSpec m f).mp hf).2.1 p hp).2)
  have hkey (p : ℕ) (hp : p.Prime) (hd : p ∣ m) : p ∈ f.keys := by
    apply List.mem_toFinset.mp
    rw [← hsupport,hfac,Nat.support_factorization]
    exact Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩
  have ha : ∃ p ∈ rawActive f l, l ≤ m := by
    rcases hc.orderSource with ⟨p,hp,hd⟩ | ⟨p,hp,hd,hlp⟩
    · have he := hc.onlyWildSquare p hp hd
      have hpd : p ∣ m := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hd
      have hk := hkey p hp hpd
      have hval : 2 ≤ m.factorization p :=
        (hp.pow_dvd_iff_le_factorization (by omega : m ≠ 0)).mp hd
      have hval' : 2 ≤ f.exponent p := by
        rw [← interpretExponent f hk,hfac]
        exact hval
      refine ⟨p, List.mem_filter.mpr ⟨hk,decide_eq_true (Or.inr ⟨he,hval'⟩)⟩,?_⟩
      rw [← he]
      exact Nat.le_of_dvd (by omega) hpd
    · have hk := hkey p hp hd
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hlp
      have hpm := Nat.le_of_dvd (by omega : 0 < m) hd
      exact ⟨p,List.mem_filter.mpr ⟨hk,decide_eq_true (Or.inl hlp)⟩,by omega⟩
  obtain ⟨p,hp,hle⟩ := ha
  refine ⟨hle,?_⟩
  simp only [rawRelevant,Bool.and_eq_true,decide_eq_true_eq,primeBitSpec]
  exact ⟨hc.oddOrder,hc.primeOrder,List.any_eq_true.mpr ⟨p,hp,rfl⟩⟩

theorem rawIntervalOddExclusion {B y : ℕ} {fs : ℕ → Factors}
    {cs : ℕ → ℕ → RankData} (h : rawIntervalCheck B y fs cs = true)
    (m l : ℕ) (hm : 3 ≤ m) (hB : m ≤ B) (hc : OddMinimalCandidate m y l) :
    ¬ ∃ ψ : DirichletCharacter ℂ m, orderOf ψ = l ∧
        ∀ u ∈ smallPrimeUnits m y, ψ u = 1 := by
  obtain ⟨hle,hr⟩ := rawCandidateRelevant hm hc (rawIntervalFactor h hm hB)
  exact rawFullSound _ _ (rawIntervalPair h hm hB hle hr)

theorem boundedGenerationFromRawCertificates (B n y : ℕ) [NeZero n] (hn : n ≤ B)
    (fs : ℕ → Factors) (cs : ℕ → ℕ → RankData)
    (hcheck : rawIntervalCheck B y fs cs = true)
    (hquad : ∀ f (χ : DirichletCharacter ℂ f), f ≠ 0 → χ.IsPrimitive →
      orderOf χ = 2 → ¬ obstructionCost f y χ ∣ n) :
    ¬ generationFails n y := by
  apply boundedGenerationFromRankChecks B n y hn hquad
  exact rawIntervalOddExclusion hcheck

#print axioms primeBitSpec
#print axioms nodupBitSpec
#print axioms rawPowReference
#print axioms rawFactorSpec
#print axioms interpretFactors
#print axioms interpretExponent
#print axioms interpretSupport
#print axioms rawFactorSound
#print axioms rawActiveSet
#print axioms rawRootSpec
#print axioms rawRootGuardSpec
#print axioms rawRowSpec
#print axioms rawFullSpec
#print axioms rawFullEquiv
#print axioms rawFullSound
#print axioms rawIntervalFactor
#print axioms rawIntervalPair
#print axioms rawCandidateRelevant
#print axioms rawIntervalOddExclusion
#print axioms boundedGenerationFromRawCertificates
end FM06.Raw
