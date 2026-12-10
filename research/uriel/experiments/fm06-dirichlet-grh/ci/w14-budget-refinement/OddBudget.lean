import Interpretation

namespace FM06.OddBudget
open FM06.Obstruction FM06.Conductor FM06.Certificate FM06.Coordinates
open FM06.Interpretation

theorem selectedRankSound {n l y : ℕ} (f : ℕ →₀ ℕ) (c : FullRankData)
    (h : fullCertificateCheck n l y f c = true)
    (χ : DirichletCharacter ℂ n) (ho : orderOf χ=l) :
    ∃ i ∈ activeFactorSet f l, χ (c.label i : ZMod n) ≠ 1 := by
  classical
  by_contra! htriv
  have hv : FullCertificateValid n l y f c := of_decide_eq_true h
  classical
  obtain ⟨hn, hl, hl3, hp, hprod, hroot, hrow, hinv⟩ := hv
  have hf := factorizationCertificate f hp hprod
  subst f
  have hn0 : n ≠ 0 := by omega
  letI : NeZero n := ⟨hn0⟩
  have hmem (p : ActivePrime n l) : (p.1 : ℕ) ∈ activeFactorSet n.factorization l :=
    Finset.mem_filter.mpr ⟨p.1.2,p.2⟩
  have hlocal : ∀ p : ActivePrime n l,
      ∃ ρ : (ZMod (PrimePower n p.1))ˣ →* Multiplicative (ZMod l),
        Function.Surjective ρ ∧
        ρ.ker = (powMonoidHom l : (ZMod (PrimePower n p.1))ˣ →* (ZMod (PrimePower n p.1))ˣ).range ∧
        ∀ (u : (ZMod (PrimePower n p.1))ˣ) (b k : ℕ),
          (u : ZMod (PrimePower n p.1)) = b →
          ArithmeticRowValid p.1 l (c.root p.1) b k →
          (ρ u).toAdd = (k : ZMod l) := by
    intro p
    have hprime : (p.1 : ℕ).Prime := Nat.prime_of_mem_primeFactors p.1.2
    have ha : 0 < n.factorization p.1 := by
      apply Nat.pos_of_ne_zero
      exact Finsupp.mem_support_iff.mp (by simpa only [Nat.support_factorization] using p.1.2)
    exact localCoordinateFromArithmetic hprime hl hl3 ha p.2 (c.root p.1) (hroot p.1 (hmem p))
  choose ρ hsurj hker hcal using hlocal
  let R := coordinateProduct hn0 ρ
  have hs : Function.Surjective R := coordinateProductSurjective hn0 ρ hsurj
  have hk : R.ker = (powMonoidHom l : (ZMod n)ˣ →* (ZMod n)ˣ).range :=
    coordinateProductKernel hn0 ρ hker (inactiveFactorKernel hl)
  let A := certificateMatrix n.factorization l c.entry
  let B := certificateMatrix n.factorization l c.inverse
  have hAB : A * B = 1 := by
    ext i j
    have hnat := (hinv i.1 (hmem i) j.1 (hmem j)).2
    have hcast := congrArg (fun x : ℕ => (x : ZMod l)) hnat
    rw [ZMod.natCast_mod] at hcast
    calc
      (A * B) i j = ((∑ k ∈ activeFactorSet n.factorization l,
          c.entry i.1 k * c.inverse k j.1 : ℕ) : ZMod l) :=
        certificateMatrixProductEntry _ _ _ _ _ _
      _ = ((if (i.1 : ℕ) = (j.1 : ℕ) then 1 else 0 : ℕ) : ZMod l) := hcast
      _ = (1 : Matrix (FactorActive n.factorization l) (FactorActive n.factorization l) (ZMod l)) i j := by
        by_cases hij : i = j
        · subst j; simp [Matrix.one_apply]
        · have hne : (i.1 : ℕ) ≠ (j.1 : ℕ) := fun h => hij (Subtype.ext (Subtype.ext h))
          simp [Matrix.one_apply, hij, hne]
  letI : Fact l.Prime := ⟨hl⟩
  let S : Set (ZMod n)ˣ :=
    {u | ∃ i ∈ activeFactorSet n.factorization l, (u : ZMod n)=c.label i}
  have hrows : ∀ i, ∃ u ∈ S, (R u).toAdd=A i := by
    intro i
    obtain ⟨hprime, hy, hgcd, hentries⟩ := hrow i.1 (hmem i)
    have hc : (c.label i.1).Coprime n := hgcd
    let u := ZMod.unitOfCoprime (c.label i.1) hc
    have hu : (u : ZMod n) = c.label i.1 := ZMod.coe_unitOfCoprime _ _
    refine ⟨u, ⟨i.1,hmem i,hu⟩, ?_⟩
    funext p
    change (coordinateProduct hn0 ρ u).toAdd p = (c.entry i.1 p.1 : ZMod l)
    rw [coordinateProductProjection]
    apply hcal p _ (c.label i.1) (c.entry i.1 p.1)
    · rw [ZMod.unitsMap_val, hu, ZMod.cast_natCast (primePowerDvd hn0 p.1)]
    · exact (hentries p.1 (hmem p)).2
  have hspan := inverseRowsSpan ((fun u => (R u).toAdd) '' S) A B hAB hrows
  have hχ : ∃ ψ : DirichletCharacter ℂ n, orderOf ψ=l ∧ ∀ u∈S, ψ u=1 := by
    refine ⟨χ,ho,?_⟩
    intro u hu
    obtain ⟨i,hi,he⟩ := hu
    rw [he]
    exact htriv i hi
  exact ((rankCriterion hl R hs (le_of_eq hk) S).mpr hχ) hspan


def selectedLabels (f : ℕ →₀ ℕ) (l : ℕ) (c : FullRankData) : Finset ℕ :=
  (activeFactorSet f l).image c.label

theorem selectedSuppressed {n l y : ℕ} (f : ℕ →₀ ℕ) (c : FullRankData)
    (h : fullCertificateCheck n l y f c=true)
    (χ : DirichletCharacter ℂ n) (ho : orderOf χ=l) :
    ∃ p∈selectedLabels f l c, p∈suppressed n y χ := by
  obtain ⟨i,hi,hne⟩ := selectedRankSound f c h χ ho
  have hv : FullCertificateValid n l y f c := of_decide_eq_true h
  obtain ⟨hn,hl,hl3,hp,hprod,hroot,hrow,hinv⟩ := hv
  obtain ⟨hp',hy,hgcd,hentries⟩ := hrow i hi
  have hunit : IsUnit (c.label i : ZMod n) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hgcd
  exact ⟨c.label i,Finset.mem_image.mpr ⟨i,hi,rfl⟩,
    mem_suppressed_iff.mpr ⟨hp',hy,MulChar.apply_ne_zero_iff.mpr hunit,hne⟩⟩

/-- Every disjoint block supplies a different factor of the true suppression product. -/
theorem disjointHitBudget (bs : List (ℕ × Finset ℕ)) (S : Finset ℕ)
    (hpos : ∀ p∈S, 0<p)
    (hhit : ∀ b∈bs, ∃ p∈b.2, p∈S)
    (hlow : ∀ b∈bs, ∀ p∈b.2, b.1≤p)
    (hdis : bs.Pairwise (fun a b => Disjoint a.2 b.2)) :
    (bs.map Prod.fst).prod ≤ ∏ p∈S,p := by
  induction bs generalizing S with
  | nil =>
    simp only [List.map_nil,List.prod_nil]
    exact Nat.succ_le_of_lt (Finset.prod_pos hpos)
  | cons b bs ih =>
    obtain ⟨q,hqb,hqS⟩ := hhit b (by simp)
    obtain ⟨hd,ht⟩ := List.pairwise_cons.mp hdis
    have hhit' : ∀ c∈bs, ∃ p∈c.2, p∈S.erase q := by
      intro c hc
      obtain ⟨p,hpc,hpS⟩ := hhit c (by simp [hc])
      have hne : p≠q := by
        intro he
        subst p
        exact (Finset.disjoint_left.mp (hd c hc)) hqb hpc
      exact ⟨p,hpc,Finset.mem_erase.mpr ⟨hne,hpS⟩⟩
    have htail := ih (S.erase q)
      (fun p hp => hpos p (Finset.mem_of_mem_erase hp)) hhit'
      (fun c hc p hp => hlow c (by simp [hc]) p hp) ht
    calc
      _ = b.1 * (bs.map Prod.fst).prod := rfl
      _ ≤ q * ∏ p∈S.erase q,p :=
        Nat.mul_le_mul (hlow b (by simp) q hqb) htail
      _ = _ := by rw [mul_comm,Finset.prod_erase_mul S (fun x => x) hqS]

theorem conductorBudgetSound {n l y : ℕ} (f : ℕ →₀ ℕ)
    (χ : DirichletCharacter ℂ n) (ho : orderOf χ=l)
    (bs : List (ℕ × Finset ℕ))
    (hcert : ∀ b∈bs, ∃ c : FullRankData,
      fullCertificateCheck n l y f c=true ∧ b.2=selectedLabels f l c)
    (hlow : ∀ b∈bs, ∀ p∈b.2, b.1≤p)
    (hdis : bs.Pairwise (fun a b => Disjoint a.2 b.2)) :
    n * (bs.map Prod.fst).prod ≤ obstructionCost n y χ := by
  have hhit : ∀ b∈bs, ∃ p∈b.2, p∈suppressed n y χ := by
    intro b hb
    obtain ⟨c,hc,he⟩ := hcert b hb
    rw [he]
    exact selectedSuppressed f c hc χ ho
  exact Nat.mul_le_mul_left n (disjointHitBudget bs (suppressed n y χ)
    (fun p hp => (mem_suppressed_iff.mp hp).1.pos) hhit hlow hdis)

theorem conductorBudgetExcluded {n l y B : ℕ} (f : ℕ →₀ ℕ)
    (χ : DirichletCharacter ℂ n) (ho : orderOf χ=l)
    (bs : List (ℕ × Finset ℕ))
    (hcert : ∀ b∈bs, ∃ c : FullRankData,
      fullCertificateCheck n l y f c=true ∧ b.2=selectedLabels f l c)
    (hlow : ∀ b∈bs, ∀ p∈b.2, b.1≤p)
    (hdis : bs.Pairwise (fun a b => Disjoint a.2 b.2))
    (hB : B<n*(bs.map Prod.fst).prod) :
    B<obstructionCost n y χ :=
  hB.trans_le (conductorBudgetSound f χ ho bs hcert hlow hdis)

/-- Replace modulus-level checks by a genuine primitive-conductor lower-bound
    certificate interface. Actual conductor-domain acceptance remains explicit. -/
theorem boundedGenerationFromConductorBudgets (B n y : ℕ) [NeZero n] (hn : n≤B)
    (hquad : ∀ f (χ : DirichletCharacter ℂ f), f≠0 → χ.IsPrimitive →
      orderOf χ=2 → ¬ obstructionCost f y χ ∣ n)
    (hodd : ∀ f l (χ : DirichletCharacter ℂ f), f≠0 → f≤B →
      l.Prime → 3≤l → χ.IsPrimitive → orderOf χ=l →
      B<obstructionCost f y χ) :
    ¬ generationFails n y := by
  intro hfail
  obtain ⟨f,l,χ,hf,hl,hprim,ho,hd⟩ := (fails_iff_primitiveCost n y).mp hfail
  by_cases h2 : l=2
  · exact hquad f χ hf hprim (ho.trans h2) hd
  · have hl3 : 3≤l := by have := hl.two_le; omega
    have hnp : 0<n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hc : obstructionCost f y χ≤B := (Nat.le_of_dvd hnp hd).trans hn
    have hfdiv : f ∣ n := dvd_trans (show f ∣ obstructionCost f y χ from dvd_mul_right _ _) hd
    have hfB := (Nat.le_of_dvd hnp hfdiv).trans hn
    exact (not_lt_of_ge hc) (hodd f l χ hf hfB hl hl3 hprim ho)

#print axioms selectedRankSound
#print axioms selectedLabels
#print axioms selectedSuppressed
#print axioms disjointHitBudget
#print axioms conductorBudgetSound
#print axioms conductorBudgetExcluded
#print axioms boundedGenerationFromConductorBudgets
end FM06.OddBudget
