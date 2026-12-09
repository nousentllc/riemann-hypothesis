import CoordinateRank

/-! W14A/B: concrete prime-power and finite CRT coordinate interpretation.
    The encoded parser and exhaustive coverage are deliberately outside this module. -/
namespace FM06.Interpretation
open FM06.Obstruction FM06.Conductor FM06.Certificate FM06.Coordinates

theorem factorizationCertificate {n : ℕ} (f : ℕ →₀ ℕ)
    (hp : ∀ p ∈ f.support, Nat.Prime p)
    (hprod : f.prod (· ^ ·) = n) : f = n.factorization := by
  rw [← hprod, Nat.factorization_prod_pow_eq_self hp]

/-- Any surjection from a finite cyclic group onto a scalar prime-order
    additive group has the power subgroup as kernel. -/
theorem scalarKernelFromSurj {G : Type*} [CommGroup G] [Finite G] [IsCyclic G]
    {l : ℕ} (hl : l.Prime) (ρ : G →* Multiplicative (ZMod l))
    (hs : Function.Surjective ρ) :
    ρ.ker = (powMonoidHom l : G →* G).range := by
  letI : NeZero l := ⟨hl.ne_zero⟩
  have hz : Nat.card (Multiplicative (ZMod l)) = l := by
    change Nat.card (ZMod l) = l
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup ρ.ker
  have he := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ρ hs).toEquiv
  rw [he, hz] at hcard
  symm
  apply Subgroup.eq_of_le_of_card_ge
  · rintro u ⟨v, rfl⟩
    apply MonoidHom.mem_ker.mpr
    change ρ (v ^ l) = 1
    rw [map_pow]
    exact zmodModuleExponent (ρ v)
  · rw [IsCyclic.card_powMonoidHom_range, hcard,
      Nat.gcd_eq_right (dvd_mul_right l _), Nat.mul_div_cancel_left _ hl.pos]

/-- The calibrated tame coordinate extends to any positive exponent at p. -/
theorem tamePrimePowerCoordinate {p l a q : ℕ} [NeZero p] [NeZero (p ^ a)]
    (hp : p.Prime) (hl : l.Prime) (hl3 : 3 ≤ l) (ha : 0 < a)
    (h : p - 1 = l * q) (hq : 0 < q)
    (g : (ZMod p)ˣ) (hg : orderOf g = l) :
    ∃ ρ : (ZMod (p ^ a))ˣ →* Multiplicative (ZMod l),
      Function.Surjective ρ ∧
      ρ.ker = (powMonoidHom l : (ZMod (p ^ a))ˣ →* (ZMod (p ^ a))ˣ).range ∧
      ∀ (u : (ZMod (p ^ a))ˣ) (k : ℕ),
        (ρ u).toAdd = (k : ZMod l) ↔
          g ^ k = (ZMod.unitsMap (dvd_pow_self p ha.ne') u) ^ q := by
  have hp2 : p ≠ 2 := by
    intro he
    have hh : l ≤ l * q := Nat.le_mul_of_pos_right _ hq
    omega
  letI : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
  letI : IsCyclic (ZMod (p ^ a))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 a
  have hc : Nat.card (ZMod p)ˣ = l * q := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp, h]
  obtain ⟨ρ, hs, _, hcal⟩ := cyclicRootCoordinate hl hq hc g hg
  let red := ZMod.unitsMap (dvd_pow_self p ha.ne')
  let f := ρ.comp red
  have hf : Function.Surjective f := hs.comp (ZMod.unitsMap_surjective _)
  exact ⟨f, hf, scalarKernelFromSurj hl f hf, fun u k => hcal (red u) k⟩

/-- The concrete wild Fermat quotient extends by reduction to p². -/
theorem wildPrimePowerCoordinate {p a : ℕ} [NeZero (p ^ a)] [NeZero (p ^ 2)]
    (hp : p.Prime) (hp3 : 3 ≤ p) (ha : 2 ≤ a) :
    ∃ ρ : (ZMod (p ^ a))ˣ →* Multiplicative (ZMod p),
      Function.Surjective ρ ∧
      ρ.ker = (powMonoidHom p : (ZMod (p ^ a))ˣ →* (ZMod (p ^ a))ˣ).range ∧
      ∀ u, (ρ u).toAdd =
        (wildFermatNat (ZMod.unitsMap (Nat.pow_dvd_pow p ha) u) : ZMod p) := by
  letI : IsCyclic (ZMod (p ^ a))ˣ :=
    ZMod.isCyclic_units_of_prime_pow p hp (by omega) a
  let red := ZMod.unitsMap (Nat.pow_dvd_pow p ha)
  let f := (wildFermatHom hp).comp red
  have hf : Function.Surjective f :=
    (wildFermatSurjective hp hp3).comp (ZMod.unitsMap_surjective _)
  exact ⟨f, hf, scalarKernelFromSurj hp f hf, fun _ => rfl⟩

/-- Every inactive prime-power factor is already a group of l-th powers.
    Includes the entire two-primary factor without a cyclicity premise. -/
theorem inactivePrimePower {p l a : ℕ} [NeZero (p ^ a)]
    (hp : p.Prime) (hl : l.Prime) (ha : 0 < a)
    (ht : ¬ l ∣ p - 1) (hw : ¬ (p = l ∧ 2 ≤ a)) :
    (powMonoidHom l : (ZMod (p ^ a))ˣ →* (ZMod (p ^ a))ˣ).range = ⊤ := by
  apply coprimePowerRangeTop
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.coprime_comm]
  apply hl.coprime_iff_not_dvd.mpr
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [Nat.totient_prime_pow_succ hp]
  intro h
  rcases hl.dvd_mul.mp h with h | h
  · have he := (Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow h)
    have hb : b ≠ 0 := by
      intro hz
      simp [hz, hl.not_dvd_one] at h
    exact hw ⟨he.symm, by omega⟩
  · exact ht h

abbrev PrimePower (n : ℕ) (p : n.primeFactors) : ℕ :=
  (p : ℕ) ^ n.factorization p

abbrev ActivePrime (n l : ℕ) :=
  {p : n.primeFactors // l ∣ (p : ℕ) - 1 ∨
      ((p : ℕ) = l ∧ 2 ≤ n.factorization p)}

theorem primePowerDvd {n : ℕ} (hn : n ≠ 0) (p : n.primeFactors) :
    PrimePower n p ∣ n :=
  (Nat.prime_of_mem_primeFactors p.2).pow_dvd_iff_le_factorization hn |>.2 le_rfl

noncomputable def unitsCRT {n : ℕ} (hn : n ≠ 0) :
    (ZMod n)ˣ ≃* ((p : n.primeFactors) → (ZMod (PrimePower n p))ˣ) :=
  (Units.mapEquiv (ZMod.equivPi n hn).toMulEquiv).trans MulEquiv.piUnits

/-- The finite CRT projection is the actual reduction map, not an
    unspecified group isomorphism. -/
theorem unitsCRTProjection {n : ℕ} (hn : n ≠ 0)
    (u : (ZMod n)ˣ) (p : n.primeFactors) :
    unitsCRT hn u p = ZMod.unitsMap (primePowerDvd hn p) u := by
  let e := ZMod.equivPi n hn
  have he : (Pi.evalRingHom (fun p : n.primeFactors => ZMod (PrimePower n p)) p).comp
      e.toRingHom = ZMod.castHom (primePowerDvd hn p) _ := Subsingleton.elim _ _
  apply Units.ext
  change e (u : ZMod n) p = (↑(ZMod.unitsMap (primePowerDvd hn p) u) : ZMod (PrimePower n p))
  rw [ZMod.unitsMap_val]
  exact DFunLike.congr_fun he (u : ZMod n)

/-- The exact global map uses only active factors and actual CRT projections. -/
noncomputable def coordinateProduct {n l : ℕ} (hn : n ≠ 0)
    (ρ : (p : ActivePrime n l) →
      (ZMod (PrimePower n p.1))ˣ →* Multiplicative (ZMod l)) :
    (ZMod n)ˣ →* Multiplicative (ActivePrime n l → ZMod l) where
  toFun u := Multiplicative.ofAdd (fun p => (ρ p (unitsCRT hn u p.1)).toAdd)
  map_one' := by
    change (fun p => (ρ p (unitsCRT hn 1 p.1)).toAdd) = 0
    funext p
    simp
  map_mul' u v := by
    change (fun p => (ρ p (unitsCRT hn (u*v) p.1)).toAdd) =
      (fun p => (ρ p (unitsCRT hn u p.1)).toAdd) +
      (fun p => (ρ p (unitsCRT hn v p.1)).toAdd)
    funext p
    simp

theorem coordinateProductProjection {n l : ℕ} (hn : n ≠ 0)
    (ρ : (p : ActivePrime n l) →
      (ZMod (PrimePower n p.1))ˣ →* Multiplicative (ZMod l))
    (u : (ZMod n)ˣ) (p : ActivePrime n l) :
    (coordinateProduct hn ρ u).toAdd p =
      (ρ p (ZMod.unitsMap (primePowerDvd hn p.1) u)).toAdd := by
  change (ρ p (unitsCRT hn u p.1)).toAdd = _
  rw [unitsCRTProjection]

theorem coordinateProductSurjective {n l : ℕ} (hn : n ≠ 0)
    (ρ : (p : ActivePrime n l) →
      (ZMod (PrimePower n p.1))ˣ →* Multiplicative (ZMod l))
    (hs : ∀ p, Function.Surjective (ρ p)) :
    Function.Surjective (coordinateProduct hn ρ) := by
  classical
  intro w
  let v : (p : n.primeFactors) → (ZMod (PrimePower n p))ˣ :=
    fun p => if h : l ∣ (p : ℕ) - 1 ∨ ((p : ℕ) = l ∧ 2 ≤ n.factorization p)
      then Classical.choose (hs ⟨p,h⟩ (Multiplicative.ofAdd (w.toAdd ⟨p,h⟩)))
      else 1
  refine ⟨(unitsCRT hn).symm v, ?_⟩
  change (fun p => (ρ p (unitsCRT hn ((unitsCRT hn).symm v) p.1)).toAdd) = w.toAdd
  funext p
  rw [MulEquiv.apply_symm_apply]
  have hh := Classical.choose_spec (hs p (Multiplicative.ofAdd (w.toAdd p)))
  change (ρ p (Classical.choose (hs p (Multiplicative.ofAdd (w.toAdd p))))).toAdd = w.toAdd p at hh
  simpa only [v, dif_pos p.2] using hh

theorem coordinateProductKernel {n l : ℕ} (hn : n ≠ 0)
    (ρ : (p : ActivePrime n l) →
      (ZMod (PrimePower n p.1))ˣ →* Multiplicative (ZMod l))
    (hk : ∀ p, (ρ p).ker =
      (powMonoidHom l : (ZMod (PrimePower n p.1))ˣ →* (ZMod (PrimePower n p.1))ˣ).range)
    (hi : ∀ p : n.primeFactors,
      ¬ (l ∣ (p : ℕ) - 1 ∨ ((p : ℕ) = l ∧ 2 ≤ n.factorization p)) →
      (powMonoidHom l : (ZMod (PrimePower n p))ˣ →* (ZMod (PrimePower n p))ˣ).range = ⊤) :
    (coordinateProduct hn ρ).ker = (powMonoidHom l : (ZMod n)ˣ →* (ZMod n)ˣ).range := by
  classical
  ext u
  constructor
  · intro hu
    have hzero : (fun p => (ρ p (unitsCRT hn u p.1)).toAdd) = 0 :=
      MonoidHom.mem_ker.mp hu
    have hlocal : ∀ p : n.primeFactors, ∃ v : (ZMod (PrimePower n p))ˣ,
        v ^ l = unitsCRT hn u p := by
      intro p
      by_cases ha : l ∣ (p : ℕ) - 1 ∨ ((p : ℕ) = l ∧ 2 ≤ n.factorization p)
      · have hm : unitsCRT hn u p ∈ (ρ ⟨p,ha⟩).ker :=
          MonoidHom.mem_ker.mpr (congrFun hzero ⟨p,ha⟩)
        rw [hk ⟨p,ha⟩] at hm
        exact hm
      · have hm : unitsCRT hn u p ∈
            (powMonoidHom l : (ZMod (PrimePower n p))ˣ →* (ZMod (PrimePower n p))ˣ).range := by
          rw [hi p ha]
          trivial
        exact hm
    choose v hv using hlocal
    refine ⟨(unitsCRT hn).symm v, ?_⟩
    change ((unitsCRT hn).symm v) ^ l = u
    apply (unitsCRT hn).injective
    rw [map_pow, MulEquiv.apply_symm_apply]
    funext p
    exact hv p
  · rintro ⟨v, rfl⟩
    apply MonoidHom.mem_ker.mpr
    change coordinateProduct hn ρ (v ^ l) = 1
    rw [map_pow]
    exact zmodModuleExponent _

/-- Inactive factors need no additional supplied coordinate. -/
theorem inactiveFactorKernel {n l : ℕ} (hl : l.Prime)
    (p : n.primeFactors)
    (hi : ¬ (l ∣ (p : ℕ) - 1 ∨ ((p : ℕ) = l ∧ 2 ≤ n.factorization p))) :
    (powMonoidHom l : (ZMod (PrimePower n p))ˣ →* (ZMod (PrimePower n p))ˣ).range = ⊤ := by
  have hp := Nat.prime_of_mem_primeFactors p.2
  have ha : 0 < n.factorization p := by
    apply Nat.pos_of_ne_zero
    exact Finsupp.mem_support_iff.mp (by simpa only [Nat.support_factorization] using p.2)
  letI : NeZero (PrimePower n p) := ⟨pow_ne_zero _ hp.ne_zero⟩
  exact inactivePrimePower hp hl ha (fun h => hi (Or.inl h)) (fun h => hi (Or.inr h))

/-- An actual inverse matrix with prime-labelled rows interpreted in the
    coordinate map excludes all order-l annihilators. -/
theorem fullRankCertificateSound {n l y : ℕ} [NeZero n] (hl : l.Prime)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : (ZMod n)ˣ →* Multiplicative (ι → ZMod l))
    (hs : Function.Surjective ρ)
    (hk : ρ.ker ≤ (powMonoidHom l : (ZMod n)ˣ →* (ZMod n)ˣ).range)
    (A B : Matrix ι ι (ZMod l)) (hAB : A * B = 1)
    (hrows : ∀ i, ∃ u ∈ smallPrimeUnits n y, (ρ u).toAdd = A i) :
    ¬ ∃ χ : DirichletCharacter ℂ n, orderOf χ = l ∧
        ∀ u ∈ smallPrimeUnits n y, χ u = 1 := by
  letI : Fact l.Prime := ⟨hl⟩
  have hspan := inverseRowsSpan ((fun u => (ρ u).toAdd) '' smallPrimeUnits n y)
    A B hAB hrows
  intro h
  exact ((rankCriterion hl ρ hs hk (smallPrimeUnits n y)).mpr h) hspan

theorem deficientRankCertificateSound {n l y : ℕ} [NeZero n] (hl : l.Prime)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : (ZMod n)ˣ →* Multiplicative (ι → ZMod l))
    (hs : Function.Surjective ρ) (w : ι → ZMod l) (hw : w ≠ 0)
    (hrows : ∀ u ∈ smallPrimeUnits n y, ∑ i, (ρ u).toAdd i * w i = 0) :
    ∃ χ : DirichletCharacter ℂ n, orderOf χ = l ∧
      ∀ u ∈ smallPrimeUnits n y, χ u = 1 := by
  letI : Fact l.Prime := ⟨hl⟩
  have hspan : Submodule.span (ZMod l) ((fun u => (ρ u).toAdd) '' smallPrimeUnits n y) ≠ ⊤ := by
    apply annihilatorRowsProper _ w hw
    rintro _ ⟨u, hu, rfl⟩
    exact hrows u hu
  exact properSpanPrimeWitness hl ρ hs (smallPrimeUnits n y) hspan

/-- Actual prime labels reduce to the same integer residue in every local level. -/
theorem eligibleUnitReduction {n d p : ℕ} (hd : d ∣ n) (hc : p.Coprime n) :
    ZMod.unitsMap hd (ZMod.unitOfCoprime p hc) =
      ZMod.unitOfCoprime p (hc.coprime_dvd_right hd) := by
  apply Units.ext
  rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime,
    ZMod.cast_natCast hd]

/-- Rank exclusion at the cost modulus discharges the odd-cost premise.
    Importantly, this tests inflated characters, not just primitive ones. -/
theorem oddCostNoWitnessFromRank {m l y : ℕ} [NeZero m]
    (h : ¬ ∃ ψ : DirichletCharacter ℂ m, orderOf ψ = l ∧
        ∀ u ∈ smallPrimeUnits m y, ψ u = 1)
    (f : ℕ) (χ : DirichletCharacter ℂ f)
    (horder : orderOf χ = l) : obstructionCost f y χ ≠ m := by
  intro he
  have hf : f ∣ m := by
    rw [← he]
    exact dvd_mul_right _ _
  let ψ := DirichletCharacter.changeLevel hf χ
  have ho : orderOf ψ = l :=
    (orderOf_injective _ (DirichletCharacter.changeLevel_injective hf) χ).trans horder
  apply h
  refine ⟨ψ, ho, ?_⟩
  rintro u ⟨p, hp, hy, hu⟩
  have hc : p.Coprime m := (ZMod.isUnit_iff_coprime p m).mp (by rw [← hu]; exact u.isUnit)
  have hd : obstructionCost f y χ ∣ m := he ▸ dvd_rfl
  have hχ := (cost_iff_trivial_on_eligible χ hf).mp hd p hp hy hc
  change DirichletCharacter.changeLevel hf χ (u : ZMod m) = 1
  rw [hu, changeLevel_at_coprime_nat χ hf p hc]
  exact hχ

theorem boundedGenerationFromRankChecks (B n y : ℕ) [NeZero n] (hn : n ≤ B)
    (hquad : ∀ f (χ : DirichletCharacter ℂ f), f ≠ 0 → χ.IsPrimitive →
      orderOf χ = 2 → ¬ obstructionCost f y χ ∣ n)
    (hodd : ∀ m l, 3 ≤ m → m ≤ B → OddMinimalCandidate m y l →
      ¬ ∃ ψ : DirichletCharacter ℂ m, orderOf ψ = l ∧
        ∀ u ∈ smallPrimeUnits m y, ψ u = 1) :
    ¬ generationFails n y := by
  apply boundedGenerationFromCostChecks B n y hn hquad
  intro m l hm hB hc f χ _ _ ho
  letI : NeZero m := ⟨by omega⟩
  exact oddCostNoWitnessFromRank (hodd m l hm hB hc) f χ ho

#print axioms factorizationCertificate
#print axioms scalarKernelFromSurj
#print axioms tamePrimePowerCoordinate
#print axioms wildPrimePowerCoordinate
#print axioms inactivePrimePower
#print axioms primePowerDvd
#print axioms unitsCRTProjection
#print axioms coordinateProduct
#print axioms coordinateProductProjection
#print axioms coordinateProductSurjective
#print axioms coordinateProductKernel
#print axioms inactiveFactorKernel
#print axioms fullRankCertificateSound
#print axioms deficientRankCertificateSound
#print axioms eligibleUnitReduction
#print axioms oddCostNoWitnessFromRank
#print axioms boundedGenerationFromRankChecks
end FM06.Interpretation
