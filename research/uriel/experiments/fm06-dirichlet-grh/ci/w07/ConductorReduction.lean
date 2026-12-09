import Mathlib

/- W07: local conductor-reduction obligations.
   The root-lifting and necessity extensions below are candidate declarations until audited. -/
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


/-- Every unit in the reduction kernel from p²t to pt is a pth power
    when p is an odd prime dividing t. No CRT or cyclicity premise. -/
theorem wildPowerKernel {p t : ℕ}
    [NeZero (p * (p * t))]
    (hp : p.Prime) (hp3 : 3 ≤ p)
    (ht : p ∣ t)
    (u : (ZMod (p * (p * t)))ˣ)
    (hu : u ∈ (ZMod.unitsMap (dvd_mul_left (p * t) p)).ker) :
    ∃ v : (ZMod (p * (p * t)))ˣ, v ^ p = u := by
  let R := ZMod (p * (p * t))
  let w : R := (u : R) - 1
  have hu1 : ZMod.cast (u : R) = (1 : ZMod (p * t)) := by
    have h := congrArg
      (fun v : (ZMod (p * t))ˣ => (v : ZMod (p * t)))
      (MonoidHom.mem_ker.mp hu)
    simpa only [ZMod.unitsMap_val, Units.val_one] using h
  have hw0 : (ZMod.val w : ZMod (p * t)) = 0 := by
    rw [ZMod.natCast_val]
    change ZMod.castHom (dvd_mul_left (p * t) p)
      (ZMod (p * t)) ((u : R) - 1) = 0
    rw [map_sub, map_one, ZMod.castHom_apply, hu1, sub_self]
  obtain ⟨a, ha⟩ :=
    (ZMod.natCast_eq_zero_iff (ZMod.val w) (p * t)).mp hw0
  have hw : (ZMod.val w : R) = w := ZMod.natCast_zmod_val w
  rw [ha, Nat.cast_mul, Nat.cast_mul] at hw
  have hrepr : (u : R) = 1 + (p : R) * (t : R) * (a : R) := by
    calc
      (u : R) = 1 + w := by dsimp [w]; ring
      _ = _ := by rw [← hw]
  have hzero : (p : R) * (t : R) * (p : R) = 0 := by
    have hcast : ((p * (p * t) : ℕ) : R) = 0 := ZMod.natCast_self _
    rw [Nat.cast_mul, Nat.cast_mul] at hcast
    calc
      _ = (p : R) * ((p : R) * (t : R)) := by ring
      _ = 0 := hcast
  obtain ⟨s, hs⟩ := ht
  have hts : (t : R) = (p : R) * (s : R) := by
    have hcast := congrArg (fun k : ℕ => (k : R)) hs
    change (t : R) = ((p * s : ℕ) : R) at hcast
    rw [Nat.cast_mul] at hcast
    exact hcast
  have ht3 : (t : R) ^ 3 = 0 := by
    calc
      _ = ((p : R) * (t : R) * (p : R)) * (s : R) ^ 2 := by
        rw [hts]; ring
      _ = 0 := by rw [hzero, zero_mul]
  have htp : (t : R) ^ p = 0 := by
    have he : 3 + (p - 3) = p := by omega
    calc
      _ = (t : R) ^ (3 + (p - 3)) := by rw [he]
      _ = 0 := by rw [pow_add, ht3, zero_mul]
  have hdiv : (p : R) * (t : R) * (p : R) ∣ (t : R) ^ p := by
    rw [htp]
    exact dvd_zero _
  obtain ⟨b, hb⟩ :=
    ZMod.exists_one_add_mul_pow_prime_eq
      (R := R) (u := (t : R)) (v := (p : R))
      hp ⟨(s : R), hts⟩ hdiv (a : R)
  let z : R := 1 + (t : R) * (a : R)
  have hz : z ^ p = (u : R) := by
    calc
      z ^ p = 1 + (p : R) * (t : R) *
          ((a : R) + (p : R) * (b : R)) := hb
      _ = 1 + (p : R) * (t : R) * (a : R) +
          ((p : R) * (t : R) * (p : R)) * (b : R) := by ring
      _ = (u : R) := by rw [hzero, zero_mul, add_zero, hrepr]
  -- Construct the inverse after proving the power identity.
  have hmul : z * z ^ (p - 1) = (u : R) := by
    rw [← pow_succ', show p - 1 + 1 = p by omega, hz]
  have hzinv : z * (z ^ (p - 1) * (↑(u⁻¹) : R)) = 1 := by
    calc
      _ = (z * z ^ (p - 1)) * (↑(u⁻¹) : R) := (mul_assoc _ _ _).symm
      _ = (u : R) * (↑(u⁻¹) : R) :=
        congrArg (fun x : R => x * (↑(u⁻¹) : R)) hmul
      _ = 1 := by simp
  refine ⟨⟨z, z ^ (p - 1) * (↑(u⁻¹) : R), hzinv,
    (mul_comm _ _).trans hzinv⟩, ?_⟩
  apply Units.ext
  simpa only [Units.val_pow_eq_pow_val] using hz

/-- The wild prime cannot occur to exponent at least three in the
    conductor of a primitive character whose order divides that prime. -/
theorem primitiveWildExclusion {p t : ℕ}
    [NeZero (p * (p * t))] [NeZero (p * t)]
    (χ : DirichletCharacter ℂ (p * (p * t)))
    (hp : p.Prime) (hp3 : 3 ≤ p)
    (hχ : χ ^ p = 1) (hprim : χ.IsPrimitive) :
    ¬ p ∣ t := by
  intro ht
  have hf := factorsThroughOfPowerKernel χ (dvd_mul_left (p * t) p) hχ
    (fun u hu => wildPowerKernel hp hp3 ht u hu)
  have hc := χ.conductor_dvd_of_mem_conductorSet
    (show p * t ∈ χ.conductorSet from hf)
  have he : χ.conductor = p * (p * t) := hprim
  rw [he] at hc
  have hm : 0 < p * t := Nat.pos_of_ne_zero (NeZero.ne (p * t))
  have hlt : p * t < p * (p * t) := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hm
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hm hc)

/-- Prime-divisor form of the global necessity theorem, allowing order
    dividing l. Each tame factor is simple and congruent to 1 mod l;
    the only possible wild factor has exponent exactly two. -/
theorem primitivePrimeDivisorShape {n l : ℕ} [NeZero n]
    (χ : DirichletCharacter ℂ n) (hl : l.Prime) (hl3 : 3 ≤ l)
    (hχ : χ ^ l = 1) (hprim : χ.IsPrimitive)
    (p : ℕ) (hp : p.Prime) (hpn : p ∣ n) :
    (p ≠ l ∧ l ∣ p - 1 ∧ ¬ p ^ 2 ∣ n) ∨
      (p = l ∧ p ^ 2 ∣ n ∧ ¬ p ^ 3 ∣ n) := by
  obtain ⟨m, rfl⟩ := hpn
  letI : NeZero m := ⟨fun hm => (NeZero.ne (p * m)) (by simp [hm])⟩
  rcases primitivePrimeStep χ hp hl hχ hprim with ⟨hpm, he⟩ | ⟨hn, hd⟩
  · subst l
    obtain ⟨t, rfl⟩ := hpm
    refine Or.inr ⟨rfl, ⟨t, by rw [pow_two, Nat.mul_assoc]⟩, ?_⟩
    intro hcube
    apply primitiveWildExclusion χ hp hl3 hχ hprim
    have h1 : p * (p * p) ∣ p * (p * t) := by
      simpa only [pow_succ, pow_zero, one_mul, Nat.mul_assoc] using hcube
    exact Nat.dvd_of_mul_dvd_mul_left hp.pos
      (Nat.dvd_of_mul_dvd_mul_left hp.pos h1)
  · have hle : l ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hd
    refine Or.inl ⟨by omega, hd, ?_⟩
    intro hsq
    apply hn
    exact Nat.dvd_of_mul_dvd_mul_left hp.pos (by simpa only [pow_two] using hsq)

/-- Exact odd prime order rules out the empty conductor as well as
    imposing the prime-divisor classification. -/
theorem exactOddPrimeConductorNecessary {n l : ℕ} [NeZero n]
    (χ : DirichletCharacter ℂ n) (hl : l.Prime) (hl3 : 3 ≤ l)
    (hord : orderOf χ = l) (hprim : χ.IsPrimitive) :
    n ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ n →
      (p ≠ l ∧ l ∣ p - 1 ∧ ¬ p ^ 2 ∣ n) ∨
        (p = l ∧ p ^ 2 ∣ n ∧ ¬ p ^ 3 ∣ n) := by
  have hχ : χ ^ l = 1 := by rw [← hord]; exact pow_orderOf_eq_one χ
  refine ⟨?_, fun p hp hpn =>
    primitivePrimeDivisorShape χ hl hl3 hχ hprim p hp hpn⟩
  intro hn
  subst n
  have he : χ = 1 := Subsingleton.elim _ _
  rw [he, orderOf_one] at hord
  omega


/-- Inflation preserves and reflects the prime-torsion predicate (indeed for any l). -/
theorem changeLevelTorsionIff {n d l : ℕ} [NeZero n]
    (hd : d ∣ n) (χ : DirichletCharacter ℂ d) :
    (DirichletCharacter.changeLevel hd χ) ^ l = 1 ↔ χ ^ l = 1 := by
  rw [← map_pow, DirichletCharacter.changeLevel_eq_one_iff]

/-- A conductor fiber is equivalent to its primitive inducing characters,
    with the torsion constraint retained. No enumeration premise. -/
noncomputable def primitiveTorsionFiberEquiv {n d l : ℕ} [NeZero n]
    (hd : d ∣ n) :
    {χ : DirichletCharacter ℂ d // χ.IsPrimitive ∧ χ ^ l = 1} ≃
      {χ : DirichletCharacter ℂ n // χ.conductor = d ∧ χ ^ l = 1} := by
  classical
  let f : {χ : DirichletCharacter ℂ d // χ.IsPrimitive ∧ χ ^ l = 1} →
      {χ : DirichletCharacter ℂ n // χ.conductor = d ∧ χ ^ l = 1} :=
    fun χ => ⟨DirichletCharacter.changeLevel hd χ.1,
      (DirichletCharacter.conductor_changeLevel χ.1 hd).trans χ.2.1,
      (changeLevelTorsionIff hd χ.1).2 χ.2.2⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    apply Subtype.ext
    apply DirichletCharacter.changeLevel_injective hd
    exact congrArg Subtype.val h
  · intro y
    have hfac : y.1.FactorsThrough d :=
      (DirichletCharacter.mem_conductorSet_iff_conductor_dvd y.1 hd).2
        (by rw [y.2.1])
    obtain ⟨hd', ψ, hψ⟩ := hfac
    have hψ' : y.1 = DirichletCharacter.changeLevel hd ψ := hψ
    have hprim : ψ.IsPrimitive := by
      change ψ.conductor = d
      rw [← DirichletCharacter.conductor_changeLevel ψ hd, ← hψ']
      exact y.2.1
    have ht : ψ ^ l = 1 := by
      apply (changeLevelTorsionIff hd ψ).mp
      rw [← hψ']
      exact y.2.2
    refine ⟨⟨ψ, hprim, ht⟩, ?_⟩
    apply Subtype.ext
    exact hψ'.symm

theorem primitiveTorsionFiberCard {n d l : ℕ} [NeZero n] (hd : d ∣ n) :
    Nat.card {χ : DirichletCharacter ℂ d // χ.IsPrimitive ∧ χ ^ l = 1} =
      Nat.card {χ : DirichletCharacter ℂ n // χ.conductor = d ∧ χ ^ l = 1} :=
  Nat.card_congr (primitiveTorsionFiberEquiv hd)

/-- Exact cardinality of the torsion subgroup at any cyclic unit-group level. -/
theorem torsionCountCyclicUnits {n l : ℕ} [NeZero n] [IsCyclic (ZMod n)ˣ] :
    Nat.card {χ : DirichletCharacter ℂ n // χ ^ l = 1} = n.totient.gcd l := by
  classical
  let e : DirichletCharacter ℂ n ≃* (ZMod n)ˣ :=
    (DirichletCharacter.mulEquiv_units ℂ n).some
  let f : {χ : DirichletCharacter ℂ n // χ ^ l = 1} ≃
      (powMonoidHom l : (ZMod n)ˣ →* (ZMod n)ˣ).ker :=
    { toFun := fun χ => ⟨e χ.1, MonoidHom.mem_ker.mpr (by
        change (e χ.1) ^ l = 1
        rw [← map_pow, χ.2, map_one])⟩
      invFun := fun u => ⟨e.symm u.1, by
        have h := MonoidHom.mem_ker.mp u.2
        change u.1 ^ l = 1 at h
        rw [← map_pow, h, map_one]⟩
      left_inv := fun χ => Subtype.ext (e.symm_apply_apply χ.1)
      right_inv := fun u => Subtype.ext (e.apply_symm_apply u.1) }
  rw [Nat.card_congr f, IsCyclic.card_powMonoidHom_ker,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

/-- Odd-prime-power local torsion count, before subtracting the lower conductor. -/
theorem oddPrimePowerTorsionCount {p a l : ℕ} [NeZero (p ^ a)]
    (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card {χ : DirichletCharacter ℂ (p ^ a) // χ ^ l = 1} =
      (p ^ a).totient.gcd l := by
  letI : IsCyclic (ZMod (p ^ a))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 a
  exact torsionCountCyclicUnits


/-- Multiplicative isomorphisms restrict to power-torsion equivalences. -/
noncomputable def powerTorsionEquiv {G H : Type*} [Monoid G] [Monoid H]
    (e : G ≃* H) (l : ℕ) :
    {g : G // g ^ l = 1} ≃ {h : H // h ^ l = 1} where
  toFun x := ⟨e x.1, by rw [← map_pow, x.2, map_one]⟩
  invFun x := ⟨e.symm x.1, by rw [← map_pow, x.2, map_one]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv x := Subtype.ext (e.apply_symm_apply x.1)

/-- CRT multiplicativity for all torsion characters, not yet the primitive subset. -/
theorem torsionCountMulCoprime {m n l : ℕ}
    [NeZero m] [NeZero n] [NeZero (m * n)] (h : m.Coprime n) :
    Nat.card {χ : DirichletCharacter ℂ (m * n) // χ ^ l = 1} =
      Nat.card {χ : DirichletCharacter ℂ m // χ ^ l = 1} *
      Nat.card {χ : DirichletCharacter ℂ n // χ ^ l = 1} := by
  classical
  let em := (DirichletCharacter.mulEquiv_units ℂ m).some
  let en := (DirichletCharacter.mulEquiv_units ℂ n).some
  let eu : (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits
  let e : DirichletCharacter ℂ (m * n) ≃*
      DirichletCharacter ℂ m × DirichletCharacter ℂ n :=
    ((DirichletCharacter.mulEquiv_units ℂ (m * n)).some.trans eu).trans
      (em.symm.prodCongr en.symm)
  let f : {χ : DirichletCharacter ℂ m × DirichletCharacter ℂ n // χ ^ l = 1} ≃
      {χ : DirichletCharacter ℂ m // χ ^ l = 1} ×
      {χ : DirichletCharacter ℂ n // χ ^ l = 1} :=
    { toFun := fun x => (⟨x.1.1, congrArg Prod.fst x.2⟩,
        ⟨x.1.2, congrArg Prod.snd x.2⟩)
      invFun := fun x => ⟨(x.1.1, x.2.1), Prod.ext x.1.2 x.2.2⟩
      left_inv := fun x => Subtype.ext (Prod.ext rfl rfl)
      right_inv := fun x => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  rw [Nat.card_congr (powerTorsionEquiv e l), Nat.card_congr f, Nat.card_prod]

/-- If the torsion exponent is coprime to the totient, the principal character is alone. -/
theorem torsionCountCoprimeTotient {n l : ℕ} [NeZero n]
    (h : l.Coprime n.totient) :
    Nat.card {χ : DirichletCharacter ℂ n // χ ^ l = 1} = 1 := by
  classical
  have hcard := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ n
  let e : {χ : DirichletCharacter ℂ n // χ ^ l = 1} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨1, by simp⟩
      left_inv := fun χ => by
        apply Subtype.ext
        have h1 := orderOf_dvd_of_pow_eq_one χ.2
        have h2 := orderOf_dvd_natCard χ.1
        rw [hcard] at h2
        have h3 := Nat.dvd_gcd h1 h2
        rw [h.gcd_eq_one] at h3
        exact (orderOf_eq_one_iff.mp (Nat.dvd_one.mp h3)).symm
      right_inv := fun x => by cases x; rfl }
  rw [Nat.card_congr e]
  simp

/-- All 2-primary unit groups have trivial odd-prime torsion in their character dual,
    including the noncyclic levels. -/
theorem twoPowerOddTorsionCount {a l : ℕ} [NeZero (2 ^ a)]
    (hl : l.Prime) (hl3 : 3 ≤ l) :
    Nat.card {χ : DirichletCharacter ℂ (2 ^ a) // χ ^ l = 1} = 1 := by
  apply torsionCountCoprimeTotient
  cases a with
  | zero => simp
  | succ a =>
    rw [Nat.totient_prime_pow_succ Nat.prime_two]
    have hc : l.Coprime 2 := hl.coprime_iff_not_dvd.mpr (by
      intro h
      have hh := Nat.le_of_dvd (by decide : 0 < 2) h
      omega)
    simpa using hc.pow_right a

/-- Exact divisor-sum identity using the finite partition into conductor fibers.
    The index is the subtype of positive divisors of n, avoiding dependent casts. -/
theorem torsionCountDivisorSum {n l : ℕ} [NeZero n] :
    Nat.card {χ : DirichletCharacter ℂ n // χ ^ l = 1} =
      ∑ d : n.divisors, Nat.card
        {χ : DirichletCharacter ℂ d.val // χ.IsPrimitive ∧ χ ^ l = 1} := by
  classical
  let f : {χ : DirichletCharacter ℂ n // χ ^ l = 1} → n.divisors :=
    fun χ => ⟨χ.1.conductor, Nat.mem_divisors.mpr
      ⟨χ.1.conductor_dvd_level, NeZero.ne n⟩⟩
  calc
    _ = Nat.card (Σ d : n.divisors,
        {χ : {χ : DirichletCharacter ℂ n // χ ^ l = 1} // f χ = d}) :=
      Nat.card_congr (Equiv.sigmaFiberEquiv f).symm
    _ = ∑ d : n.divisors,
        Nat.card {χ : {χ : DirichletCharacter ℂ n // χ ^ l = 1} // f χ = d} :=
      Nat.card_sigma
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      let e : {χ : {χ : DirichletCharacter ℂ n // χ ^ l = 1} // f χ = d} ≃
          {χ : DirichletCharacter ℂ n // χ.conductor = d.val ∧ χ ^ l = 1} :=
        { toFun := fun χ => ⟨χ.1.1, congrArg Subtype.val χ.2, χ.1.2⟩
          invFun := fun χ => ⟨⟨χ.1, χ.2.2⟩, Subtype.ext χ.2.1⟩
          left_inv := fun χ => Subtype.ext (Subtype.ext rfl)
          right_inv := fun χ => Subtype.ext rfl }
      rw [Nat.card_congr e, ← primitiveTorsionFiberCard (Nat.mem_divisors.mp d.2).1]


/-- Integer-valued arithmetic functions, normalized at zero. The normalization
    does not assign a character interpretation to level zero. -/
noncomputable def torsionArithmetic (l : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n = 0 then 0 else
    (Nat.card {χ : DirichletCharacter ℂ n // χ ^ l = 1} : ℤ), by simp⟩

noncomputable def primitiveArithmetic (l : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n = 0 then 0 else
    (Nat.card {χ : DirichletCharacter ℂ n // χ.IsPrimitive ∧ χ ^ l = 1} : ℤ), by simp⟩

theorem torsionArithmeticApply {n l : ℕ} [NeZero n] :
    torsionArithmetic l n = (Nat.card {χ : DirichletCharacter ℂ n // χ ^ l = 1} : ℤ) := by
  simp [torsionArithmetic, NeZero.ne n]

theorem primitiveArithmeticApply {n l : ℕ} [NeZero n] :
    primitiveArithmetic l n =
      (Nat.card {χ : DirichletCharacter ℂ n // χ.IsPrimitive ∧ χ ^ l = 1} : ℤ) := by
  simp [primitiveArithmetic, NeZero.ne n]

theorem torsionArithmeticMultiplicative (l : ℕ) :
    (torsionArithmetic l).IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  refine ⟨?_, ?_⟩
  · rw [torsionArithmeticApply, torsionCountCoprimeTotient (n := 1) (l := l) (by simp)]
    rfl
  · intro m n hm hn hc
    letI : NeZero m := ⟨hm⟩
    letI : NeZero n := ⟨hn⟩
    letI : NeZero (m * n) := ⟨mul_ne_zero hm hn⟩
    rw [torsionArithmeticApply, torsionArithmeticApply, torsionArithmeticApply,
      torsionCountMulCoprime hc, Nat.cast_mul]

theorem torsionArithmeticConvolution (l : ℕ) :
    torsionArithmetic l = (ArithmeticFunction.zeta : ArithmeticFunction ℤ) *
      primitiveArithmetic l := by
  classical
  ext n
  by_cases hn : n = 0
  · subst n; simp
  letI : NeZero n := ⟨hn⟩
  rw [ArithmeticFunction.coe_zeta_mul_apply, torsionArithmeticApply]
  have h := torsionCountDivisorSum (n := n) (l := l)
  rw [h, Nat.cast_sum]
  calc
    _ = ∑ d : n.divisors, primitiveArithmetic l d.val := by
      apply Finset.sum_congr rfl
      intro d _
      letI : NeZero d.val := ⟨(Nat.pos_of_mem_divisors d.2).ne'⟩
      exact primitiveArithmeticApply.symm
    _ = _ := Finset.sum_coe_sort _ _

/-- Exact global Möbius inversion, with no analytic or enumeration premise. -/
theorem primitiveArithmeticMobius (l : ℕ) :
    primitiveArithmetic l = ArithmeticFunction.moebius * torsionArithmetic l := by
  rw [torsionArithmeticConvolution, ← mul_assoc,
    ArithmeticFunction.moebius_mul_coe_zeta, one_mul]

theorem primitiveArithmeticMultiplicative (l : ℕ) :
    (primitiveArithmetic l).IsMultiplicative := by
  rw [primitiveArithmeticMobius]
  exact ArithmeticFunction.isMultiplicative_moebius.mul (torsionArithmeticMultiplicative l)

/-- At a positive prime power, primitive count is a first difference. -/
theorem primitivePrimePowerDifference {p l : ℕ} (hp : p.Prime) (a : ℕ) :
    primitiveArithmetic l (p ^ (a + 1)) =
      torsionArithmetic l (p ^ (a + 1)) - torsionArithmetic l (p ^ a) := by
  have h (k : ℕ) : torsionArithmetic l (p ^ k) =
      ∑ j ∈ Finset.range (k + 1), primitiveArithmetic l (p ^ j) := by
    rw [torsionArithmeticConvolution, ArithmeticFunction.coe_zeta_mul_apply,
      Nat.sum_divisors_prime_pow hp]
  rw [h (a + 1), h a, Finset.sum_range_succ]
  ring

/-- All odd-prime torsion at a prime power, including p=2. -/
theorem primePowerTorsionSucc {p l : ℕ} (hp : p.Prime) (hl : l.Prime)
    (hl3 : 3 ≤ l) (a : ℕ) :
    torsionArithmetic l (p ^ (a + 1)) =
      if (p = l ∧ a ≠ 0) ∨ l ∣ p - 1 then (l : ℤ) else 1 := by
  classical
  letI : NeZero (p ^ (a + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hpow : l ∣ p ^ a ↔ p = l ∧ a ≠ 0 := by
    constructor
    · intro h
      have he := (Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow h)
      refine ⟨he.symm, ?_⟩
      intro ha
      simp [ha, hl.not_dvd_one] at h
    · rintro ⟨rfl, ha⟩
      exact dvd_pow_self _ ha
  by_cases h2 : p = 2
  · subst p
    rw [torsionArithmeticApply, twoPowerOddTorsionCount hl hl3]
    have hne : (2 : ℕ) ≠ l := by omega
    simp [hne, hl.not_dvd_one]
  · rw [torsionArithmeticApply, oddPrimePowerTorsionCount (l := l) hp h2,
      Nat.totient_prime_pow_succ hp]
    have hiff : l ∣ p ^ a * (p - 1) ↔ (p = l ∧ a ≠ 0) ∨ l ∣ p - 1 :=
      hl.dvd_mul.trans (or_congr hpow Iff.rfl)
    by_cases hd : l ∣ p ^ a * (p - 1)
    · rw [if_pos (hiff.mp hd), Nat.gcd_eq_right hd]
    · rw [if_neg (fun h => hd (hiff.mpr h)), Nat.gcd_comm,
        (hl.coprime_iff_not_dvd.mpr hd).gcd_eq_one]
      rfl

/-- Closed local primitive count; a indexes the exponent a+1. -/
theorem primitivePrimePowerClosed {p l : ℕ} (hp : p.Prime) (hl : l.Prime)
    (hl3 : 3 ≤ l) (a : ℕ) :
    primitiveArithmetic l (p ^ (a + 1)) =
      if (p = l ∧ a = 1) ∨ (p ≠ l ∧ a = 0 ∧ l ∣ p - 1)
        then (l : ℤ) - 1 else 0 := by
  classical
  have hnot : p = l → ¬ l ∣ p - 1 := by
    intro he hd
    have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hd
    omega
  rw [primitivePrimePowerDifference hp]
  cases a with
  | zero =>
    rw [primePowerTorsionSucc hp hl hl3, pow_zero,
      (torsionArithmeticMultiplicative l).map_one]
    by_cases he : p = l
    · simp [he, hnot he, show ¬ l ≤ 1 by omega]
    · by_cases hd : l ∣ p - 1 <;> simp [he, hd]
  | succ a =>
    rw [primePowerTorsionSucc hp hl hl3, primePowerTorsionSucc hp hl hl3]
    cases a with
    | zero =>
      by_cases he : p = l
      · simp [he, hnot he, show ¬ l ≤ 1 by omega]
      · by_cases hd : l ∣ p - 1 <;> simp [he, hd]
    | succ a =>
      by_cases he : p = l
      · simp [he]
      · by_cases hd : l ∣ p - 1 <;> simp [he, hd]

/-- Fully factored count including the unique order-one primitive character
    at conductor 1 (empty product). No condition on n other than positivity. -/
theorem primitiveArithmeticClosedProduct {n l : ℕ} (hn : n ≠ 0)
    (hl : l.Prime) (hl3 : 3 ≤ l) :
    primitiveArithmetic l n =
      n.factorization.prod (fun p a =>
        if (p = l ∧ a = 2) ∨ (p ≠ l ∧ a = 1 ∧ l ∣ p - 1)
          then (l : ℤ) - 1 else 0) := by
  classical
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization _
    (primitiveArithmeticMultiplicative l) hn]
  apply Finsupp.prod_congr
  intro p hp
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors (by
    simpa only [Nat.support_factorization] using hp)
  have ha : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  obtain ⟨a, ha'⟩ := Nat.exists_eq_succ_of_ne_zero ha
  rw [ha', primitivePrimePowerClosed hp' hl hl3]
  congr 1
  simp

/-- For n>1, a primitive l-torsion character has exact prime order l. -/
noncomputable def exactPrimeTorsionEquiv {n l : ℕ} [NeZero n]
    (hn : n ≠ 1) (hl : l.Prime) :
    {χ : DirichletCharacter ℂ n // χ.IsPrimitive ∧ orderOf χ = l} ≃
      {χ : DirichletCharacter ℂ n // χ.IsPrimitive ∧ χ ^ l = 1} := by
  letI : Fact l.Prime := ⟨hl⟩
  exact
    { toFun := fun χ => ⟨χ.1, χ.2.1, by
        exact (orderOf_eq_prime_iff.mp χ.2.2).1⟩
      invFun := fun χ => ⟨χ.1, χ.2.1, orderOf_eq_prime χ.2.2 (by
        intro he
        have hcond : χ.1.conductor = n := χ.2.1
        rw [he, DirichletCharacter.conductor_one] at hcond
        exact hn hcond.symm)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }

/-- Exact global primitive odd-prime-order count as a product over prime factors. -/
theorem exactOddPrimeCountProduct {n l : ℕ} [NeZero n] (hn : n ≠ 1)
    (hl : l.Prime) (hl3 : 3 ≤ l) :
    (Nat.card {χ : DirichletCharacter ℂ n // χ.IsPrimitive ∧ orderOf χ = l} : ℤ) =
      n.factorization.prod (fun p a =>
        if (p = l ∧ a = 2) ∨ (p ≠ l ∧ a = 1 ∧ l ∣ p - 1)
          then (l : ℤ) - 1 else 0) := by
  rw [Nat.card_congr (exactPrimeTorsionEquiv hn hl), ← primitiveArithmeticApply]
  exact primitiveArithmeticClosedProduct (NeZero.ne n) hl hl3


/-- Explicit power-or-zero form of the exact character count. -/
theorem exactOddPrimeCountClosed {n l : ℕ} [NeZero n] (hn : n ≠ 1)
    (hl : l.Prime) (hl3 : 3 ≤ l) :
    (Nat.card {χ : DirichletCharacter ℂ n // χ.IsPrimitive ∧ orderOf χ = l} : ℤ) =
      if ∀ p ∈ n.primeFactors,
          (p = l ∧ n.factorization p = 2) ∨
          (p ≠ l ∧ n.factorization p = 1 ∧ l ∣ p - 1)
      then ((l : ℤ) - 1) ^ n.primeFactors.card else 0 := by
  classical
  rw [exactOddPrimeCountProduct hn hl hl3]
  unfold Finsupp.prod
  rw [Nat.support_factorization]
  split_ifs with h
  · calc
      _ = ∏ _p ∈ n.primeFactors, ((l : ℤ) - 1) := by
        apply Finset.prod_congr rfl
        intro p hp
        exact if_pos (h p hp)
      _ = _ := by simp
  · push_neg at h
    obtain ⟨p, hp, hbad⟩ := h
    have hn : ¬ ((p = l ∧ n.factorization p = 2) ∨
        (p ≠ l ∧ n.factorization p = 1 ∧ l ∣ p - 1)) := by
      rintro (⟨he, ha⟩ | ⟨he, ha, hd⟩)
      · exact hbad.1 he ha
      · exact hbad.2 he ha hd
    exact Finset.prod_eq_zero hp (ite_eq_right hn)

/-- The conductor-one boundary contributes no exact prime-order character. -/
theorem exactPrimeCountAtOne (l : ℕ) (hl : l.Prime) :
    Nat.card {χ : DirichletCharacter ℂ 1 // χ.IsPrimitive ∧ orderOf χ = l} = 0 := by
  letI : IsEmpty {χ : DirichletCharacter ℂ 1 // χ.IsPrimitive ∧ orderOf χ = l} :=
    ⟨fun χ => by
      have he : χ.1 = 1 := Subsingleton.elim _ _
      have ho := χ.2.2
      rw [he, orderOf_one] at ho
      exact hl.ne_one ho.symm⟩
  simp

abbrev ExactPrimitive (n l : ℕ) :=
  {χ : DirichletCharacter ℂ n // χ.IsPrimitive ∧ orderOf χ = l}

/-- Lines are actual cyclic subgroups in the image, not arbitrary labels. -/
abbrev PrimitiveLines (n l : ℕ) :=
  ↥(Set.range (fun χ : ExactPrimitive n l => Subgroup.zpowers χ.1))

noncomputable def primitiveLineMap {n l : ℕ} (χ : ExactPrimitive n l) : PrimitiveLines n l :=
  ⟨Subgroup.zpowers χ.1, ⟨χ, rfl⟩⟩

/-- Character conductor is constant on generators of the same subgroup. -/
theorem conductorEqOfZpowersEq {n : ℕ} (χ ψ : DirichletCharacter ℂ n)
    (h : Subgroup.zpowers χ = Subgroup.zpowers ψ) : χ.conductor = ψ.conductor := by
  have hχ : χ ∈ Subgroup.zpowers ψ := h ▸ Subgroup.mem_zpowers χ
  have hψ : ψ ∈ Subgroup.zpowers χ := h.symm ▸ Subgroup.mem_zpowers ψ
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp hχ
  obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.mp hψ
  apply Nat.dvd_antisymm
  · rw [← ha]
    exact DirichletCharacter.conductor_zpow_dvd ψ a
  · rw [← hb]
    exact DirichletCharacter.conductor_zpow_dvd χ b

/-- Every nonidentity member of a prime-order cyclic subgroup generates it. -/
theorem primeGeneratorOfMem {n l : ℕ} [NeZero n]
    (hl : l.Prime) (χ ψ : DirichletCharacter ℂ n) (ho : orderOf χ = l)
    (hm : ψ ∈ Subgroup.zpowers χ) (hne : ψ ≠ 1) :
    orderOf ψ = l ∧ Subgroup.zpowers ψ = Subgroup.zpowers χ := by
  have hd := orderOf_dvd_of_mem_zpowers hm
  rw [ho] at hd
  have hψ : orderOf ψ = l := (Nat.dvd_prime hl).mp hd |>.resolve_left
    (fun h => hne (orderOf_eq_one_iff.mp h))
  refine ⟨hψ, Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hm) ?_⟩
  calc
    Nat.card (Subgroup.zpowers χ) = l := (Nat.card_zpowers _).trans ho
    _ ≤ Nat.card (Subgroup.zpowers ψ) := le_of_eq ((Nat.card_zpowers _).trans hψ).symm

/-- Each line has exactly l-1 primitive exact-order generators. -/
theorem primitiveLineFiberCard {n l : ℕ} [NeZero n] (hl : l.Prime)
    (H : PrimitiveLines n l) :
    Nat.card {χ : ExactPrimitive n l // primitiveLineMap χ = H} = l - 1 := by
  classical
  obtain ⟨χ, hχ⟩ := H.2
  change Subgroup.zpowers χ.1 = H.1 at hχ
  have hcard : Nat.card H.1 = l := by
    calc
      _ = Nat.card (Subgroup.zpowers χ.1) :=
        congrArg (fun K : Subgroup (DirichletCharacter ℂ n) => Nat.card K) hχ.symm
      _ = _ := (Nat.card_zpowers _).trans χ.2.2
  let f : {ψ : ExactPrimitive n l // primitiveLineMap ψ = H} →
      {u : H.1 // u ≠ 1} := fun x => ⟨⟨x.1.1, by
        have he : Subgroup.zpowers x.1.1 = H.1 := congrArg Subtype.val x.2
        exact he ▸ Subgroup.mem_zpowers x.1.1⟩, by
          intro he
          have hv : x.1.1 = 1 := congrArg Subtype.val he
          have ho := x.1.2.2
          rw [hv, orderOf_one] at ho
          exact hl.ne_one ho.symm⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun u : {v : H.1 // v ≠ 1} =>
        (u.1 : DirichletCharacter ℂ n)) he
    · intro u
      have hm : (u.1 : DirichletCharacter ℂ n) ∈ Subgroup.zpowers χ.1 := by
        rw [hχ]
        exact u.1.2
      have hne : (u.1 : DirichletCharacter ℂ n) ≠ 1 :=
        fun he => u.2 (Subtype.ext he)
      obtain ⟨ho, hz⟩ := primeGeneratorOfMem hl χ.1 u.1 χ.2.2 hm hne
      have hprim : (u.1 : DirichletCharacter ℂ n).IsPrimitive :=
        (conductorEqOfZpowersEq _ _ hz).trans χ.2.1
      let y : ExactPrimitive n l := ⟨u.1, hprim, ho⟩
      have hy : primitiveLineMap y = H := Subtype.ext (hz.trans hχ)
      refine ⟨⟨y, hy⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      rfl
  rw [Nat.card_congr (Equiv.ofBijective f hf)]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun u : H.1 => u = 1),
    Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, hcard]

/-- Exact quotient cardinality, including empty sets of lines. -/
theorem primitiveLineCardinality {n l : ℕ} [NeZero n] (hl : l.Prime) :
    Nat.card (ExactPrimitive n l) = Nat.card (PrimitiveLines n l) * (l - 1) := by
  classical
  have hs : Function.Surjective (primitiveLineMap (n := n) (l := l)) := by
    intro H
    obtain ⟨χ, hχ⟩ := H.2
    exact ⟨χ, Subtype.ext hχ⟩
  letI : Finite (PrimitiveLines n l) := Finite.of_surjective _ hs
  letI : Fintype (PrimitiveLines n l) := Fintype.ofFinite _
  calc
    _ = Nat.card (Σ H : PrimitiveLines n l,
        {χ : ExactPrimitive n l // primitiveLineMap χ = H}) :=
      Nat.card_congr (Equiv.sigmaFiberEquiv primitiveLineMap).symm
    _ = ∑ H : PrimitiveLines n l,
        Nat.card {χ : ExactPrimitive n l // primitiveLineMap χ = H} :=
      Nat.card_sigma
    _ = _ := by
      simp only [primitiveLineFiberCard hl]
      simp [Nat.card_eq_fintype_card, mul_comm]

#print axioms unitValuePowOne
#print axioms reductionKernelCard
#print axioms factorsThroughOfCoprimeKernel
#print axioms primitiveProperReduction
#print axioms primitivePrimeStep
#print axioms factorsThroughOfPowerKernel

#print axioms wildPowerKernel
#print axioms primitiveWildExclusion
#print axioms primitivePrimeDivisorShape
#print axioms exactOddPrimeConductorNecessary

#print axioms changeLevelTorsionIff
#print axioms primitiveTorsionFiberEquiv
#print axioms primitiveTorsionFiberCard
#print axioms torsionCountCyclicUnits
#print axioms oddPrimePowerTorsionCount

#print axioms powerTorsionEquiv
#print axioms torsionCountMulCoprime
#print axioms torsionCountCoprimeTotient
#print axioms twoPowerOddTorsionCount
#print axioms torsionCountDivisorSum

#print axioms torsionArithmetic
#print axioms primitiveArithmetic
#print axioms torsionArithmeticApply
#print axioms primitiveArithmeticApply
#print axioms torsionArithmeticMultiplicative
#print axioms torsionArithmeticConvolution
#print axioms primitiveArithmeticMobius
#print axioms primitiveArithmeticMultiplicative
#print axioms primitivePrimePowerDifference
#print axioms primePowerTorsionSucc
#print axioms primitivePrimePowerClosed
#print axioms primitiveArithmeticClosedProduct
#print axioms exactPrimeTorsionEquiv
#print axioms exactOddPrimeCountProduct

#print axioms exactOddPrimeCountClosed
#print axioms exactPrimeCountAtOne
#print axioms ExactPrimitive
#print axioms PrimitiveLines
#print axioms primitiveLineMap
#print axioms conductorEqOfZpowersEq
#print axioms primeGeneratorOfMem
#print axioms primitiveLineFiberCard
#print axioms primitiveLineCardinality

end FM06.Conductor
