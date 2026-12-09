import CertificateBridge

/-! W12: modular coordinate arithmetic and the abstract row-span criterion.
    A concrete global CRT coordinate map must still be constructed and its
    implementation equivalence checked. -/
namespace FM06.Coordinates
open FM06.Obstruction FM06.Conductor FM06.Certificate

/-- A cyclic group of order l*q has the l-power subgroup as the kernel
    of the q-power map. -/
theorem cyclicPowerKernel {G : Type*} [CommGroup G] [Finite G] [IsCyclic G]
    {l q : ℕ} (h : Nat.card G = l * q) (hl : 0 < l) :
    (powMonoidHom q : G →* G).ker = (powMonoidHom l : G →* G).range := by
  symm
  apply Subgroup.eq_of_le_of_card_ge
  · rintro u ⟨v, rfl⟩
    apply MonoidHom.mem_ker.mpr
    change (v ^ l) ^ q = 1
    rw [← pow_mul, ← h]
    exact pow_card_eq_one'
  · rw [IsCyclic.card_powMonoidHom_ker, IsCyclic.card_powMonoidHom_range, h,
      Nat.gcd_eq_right (dvd_mul_left q l), Nat.gcd_eq_right (dvd_mul_right l q),
      Nat.mul_div_cancel_left _ hl]

theorem cyclicPowerImageCard {G : Type*} [CommGroup G] [Finite G] [IsCyclic G]
    {l q : ℕ} (h : Nat.card G = l * q) (hq : 0 < q) :
    Nat.card (powMonoidHom q : G →* G).range = l := by
  rw [IsCyclic.card_powMonoidHom_range, h, Nat.gcd_eq_right (dvd_mul_left q l),
    Nat.mul_div_cancel _ hq]

/-- Existence of a scalar coordinate, with precisely the power subgroup kernel. -/
theorem cyclicCoordinateExists {G : Type*} [CommGroup G] [Finite G] [IsCyclic G]
    {l q : ℕ} (hl : l.Prime) (hq : 0 < q) (h : Nat.card G = l * q) :
    ∃ ρ : G →* Multiplicative (ZMod l), Function.Surjective ρ ∧
      ρ.ker = (powMonoidHom l : G →* G).range := by
  classical
  letI : Fact l.Prime := ⟨hl⟩
  letI : NeZero l := ⟨hl.ne_zero⟩
  let f : G →* G := powMonoidHom q
  have hc : Nat.card f.range = l := cyclicPowerImageCard h hq
  have hz : Nat.card (Multiplicative (ZMod l)) = l := by
    change Nat.card (ZMod l) = l
    rw [Nat.card_eq_fintype_card, ZMod.card]
  let e := mulEquivOfPrimeCardEq hc hz
  let ρ := e.toMonoidHom.comp f.rangeRestrict
  refine ⟨ρ, e.surjective.comp f.rangeRestrict_surjective, ?_⟩
  rw [← cyclicPowerKernel h hl.pos]
  ext u
  simp only [MonoidHom.mem_ker]
  change e (f.rangeRestrict u) = 1 ↔ f u = 1
  rw [← e.map_one, e.injective.eq_iff]
  exact ⟨fun hu => congrArg Subtype.val hu, fun hu => Subtype.ext hu⟩

/-- The tame coordinate implemented by modular exponentiation has exactly
    the l-power kernel at prime level. -/
theorem tameExponentKernel {p l q : ℕ} [NeZero p] (hp : p.Prime)
    (hl : l.Prime) (h : p - 1 = l * q) :
    (powMonoidHom q : (ZMod p)ˣ →* (ZMod p)ˣ).ker =
      (powMonoidHom l : (ZMod p)ˣ →* (ZMod p)ˣ).range := by
  letI : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
  apply cyclicPowerKernel _ hl.pos
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp, h]

/-- Wild coordinate exponent p-1 on units modulo p². -/
theorem wildExponentKernel {p : ℕ} [NeZero (p ^ 2)] (hp : p.Prime)
    (hp3 : 3 ≤ p) :
    (powMonoidHom (p - 1) : (ZMod (p ^ 2))ˣ →* (ZMod (p ^ 2))ˣ).ker =
      (powMonoidHom p : (ZMod (p ^ 2))ˣ →* (ZMod (p ^ 2))ˣ).range := by
  letI : IsCyclic (ZMod (p ^ 2))ˣ :=
    ZMod.isCyclic_units_of_prime_pow p hp (by omega) 2
  apply cyclicPowerKernel _ hp.pos
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow_succ hp 1, pow_one]

/-- Exact representative of the C++ wild coordinate before casting into F_p. -/
def wildFermatNat {p : ℕ} (u : (ZMod (p ^ 2))ˣ) : ℕ :=
  (((u : ZMod (p ^ 2)) ^ (p - 1)).val - 1) / p

theorem wildFermatNatRepresentative {p : ℕ} [NeZero (p ^ 2)] (hp : p.Prime)
    (u : (ZMod (p ^ 2))ˣ) :
    wildFermatNat u < p ∧
    (u : ZMod (p ^ 2)) ^ (p - 1) =
      1 + (p : ZMod (p ^ 2)) * (wildFermatNat u : ZMod (p ^ 2)) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  let R := ZMod (p ^ 2)
  let v : R := (u : R) ^ (p - 1)
  have hd : p ∣ p ^ 2 := dvd_pow_self _ (by decide)
  let red := ZMod.unitsMap hd
  have hc : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hz : (red u) ^ (p - 1) = 1 := by
    rw [← hc]
    exact pow_card_eq_one'
  have hz' := congrArg (fun a : (ZMod p)ˣ => (a : ZMod p)) hz
  have hv : (ZMod.cast v : ZMod p) = 1 := by
    change ZMod.cast ((u : R) ^ (p - 1)) = (1 : ZMod p)
    rw [ZMod.cast_pow hd]
    simpa only [red, Units.val_pow_eq_pow_val, ZMod.unitsMap_val, Units.val_one] using hz'
  have hv' : (v.val : ZMod p) = 1 := by rw [ZMod.natCast_val]; exact hv
  have hmod : v.val % p = 1 := by
    have h := congrArg ZMod.val hv'
    rw [ZMod.val_natCast, ZMod.val_one'' hp.ne_one] at h
    exact h
  have hre : v.val = 1 + p * (v.val / p) := by
    have h := Nat.mod_add_div v.val p
    rw [hmod] at h
    exact h.symm
  have hnat : wildFermatNat u = v.val / p := by
    change (v.val - 1) / p = v.val / p
    have h : v.val - 1 = p * (v.val / p) := by omega
    rw [h, Nat.mul_div_cancel_left _ hp.pos]
  have hlt : v.val / p < p := by
    apply (Nat.div_lt_iff_lt_mul hp.pos).mpr
    simpa only [pow_two] using v.val_lt
  refine ⟨hnat ▸ ?_, ?_⟩
  · exact hlt
  · change v = 1 + (p : R) * (wildFermatNat u : R)
    rw [hnat]
    have hcast : (v.val : R) = ((1 + p * (v.val / p) : ℕ) : R) :=
      congrArg (fun k : ℕ => (k : R)) hre
    rw [ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_one, Nat.cast_mul] at hcast
    exact hcast

/-- The integer quotient coordinate is additive modulo p. -/
theorem wildFermatNatMul {p : ℕ} [NeZero (p ^ 2)] (hp : p.Prime)
    (u v : (ZMod (p ^ 2))ˣ) :
    (wildFermatNat (u * v) : ZMod p) =
      (wildFermatNat u : ZMod p) + (wildFermatNat v : ZMod p) := by
  let R := ZMod (p ^ 2)
  have hzero : (p : R) * (p : R) = 0 := by
    calc
      _ = ((p * p : ℕ) : R) := (Nat.cast_mul _ _).symm
      _ = ((p ^ 2 : ℕ) : R) := congrArg (fun k : ℕ => (k : R)) (pow_two p).symm
      _ = 0 := ZMod.natCast_self _
  have ha := (wildFermatNatRepresentative hp u).2
  have hb := (wildFermatNatRepresentative hp v).2
  have hc := (wildFermatNatRepresentative hp (u*v)).2
  have he : (1 : R) + (p : R) * (wildFermatNat (u*v) : R) =
      1 + (p : R) * ((wildFermatNat u : R) + (wildFermatNat v : R)) := by
    calc
      _ = ((u*v : (ZMod (p ^ 2))ˣ) : R) ^ (p-1) := hc.symm
      _ = (1 + (p : R) * (wildFermatNat u : R)) *
          (1 + (p : R) * (wildFermatNat v : R)) := by
        rw [Units.val_mul, mul_pow, ha, hb]
      _ = (1 + (p : R) * ((wildFermatNat u : R) + (wildFermatNat v : R))) +
          ((p : R) * (p : R)) * ((wildFermatNat u : R) * (wildFermatNat v : R)) := by ring
      _ = _ := by rw [hzero, zero_mul, add_zero]
  have hcast : ((1 + p * wildFermatNat (u*v) : ℕ) : R) =
      ((1 + p * (wildFermatNat u + wildFermatNat v) : ℕ) : R) := by
    calc
      _ = (1 : R) + (p : R) * (wildFermatNat (u*v) : R) := by
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul]
      _ = (1 : R) + (p : R) * ((wildFermatNat u : R) + (wildFermatNat v : R)) := he
      _ = _ := by rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_add]
  have hm := (ZMod.natCast_eq_natCast_iff _ _ (p ^ 2)).mp hcast
  have hm' := Nat.ModEq.add_left_cancel' 1 hm
  have hm'' : p * wildFermatNat (u*v) ≡ p * (wildFermatNat u + wildFermatNat v) [MOD p*p] := by
    simpa only [pow_two] using hm'
  have hf := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (Nat.ModEq.mul_left_cancel' hp.ne_zero hm'')
  simpa only [Nat.cast_add] using hf

/-- The concrete wild homomorphism, matching the integer quotient in Work::val. -/
def wildFermatHom {p : ℕ} [NeZero (p ^ 2)] (hp : p.Prime) :
    (ZMod (p ^ 2))ˣ →* Multiplicative (ZMod p) where
  toFun u := Multiplicative.ofAdd (wildFermatNat u : ZMod p)
  map_one' := by
    change (wildFermatNat (1 : (ZMod (p ^ 2))ˣ) : ZMod p) = 0
    have hsq : p ^ 2 ≠ 1 := by nlinarith [hp.two_le]
    simp [wildFermatNat, ZMod.val_one'' hsq]
  map_mul' u v := wildFermatNatMul hp u v

theorem wildFermatKernel {p : ℕ} [NeZero (p ^ 2)] (hp : p.Prime)
    (hp3 : 3 ≤ p) :
    (wildFermatHom hp).ker =
      (powMonoidHom p : (ZMod (p ^ 2))ˣ →* (ZMod (p ^ 2))ˣ).range := by
  rw [← wildExponentKernel hp hp3]
  ext u
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  change (wildFermatNat u : ZMod p) = 0 ↔ u ^ (p - 1) = 1
  obtain ⟨hlt, hre⟩ := wildFermatNatRepresentative hp u
  constructor
  · intro h
    have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp h
    have hz : wildFermatNat u = 0 := by
      by_contra hn
      exact (not_le_of_gt hlt) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv)
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, hre, hz]
    simp
  · intro h
    have hv := congrArg (fun v : (ZMod (p ^ 2))ˣ => (v : ZMod (p ^ 2))) h
    change (u : ZMod (p ^ 2)) ^ (p-1) = 1 at hv
    have hsq : p ^ 2 ≠ 1 := by nlinarith [hp.two_le]
    simp [wildFermatNat, hv, ZMod.val_one'' hsq]

/-- Every element of a module over Z/lZ has additive exponent dividing l. -/
theorem zmodModuleExponent {l : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod l) V]
    (v : Multiplicative V) : v ^ l = 1 := by
  change l • v.toAdd = 0
  rw [← Nat.cast_smul_eq_nsmul (R := ZMod l), ZMod.natCast_self, zero_smul]

/-- Full coordinate span kills every l-torsion character that kills the
    tested units. No claim about a concrete implementation of rho is hidden. -/
theorem fullSpanKillsCharacter {n l : ℕ} [NeZero n]
    {V : Type*} [AddCommGroup V] [Module (ZMod l) V]
    (ρ : (ZMod n)ˣ →* Multiplicative V) (hsurj : Function.Surjective ρ)
    (hker : ρ.ker ≤ (powMonoidHom l : (ZMod n)ˣ →* (ZMod n)ˣ).range)
    (S : Set (ZMod n)ˣ)
    (hspan : Submodule.span (ZMod l) ((fun u => (ρ u).toAdd) '' S) = ⊤)
    (χ : DirichletCharacter ℂ n) (hχ : χ ^ l = 1)
    (hS : ∀ u ∈ S, χ u = 1) : χ = 1 := by
  have hle : ρ.ker ≤ χ.toUnitHom.ker := by
    intro u hu
    obtain ⟨v, hv⟩ := hker hu
    apply MonoidHom.mem_ker.mpr
    change v ^ l = u at hv
    rw [← hv, map_pow]
    exact unitValuePowOne χ hχ v
  let ψ := MonoidHom.liftOfSurjective ρ hsurj ⟨χ.toUnitHom, hle⟩
  have hψ : ψ.comp ρ = χ.toUnitHom := MonoidHom.liftOfRightInverse_comp ..
  let K : Submodule (ZMod l) V := AddSubgroup.toZModSubmodule l ψ.ker.toAddSubgroup
  have hSK : Submodule.span (ZMod l) ((fun u => (ρ u).toAdd) '' S) ≤ K := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    change ρ u ∈ ψ.ker
    apply MonoidHom.mem_ker.mpr
    have he := DFunLike.congr_fun hψ u
    change ψ (ρ u) = χ.toUnitHom u at he
    rw [he]
    apply Units.ext
    rw [MulChar.coe_toUnitHom, Units.val_one]
    exact hS u hu
  rw [hspan] at hSK
  apply MulChar.ext
  intro u
  have hm : (ρ u).toAdd ∈ K := hSK (Submodule.mem_top)
  have h1 : ψ (ρ u) = 1 := MonoidHom.mem_ker.mp (show ρ u ∈ ψ.ker from hm)
  have he := DFunLike.congr_fun hψ u
  change ψ (ρ u) = χ.toUnitHom u at he
  rw [MulChar.one_apply_coe, ← MulChar.coe_toUnitHom, ← he, h1, Units.val_one]

/-- A proper coordinate span produces an exact prime-order annihilator.
    Here surjectivity is sufficient for this direction. -/
theorem properSpanPrimeWitness {n l : ℕ} [NeZero n] (hl : l.Prime)
    {V : Type*} [AddCommGroup V] [Module (ZMod l) V]
    (ρ : (ZMod n)ˣ →* Multiplicative V) (hsurj : Function.Surjective ρ)
    (S : Set (ZMod n)ˣ)
    (hspan : Submodule.span (ZMod l) ((fun u => (ρ u).toAdd) '' S) ≠ ⊤) :
    ∃ χ : DirichletCharacter ℂ n, orderOf χ = l ∧ ∀ u ∈ S, χ u = 1 := by
  let K := Submodule.span (ZMod l) ((fun u => (ρ u).toAdd) '' S)
  let H : Subgroup (ZMod n)ˣ := K.toAddSubgroup.toSubgroup.comap ρ
  have hH : H ≠ ⊤ := by
    intro he
    apply hspan
    change K = ⊤
    apply top_unique
    intro v _
    obtain ⟨u, hu⟩ := hsurj (Multiplicative.ofAdd v)
    have hm : u ∈ H := by rw [he]; trivial
    change (ρ u).toAdd ∈ K at hm
    rw [hu] at hm
    exact hm
  obtain ⟨p, χ, hp, ho, hann⟩ := (primeOrder_annihilator_iff n H).mp hH
  have hpow (u : (ZMod n)ˣ) : χ.toUnitHom u ^ l = 1 := by
    rw [← map_pow]
    apply Units.ext
    rw [MulChar.coe_toUnitHom, Units.val_one]
    apply hann
    change (ρ (u ^ l)).toAdd ∈ K
    rw [map_pow, zmodModuleExponent]
    exact K.zero_mem
  have ht : χ ^ l = 1 := by
    apply MulChar.ext
    intro u
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, ← MulChar.coe_toUnitHom,
      ← Units.val_pow_eq_pow_val, hpow u, Units.val_one]
  have hd := orderOf_dvd_of_pow_eq_one ht
  rw [ho] at hd
  have he := (Nat.prime_dvd_prime_iff_eq hp hl).mp hd
  refine ⟨χ, ho.trans he, fun u hu => hann u ?_⟩
  change (ρ u).toAdd ∈ K
  exact Submodule.subset_span ⟨u, hu, rfl⟩

theorem rankCriterion {n l : ℕ} [NeZero n] (hl : l.Prime)
    {V : Type*} [AddCommGroup V] [Module (ZMod l) V]
    (ρ : (ZMod n)ˣ →* Multiplicative V) (hsurj : Function.Surjective ρ)
    (hker : ρ.ker ≤ (powMonoidHom l : (ZMod n)ˣ →* (ZMod n)ˣ).range)
    (S : Set (ZMod n)ˣ) :
    Submodule.span (ZMod l) ((fun u => (ρ u).toAdd) '' S) ≠ ⊤ ↔
      ∃ χ : DirichletCharacter ℂ n, orderOf χ = l ∧ ∀ u ∈ S, χ u = 1 := by
  constructor
  · exact properSpanPrimeWitness hl ρ hsurj S
  · rintro ⟨χ, ho, hS⟩ hspan
    have ht : χ ^ l = 1 := by rw [← ho]; exact pow_orderOf_eq_one χ
    have he := fullSpanKillsCharacter ρ hsurj hker S hspan χ ht hS
    rw [he, orderOf_one] at ho
    exact hl.ne_one ho.symm


/-- Inactive coordinates: if l is coprime to the group cardinality,
    all elements are l-th powers. -/
theorem coprimePowerRangeTop {G : Type*} [CommGroup G] [Finite G]
    {l : ℕ} (h : (Nat.card G).Coprime l) :
    (powMonoidHom l : G →* G).range = ⊤ := by
  apply MonoidHom.range_eq_top.mpr
  exact (powCoprime h).surjective

/-- The exact C++ wild quotient map is onto, not merely a homomorphism. -/
theorem wildFermatSurjective {p : ℕ} [NeZero (p ^ 2)] (hp : p.Prime)
    (hp3 : 3 ≤ p) : Function.Surjective (wildFermatHom hp) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : IsCyclic (ZMod (p ^ 2))ˣ :=
    ZMod.isCyclic_units_of_prime_pow p hp (by omega) 2
  have hcard : Nat.card (ZMod (p ^ 2))ˣ = p * (p - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow_succ hp 1, pow_one]
  have hpow : Nat.card (powMonoidHom p : (ZMod (p ^ 2))ˣ →* (ZMod (p ^ 2))ˣ).range =
      p - 1 := by
    rw [IsCyclic.card_powMonoidHom_range, hcard,
      Nat.gcd_eq_right (dvd_mul_right p (p-1)), Nat.mul_div_cancel_left _ hp.pos]
  let f := wildFermatHom hp
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  have he := Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv
  have hk : f.ker = (powMonoidHom p : (ZMod (p ^ 2))ˣ →* (ZMod (p ^ 2))ˣ).range :=
    wildFermatKernel hp hp3
  rw [hcard, he, hk, hpow] at h
  have hr : Nat.card f.range = p :=
    Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt) h.symm
  have hz : Nat.card (Multiplicative (ZMod p)) = p := by
    change Nat.card (ZMod p) = p
    rw [Nat.card_eq_fintype_card, ZMod.card]
  exact MonoidHom.range_eq_top.mp (Subgroup.eq_top_of_card_eq f.range (hr.trans hz.symm))

/-- A specified prime-order root calibrates the cyclic coordinate. A discrete
    log witness k is correct exactly when g^k equals the power-map value. -/
theorem cyclicRootCoordinate {G : Type*} [CommGroup G] [Finite G] [IsCyclic G]
    {l q : ℕ} (hl : l.Prime) (hq : 0 < q) (h : Nat.card G = l*q)
    (g : G) (hg : orderOf g = l) :
    ∃ ρ : G →* Multiplicative (ZMod l), Function.Surjective ρ ∧
      ρ.ker = (powMonoidHom l : G →* G).range ∧
      ∀ (u : G) (k : ℕ), (ρ u).toAdd = (k : ZMod l) ↔ g ^ k = u ^ q := by
  classical
  let f : G →* G := powMonoidHom q
  have hc : Nat.card f.range = l := cyclicPowerImageCard h hq
  have hrev : (powMonoidHom l : G →* G).ker = f.range :=
    cyclicPowerKernel (h.trans (Nat.mul_comm l q)) hq
  have hgmem : g ∈ f.range := by
    rw [← hrev]
    apply MonoidHom.mem_ker.mpr
    change g ^ l = 1
    rw [← hg]
    exact pow_orderOf_eq_one g
  let gg : f.range := ⟨g,hgmem⟩
  have hgg : orderOf gg = l := by
    rw [← orderOf_injective f.range.subtype Subtype.coe_injective gg]
    exact hg
  have htop : Subgroup.zpowers gg = ⊤ :=
    Subgroup.eq_top_of_card_eq (Subgroup.zpowers gg) (by rw [Nat.card_zpowers, hgg, hc])
  have hgen : ∀ x : f.range, x ∈ Subgroup.zpowers gg := fun x => by
    rw [htop]
    trivial
  let e := zmodMulEquivOfGenerator hgen hc
  let ρ := e.symm.toMonoidHom.comp f.rangeRestrict
  refine ⟨ρ, e.symm.surjective.comp f.rangeRestrict_surjective, ?_, ?_⟩
  · rw [← cyclicPowerKernel h hl.pos]
    ext u
    simp only [MonoidHom.mem_ker]
    change e.symm (f.rangeRestrict u) = 1 ↔ f u = 1
    rw [← e.symm.map_one, e.symm.injective.eq_iff]
    exact ⟨fun hu => congrArg Subtype.val hu, fun hu => Subtype.ext hu⟩
  · intro u k
    have he : e (Multiplicative.ofAdd (k : ZMod l)) = gg ^ k := by
      simpa only [Int.cast_natCast, zpow_natCast] using
        zmodMulEquivOfGenerator_apply_ofAdd_intCast hgen hc (k : ℤ)
    change e.symm (f.rangeRestrict u) = Multiplicative.ofAdd (k : ZMod l) ↔ _
    constructor
    · intro hh
      have hh' := congrArg e hh
      rw [e.apply_symm_apply, he] at hh'
      exact congrArg Subtype.val hh'.symm
    · intro hh
      apply e.injective
      rw [e.apply_symm_apply, he]
      apply Subtype.ext
      exact hh.symm

/-- Compose two local coordinates through the actual CRT unit isomorphism.
    The target is the product module; the kernel remains precisely l-powers. -/
theorem crtCoordinateProduct {m n l : ℕ} (h : m.Coprime n)
    {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod l) V] [Module (ZMod l) W]
    (ρm : (ZMod m)ˣ →* Multiplicative V)
    (ρn : (ZMod n)ˣ →* Multiplicative W)
    (hm : Function.Surjective ρm) (hn : Function.Surjective ρn)
    (hkm : ρm.ker = (powMonoidHom l : (ZMod m)ˣ →* (ZMod m)ˣ).range)
    (hkn : ρn.ker = (powMonoidHom l : (ZMod n)ˣ →* (ZMod n)ˣ).range) :
    ∃ ρ : (ZMod (m*n))ˣ →* Multiplicative (V × W), Function.Surjective ρ ∧
      ρ.ker = (powMonoidHom l : (ZMod (m*n))ˣ →* (ZMod (m*n))ˣ).range := by
  let e : (ZMod (m*n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits
  let ρ : (ZMod (m*n))ˣ →* Multiplicative (V × W) :=
    (ρm.prodMap ρn).comp e.toMonoidHom
  refine ⟨ρ, ?_, ?_⟩
  · intro w
    obtain ⟨u, hu⟩ := hm (Multiplicative.ofAdd w.toAdd.1)
    obtain ⟨v, hv⟩ := hn (Multiplicative.ofAdd w.toAdd.2)
    refine ⟨e.symm (u,v), ?_⟩
    change (ρm (e (e.symm (u,v))).1, ρn (e (e.symm (u,v))).2) = (w.toAdd.1,w.toAdd.2)
    rw [e.apply_symm_apply]
    exact Prod.ext hu hv
  · ext x
    constructor
    · intro hx
      have hh : (ρm (e x).1, ρn (e x).2) = (1,1) := MonoidHom.mem_ker.mp hx
      have h1 : (e x).1 ∈ ρm.ker := MonoidHom.mem_ker.mpr (congrArg Prod.fst hh)
      have h2 : (e x).2 ∈ ρn.ker := MonoidHom.mem_ker.mpr (congrArg Prod.snd hh)
      rw [hkm] at h1
      rw [hkn] at h2
      obtain ⟨u, hu⟩ := h1
      obtain ⟨v, hv⟩ := h2
      refine ⟨e.symm (u,v), ?_⟩
      change (e.symm (u,v)) ^ l = x
      apply e.injective
      rw [map_pow,e.apply_symm_apply]
      exact Prod.ext hu hv
    · rintro ⟨x, rfl⟩
      apply MonoidHom.mem_ker.mpr
      change ρ (x ^ l) = 1
      rw [map_pow]
      exact zmodModuleExponent (ρ x)

/-- An inverse certificate for a square matrix made of observed rows proves
    that the observed rows span the entire coordinate module. -/
theorem inverseRowsSpan {l : ℕ} [Fact l.Prime]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Set (ι → ZMod l)) (A B : Matrix ι ι (ZMod l))
    (h : A * B = 1) (hrow : ∀ i, A i ∈ S) :
    Submodule.span (ZMod l) S = ⊤ := by
  classical
  let K := Submodule.span (ZMod l) S
  have hBA : B * A = 1 := mul_eq_one_comm.mp h
  have hs (i : ι) : (Pi.single i (1 : ZMod l)) ∈ K := by
    have he : (∑ k, B i k • A k) = Pi.single i (1 : ZMod l) := by
      funext j
      have hj := congrArg (fun M : Matrix ι ι (ZMod l) => M i j) hBA
      simpa [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using hj
    rw [← he]
    exact Submodule.sum_mem K (fun k _ => K.smul_mem _ (Submodule.subset_span (hrow k)))
  apply top_unique
  intro x _
  have he : x = ∑ i, x i • Pi.single i (1 : ZMod l) := by
    funext j
    simp [Pi.single_apply, eq_comm]
  rw [he]
  exact Submodule.sum_mem K (fun i _ => K.smul_mem _ (hs i))

/-- A nonzero annihilator vector certifies proper span. -/
theorem annihilatorRowsProper {l : ℕ} [Fact l.Prime]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Set (ι → ZMod l)) (w : ι → ZMod l) (hw : w ≠ 0)
    (hS : ∀ x ∈ S, ∑ i, x i * w i = 0) :
    Submodule.span (ZMod l) S ≠ ⊤ := by
  classical
  let F : (ι → ZMod l) →ₗ[ZMod l] ZMod l :=
    { toFun := fun x => ∑ i, x i * w i
      map_add' := fun x y => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a x => by simp [mul_assoc, Finset.mul_sum] }
  have hle : Submodule.span (ZMod l) S ≤ F.ker := by
    apply Submodule.span_le.mpr
    intro x hx
    exact hS x hx
  have hi : ∃ i, w i ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact hw (funext hn)
  obtain ⟨i, hi⟩ := hi
  intro ht
  have hm : (Pi.single i (1 : ZMod l)) ∈ F.ker := hle (by rw [ht]; trivial)
  change F (Pi.single i 1) = 0 at hm
  exact hi (by simpa [F, Pi.single_apply, eq_comm] using hm)

#print axioms cyclicPowerKernel
#print axioms cyclicPowerImageCard
#print axioms cyclicCoordinateExists
#print axioms tameExponentKernel
#print axioms wildExponentKernel
#print axioms wildFermatNat
#print axioms wildFermatNatRepresentative
#print axioms wildFermatNatMul
#print axioms wildFermatHom
#print axioms wildFermatKernel
#print axioms zmodModuleExponent
#print axioms fullSpanKillsCharacter
#print axioms properSpanPrimeWitness
#print axioms rankCriterion
#print axioms coprimePowerRangeTop
#print axioms wildFermatSurjective
#print axioms cyclicRootCoordinate
#print axioms crtCoordinateProduct
#print axioms inverseRowsSpan
#print axioms annihilatorRowsProper
end FM06.Coordinates
