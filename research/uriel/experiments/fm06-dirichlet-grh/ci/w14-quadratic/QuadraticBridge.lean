import QuadraticArithmetic
import RawBridge

namespace FM06.Quadratic
open FM06.Obstruction FM06.Conductor FM06.Certificate FM06.Coordinates
  FM06.Interpretation FM06.Raw

/-- At a modulus divisible by 16, the kernel of reduction by a factor of
two consists of squares. Explicit global lifting, not a CRT assumption. -/
theorem twoPowerKernel {t : ℕ} [NeZero (2 * (8*t))]
    (u : (ZMod (2 * (8*t)))ˣ)
    (hu : u ∈ (ZMod.unitsMap (dvd_mul_left (8*t) 2)).ker) :
    ∃ v : (ZMod (2 * (8*t)))ˣ, v ^ 2 = u := by
  let R := ZMod (2 * (8*t))
  let w : R := (u : R) - 1
  have hu1 : ZMod.cast (u : R) = (1 : ZMod (8*t)) := by
    have h := congrArg
      (fun v : (ZMod (8*t))ˣ => (v : ZMod (8*t)))
      (MonoidHom.mem_ker.mp hu)
    simpa only [ZMod.unitsMap_val, Units.val_one] using h
  have hw0 : (ZMod.val w : ZMod (8*t)) = 0 := by
    rw [ZMod.natCast_val]
    change ZMod.castHom (dvd_mul_left (8*t) 2)
      (ZMod (8*t)) ((u : R) - 1) = 0
    rw [map_sub,map_one,ZMod.castHom_apply,hu1,sub_self]
  obtain ⟨a,ha⟩ := (ZMod.natCast_eq_zero_iff (ZMod.val w) (8*t)).mp hw0
  have hw : (ZMod.val w : R) = w := ZMod.natCast_zmod_val w
  rw [ha,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at hw
  have hrepr : (u : R) = 1 + 8*(t : R)*(a : R) := by
    calc
      (u : R) = 1+w := by dsimp [w]; ring
      _ = _ := by rw [← hw]
  have hzero : (16 : R)*(t : R) = 0 := by
    have hcast : ((2*(8*t) : ℕ) : R) = 0 := ZMod.natCast_self _
    rw [Nat.cast_mul, Nat.cast_mul] at hcast
    norm_num at hcast ⊢
    linear_combination hcast
  let z : R := 1 + 4*(t : R)*(a : R)
  have hz : z^2 = (u : R) := by
    calc
      z^2 = (1+8*(t : R)*(a : R)) +
        (16*(t : R))*((t : R)*(a : R)^2) := by dsimp [z]; ring
      _ = (u : R) := by rw [hzero,zero_mul,add_zero,hrepr]
  have hzInv : z * (z * (↑(u⁻¹) : R)) = 1 := by
    rw [← mul_assoc,← pow_two,hz]
    simp
  refine ⟨⟨z,z*(↑(u⁻¹) : R),hzInv,(mul_comm _ _).trans hzInv⟩,?_⟩
  apply Units.ext
  simpa only [Units.val_pow_eq_pow_val] using hz

theorem primitiveTwoFourthExcluded {n : ℕ} [NeZero n]
    (χ : DirichletCharacter ℂ n) (hχ : χ^2 = 1) (hprim : χ.IsPrimitive) :
    ¬ 2^4 ∣ n := by
  rintro ⟨t,ht⟩
  have hn : n = 2*(8*t) := by omega
  clear ht
  subst n
  have hf := factorsThroughOfPowerKernel χ (dvd_mul_left (8*t) 2) hχ
    (fun u hu => twoPowerKernel u hu)
  have hc := χ.conductor_dvd_of_mem_conductorSet
    (show 8*t ∈ χ.conductorSet from hf)
  have he : χ.conductor = 2*(8*t) := hprim
  rw [he] at hc
  have hp : 0 < 8*t := by
    have hne := NeZero.ne (2*(8*t))
    omega
  have hle := Nat.le_of_dvd hp hc
  omega

theorem primitiveOddSquareExcluded {n : ℕ} [NeZero n]
    (χ : DirichletCharacter ℂ n) (hχ : χ^2 = 1) (hprim : χ.IsPrimitive)
    (p : ℕ) (hp : p.Prime) (hne : p ≠ 2) : ¬ p^2 ∣ n := by
  intro hs
  have hd : p ∣ n := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hs
  obtain ⟨m,rfl⟩ := hd
  letI : NeZero m := ⟨fun hm => (NeZero.ne (p*m)) (by simp [hm])⟩
  have hpm : p ∣ m := Nat.dvd_of_mul_dvd_mul_left hp.pos (by simpa only [pow_two] using hs)
  rcases primitivePrimeStep χ hp Nat.prime_two hχ hprim with ⟨_,he⟩ | ⟨h,_⟩
  · exact hne he.symm
  · exact h hpm

theorem primitiveEvenConductorFour {n : ℕ} [NeZero n]
    (χ : DirichletCharacter ℂ n) (hχ : χ^2 = 1) (hprim : χ.IsPrimitive)
    (hd : 2 ∣ n) : 4 ∣ n := by
  obtain ⟨m,rfl⟩ := hd
  letI : NeZero m := ⟨fun hm => (NeZero.ne (2*m)) (by simp [hm])⟩
  rcases primitivePrimeStep χ Nat.prime_two Nat.prime_two hχ hprim with ⟨h,_⟩ | ⟨_,h⟩
  · obtain ⟨k,rfl⟩ := h
    exact ⟨k,by omega⟩
  · norm_num at h

theorem quadraticConductorNecessary {n : ℕ} [NeZero n]
    (χ : DirichletCharacter ℂ n) (ho : orderOf χ = 2) (hp : χ.IsPrimitive) :
    3 ≤ n ∧ (2 ∣ n → 4 ∣ n) ∧ ¬ 2^4 ∣ n ∧
      ∀ p, p.Prime → p ≠ 2 → ¬ p^2 ∣ n := by
  have hχ : χ^2 = 1 := by rw [← ho]; exact pow_orderOf_eq_one χ
  have hn1 : n ≠ 1 := by
    intro he
    subst n
    have h : χ = 1 := Subsingleton.elim _ _
    rw [h,orderOf_one] at ho
    omega
  have hn2 : n ≠ 2 := by
    intro he
    have hd : 2 ∣ n := by rw [he]
    have h := primitiveEvenConductorFour χ hχ hp hd
    rw [he] at h
    norm_num at h
  refine ⟨by have := NeZero.ne n; omega,
    primitiveEvenConductorFour χ hχ hp,
    primitiveTwoFourthExcluded χ hχ hp,
    fun p hprime hne => primitiveOddSquareExcluded χ hχ hp p hprime hne⟩

theorem quadraticCostNecessary {n y : ℕ} [NeZero n]
    (χ : DirichletCharacter ℂ n) (ho : orderOf χ = 2) (hp : χ.IsPrimitive) :
    3 ≤ obstructionCost n y χ ∧ ¬ 2^4 ∣ obstructionCost n y χ ∧
      ∀ p, p.Prime → p ≠ 2 → ¬ p^2 ∣ obstructionCost n y χ := by
  obtain ⟨hn3,_,hn4,hodd⟩ := quadraticConductorNecessary χ ho hp
  have hpos : 0 < ∏ p ∈ suppressed n y χ, p :=
    Finset.prod_pos (fun p hp => (mem_suppressed_iff.mp hp).1.pos)
  have hmpos : 0 < obstructionCost n y χ :=
    Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne n)) hpos
  refine ⟨hn3.trans (Nat.le_of_dvd hmpos (dvd_mul_right _ _)),?_,?_⟩
  · intro h
    have hsq : 2^2 ∣ obstructionCost n y χ :=
      dvd_trans (Nat.pow_dvd_pow 2 (by decide : 2 ≤ 4)) h
    have hdn : 2^2 ∣ n := (squareDvdCostIff χ Nat.prime_two).mp hsq
    have hd : 2 ∣ n := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hdn
    exact hn4 ((powDvdCostIffOfDvdConductor χ Nat.prime_two hd 4).mp h)
  · intro p hprime hne h
    exact hodd p hprime hne ((squareDvdCostIff χ hprime).mp h)

theorem eligibleBitSpec (n y p : ℕ) :
    eligibleBit n y p = true ↔ p.Prime ∧ p ≤ y ∧ p.Coprime n := by
  simp only [eligibleBit,Bool.and_eq_true,primeBitSpec,decide_eq_true_eq,beq_iff_eq,
    Nat.coprime_iff_gcd_eq_one]

theorem squareRowSpec (n y b : ℕ) (c : SquareData) :
    squareRow n y b c = true ↔
    (c.root b).Coprime n ∧
    (∀ p ∈ c.word b,p.Prime ∧ p ≤ y ∧ p.Coprime n) ∧
    rawPow (c.root b) 2 n * (c.word b).prod % n = b := by
  simp only [squareRow,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,eligibleBitSpec,
    Nat.coprime_iff_gcd_eq_one]

theorem squareCheckRow {n y b : ℕ} (c : SquareData)
    (h : squareCheck n y c = true) (hb : b < n) (hc : b.Coprime n) :
    squareRow n y b c = true := by
  unfold squareCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hr := List.all_eq_true.mp h.2 b (List.mem_range.mpr hb)
  simpa only [if_pos hc] using hr

theorem wordValueOne {n y : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n)
    (hS : ∀ u ∈ smallPrimeUnits n y, χ u = 1)
    (w : List ℕ) (hw : ∀ p ∈ w,p.Prime ∧ p ≤ y ∧ p.Coprime n) :
    χ (w.prod : ZMod n) = 1 := by
  induction w with
  | nil => simp
  | cons p w ih =>
    obtain ⟨hp,hy,hc⟩ := hw p (by simp)
    have ht : ∀ q ∈ w,q.Prime ∧ q ≤ y ∧ q.Coprime n := fun q h => hw q (by simp [h])
    let u := ZMod.unitOfCoprime p hc
    have hu : (u : ZMod n) = p := ZMod.coe_unitOfCoprime _ _
    have hval := hS u ⟨p,hp,hy,hu⟩
    rw [hu] at hval
    simp only [List.prod_cons,Nat.cast_mul,map_mul,hval,ih ht,one_mul]

theorem squareCheckSound {n y : ℕ} [NeZero n] (c : SquareData)
    (h : squareCheck n y c = true) :
    ¬ ∃ χ : DirichletCharacter ℂ n, orderOf χ = 2 ∧
      ∀ u ∈ smallPrimeUnits n y, χ u = 1 := by
  rintro ⟨χ,ho,hS⟩
  have hχ : χ^2 = 1 := by rw [← ho]; exact pow_orderOf_eq_one χ
  have htriv : χ = 1 := by
    apply MulChar.ext
    intro u
    let b := (u : ZMod n).val
    have hb : b < n := ZMod.val_lt _
    have hv : (b : ZMod n) = u := ZMod.natCast_zmod_val _
    have hc : b.Coprime n := (ZMod.isUnit_iff_coprime b n).mp (by rw [hv]; exact u.isUnit)
    obtain ⟨hr,hw,he⟩ := (squareRowSpec n y b c).mp (squareCheckRow c h hb hc)
    let v := ZMod.unitOfCoprime (c.root b) hr
    have hv' : (v : ZMod n) = c.root b := ZMod.coe_unitOfCoprime _ _
    have hs : χ (v : ZMod n)^2 = 1 := by
      rw [← MulChar.pow_apply_coe,hχ,MulChar.one_apply_coe]
    have hcast := congrArg (fun k : ℕ => (k : ZMod n)) he
    rw [ZMod.natCast_mod,Nat.cast_mul,rawPowReference,certificateModPowCast,hv] at hcast
    rw [MulChar.one_apply_coe,← hcast,map_mul,map_pow,← hv',hs,wordValueOne χ hS _ hw,mul_one]
  rw [htriv,orderOf_one] at ho
  omega

theorem squareIntervalSound {B y m : ℕ} [NeZero m] {cs : ℕ → SquareData}
    (h : squareInterval B y cs = true) (hm : 3 ≤ m) (hB : m ≤ B) :
    ¬ ∃ χ : DirichletCharacter ℂ m, orderOf χ = 2 ∧
      ∀ u ∈ smallPrimeUnits m y, χ u = 1 := by
  unfold squareInterval at h
  have hr := List.all_eq_true.mp h m (List.mem_range.mpr (by omega))
  exact squareCheckSound _ (by simpa only [if_neg (not_lt.mpr hm)] using hr)

theorem squareIntervalCostExclusion {B n y : ℕ} [NeZero n] (hn : n ≤ B)
    {cs : ℕ → SquareData} (h : squareInterval B y cs = true)
    (f : ℕ) (χ : DirichletCharacter ℂ f) (hf : f ≠ 0) (hp : χ.IsPrimitive)
    (ho : orderOf χ = 2) :
    ¬ obstructionCost f y χ ∣ n := by
  intro hd
  letI : NeZero f := ⟨hf⟩
  have hm := (quadraticCostNecessary (y:=y) χ ho hp).1
  have hB := (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) hd).trans hn
  letI : NeZero (obstructionCost f y χ) := ⟨by omega⟩
  exact oddCostNoWitnessFromRank (squareIntervalSound h hm hB) f χ ho rfl

/-- Both prime-order branches now have an executable acceptance premise.
The quadratic premise is no longer an assumed analytic exclusion. -/
theorem boundedGenerationFromAllReferenceCertificates (B n y : ℕ) [NeZero n] (hn : n ≤ B)
    (fs : ℕ → Factors) (rs : ℕ → ℕ → RankData) (qs : ℕ → SquareData)
    (hodd : rawIntervalCheck B y fs rs = true)
    (hquad : squareInterval B y qs = true) :
    ¬ generationFails n y := by
  apply boundedGenerationFromRawCertificates B n y hn fs rs hodd
  exact squareIntervalCostExclusion hn hquad

#print axioms twoPowerKernel
#print axioms primitiveTwoFourthExcluded
#print axioms primitiveOddSquareExcluded
#print axioms primitiveEvenConductorFour
#print axioms quadraticConductorNecessary
#print axioms quadraticCostNecessary
#print axioms eligibleBitSpec
#print axioms squareRowSpec
#print axioms squareCheckRow
#print axioms wordValueOne
#print axioms squareCheckSound
#print axioms squareIntervalSound
#print axioms squareIntervalCostExclusion
#print axioms boundedGenerationFromAllReferenceCertificates
end FM06.Quadratic
