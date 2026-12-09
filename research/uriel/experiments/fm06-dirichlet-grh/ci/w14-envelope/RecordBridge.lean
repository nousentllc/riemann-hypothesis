import RecordArithmetic
import RawBridge

namespace FM06.Envelope
open FM06.Raw FM06.Obstruction

theorem eligibleSpec (n y p : ℕ) :
    eligible n y p = true ↔ p.Prime ∧ p ≤ y ∧ p.Coprime n := by
  simp only [eligible,Bool.and_eq_true,primeBitSpec,decide_eq_true_eq,beq_iff_eq,
    Nat.coprime_iff_gcd_eq_one]

theorem validUnitSpec (n b : ℕ) :
    validUnit n b = true ↔ b < n ∧ b.Coprime n := by
  simp only [validUnit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    Nat.coprime_iff_gcd_eq_one]

theorem generationMonotone {n a b : ℕ} (hab : a ≤ b)
    (h : ¬ generationFails n a) : ¬ generationFails n b := by
  have ha : Subgroup.closure (smallPrimeUnits n a) = ⊤ := by
    by_contra hn
    exact h hn
  have hle : smallPrimeUnits n a ⊆ smallPrimeUnits n b := by
    rintro u ⟨p,hp,hy,hu⟩
    exact ⟨p,hp,hy.trans hab,hu⟩
  intro hb
  apply hb
  apply top_unique
  rw [← ha]
  exact Subgroup.closure_mono hle

theorem wordTrivial {n y : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n)
    (hχ : ∀ p : ℕ,p.Prime → p ≤ y → p.Coprime n → χ (p : ZMod n) = 1)
    (w : List ℕ) (hw : ∀ p ∈ w,p.Prime ∧ p ≤ y ∧ p.Coprime n) :
    χ (w.prod : ZMod n) = 1 := by
  induction w with
  | nil => simp
  | cons p w ih =>
    obtain ⟨hp,hy,hc⟩ := hw p (by simp)
    have ht : ∀ q ∈ w,q.Prime ∧ q ≤ y ∧ q.Coprime n := fun q h => hw q (by simp [h])
    simp only [List.prod_cons,Nat.cast_mul,map_mul,hχ p hp hy hc,ih ht,one_mul]

theorem upperCheckSound {n y : ℕ} [NeZero n] (w : ℕ → List ℕ)
    (h : upperCheck n y w = true) : ¬ generationFails n y := by
  intro hf
  obtain ⟨l,χ,hl,ho,hχ⟩ := (fails_iff_primeOrder n y).mp hf
  unfold upperCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have h' := h.2
  have he : χ = 1 := by
    apply MulChar.ext
    intro u
    let b := (u : ZMod n).val
    have hb : b < n := ZMod.val_lt _
    have hv : (b : ZMod n) = u := ZMod.natCast_zmod_val _
    have hc : b.Coprime n := (ZMod.isUnit_iff_coprime b n).mp (by rw [hv]; exact u.isUnit)
    have hr := List.all_eq_true.mp h' b (List.mem_range.mpr hb)
    have hrow : (w b).all (eligible n y) = true ∧ (w b).prod % n = b := by
      simpa only [if_pos hc,Bool.and_eq_true,beq_iff_eq] using hr
    have hword : ∀ p ∈ w b,p.Prime ∧ p ≤ y ∧ p.Coprime n :=
      fun p hp => (eligibleSpec n y p).mp (List.all_eq_true.mp hrow.1 p hp)
    have hcast := congrArg (fun a : ℕ => (a : ZMod n)) hrow.2
    rw [ZMod.natCast_mod,hv] at hcast
    rw [MulChar.one_apply_coe,← hcast]
    exact wordTrivial χ hχ _ hword
  rw [he,orderOf_one] at ho
  exact hl.ne_one ho.symm

theorem containsSpec {α : Type*} [BEq α] [LawfulBEq α] (xs : List α) (a : α) :
    xs.contains a = true ↔ a ∈ xs := by simp

theorem notContainsSpec {α : Type*} [BEq α] [LawfulBEq α] (xs : List α) (a : α) :
    (!xs.contains a) = true ↔ a ∉ xs := by
  simp [containsSpec]

theorem guardContainsSpec (n y p : ℕ) (ks : List ℕ) :
    (if eligible n y p then ks.contains (p%n) else true) = true ↔
      (eligible n y p = true → p%n ∈ ks) := by
  cases h : eligible n y p <;> simp [h,containsSpec]

theorem lowerCheckSpec (n y : ℕ) (c : LowerData) :
    lowerCheck n y c = true ↔ 3 ≤ n ∧ 1 ∈ c.keys ∧
      (∀ a ∈ c.keys, (a < n ∧ a.Coprime n) ∧ c.inverse a ∈ c.keys ∧
        a*c.inverse a % n = 1 ∧ ∀ b ∈ c.keys, a*b % n ∈ c.keys) ∧
      (∀ p < y+1, eligible n y p = true → p%n ∈ c.keys) ∧
      (c.outsider < n ∧ c.outsider.Coprime n) ∧ c.outsider ∉ c.keys := by
  simp only [lowerCheck,lowerRows,Bool.and_eq_true,decide_eq_true_eq,
    notContainsSpec,containsSpec,List.all_eq_true,List.mem_range,validUnitSpec,
    beq_iff_eq,guardContainsSpec]

theorem lowerCheckSound {n y : ℕ} [NeZero n] (c : LowerData)
    (h : lowerCheck n y c = true) : generationFails n y := by
  obtain ⟨hn,h1,hr,hp,ho,hnm⟩ := (lowerCheckSpec n y c).mp h
  let H : Subgroup (ZMod n)ˣ :=
    { carrier := {u | (u : ZMod n).val ∈ c.keys}
      one_mem' := by
        change (↑(1 : (ZMod n)ˣ) : ZMod n).val ∈ c.keys
        rw [Units.val_one,ZMod.val_one'' (by omega : n ≠ 1)]
        exact h1
      mul_mem' := by
        intro u v hu hv
        change (u : ZMod n).val ∈ c.keys at hu
        change (v : ZMod n).val ∈ c.keys at hv
        change (↑(u*v) : ZMod n).val ∈ c.keys
        rw [Units.val_mul,ZMod.val_mul]
        exact (hr _ hu).2.2.2 _ hv
      inv_mem' := by
        intro u hu
        change (u : ZMod n).val ∈ c.keys at hu
        let a := (u : ZMod n).val
        have ha : a ∈ c.keys := hu
        have hav := (hr a ha).2
        have hc := (hr (c.inverse a) hav.1).1
        let v := ZMod.unitOfCoprime (c.inverse a) hc.2
        have hv : (v : ZMod n) = c.inverse a := ZMod.coe_unitOfCoprime _ _
        have hprod : u*v = 1 := by
          apply Units.ext
          rw [Units.val_mul,Units.val_one,hv]
          have he := congrArg (fun z : ℕ => (z : ZMod n)) hav.2.1
          rw [ZMod.natCast_mod,Nat.cast_mul,ZMod.natCast_zmod_val,Nat.cast_one] at he
          exact he
        have he : v = u⁻¹ := by
          apply mul_left_cancel (a:=u)
          rw [hprod,mul_inv_cancel]
        change (↑(u⁻¹) : ZMod n).val ∈ c.keys
        rw [← he,hv,ZMod.val_natCast_of_lt hc.1]
        exact hav.1 }
  have hle : Subgroup.closure (smallPrimeUnits n y) ≤ H := by
    apply (Subgroup.closure_le (K:=H)).mpr
    rintro u ⟨p,hprime,hy,hu⟩
    have hc : p.Coprime n := (ZMod.isUnit_iff_coprime p n).mp (by rw [← hu]; exact u.isUnit)
    change (u : ZMod n).val ∈ c.keys
    rw [hu,ZMod.val_natCast]
    exact hp p (by omega) ((eligibleSpec n y p).mpr ⟨hprime,hy,hc⟩)
  intro ht
  let v := ZMod.unitOfCoprime c.outsider ho.2
  have hv : v ∈ H := hle (by rw [ht]; trivial)
  change (v : ZMod n).val ∈ c.keys at hv
  rw [ZMod.coe_unitOfCoprime,ZMod.val_natCast_of_lt ho.1] at hv
  exact hnm hv

/-- Integer cutoff characterization; no analytic or computational
    assumption of existence for arbitrary moduli is needed. -/
def leastCutoff (n y : ℕ) : Prop :=
  ¬ generationFails n y ∧ ∀ t, t < y → generationFails n t

def strictRecord (n : ℕ) : Prop :=
  3 ≤ n ∧ ∃ y, 0 < y ∧ leastCutoff n y ∧
    ∀ m, 3 ≤ m → m < n → ¬ generationFails m (y-1)

theorem leastCutoffFromEndpoints {n y : ℕ} (hy : 0 < y)
    (hU : ¬ generationFails n y) (hL : generationFails n (y-1)) :
    leastCutoff n y := by
  refine ⟨hU,?_⟩
  intro t ht htop
  have hgen : ¬ generationFails n t := fun hfail => hfail htop
  exact generationMonotone (by omega : t ≤ y-1) hgen hL

theorem recordEnvelopeCorrect (B : ℕ) (R : List (ℕ × ℕ))
    (hcover : ∀ m, 3 ≤ m → m ≤ B →
      ∃ r ∈ R, r.1 ≤ m ∧ ¬ generationFails m r.2)
    (hends : ∀ r ∈ R, 3 ≤ r.1 ∧ r.1 ≤ B ∧ 0 < r.2 ∧
      ¬ generationFails r.1 r.2 ∧ generationFails r.1 (r.2-1))
    (hstrict : ∀ r ∈ R, ∀ s ∈ R, s.1 < r.1 → s.2 < r.2) :
    (∀ n, n ≤ B → (strictRecord n ↔ ∃ y, (n,y) ∈ R)) ∧
      (∀ r ∈ R, leastCutoff r.1 r.2) := by
  refine ⟨?_,?_⟩
  · intro n hn
    constructor
    · rintro ⟨hn3,z,hz,hmin,hprev⟩
      obtain ⟨r,hr,hle,hu⟩ := hcover n hn3 hn
      by_cases he : r.1 = n
      · rcases r with ⟨a,b⟩
        change a = n at he
        subst a
        exact ⟨b,hr⟩
      · obtain ⟨hr3,_,hy,_,hl⟩ := hends r hr
        have hzle : z ≤ r.2 := by
          by_contra! hgt
          exact hu (hmin.2 _ hgt)
        exact False.elim (generationMonotone (by omega : z-1 ≤ r.2-1)
          (hprev r.1 hr3 (by omega)) hl)
    · rintro ⟨y,hy⟩
      obtain ⟨hn3,_,hypos,hu,hl⟩ := hends (n,y) hy
      refine ⟨hn3,y,hypos,leastCutoffFromEndpoints hypos hu hl,?_⟩
      intro m hm hmn
      obtain ⟨s,hs,hsm,hU⟩ := hcover m hm (by omega)
      have hsy := hstrict (n,y) hy s hs (by omega)
      exact generationMonotone (by omega) hU
  · intro r hr
    obtain ⟨_,_,hy,hu,hl⟩ := hends r hr
    exact leastCutoffFromEndpoints hy hu hl

theorem envelopeCheckSound (B : ℕ) (R : List (ℕ × ℕ))
    (assign : ℕ → ℕ × ℕ) (words : ℕ → ℕ → List ℕ)
    (lower : ℕ → LowerData) (h : envelopeCheck B R assign words lower = true) :
    (∀ n, n ≤ B → (strictRecord n ↔ ∃ y,(n,y) ∈ R)) ∧
      (∀ r ∈ R, leastCutoff r.1 r.2) := by
  unfold envelopeCheck at h
  simp only [Bool.and_eq_true] at h
  have hh := h
  have hc : ∀ m,3 ≤ m → m ≤ B →
      ∃ r ∈ R,r.1 ≤ m ∧ ¬ generationFails m r.2 := by
    intro m hm hB
    have hx := List.all_eq_true.mp hh.1 m (List.mem_range.mpr (by omega))
    have hr : assign m ∈ R ∧ (assign m).1 ≤ m ∧
        upperCheck m (assign m).2 (words m) = true := by
      simpa only [if_neg (not_lt.mpr hm),Bool.and_eq_true,containsSpec,decide_eq_true_eq] using hx
    letI : NeZero m := ⟨by omega⟩
    exact ⟨assign m,hr.1,hr.2.1,upperCheckSound _ hr.2.2⟩
  have he (r : ℕ × ℕ) (hr : r ∈ R) :
      3 ≤ r.1 ∧ r.1 ≤ B ∧ 0 < r.2 ∧
        upperCheck r.1 r.2 (words r.1) = true ∧
        lowerCheck r.1 (r.2-1) (lower r.1) = true ∧
        (R.all (fun s => if s.1 < r.1 then decide (s.2 < r.2) else true)) = true := by
    have hx := List.all_eq_true.mp hh.2 r hr
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using hx
  apply recordEnvelopeCorrect B R hc
  · intro r hr
    obtain ⟨hm,hB,hy,hU,hL,_⟩ := he r hr
    letI : NeZero r.1 := ⟨by omega⟩
    exact ⟨hm,hB,hy,upperCheckSound _ hU,lowerCheckSound _ hL⟩
  · intro r hr s hs hsr
    have hx := List.all_eq_true.mp (he r hr).2.2.2.2.2 s hs
    simpa only [if_pos hsr,decide_eq_true_eq] using hx

#print axioms eligibleSpec
#print axioms validUnitSpec
#print axioms generationMonotone
#print axioms wordTrivial
#print axioms upperCheckSound
#print axioms containsSpec
#print axioms notContainsSpec
#print axioms guardContainsSpec
#print axioms lowerCheckSpec
#print axioms lowerCheckSound
#print axioms leastCutoff
#print axioms strictRecord
#print axioms leastCutoffFromEndpoints
#print axioms recordEnvelopeCorrect
#print axioms envelopeCheckSound
end FM06.Envelope
