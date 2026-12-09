import QuadraticSemantics
import QuadraticPrimeStar

namespace FM06.QuadraticRepresentation
open FM06.QuadraticSemantics FM06.QuadraticPrimeStar FM06.SignedEnumerator FM06.Wheel

/-- Only prime denominators are required for the obstruction cost. -/
def primeSymbol (D : ℤ) (q : ℕ) (hq : q.Prime) : ℤ :=
  if q = 2 then ZMod.χ₈ (D : ZMod 8) else
    letI : Fact q.Prime := ⟨hq⟩
    legendreSym q D

theorem primeSymbolOne (q : ℕ) (hq : q.Prime) :
    primeSymbol 1 q hq = 1 := by
  haveI : Fact q.Prime := ⟨hq⟩
  by_cases h : q = 2
  · simp [primeSymbol,h]
  · simp [primeSymbol,h,legendreSym.at_one]

theorem primeSymbolMul (D E : ℤ) (q : ℕ) (hq : q.Prime) :
    primeSymbol (D*E) q hq = primeSymbol D q hq * primeSymbol E q hq := by
  haveI : Fact q.Prime := ⟨hq⟩
  by_cases h : q = 2
  · simp [primeSymbol,h,Int.cast_mul,map_mul]
  · simp [primeSymbol,h,legendreSym.mul]

theorem primeSymbolStar (p q : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) :
    primeSymbol (primeStar p) q hq =
      letI : Fact p.Prime := ⟨hp⟩
      legendreSym p q := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact q.Prime := ⟨hq⟩
  by_cases he : q = 2
  · subst q
    simpa [primeSymbol] using primeStarTwo p hp2
  · simpa [primeSymbol,he] using primeStarOdd p q hp2 he

theorem primeStarMagnitude (p : ℕ) : (primeStar p).natAbs = p := by
  simp [primeStar, Int.natAbs_mul, Int.natAbs_pow]

theorem primeStarModFour (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (primeStar p : ZMod 4) = 1 := by
  have hodd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr hp2
  have hc : (p : ZMod 4) = ((p%4 : ℕ) : ZMod 4) := by
    rw [ZMod.natCast_mod]
  have he : p/2 = (p/2)%2 + 2*((p/2)/2) :=
    (Nat.mod_add_div (p/2) 2).symm
  have hpow : (-1 : ZMod 4) ^ (p/2) = (-1 : ZMod 4)^((p/2)%2) := by
    calc
      _ = (-1 : ZMod 4)^((p/2)%2 + 2*((p/2)/2)) :=
        congrArg (fun n : ℕ => (-1 : ZMod 4)^n) he
      _ = _ := by rw [pow_add,pow_mul]; norm_num
  simp only [primeStar,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast]
  rw [hpow,hc]
  have hcases : p%4=1 ∨ p%4=3 := by omega
  rcases hcases with h | h
  · have hh : (p/2)%2=0 := by omega
    rw [h,hh]; decide
  · have hh : (p/2)%2=1 := by omega
    rw [h,hh]; decide

theorem signBitSymbol (s : Bool) (a q : ℕ) (hq : q.Prime) :
    negativeBit s a q = true ↔ primeSymbol (signedInteger s a) q hq = -1 := by
  haveI : Fact q.Prime := ⟨hq⟩
  by_cases he : q = 2
  · subst q
    simpa [primeSymbol] using twoBitSpec s a
  · simpa [primeSymbol,he] using oddBitSpec s a q he

theorem signedIntegerMagnitude (D : ℤ) :
    ∃ s : Bool, signedInteger s D.natAbs = D := by
  cases D with
  | ofNat a => exact ⟨false,rfl⟩
  | negSucc a => exact ⟨true,by simp [signedInteger]⟩

theorem signedScale (s : Bool) (a k : ℕ) :
    signedInteger s (k*a) = (k : ℤ)*signedInteger s a := by
  cases s <;> simp [signedInteger,Nat.cast_mul,mul_neg]

theorem signedFlip (s : Bool) (a : ℕ) :
    signedInteger (!s) a = -signedInteger s a := by
  cases s <;> simp [signedInteger]

theorem residueOfCast {s : Bool} {a p r : ℕ} [NeZero p] (hr : r < p)
    (h : (signedInteger s a : ZMod p) = (r : ZMod p)) :
    signedResidue s a p = r := by
  have hlt := signedResidueLt s a p (Nat.pos_of_ne_zero (NeZero.ne p))
  have hc := (signedResidueCast s a p).trans h
  have hv := congrArg ZMod.val hc
  simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt hlt,Nat.mod_eq_of_lt hr] using hv

/-- Arithmetic conductor restrictions imply the usual odd squarefree core. -/
theorem conductorShape {f : ℕ} (hf : 3 ≤ f)
    (heven : 2 ∣ f → 4 ∣ f) (h16 : ¬ 16 ∣ f)
    (hodd : ∀ p, p.Prime → p ≠ 2 → ¬ p^2 ∣ f) :
    ∃ e k : ℕ, (e=1 ∨ e=4 ∨ e=8) ∧ k%2=1 ∧ Squarefree k ∧ f=e*k := by
  have core (e k : ℕ) (h : f=e*k) (hk : k%2=1) : Squarefree k := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    by_cases h2 : p=2
    · subst p
      have hh : 2 ∣ k := dvd_trans (dvd_mul_right 2 2) hd
      omega
    · exact hodd p hp h2 (dvd_trans (by simpa only [pow_two] using hd)
        (show k ∣ f from h ▸ dvd_mul_left k e))
  by_cases h2 : 2 ∣ f
  · by_cases h8 : 8 ∣ f
    · obtain ⟨k,hk⟩ := h8
      have ho : k%2=1 := by
        by_contra hn
        have hkd : 2 ∣ k := by omega
        obtain ⟨j,hj⟩ := hkd
        exact h16 ⟨j,by rw [hk,hj]; omega⟩
      exact ⟨8,k,Or.inr (Or.inr rfl),ho,core 8 k hk ho,hk⟩
    · obtain ⟨k,hk⟩ := heven h2
      have ho : k%2=1 := by
        by_contra hn
        have hkd : 2 ∣ k := by omega
        obtain ⟨j,hj⟩ := hkd
        exact h8 ⟨j,by rw [hk,hj]; omega⟩
      exact ⟨4,k,Or.inr (Or.inl rfl),ho,core 4 k hk ho,hk⟩
  · have ho : f%2=1 := by omega
    exact ⟨1,f,Or.inl rfl,ho,core 1 f (by simp) ho,by simp⟩

/-- Convert the constructed odd signed core and two-primary factor into
the exact accepted reference fundamental bit, retaining the signed value. -/
theorem coreFundamental {k : ℕ} {T : ℤ} (hk : k%2=1) (hs : Squarefree k)
    (hT : T.natAbs=k) (h4 : (T : ZMod 4)=1)
    (e : ℕ) (d : ℤ) (hd : (e=1 ∧ d=1) ∨ (e=4 ∧ d= -4) ∨
      (e=8 ∧ (d=8 ∨ d= -8))) (hf : 3 ≤ e*k) :
    ∃ s : Bool, fundamentalBit s (e*k)=true ∧ signedInteger s (e*k)=d*T := by
  obtain ⟨s,hsign⟩ := signedIntegerMagnitude T
  rw [hT] at hsign
  rcases hd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,hd⟩
  · refine ⟨s, (fundamentalBitSpec _ _).mpr ?_, ?_⟩
    · simp only [one_mul] at hf ⊢
      exact ⟨hf,Or.inl ⟨hk,hs,residueOfCast (by decide : 1<4)
        (by rw [hsign]; exact h4)⟩⟩
    · simpa using hsign
  · have hres : signedResidue (!s) k 4 = 3 :=
      residueOfCast (by decide : 3<4) (by
        rw [signedFlip,hsign,Int.cast_neg,h4]; decide)
    refine ⟨!s,(fundamentalBitSpec _ _).mpr ?_,?_⟩
    · refine ⟨hf,Or.inr ⟨by omega,?_,?_⟩⟩
      · have h : 4*k/4=k := by omega
        rwa [h]
      · have h : 4*k/4=k := by omega
        rw [h]; exact Or.inr hres
    · rw [signedScale,signedFlip,hsign]; ring
  · have hcop : Nat.Coprime 2 k := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hs2 : Squarefree (2*k) := (Nat.squarefree_mul hcop).mpr ⟨Nat.prime_two.squarefree,hs⟩
    have hdiv : 8*k/4=2*k := by omega
    rcases hd with rfl | rfl
    · have hr : signedResidue s (2*k) 4=2 :=
        residueOfCast (by decide : 2<4) (by
          rw [signedScale,hsign,Int.cast_mul,h4]; norm_num)
      refine ⟨s,(fundamentalBitSpec _ _).mpr ⟨hf,Or.inr ⟨by omega,?_,?_⟩⟩,?_⟩
      · rwa [hdiv]
      · rw [hdiv]; exact Or.inl hr
      · rw [signedScale,hsign]; norm_num
    · have hr : signedResidue (!s) (2*k) 4=2 :=
        residueOfCast (by decide : 2<4) (by
          rw [signedScale,signedFlip,hsign,Int.cast_mul,Int.cast_neg,h4]; decide)
      refine ⟨!s,(fundamentalBitSpec _ _).mpr ⟨hf,Or.inr ⟨by omega,?_,?_⟩⟩,?_⟩
      · rwa [hdiv]
      · rw [hdiv]; exact Or.inl hr
      · rw [signedScale,signedFlip,hsign]; ring

#print axioms primeSymbol
#print axioms primeSymbolOne
#print axioms primeSymbolMul
#print axioms primeSymbolStar
#print axioms primeStarMagnitude
#print axioms primeStarModFour
#print axioms signBitSymbol
#print axioms signedIntegerMagnitude
#print axioms signedScale
#print axioms signedFlip
#print axioms residueOfCast
#print axioms conductorShape
#print axioms coreFundamental
end FM06.QuadraticRepresentation
