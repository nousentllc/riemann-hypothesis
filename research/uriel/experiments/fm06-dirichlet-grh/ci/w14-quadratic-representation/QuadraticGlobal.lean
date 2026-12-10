import RepresentationSymbols
import QuadraticCRT

namespace FM06.QuadraticGlobal
open FM06.QuadraticRepresentation FM06.QuadraticPrimeStar FM06.QuadraticLocal FM06.QuadraticCRT
open FM06.SignedEnumerator FM06.QuadraticSemantics

theorem crtEvalNat {m n : ℕ} (h : m.Coprime n)
    (χ : DirichletCharacter ℂ (m*n)) (a : ℕ) :
    χ (a : ZMod (m*n)) = leftCharacter h χ (a : ZMod m) *
      rightCharacter h χ (a : ZMod n) := by
  by_cases hc : a.Coprime (m*n)
  · have hl : DirichletCharacter.changeLevel (dvd_mul_right m n) (leftCharacter h χ)
        (a : ZMod (m*n)) = leftCharacter h χ (a : ZMod m) := by
      simpa only [Int.cast_natCast] using
        DirichletCharacter.changeLevel_eq_cast_of_dvd' (leftCharacter h χ)
          (dvd_mul_right m n) (a := (a : ℤ)) hc.isCoprime
    have hr : DirichletCharacter.changeLevel (dvd_mul_left n m) (rightCharacter h χ)
        (a : ZMod (m*n)) = rightCharacter h χ (a : ZMod n) := by
      simpa only [Int.cast_natCast] using
        DirichletCharacter.changeLevel_eq_cast_of_dvd' (rightCharacter h χ)
          (dvd_mul_left n m) (a := (a : ℤ)) hc.isCoprime
    calc
      _ = (DirichletCharacter.changeLevel (dvd_mul_right m n) (leftCharacter h χ) *
          DirichletCharacter.changeLevel (dvd_mul_left n m) (rightCharacter h χ)) (a : ZMod (m*n)) :=
        congrArg (fun ψ : DirichletCharacter ℂ (m*n) => ψ (a : ZMod (m*n))) (crtFactor h χ)
      _ = _ := by rw [MulChar.mul_apply,hl,hr]
  · rw [χ.map_nonunit (fun hu => hc ((ZMod.isUnit_iff_coprime a (m*n)).mp hu))]
    by_cases hm : a.Coprime m
    · have hn : ¬ a.Coprime n := fun hn => hc (hm.mul_right hn)
      rw [(rightCharacter h χ).map_nonunit (fun hu => hn ((ZMod.isUnit_iff_coprime a n).mp hu)),mul_zero]
    · rw [(leftCharacter h χ).map_nonunit (fun hu => hm ((ZMod.isUnit_iff_coprime a m).mp hu)),zero_mul]

theorem primitiveNonprincipal {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n)
    (hp : χ.IsPrimitive) (hn : n ≠ 1) : χ ≠ 1 := by
  intro he
  exact hn ((show χ.conductor=n from hp).symm.trans
    (DirichletCharacter.eq_one_iff_conductor_eq_one.mp he))

theorem oddLocalRepresentation (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (χ : DirichletCharacter ℂ p) (hprim : χ.IsPrimitive) (ht : χ^2=1) :
    ∀ (q : ℕ) (hq : q.Prime), χ (q : ZMod p) = (primeSymbol (primeStar p) q hq : ℂ) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have he := oddPrimeQuadraticClassified p hp hp2 χ ht
    (primitiveNonprincipal χ hprim hp.ne_one)
  intro q hq
  rw [he,primeSymbolStar p q hp hp2 hq]
  change (↑(quadraticChar (ZMod p) (q : ZMod p)) : ℂ) =
    ↑(quadraticChar (ZMod p) ((q : ℤ) : ZMod p))
  rw [Int.cast_natCast]

/-- Strong induction on the odd squarefree conductor. The base is the
principal character at level one, not an excluded nontrivial character. -/
theorem oddRepresentation (k : ℕ) (hk : k%2=1) (hs : Squarefree k)
    (χ : DirichletCharacter ℂ k) (hp : χ.IsPrimitive) (ht : χ^2=1) :
    ∃ T : ℤ, T.natAbs=k ∧ (T : ZMod 4)=1 ∧
      ∀ (q : ℕ) (hq : q.Prime), χ (q : ZMod k) = (primeSymbol T q hq : ℂ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h1 : k=1
    · subst k
      refine ⟨1,by decide,by decide,?_⟩
      intro q hq
      have he : (q : ZMod 1)=1 := Subsingleton.elim _ _
      rw [he,map_one,primeSymbolOne q hq]
      norm_num
    · obtain ⟨p,hp',hd⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨m,rfl⟩ := hd
      have hp2 : p ≠ 2 := by intro he; rw [he] at hk; omega
      have hm : m%2=1 := by
        have he : (p*m)%2=(p%2)*(m%2)%2 := Nat.mul_mod _ _ _
        rw [hk] at he
        by_contra hn
        have hz : m%2=0 := by omega
        simp [hz] at he
      have hpos : 0 < m := by omega
      have hlt : m < p*m := by
        have hh := Nat.mul_le_mul_right m hp'.two_le
        omega
      obtain ⟨hc,_,hsm⟩ := Nat.squarefree_mul_iff.mp hs
      haveI : NeZero p := ⟨hp'.ne_zero⟩
      haveI : NeZero m := ⟨hpos.ne'⟩
      haveI : NeZero (p*m) := ⟨mul_ne_zero hp'.ne_zero hpos.ne'⟩
      have hlocal := localPrimitive hc χ hp
      obtain ⟨T,hmag,hfour,hrep⟩ :=
        ih m hlt hm hsm (rightCharacter hc χ) hlocal.2 (rightTorsion hc χ ht)
      refine ⟨primeStar p*T,?_,?_,?_⟩
      · rw [Int.natAbs_mul,primeStarMagnitude,hmag]
      · rw [Int.cast_mul,primeStarModFour p hp' hp2,hfour,mul_one]
      · intro q hq
        rw [crtEvalNat hc χ q,oddLocalRepresentation p hp' hp2
          (leftCharacter hc χ) hlocal.1 (leftTorsion hc χ ht) q hq,
          hrep q hq,primeSymbolMul,Int.cast_mul]

theorem twoPartOne (χ : DirichletCharacter ℂ 1) :
    ∀ (q : ℕ) (hq : q.Prime), χ (q : ZMod 1) = (primeSymbol 1 q hq : ℂ) := by
  intro q hq
  rw [show (q : ZMod 1)=1 from Subsingleton.elim _ _,map_one,primeSymbolOne q hq]
  norm_num

theorem twoPartFour (χ : DirichletCharacter ℂ 4) (hp : χ.IsPrimitive) (ht : χ^2=1) :
    ∀ (q : ℕ) (hq : q.Prime), χ (q : ZMod 4) = (primeSymbol (-4) q hq : ℂ) := by
  intro q hq
  haveI : Fact q.Prime := ⟨hq⟩
  rw [modFourClassified χ ht (primitiveNonprincipal χ hp (by decide))]
  by_cases he : q=2
  · subst q
    change ((ZMod.χ₄ (2 : ZMod 4) : ℤ) : ℂ) =
      ((ZMod.χ₈ ((-4 : ℤ) : ZMod 8) : ℤ) : ℂ)
    rw [show ZMod.χ₄ (2 : ZMod 4)=0 by decide,
      show ZMod.χ₈ ((-4 : ℤ) : ZMod 8)=0 by decide]
  · simp only [primeSymbol,if_neg he,minusFourSymbol q he,MulChar.ringHomComp_apply]
    rfl

theorem twoPartEight (χ : DirichletCharacter ℂ 8) (hp : χ.IsPrimitive) (ht : χ^2=1) :
    ∃ d : ℤ, (d=8 ∨ d= -8) ∧
      ∀ (q : ℕ) (hq : q.Prime), χ (q : ZMod 8) = (primeSymbol d q hq : ℂ) := by
  rcases modEightClassified χ ht hp with he | he
  · refine ⟨8,Or.inl rfl,?_⟩
    intro q hq
    haveI : Fact q.Prime := ⟨hq⟩
    rw [he]
    by_cases h : q=2
    · subst q
      change ((ZMod.χ₈ (2 : ZMod 8) : ℤ) : ℂ) =
        ((ZMod.χ₈ ((8 : ℤ) : ZMod 8) : ℤ) : ℂ)
      rw [show ZMod.χ₈ (2 : ZMod 8)=0 by decide,
        show ZMod.χ₈ ((8 : ℤ) : ZMod 8)=0 by decide]
    · simp only [primeSymbol,if_neg h,eightSymbol q h,MulChar.ringHomComp_apply]
      rfl
  · refine ⟨-8,Or.inr rfl,?_⟩
    intro q hq
    haveI : Fact q.Prime := ⟨hq⟩
    rw [he]
    by_cases h : q=2
    · subst q
      change ((ZMod.χ₈' (2 : ZMod 8) : ℤ) : ℂ) =
        ((ZMod.χ₈ ((-8 : ℤ) : ZMod 8) : ℤ) : ℂ)
      rw [show ZMod.χ₈' (2 : ZMod 8)=0 by decide,
        show ZMod.χ₈ ((-8 : ℤ) : ZMod 8)=0 by decide]
    · simp only [primeSymbol,if_neg h,minusEightSymbol q h,MulChar.ringHomComp_apply]
      rfl

theorem twoPartRepresentation (e : ℕ) (χ : DirichletCharacter ℂ e)
    (he : e=1 ∨ e=4 ∨ e=8) (hp : χ.IsPrimitive) (ht : χ^2=1) :
    ∃ d : ℤ, ((e=1 ∧ d=1) ∨ (e=4 ∧ d= -4) ∨
      (e=8 ∧ (d=8 ∨ d= -8))) ∧
      ∀ (q : ℕ) (hq : q.Prime), χ (q : ZMod e) = (primeSymbol d q hq : ℂ) := by
  rcases he with rfl | rfl | rfl
  · exact ⟨1,Or.inl ⟨rfl,rfl⟩,twoPartOne χ⟩
  · exact ⟨-4,Or.inr (Or.inl ⟨rfl,rfl⟩),twoPartFour χ hp ht⟩
  · obtain ⟨d,hd,hr⟩ := twoPartEight χ hp ht
    exact ⟨d,Or.inr (Or.inr ⟨rfl,hd⟩),hr⟩

theorem globalRepresentationFromShape {e k : ℕ}
    (he : e=1 ∨ e=4 ∨ e=8) (hk : k%2=1) (hs : Squarefree k)
    (hf : 3 ≤ e*k) (χ : DirichletCharacter ℂ (e*k))
    (hp : χ.IsPrimitive) (ht : χ^2=1) :
    ∃ s : Bool, fundamentalBit s (e*k)=true ∧
      ∀ (q : ℕ) (hq : q.Prime), χ (q : ZMod (e*k)) =
        (primeSymbol (signedInteger s (e*k)) q hq : ℂ) := by
  have hc2 : Nat.Coprime 2 k := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hc : e.Coprime k := by
    rcases he with rfl | rfl | rfl
    · simp
    · simpa using hc2.pow_left 2
    · simpa using hc2.pow_left 3
  haveI : NeZero e := ⟨by omega⟩
  haveI : NeZero k := ⟨by omega⟩
  haveI : NeZero (e*k) := ⟨by omega⟩
  have hl := localPrimitive hc χ hp
  obtain ⟨d,hd,hrep⟩ := twoPartRepresentation e (leftCharacter hc χ) he hl.1 (leftTorsion hc χ ht)
  obtain ⟨T,hmag,hfour,hodd⟩ := oddRepresentation k hk hs (rightCharacter hc χ) hl.2 (rightTorsion hc χ ht)
  obtain ⟨s,hbit,hsign⟩ := coreFundamental hk hs hmag hfour e d hd hf
  refine ⟨s,hbit,?_⟩
  intro q hq
  rw [crtEvalNat hc χ q,hrep q hq,hodd q hq,hsign,primeSymbolMul,Int.cast_mul]

/-- All hypotheses are exactly the previously accepted conductor restrictions
plus primitive 2-torsion. Their derivation from order two is a separate import gate. -/
theorem globalRepresentation {f : ℕ} (χ : DirichletCharacter ℂ f)
    (hp : χ.IsPrimitive) (ht : χ^2=1) (hf : 3≤f)
    (heven : 2 ∣ f → 4 ∣ f) (h16 : ¬16 ∣ f)
    (hodd : ∀ p, p.Prime → p ≠ 2 → ¬p^2 ∣ f) :
    ∃ s : Bool, fundamentalBit s f=true ∧
      ∀ (q : ℕ) (hq : q.Prime), χ (q : ZMod f) =
        (primeSymbol (signedInteger s f) q hq : ℂ) := by
  obtain ⟨e,k,he,hk,hs,rfl⟩ := conductorShape hf heven h16 hodd
  exact globalRepresentationFromShape he hk hs hf χ hp ht

#print axioms crtEvalNat
#print axioms primitiveNonprincipal
#print axioms oddLocalRepresentation
#print axioms oddRepresentation
#print axioms twoPartOne
#print axioms twoPartFour
#print axioms twoPartEight
#print axioms twoPartRepresentation
#print axioms globalRepresentationFromShape
#print axioms globalRepresentation
end FM06.QuadraticGlobal
