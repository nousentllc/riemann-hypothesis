import LocalQuadratic

namespace FM06.QuadraticCRT
open MulChar

/-- The actual CRT map, not a noncanonical identification with the character dual. -/
noncomputable def crtUnits {m n : ℕ} (h : m.Coprime n) :
    (ZMod (m*n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits

theorem crtFst {m n : ℕ} (h : m.Coprime n) (u : (ZMod (m*n))ˣ) :
    (crtUnits h u).1 = ZMod.unitsMap (dvd_mul_right m n) u := by
  apply Units.ext
  change ((ZMod.cast (u : ZMod (m*n)) : ZMod m × ZMod n).1) =
    ((ZMod.unitsMap (dvd_mul_right m n) u : (ZMod m)ˣ) : ZMod m)
  rw [Prod.fst_zmod_cast, ZMod.unitsMap_val]

theorem crtSnd {m n : ℕ} (h : m.Coprime n) (u : (ZMod (m*n))ˣ) :
    (crtUnits h u).2 = ZMod.unitsMap (dvd_mul_left n m) u := by
  apply Units.ext
  change ((ZMod.cast (u : ZMod (m*n)) : ZMod m × ZMod n).2) =
    ((ZMod.unitsMap (dvd_mul_left n m) u : (ZMod n)ˣ) : ZMod n)
  rw [Prod.snd_zmod_cast, ZMod.unitsMap_val]

noncomputable def leftCharacter {m n : ℕ} (h : m.Coprime n)
    (χ : DirichletCharacter ℂ (m*n)) : DirichletCharacter ℂ m :=
  MulChar.ofUnitHom
    { toFun := fun u => χ.toUnitHom ((crtUnits h).symm (u,1))
      map_one' := by change χ.toUnitHom ((crtUnits h).symm (1 : (ZMod m)ˣ × (ZMod n)ˣ)) = 1; simp
      map_mul' := by
        intro u v
        rw [← map_mul, ← map_mul]
        simp }

noncomputable def rightCharacter {m n : ℕ} (h : m.Coprime n)
    (χ : DirichletCharacter ℂ (m*n)) : DirichletCharacter ℂ n :=
  MulChar.ofUnitHom
    { toFun := fun v => χ.toUnitHom ((crtUnits h).symm (1,v))
      map_one' := by change χ.toUnitHom ((crtUnits h).symm (1 : (ZMod m)ˣ × (ZMod n)ˣ)) = 1; simp
      map_mul' := by
        intro u v
        rw [← map_mul, ← map_mul]
        simp }

theorem leftEval {m n : ℕ} (h : m.Coprime n) (χ : DirichletCharacter ℂ (m*n))
    (u : (ZMod m)ˣ) :
    leftCharacter h χ (u : ZMod m) =
      χ ((crtUnits h).symm (u,1) : (ZMod (m*n))ˣ) := by
  unfold leftCharacter
  rw [MulChar.ofUnitHom_coe]
  rfl

theorem rightEval {m n : ℕ} (h : m.Coprime n) (χ : DirichletCharacter ℂ (m*n))
    (u : (ZMod n)ˣ) :
    rightCharacter h χ (u : ZMod n) =
      χ ((crtUnits h).symm (1,u) : (ZMod (m*n))ˣ) := by
  unfold rightCharacter
  rw [MulChar.ofUnitHom_coe]
  rfl

theorem crtEval {m n : ℕ} (h : m.Coprime n) (χ : DirichletCharacter ℂ (m*n))
    (u : (ZMod (m*n))ˣ) :
    χ (u : ZMod (m*n)) =
      leftCharacter h χ ((crtUnits h u).1 : (ZMod m)ˣ) *
      rightCharacter h χ ((crtUnits h u).2 : (ZMod n)ˣ) := by
  have hu : (crtUnits h).symm ((crtUnits h u).1,1) *
      (crtUnits h).symm (1,(crtUnits h u).2) = u := by
    apply (crtUnits h).injective
    rw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    simp
  rw [leftEval,rightEval,← map_mul,← Units.val_mul,hu]

/-- Equality as Dirichlet characters; all nonunit values agree by MulChar.ext. -/
theorem crtFactor {m n : ℕ} (h : m.Coprime n) (χ : DirichletCharacter ℂ (m*n)) :
    χ = DirichletCharacter.changeLevel (dvd_mul_right m n) (leftCharacter h χ) *
      DirichletCharacter.changeLevel (dvd_mul_left n m) (rightCharacter h χ) := by
  apply MulChar.ext
  intro u
  rw [MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd,
    DirichletCharacter.changeLevel_eq_cast_of_dvd]
  have he := crtEval h χ u
  rw [crtFst,crtSnd,ZMod.unitsMap_val,ZMod.unitsMap_val] at he
  exact he

theorem leftTorsion {m n l : ℕ} (h : m.Coprime n) (χ : DirichletCharacter ℂ (m*n))
    (ht : χ^l = 1) : (leftCharacter h χ)^l = 1 := by
  apply MulChar.ext
  intro u
  rw [MulChar.pow_apply_coe,leftEval,← MulChar.pow_apply_coe,ht]
  simp only [MulChar.one_apply_coe]

theorem rightTorsion {m n l : ℕ} (h : m.Coprime n) (χ : DirichletCharacter ℂ (m*n))
    (ht : χ^l = 1) : (rightCharacter h χ)^l = 1 := by
  apply MulChar.ext
  intro u
  rw [MulChar.pow_apply_coe,rightEval,← MulChar.pow_apply_coe,ht]
  simp only [MulChar.one_apply_coe]

/-- A primitive character has primitive restrictions to both coprime CRT factors.
    This is a forward theorem, sufficient for a future exclusion argument. -/
theorem localPrimitive {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (χ : DirichletCharacter ℂ (m*n))
    (hp : χ.IsPrimitive) :
    (leftCharacter h χ).IsPrimitive ∧ (rightCharacter h χ).IsPrimitive := by
  let α := leftCharacter h χ
  let β := rightCharacter h χ
  have hfac : χ = DirichletCharacter.changeLevel (dvd_mul_right m n) α *
      DirichletCharacter.changeLevel (dvd_mul_left n m) β := crtFactor h χ
  have hd := DirichletCharacter.conductor_mul_dvd_lcm_conductor
    (DirichletCharacter.changeLevel (dvd_mul_right m n) α)
    (DirichletCharacter.changeLevel (dvd_mul_left n m) β)
  rw [← hfac, DirichletCharacter.conductor_changeLevel,
    DirichletCharacter.conductor_changeLevel, show χ.conductor = m*n from hp] at hd
  have hl : α.conductor.lcm β.conductor ∣ α.conductor * β.conductor :=
    Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
  have hprod := dvd_trans hd hl
  have hm := α.conductor_dvd_level
  have hn := β.conductor_dvd_level
  have hleft : m*n ∣ α.conductor*n := dvd_trans hprod (mul_dvd_mul (dvd_refl _) hn)
  have hright : m*n ∣ m*β.conductor := dvd_trans hprod (mul_dvd_mul hm (dvd_refl _))
  exact ⟨Nat.dvd_antisymm hm (Nat.dvd_of_mul_dvd_mul_right
    (Nat.pos_of_ne_zero (NeZero.ne n)) hleft),
    Nat.dvd_antisymm hn (Nat.dvd_of_mul_dvd_mul_left
    (Nat.pos_of_ne_zero (NeZero.ne m)) hright)⟩

theorem primitiveQuadraticFactors {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (χ : DirichletCharacter ℂ (m*n))
    (hp : χ.IsPrimitive) (ht : χ^2 = 1) :
    ∃ α : DirichletCharacter ℂ m, ∃ β : DirichletCharacter ℂ n,
      α.IsPrimitive ∧ β.IsPrimitive ∧ α^2 = 1 ∧ β^2 = 1 ∧
      χ = DirichletCharacter.changeLevel (dvd_mul_right m n) α *
        DirichletCharacter.changeLevel (dvd_mul_left n m) β := by
  exact ⟨leftCharacter h χ,rightCharacter h χ,(localPrimitive h χ hp).1,
    (localPrimitive h χ hp).2,leftTorsion h χ ht,rightTorsion h χ ht,crtFactor h χ⟩

#print axioms crtUnits
#print axioms crtFst
#print axioms crtSnd
#print axioms leftCharacter
#print axioms rightCharacter
#print axioms leftEval
#print axioms rightEval
#print axioms crtEval
#print axioms crtFactor
#print axioms leftTorsion
#print axioms rightTorsion
#print axioms localPrimitive
#print axioms primitiveQuadraticFactors
end FM06.QuadraticCRT
