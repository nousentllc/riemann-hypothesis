import FM06.PrimeOrder
import W09Elementary

/-! Independent modulo-three lower bound, with no upper-bound premises. -/
namespace FM06.W09.Global
open FM06.Obstruction FM06.W09
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The lower-bound witness requires no analytic hypothesis, finite table,
or Dirichlet character enumeration. There are no primes below 2, and -1
modulo 3 is a unit distinct from the identity. -/
theorem belowTwoFails (y : ℕ) (hy : y<2) : generationFails 3 y := by
  have he : smallPrimeUnits 3 y = ∅ := by
    ext u
    simp only [smallPrimeUnits,Set.mem_setOf_eq,Set.mem_empty_iff_false]
    constructor
    · rintro ⟨p,hp,hpy,_⟩
      have := hp.two_le
      omega
    · intro h
      exact h.elim
  unfold generationFails
  rw [he,Subgroup.closure_empty]
  intro h
  let u := ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 3)
  have ht : u ∈ (⊤ : Subgroup (ZMod 3)ˣ) := Subgroup.mem_top u
  have hb : u ∈ (⊥ : Subgroup (ZMod 3)ˣ) := by rw [h]; exact ht
  have h1 : u=1 := Subgroup.mem_bot.mp hb
  have h2 := congrArg (fun a : (ZMod 3)ˣ => (a : ZMod 3)) h1
  have hval : (u:ZMod 3)=(2:ZMod 3) := ZMod.coe_unitOfCoprime _ _
  rw [hval,Units.val_one] at h2
  exact (by decide : (2:ZMod 3)≠1) h2

def WeakUniversal (c : ℝ) : Prop :=
  ∀ n : ℕ, 3≤n → ∃ y : ℕ, ¬generationFails n y ∧ (y:ℝ)≤c*(Real.log (n:ℝ))^2

theorem coefficientLower (c : ℝ) (h : WeakUniversal c) : sharpConstant≤c := by
  obtain ⟨y,hy,hc⟩ := h 3 (by decide)
  have h2 : 2≤y := by
    by_contra hn
    exact hy (belowTwoFails y (by omega))
  have h2' : (2:ℝ)≤(y:ℝ) := by exact_mod_cast h2
  unfold sharpConstant
  apply (div_le_iff₀ (sq_pos_of_pos (Real.log_pos (by norm_num : (1:ℝ)<3)))).2
  exact h2'.trans hc

#print axioms belowTwoFails
#print axioms WeakUniversal
#print axioms coefficientLower
end FM06.W09.Global
