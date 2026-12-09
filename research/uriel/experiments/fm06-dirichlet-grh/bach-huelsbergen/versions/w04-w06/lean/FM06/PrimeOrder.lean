import Mathlib

/-!
Source-level proof candidate. Toolchain: Lean 4.35.0, Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679. NOT YET ELABORATED OR KERNEL-CHECKED.
The finite duality result is upstream (Michael Stoll's Mathlib development).
This file specializes it and reduces a nonidentity annihilator to prime order.
-/

namespace FM06.Obstruction

/-- Every proper subgroup of the unit group has an annihilating complex
Dirichlet character of prime order. No GRH premise is involved. -/
theorem primeOrder_annihilator_iff (n : ℕ) [NeZero n]
    (H : Subgroup (ZMod n)ˣ) :
    H ≠ ⊤ ↔ ∃ (ℓ : ℕ) (χ : DirichletCharacter ℂ n),
      ℓ.Prime ∧ orderOf χ = ℓ ∧ ∀ u ∈ H, χ u = 1 := by
  classical
  constructor
  · intro hH
    let d := MulChar.subgroupOrderIsoSubgroupMulChar (ZMod n) ℂ
    let A : Subgroup (DirichletCharacter ℂ n) := (d H).ofDual
    have htop : (d (⊤ : Subgroup (ZMod n)ˣ)).ofDual = ⊥ := by
      change d (⊤ : Subgroup (ZMod n)ˣ) =
        (⊤ : (Subgroup (DirichletCharacter ℂ n))ᵒᵈ)
      exact d.map_top
    have hA : A ≠ ⊥ := by
      intro ha
      apply hH
      apply d.injective
      change A = (d (⊤ : Subgroup (ZMod n)ˣ)).ofDual
      exact ha.trans htop.symm
    have hex : ∃ ψ : DirichletCharacter ℂ n, ψ ∈ A ∧ ψ ≠ 1 := by
      by_contra hn
      apply hA
      apply le_antisymm _ bot_le
      intro ψ hψ
      apply Subgroup.mem_bot.mpr
      by_contra hne
      exact hn ⟨ψ, hψ, hne⟩
    obtain ⟨ψ, hψA, hψne⟩ := hex
    obtain ⟨ℓ, hℓ, hd⟩ := Nat.exists_prime_and_dvd
      (fun h : orderOf ψ = 1 => hψne (orderOf_eq_one_iff.mp h))
    let χ := ψ ^ (orderOf ψ / ℓ)
    have ho : orderOf χ = ℓ :=
      orderOf_pow_orderOf_div (MulChar.orderOf_pos ψ).ne' hd
    have hχA : χ ∈ A := A.pow_mem hψA _
    refine ⟨ℓ, χ, hℓ, ho, ?_⟩
    change χ ∈ (MulChar.subgroupOrderIsoSubgroupMulChar (ZMod n) ℂ H).ofDual at hχA
    exact MulChar.mem_subgroupOrderIsoSubgroupMulChar_iff.mp hχA
  · rintro ⟨ℓ, χ, hℓ, ho, hχ⟩ htop
    have hone : χ = 1 := by
      apply MulChar.ext
      intro u
      rw [MulChar.one_apply_coe]
      exact hχ u (by simpa [htop])
    exact hℓ.ne_one (ho.symm.trans (orderOf_eq_one_iff.mpr hone))

/-- The generators are *eligible* primes represented as units, not all integers. -/
def smallPrimeUnits (n y : ℕ) : Set (ZMod n)ˣ :=
  {u | ∃ p : ℕ, p.Prime ∧ p ≤ y ∧ (u : ZMod n) = (p : ZMod n)}

/-- Failure of generation by eligible primes at cutoff y; equivalent to G(n)>y
for n≥3 with the conventional definition of G. -/
def generationFails (n y : ℕ) : Prop :=
  Subgroup.closure (smallPrimeUnits n y) ≠ ⊤

/-- Equivalent prime-order witness criterion with the precise coprimality guard. -/
theorem fails_iff_primeOrder (n y : ℕ) [NeZero n] :
    generationFails n y ↔
      ∃ (ℓ : ℕ) (χ : DirichletCharacter ℂ n),
        ℓ.Prime ∧ orderOf χ = ℓ ∧
        ∀ p : ℕ, p.Prime → p ≤ y → p.Coprime n → χ (p : ZMod n) = 1 := by
  classical
  rw [generationFails, primeOrder_annihilator_iff]
  constructor
  · rintro ⟨ℓ, χ, hℓ, ho, hχ⟩
    refine ⟨ℓ, χ, hℓ, ho, ?_⟩
    intro p hp hy hc
    have hu : IsUnit (p : ZMod n) := (ZMod.isUnit_iff_coprime p n).mpr hc
    have hm : hu.unit ∈ Subgroup.closure (smallPrimeUnits n y) :=
      Subgroup.subset_closure ⟨p, hp, hy, hu.unit_spec⟩
    simpa only [hu.unit_spec] using hχ hu.unit hm
  · rintro ⟨ℓ, χ, hℓ, ho, hχ⟩
    refine ⟨ℓ, χ, hℓ, ho, ?_⟩
    have hle : Subgroup.closure (smallPrimeUnits n y) ≤ χ.toUnitHom.ker := by
      apply Subgroup.closure_le.mpr
      rintro u ⟨p, hp, hy, he⟩
      have hu : IsUnit (p : ZMod n) := by rw [← he]; exact u.isUnit
      apply MonoidHom.mem_ker.mpr
      apply Units.ext
      rw [MulChar.coe_toUnitHom, Units.val_one, he]
      exact hχ p hp hy ((ZMod.isUnit_iff_coprime p n).mp hu)
    intro u hu
    have hh := MonoidHom.mem_ker.mp (hle hu)
    rw [← MulChar.coe_toUnitHom, hh, Units.val_one]

#print axioms primeOrder_annihilator_iff
#print axioms fails_iff_primeOrder

end FM06.Obstruction
