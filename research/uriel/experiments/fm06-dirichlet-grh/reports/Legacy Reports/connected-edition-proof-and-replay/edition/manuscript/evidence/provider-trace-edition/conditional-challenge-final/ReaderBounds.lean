import BoundStatements
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Tactic

namespace FM06.Reader

/-- A positive, coprime, canonical natural representative missing from the given subgroup. -/
def NaturalBach : Prop :=
  ∀ (q : ℕ) [NeZero q] (H : Subgroup (ZMod q)ˣ), H ≠ ⊤ →
    ∃ a : ℕ, ∃ h : a.Coprime q, 0 < a ∧ a < q ∧
      a ≤ Nat.floor (2*Real.log q^2) ∧ ZMod.unitOfCoprime a h ∉ H

theorem naturalBach_iff : NaturalBach ↔ Ankeny.BachSubgroupBound 2 := by
  constructor
  · intro h q _ H proper
    obtain ⟨a,ha,hpos,hlt,hB,hout⟩ := h q H proper
    refine ⟨ZMod.unitOfCoprime a ha,hout,?_⟩
    rw [ZMod.coe_unitOfCoprime,ZMod.val_natCast_of_lt hlt]
    exact (Nat.le_floor_iff (by positivity)).mp hB
  · intro h q _ H proper
    obtain ⟨u,hout,hB⟩ := h q H proper
    let a := (u : ZMod q).val
    have hc : a.Coprime q := ZMod.val_coe_unit_coprime u
    have hu : ZMod.unitOfCoprime a hc = u := Units.ext (ZMod.natCast_zmod_val _)
    have hp : 0 < a := by
      by_contra! hz
      have eq0 : a=0 := by omega
      have eq1 : q=1 := by simpa [eq0] using hc
      subst q
      exact hout (Subsingleton.elim u 1 ▸ H.one_mem)
    exact ⟨a,hc,hp,ZMod.val_lt _,Nat.le_floor hB,hu ▸ hout⟩

/-- The units under the integer cutoff generate the entire group. -/
def SmallUnitsGenerate : Prop :=
  ∀ (q : ℕ) [NeZero q], Subgroup.closure
    {u : (ZMod q)ˣ | (u : ZMod q).val ≤ Nat.floor (2*Real.log q^2)} = ⊤

theorem generation_iff : SmallUnitsGenerate ↔ Ankeny.BachSubgroupBound 2 := by
  constructor
  · intro h q _ H proper
    by_contra! bad
    have incl : Subgroup.closure {u : (ZMod q)ˣ | (u : ZMod q).val ≤ Nat.floor (2*Real.log q^2)} ≤ H := by
      apply (Subgroup.closure_le H).mpr
      intro u hu
      by_contra hn
      exact (lt_of_lt_of_le (bad u hn) ((Nat.le_floor_iff (by positivity)).mp hu)).false
    rw [h q] at incl
    exact proper (top_unique incl)
  · intro h q _
    by_contra hn
    obtain ⟨u,hout,small⟩ := h q _ hn
    exact hout (Subgroup.subset_closure (Nat.le_floor small))

/-- Miller witness in integer-cutoff and explicit failure form. The witness domain remains natural. -/
def IntegerMiller : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → ¬ n.Prime →
    let s := (n-1).factorization 2
    let d := (n-1)/2^s
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ Nat.floor (2*Real.log n^2) ∧
      (a : ZMod n)^d ≠ 1 ∧ ∀ r < s, (a : ZMod n)^(2^r*d) ≠ -1

theorem integerMiller_iff : IntegerMiller ↔ Miller.MillerStatement 2 := by
  constructor
  · intro h n ho hn hc
    obtain ⟨a,ha,small,oddPower,rounds⟩ := h n ho hn hc
    refine ⟨a,ha,(Nat.le_floor_iff (by positivity)).mp small,?_⟩
    rintro (hit | ⟨r,hr,hit⟩)
    · exact oddPower hit
    · exact rounds r hr hit
  · intro h n ho hn hc
    obtain ⟨a,ha,small,hw⟩ := h n ho hn hc
    exact ⟨a,ha,Nat.le_floor small,fun e => hw (.inl e),fun r hr e => hw (.inr ⟨r,hr,e⟩)⟩

#print axioms naturalBach_iff
#print axioms generation_iff
#print axioms integerMiller_iff
end FM06.Reader
