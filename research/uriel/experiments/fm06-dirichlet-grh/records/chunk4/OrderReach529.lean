import OrderPilot529
import SearchCharacterization

namespace FM06.OrderWitness
open Ankeny.Checker

/-- The same local reachability test used by the pinned certificate, shown via powers. -/
theorem reaches529 : reachesAll 529 [(43 * 127) % 529] = true := by
  apply (FM06.Search.reaches_iff_closed (q:=529) (by decide) _).2
  intro P one step i hi cop
  let v := ZMod.unitOfCoprime i cop
  have inGroup : v ∈ Subgroup.zpowers unit529 := by
    rw [fullAt529]
    exact Subgroup.mem_top v
  obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr inGroup
  have hc : ((((43 * 127 : ℕ)^k) : ℕ) : ZMod 529) = (i : ZMod 529) := by
    simpa [unit529, v] using congrArg (fun x : (ZMod 529)ˣ => (x : ZMod 529)) hk
  have reduced := (ZMod.natCast_eq_natCast_iff _ _ _).mp hc
  change ((43 * 127 : ℕ)^k) % 529 = i % 529 at reduced
  have hmod := reduced.trans (Nat.mod_eq_of_lt hi)
  have allP (j : ℕ) : P (((43 * 127 : ℕ)^j) % 529) := by
    induction j with
    | zero => simpa using one
    | succ j ih =>
      have hs := step _ ih _ (List.mem_singleton_self _)
      simpa only [Nat.mod_mul_mod, Nat.mul_mod_mod, pow_succ] using hs
  exact hmod ▸ allP k

#print axioms reaches529
end FM06.OrderWitness
