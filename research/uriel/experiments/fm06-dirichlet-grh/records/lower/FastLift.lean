import UnitLift

namespace FM06.Search
open Ankeny.Checker

def residueOK (q m n : Nat) (allowed : List Nat) (ws : List (List Nat)) : Bool :=
  ws.all (fun w => w.all (fun p => decide (p ∈ allowed)) &&
    decide (w.prod.Coprime q) && decide (w.prod % m = 1 % m)) &&
  (List.range n).all (fun a => !decide (a.Coprime n) ||
    (ws.map fun w => w.prod % n).contains a)

theorem enlarge_residue {q m n : Nat} {gs allowed : List Nat} {ws : List (List Nat)}
    (old : Covers q gs m) (sub : allowed ⊆ gs) (dn : n ∣ q) (hn : 0<n)
    (cop : m.Coprime n) (ok : residueOK q m n allowed ws = true) : Covers q gs (m*n) := by
  intro a ha
  obtain ⟨w, hw, wcop, wm⟩ := old a ha
  let : NeZero n := ⟨hn.ne'⟩
  let u := ZMod.unitOfCoprime w.prod (wcop.of_dvd_right dn)
  let v := ZMod.unitOfCoprime a (ha.of_dvd_right dn)
  let y : (ZMod n)ˣ := u⁻¹ * v
  let r := (y : ZMod n).val
  have hr : r < n := ZMod.val_lt _
  have hrc : r.Coprime n := ZMod.val_coe_unit_coprime y
  simp only [residueOK, Bool.and_eq_true, List.all_eq_true] at ok
  have next := ok.2 r (List.mem_range.mpr hr)
  change (!decide (r.Coprime n) || (ws.map fun w => w.prod % n).contains r) = true at next
  have hd : decide (r.Coprime n) = true := decide_eq_true hrc
  rw [hd] at next
  have hm : r ∈ ws.map (fun w => w.prod % n) := List.contains_iff_mem.mp (by simpa using next)
  obtain ⟨z, hz, hit⟩ := List.mem_map.mp hm
  have zc : (z.prod : ZMod n) = (y : ZMod n) := by
    calc
      (z.prod : ZMod n) = ((z.prod % n : Nat) : ZMod n) := (ZMod.natCast_mod _ _).symm
      _ = (r : ZMod n) := congrArg (fun t : Nat => (t : ZMod n)) hit
      _ = (y : ZMod n) := ZMod.natCast_zmod_val _
  have vn : (w.prod*z.prod) ≡ a [MOD n] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul, zc]
    change (u : ZMod n) * (y : ZMod n) = (v : ZMod n)
    change ((u*y : (ZMod n)ˣ) : ZMod n) = (v : ZMod n)
    simp [y]
  have facts := ok.1 z hz
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at facts
  have vm : z.prod ≡ 1 [MOD m] := facts.2
  exact ⟨w++z, by
    intro p hp
    rcases List.mem_append.mp hp with l|r
    · exact hw l
    · exact sub (facts.1.1 p r), by simpa using wcop.mul_left facts.1.2, by
    rw [List.prod_append]
    exact (Nat.modEq_and_modEq_iff_modEq_mul cop).1 ⟨by simpa using wm.mul vm, vn⟩⟩

#print axioms enlarge_residue
end FM06.Search
