import CapBridge
import FastPrimeTable
namespace W03Uniform
open LLS.Check Tables

def eCost (d : BD) (e : PE) : Nat := (wOf d e * (SC : Rat)).ceil.toNat

theorem slice_entries (x : Nat) (hx : x ≤ 700) :
    ((primesL.filter (· ≤ x)).map mkPE) =
      (((primesL.filter (· ≤ 700)).map mkPE).filter fun e => decide (e.p ≤ x)) := by
  rw [List.filter_map, List.filter_filter]
  apply congrArg (List.map mkPE)
  apply List.filter_congr
  intro p _
  change decide (p ≤ x) = (decide (p ≤ x) && decide (p ≤ 700))
  by_cases hp : p ≤ x
  · simp [hp, Nat.le_trans hp hx]
  · simp [hp]

theorem excess_entries (d : BD) (t : Nat) :
    excess d t = (((primesL.filter (· ≤ d.x)).map mkPE).map (fun e => eCost d e - t)).sum := by
  unfold excess wList
  simp only [List.map_map]
  rfl

theorem ok_entries (d : BD) :
    wListOK d = (((primesL.filter (· ≤ d.x)).map mkPE).all
      (fun e => peOK d e && decide (wOf d e ≤ (eCost d e : Rat)/(SC : Rat)))) := by
  unfold wListOK
  rw [List.all_map]
  rfl

theorem pe_cons {p : Nat} {l h : Rat} {ps : List Nat} {es : List PE}
    (hl : logLo p MP = l) (hh : logHi p MP = h) (ht : ps.map mkPE = es) :
    (p::ps).map mkPE = ⟨p,l,h⟩::es := by
  change ⟨p, logLo p MP, logHi p MP⟩ :: ps.map mkPE = _
  rw [hl,hh,ht]
end W03Uniform
