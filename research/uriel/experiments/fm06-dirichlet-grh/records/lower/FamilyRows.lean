import SieveBridge
import ChunkTools
import FastLogs

namespace FM06.LowerRows
open LLS.Check W03Uniform FM06.C11

structure Row where
  a : Nat
  b : Nat
  lowBit : Nat
  highBit : Nat

def Row.pair (r : Row) := (r.a,r.b)

def smallLog (k : Nat) : Rat := (k : Rat) / 1024 * lg2lo
def bigLog (k : Nat) : Rat := ((k+1 : Nat) : Rat) / 1024 * lg2hi

def certifiesBits (n k : Nat) : Bool :=
  decide (0 < n ∧ 2^k ≤ n^1024 ∧ n^1024 < 2^(k+1))

theorem bits {n k : Nat} (h : certifiesBits n k = true) : (n^1024).log2 = k := by
  obtain ⟨pos, lower, upper⟩ := of_decide_eq_true h
  exact certified_bits _ _ _ (pow_ne_zero _ pos.ne') lower upper

def rowOK (anchor : BD) (A B : Nat) (r : Row) : Bool :=
  let lo := smallLog r.lowBit
  let hi := bigLog r.highBit
  certifiesBits r.a r.lowBit && certifiesBits r.b r.highBit &&
  decide (A ≤ r.a ∧ r.b ≤ B ∧ 0 ≤ lo ∧ (anchor.x : Rat) ≤ 2*lo*lo ∧
    (2*lo*lo).floor.toNat = anchor.x ∧ 0 ≤ hi ∧ hi ≤ anchor.Lb)

theorem all_accepted {A B budget : Nat} {rows : List Row} (base anchor : BD)
    (core : coreData anchor.x = base)
    (hanchor : anchor = endpoints base 0 anchor.Lb)
    (h64 : ¬anchor.x < 64) (side : sideOK anchor=true)
    (np : anchor.x < NP) (weights : wListOK anchor=true)
    (hk : 0≤k2 anchor.x anchor.s1 anchor.s2 anchor.l2)
    (room : ((budget+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat))
    (ready : rows.all (rowOK anchor A B) = true)
    (family : ∀ q, A≤q → q<B → sumDiv q (wList anchor) 0 ≤ budget ∨ Ankeny.Checker.checkGen q anchor.x=true) :
    accepted 1024 (rows.map Row.pair) := by
  intro pair member
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp member
  have checked := List.all_eq_true.mp ready r hr
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨lowBit, highBit⟩, hlo, hhi, loPos, enough, hx, hiPos, orient⟩ := checked
  have ha : logLo r.a 1024 = smallLog r.lowBit := lo_bits (bits lowBit) rfl
  have hb : logHi r.b 1024 = bigLog r.highBit := hi_bits (bits highBit) rfl
  have hd := mkBD_endpoints ha hb hx
  rw [core] at hd
  have eq : endpoints anchor (smallLog r.lowBit) (bigLog r.highBit) =
    endpoints base (smallLog r.lowBit) (bigLog r.highBit) := by
    conv_lhs => rw [hanchor]
    rfl
  rw [← eq] at hd
  exact accepted_by anchor hd loPos enough h64 side hiPos orient np weights hk room
    (fun q qa qb => family q (hlo.trans qa) (qb.trans_le hhi))

#print axioms all_accepted
end FM06.LowerRows
