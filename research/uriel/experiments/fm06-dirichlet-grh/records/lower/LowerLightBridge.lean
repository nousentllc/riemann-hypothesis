import SieveBridge
import LowerNumeric

namespace FM06.Numeric
open LLS.Check W03Uniform FM06.C11

theorem bound {q k : Nat} (ws : List (Nat × Nat))
    (cnt : (selected q ws).length ≤ k) : sumDiv q ws 0 ≤ cap ws k := by
  rw [sumDiv_eq, Nat.zero_add]
  unfold cap
  let t := ((ws[k]?).getD (0, 0)).2
  exact (capped_filter ws (fun z => q % z.1 == 0) t).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ cnt) _)

theorem mem_multiples {a b d q : Nat} (hd : 0 < d) (lo : a ≤ q) (hi : q < b)
    (dvd : d ∣ q) : q ∈ multiples a b d := by
  obtain ⟨k, rfl⟩ := dvd
  have l : first a d ≤ k := by
    unfold first
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    rw [Nat.succ_mul, Nat.mul_comm k d]
    omega
  have u : k ≤ (b-1)/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.mul_comm k d]
    omega
  apply List.mem_map.mpr
  refine ⟨k-first a d, List.mem_range.mpr ?_, ?_⟩
  · unfold count
    omega
  · rw [Nat.add_sub_of_le l]

theorem part_pos {d p : Nat} (h : 0 < d) : 0 < part d p := by
  unfold part
  split
  · rename_i good
    exact Nat.mul_pos h good.2
  · exact h

theorem part_dvd {d p q : Nat} (h1 : d ∣ q) (h2 : p ∣ q) : part d p ∣ q := by
  unfold part
  split
  · rename_i h
    exact (show d.Coprime p from h.1).mul_dvd_of_dvd_of_dvd h1 h2
  · exact h1

theorem cover {a b budget q : Nat} (lo : a ≤ q) (hi : q < b)
    (ws : List (Nat × Nat)) (k d acc : Nat)
    (cnt : (selected q ws).length ≤ k) (hd : 0 < d) (dvd : d ∣ q) :
    acc + sumDiv q ws 0 ≤ budget ∨ q ∈ shortlist a b budget ws k d acc := by
  induction ws generalizing k d acc with
  | nil =>
    rw [shortlist]
    split
    · exact .inl ((Nat.add_le_add_left (bound [] cnt) _).trans (by assumption))
    · exact .inr (mem_multiples hd lo hi dvd)
  | cons w ws ih =>
    rw [shortlist]
    split
    · exact .inl ((Nat.add_le_add_left (bound (w::ws) cnt) _).trans (by assumption))
    split
    · exact .inr (mem_multiples hd lo hi dvd)
    · by_cases h : q % w.1 = 0
      · have hc : (selected q ws).length ≤ k-1 := by
          simp [selected, h] at cnt ⊢
          omega
        rcases ih (k-1) (part d w.1) (acc+w.2) hc (part_pos hd) (part_dvd dvd (Nat.dvd_of_mod_eq_zero h)) with ht | ht
        · apply Or.inl
          rw [sumDiv_eq] at ht ⊢
          simp [h, Nat.add_assoc] at ht ⊢
          exact ht
        · exact .inr (List.mem_append_left _ ht)
      · have hc : (selected q ws).length ≤ k := by simpa [selected, h] using cnt
        rcases ih k d acc hc hd dvd with ht | ht
        · apply Or.inl
          rw [sumDiv_eq] at ht ⊢
          simpa [h] using ht
        · exact .inr (List.mem_append_right _ ht)

theorem passes_or_mem {a b q budget k : Nat} (ws : List (Nat × Nat))
    (lo : a ≤ q) (hi : q < b) (cnt : (selected q ws).length ≤ k) :
    sumDiv q ws 0 ≤ budget ∨ q ∈ bad a b budget k ws := by
  rcases cover lo hi ws k 1 0 cnt (by decide) (Nat.one_dvd q) with h | h
  · exact .inl (by simpa using h)
  · by_cases pass : sumDiv q ws 0 ≤ budget
    · exact .inl pass
    · exact .inr (List.mem_filter.mpr ⟨h, decide_eq_true ⟨lo, hi, Nat.lt_of_not_ge pass⟩⟩)

#print axioms passes_or_mem
end FM06.Numeric


namespace FM06.LightRows
open LLS.Check W03Uniform FM06.C11

theorem bits {n k : Nat} (h : certifiesBits n k = true) : (n^1024).log2 = k := by
  obtain ⟨pos, lower, upper⟩ := of_decide_eq_true h
  exact certified_bits _ _ _ (pow_ne_zero _ pos.ne') lower upper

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
end FM06.LightRows
