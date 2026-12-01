import Chunk0.Rows
import ChunkTools

/-!
# Chunk 0, singleton prefix `3 ≤ q < 287`, without `native_decide`

* `Chunk0.RowCheck`: `blockOK_of_rowOK` reduces `blockOK 1024 q (q+1)` (cutoff `x < 64`, the
  `Ankeny.Checker.checkGen` branch) to a kernel-cheap bitmask sweep, via `FM06.Search.reaches_of_closed`.
* `Chunk0.Rows` (generated): one `decide +kernel` per 16-row segment of the cutoff table; each row
  re-derives the upstream cutoff `(mkBD 1024 q (q+1)).x` and checks it against the table.
* Here: the uniform prefix theorem, fuel lemmas, both controls, and the composition reducing the
  original `checkChunk 1024 10 3 (2^17)` to its tail from `287`.
-/

namespace FM06.Chunk0
open LLS.Check Ankeny.Checker W03Uniform

theorem xTab_length : xTab.length = 284 := by decide +kernel

/-- **Main objective, part 1.** Every singleton row of the original chunk-0 prefix is accepted. -/
theorem prefix_blockOK : ∀ q, 3 ≤ q → q < 287 → blockOK 1024 q (q + 1) = true := by
  intro q h1 h2
  exact blockOK_of_rowsFrom xTab 3 (by decide) rows_ok q h1 (by rw [xTab_length]; omega)

/-! ### The original block list and its links -/

def prefixList : BlockList := (List.range' 3 284).map fun q => (q, q + 1)

theorem prefix_length : prefixList.length = 284 := by simp [prefixList]

theorem prefix_accepted : accepted 1024 prefixList := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  rw [List.mem_range'_1] at hq
  exact prefix_blockOK q hq.1 (by omega)

theorem prefix_linked : linked 10 287 3 prefixList = true := by decide +kernel

/-- **Main objective, part 2 (positive control).** -/
theorem go_prefix : go 1024 10 287 285 3 = true :=
  go_of_linked 1024 10 287 prefixList 3 285 prefix_linked prefix_accepted (by rw [prefix_length]; omega)

/-! ### Fuel lemmas -/

/-- In the singleton regime (`c >>> w = 0` on `[a, hi)`) `go` needs strictly more than `hi - a`
units of fuel, whatever `blockOK` returns: the zero-fuel case is tested before the endpoint. -/
theorem go_false_of_fuel_le (m w hi : Nat) : ∀ (fuel a : Nat),
    (∀ c, a ≤ c → c < hi → c >>> w = 0) → fuel ≤ hi - a → go m w hi fuel a = false
  | 0, _, _, _ => rfl
  | f + 1, a, hu, hf => by
    have ha : ¬ hi ≤ a := by omega
    have hb : min hi (a + max 1 (a >>> w)) = a + 1 := by rw [hu a le_rfl (by omega)]; omega
    rw [go]
    simp only [ha, ite_false, hb,
      go_false_of_fuel_le m w hi f (a + 1) (fun c h1 h2 => hu c (by omega) h2) (by omega),
      Bool.and_false]

theorem shift10_zero (c : Nat) (h : c < 1024) : c >>> 10 = 0 := by
  rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (by simpa using h)

/-- **Main objective, part 2 (negative control)**, with no evaluation of `blockOK`. -/
theorem go_prefix_neg : go 1024 10 287 284 3 = false :=
  go_false_of_fuel_le 1024 10 287 284 3 (fun c _ h => shift10_zero c (by omega)) (by decide)

/-- The clipped checker supplies `hi - lo = 284` units, one too few. -/
theorem checkChunk_clipped_false : checkChunk 1024 10 3 287 = false := by
  simp [checkChunk, go_prefix_neg]

/-! ### Composition with the rest of the original chunk -/

def linkedTo (w hi a e : Nat) : BlockList → Bool
  | [] => decide (a = e)
  | (u, v) :: rest => decide (a < hi) && decide (u = a) &&
      decide (v = min hi (a + max 1 (a >>> w))) && linkedTo w hi v e rest

theorem go_of_linkedTo (m w hi f : Nat) (xs : BlockList) : ∀ (a e : Nat),
    linkedTo w hi a e xs = true → accepted m xs → go m w hi f e = true →
    go m w hi (f + xs.length) a = true := by
  induction xs with
  | nil =>
    intro a e hs _ he
    have : a = e := of_decide_eq_true hs
    subst this; simpa using he
  | cons p rest ih =>
    intro a e hs hc he
    obtain ⟨u, v⟩ := p
    simp only [linkedTo, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨⟨ha, hu⟩, hv⟩, hr⟩ := hs
    subst u
    subst v
    rw [List.length_cons, ← Nat.add_assoc, go]
    simp only [Nat.not_le.mpr ha, ite_false, Bool.and_eq_true]
    exact ⟨hc (a, min hi (a + max 1 (a >>> w))) List.mem_cons_self,
      ih (min hi (a + max 1 (a >>> w))) e hr (fun p hp => hc p (List.mem_cons_of_mem _ hp)) he⟩

theorem go_tail_of_linkedTo (m w hi f : Nat) (xs : BlockList) : ∀ (a e : Nat),
    linkedTo w hi a e xs = true → go m w hi (f + xs.length) a = true → go m w hi f e = true := by
  induction xs with
  | nil =>
    intro a e hs h
    have : a = e := of_decide_eq_true hs
    subst this; simpa using h
  | cons p rest ih =>
    intro a e hs h
    obtain ⟨u, v⟩ := p
    simp only [linkedTo, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨⟨ha, hu⟩, hv⟩, hr⟩ := hs
    subst u
    subst v
    rw [List.length_cons, ← Nat.add_assoc, go] at h
    simp only [Nat.not_le.mpr ha, ite_false, Bool.and_eq_true] at h
    exact ih _ e hr h.2

theorem prefix_linkedTo : linkedTo 10 (2 ^ 17) 3 287 prefixList = true := by decide +kernel

/-- **Composition.** The original chunk-0 statement is *equivalent* to its tail from `287` with
the remaining fuel `131069 - 284 = 130785`; the prefix contributes no further obligation. -/
theorem chunk0_iff_tail :
    checkChunk 1024 10 3 (2 ^ 17) = true ↔ go 1024 10 (2 ^ 17) 130785 287 = true := by
  have hfuel : (2 ^ 17 - 3 : Nat) = 130785 + prefixList.length := by rw [prefix_length]; norm_num
  simp only [checkChunk, show decide (3 ≤ 3) = true from rfl, show decide (1 ≤ 1024) = true from rfl,
    Bool.true_and, hfuel]
  exact ⟨go_tail_of_linkedTo 1024 10 (2 ^ 17) 130785 prefixList 3 287 prefix_linkedTo,
    go_of_linkedTo 1024 10 (2 ^ 17) 130785 prefixList 3 287 prefix_linkedTo prefix_accepted⟩

end FM06.Chunk0

#print axioms FM06.Chunk0.prefix_blockOK
#print axioms FM06.Chunk0.prefix_accepted
#print axioms FM06.Chunk0.go_prefix
#print axioms FM06.Chunk0.go_prefix_neg
#print axioms FM06.Chunk0.checkChunk_clipped_false
#print axioms FM06.Chunk0.chunk0_iff_tail
