import Chunk0.Tail.All

/-!
# Chunk 0 through `q < 1024`: all 1021 singleton rows, and the reduction of the original statement

Rows `3 ≤ q < 287` (cutoff `x < 64`) come from `Chunk0.Prefix`; rows `287 ≤ q < 1024` (cutoff
`64 ≤ x ≤ 95`, per-modulus branch, `199` of them through the `checkGen` fallback) from the generated
`Chunk0.Tail.S*` files, each row a separate `decide +kernel` on `blockS`.
-/

namespace FM06.Chunk0
open LLS.Check W03Uniform

theorem tail_blockOK : ∀ q, 287 ≤ q → q < 1024 → blockOK 1024 q (q + 1) = true := fun q h1 h2 =>
  blockOK_of_blockS (allQ_spec 287 737 Tail.tail_all q h1 (by omega))

theorem low_blockOK : ∀ q, 3 ≤ q → q < 1024 → blockOK 1024 q (q + 1) = true := fun q h1 h2 =>
  if h : q < 287 then prefix_blockOK q h1 h else tail_blockOK q (by omega) h2

def lowList : BlockList := (List.range' 3 1021).map fun q => (q, q + 1)

theorem lowList_length : lowList.length = 1021 := by simp [lowList]

theorem low_accepted : accepted 1024 lowList := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  rw [List.mem_range'_1] at hq
  exact low_blockOK q hq.1 (by omega)

theorem low_linked : linked 10 1024 3 lowList = true := by decide +kernel

/-- The clipped sub-chunk `[3, 1024)` with one unit of fuel beyond its row count. -/
theorem go_low : go 1024 10 1024 1022 3 = true :=
  go_of_linked 1024 10 1024 lowList 3 1022 low_linked low_accepted (by rw [lowList_length]; omega)

theorem go_low_neg : go 1024 10 1024 1021 3 = false :=
  go_false_of_fuel_le 1024 10 1024 1021 3 (fun c _ h => shift10_zero c h) (by decide)

theorem low_linkedTo : linkedTo 10 (2 ^ 17) 3 1024 lowList = true := by decide +kernel

/-- **Stretch reduction.** The original chunk-0 statement is equivalent to the schedule from
`1024` with the remaining fuel `131069 - 1021 = 130048`. -/
theorem chunk0_iff_tail1024 :
    checkChunk 1024 10 3 (2 ^ 17) = true ↔ go 1024 10 (2 ^ 17) 130048 1024 = true := by
  have hfuel : (2 ^ 17 - 3 : Nat) = 130048 + lowList.length := by rw [lowList_length]; norm_num
  simp only [checkChunk, show decide (3 ≤ 3) = true from rfl, show decide (1 ≤ 1024) = true from rfl,
    Bool.true_and, hfuel]
  exact ⟨go_tail_of_linkedTo 1024 10 (2 ^ 17) 130048 lowList 3 1024 low_linkedTo,
    go_of_linkedTo 1024 10 (2 ^ 17) 130048 lowList 3 1024 low_linkedTo low_accepted⟩

end FM06.Chunk0

#print axioms FM06.Chunk0.low_blockOK
#print axioms FM06.Chunk0.go_low
#print axioms FM06.Chunk0.go_low_neg
#print axioms FM06.Chunk0.chunk0_iff_tail1024
