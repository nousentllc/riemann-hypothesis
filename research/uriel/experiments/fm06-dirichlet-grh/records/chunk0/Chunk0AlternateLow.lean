import Chunk0MidSegment

namespace FM06.Chunk0.Alternate
open LLS.Check W03Uniform

private theorem mid_schedule :
    FM06.Lower.C0.Chunk0Mid.schedule = (List.range' 287 737).map (fun q => (q, q + 1)) := by
  decide +kernel

theorem low_blockOK : ∀ q, 3 ≤ q → q < 1024 → blockOK 1024 q (q + 1) = true := by
  intro q hlo hhi
  by_cases small : q < 287
  · exact prefix_blockOK q hlo small
  · apply FM06.Lower.C0.Chunk0Mid.all_blocks (q, q + 1)
    rw [mid_schedule]
    exact List.mem_map.mpr ⟨q, List.mem_range'_1.mpr ⟨by omega, by omega⟩, rfl⟩

private def lowList : BlockList := (List.range' 3 1021).map fun q => (q, q + 1)

private theorem low_accepted : accepted 1024 lowList := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  rw [List.mem_range'_1] at hq
  exact low_blockOK q hq.1 (by omega)

theorem go_low : go 1024 10 1024 1022 3 = true :=
  go_of_linked 1024 10 1024 lowList 3 1022 (by decide +kernel) low_accepted (by decide +kernel)

theorem go_low_neg : go 1024 10 1024 1021 3 = false :=
  go_false_of_fuel_le 1024 10 1024 1021 3 (fun c _ hc => shift10_zero c hc) (by decide)

theorem chunk0_iff_tail1024 :
    checkChunk 1024 10 3 (2 ^ 17) = true ↔ go 1024 10 (2 ^ 17) 130048 1024 = true := by
  rw [chunk0_iff_tail]
  exact FM06.Lower.C0.Chunk0Mid.peel_tail 130048

theorem low_good2 : ∀ q, 3 ≤ q → q < 1024 → LLS.Good2 q := by
  intro q hlo hhi
  exact blockOK_sound 1024 q (q + 1) (by decide) hlo (low_blockOK q hlo hhi) q le_rfl (by omega)

theorem chunk0_good2_of_tail1024 (h : go 1024 10 (2 ^ 17) 130048 1024 = true) :
    ∀ q, 3 ≤ q → q < 2 ^ 17 → LLS.Good2 q :=
  checkChunk_sound (chunk0_iff_tail1024.mpr h)

#check low_good2
#check chunk0_iff_tail1024
#print axioms low_blockOK
#print axioms low_good2
#print axioms chunk0_iff_tail1024
#print axioms chunk0_good2_of_tail1024

end FM06.Chunk0.Alternate
