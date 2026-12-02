import Chunk0SeventhComposition
import Chunk0AlternateLow
import Chunk0After32803Segment

namespace FM06.Chunk0
open LLS.Check

theorem direct_chunk0_iff_tail49169 :
    checkChunk 1024 10 3 (2 ^ 17) = true ↔ go 1024 10 (2 ^ 17) 125502 49169 = true := by
  rw [chunk0_iff_tail32803]
  exact FM06.Lower.C0.Chunk0After32803.peel_tail 125502

theorem direct_good2_below49169 : ∀ q, 3 ≤ q → q < 49169 → LLS.Good2 q := by
  intro q lo hi
  by_cases small : q < 32803
  · exact good2_below32803 q lo small
  · exact FM06.Lower.C0.Chunk0After32803.sound q (Nat.le_of_not_gt small) hi

theorem compact_iff_tail32803 :
    checkChunk 1024 10 3 (2 ^ 17) = true ↔ go 1024 10 (2 ^ 17) 125922 32803 = true := by
  rw [Alternate.chunk0_iff_tail1024]
  calc
    _ ↔ go 1024 10 (2 ^ 17) 129024 2048 = true :=
      FM06.Lower.C0.peel_tail 129024
    _ ↔ go 1024 10 (2 ^ 17) 128170 4098 = true :=
      FM06.Lower.C0.Chunk0Next.peel_tail 128170
    _ ↔ go 1024 10 (2 ^ 17) 127392 8195 = true :=
      FM06.Lower.C0.Chunk0After4098.peel_tail 127392
    _ ↔ go 1024 10 (2 ^ 17) 127150 10245 = true :=
      FM06.Lower.C0.Chunk0After8195.peel_tail 127150
    _ ↔ go 1024 10 (2 ^ 17) 126649 16389 = true :=
      FM06.Lower.C0.Chunk0After10245.peel_tail 126649
    _ ↔ go 1024 10 (2 ^ 17) 126223 24580 = true :=
      FM06.Lower.C0.Chunk0After16389.peel_tail 126223
    _ ↔ _ := FM06.Lower.C0.Chunk0Linked32803.peel_tail 125922

theorem compact_good2_below32803 : ∀ q, 3 ≤ q → q < 32803 → LLS.Good2 q := by
  intro q lo hi
  by_cases h : q < 1024
  · exact Alternate.low_good2 q lo h
  by_cases h₂ : q < 2048
  · exact FM06.Lower.C0.sound q (Nat.le_of_not_gt h) h₂
  by_cases h₃ : q < 4098
  · exact FM06.Lower.C0.Chunk0Next.sound q (Nat.le_of_not_gt h₂) h₃
  by_cases h₄ : q < 8195
  · exact FM06.Lower.C0.Chunk0After4098.sound q (Nat.le_of_not_gt h₃) h₄
  by_cases h₅ : q < 10245
  · exact FM06.Lower.C0.Chunk0After8195.sound q (Nat.le_of_not_gt h₄) h₅
  by_cases h₆ : q < 16389
  · exact FM06.Lower.C0.Chunk0After10245.sound q (Nat.le_of_not_gt h₅) h₆
  by_cases h₇ : q < 24580
  · exact FM06.Lower.C0.Chunk0After16389.sound q (Nat.le_of_not_gt h₆) h₇
  · exact FM06.Lower.C0.Chunk0Linked32803.sound q (Nat.le_of_not_gt h₇) hi

theorem chunk0_iff_tail49169 :
    checkChunk 1024 10 3 (2 ^ 17) = true ↔ go 1024 10 (2 ^ 17) 125502 49169 = true := by
  rw [compact_iff_tail32803]
  exact FM06.Lower.C0.Chunk0After32803.peel_tail 125502

theorem good2_below49169 : ∀ q, 3 ≤ q → q < 49169 → LLS.Good2 q := by
  intro q lo hi
  by_cases small : q < 32803
  · exact compact_good2_below32803 q lo small
  · exact FM06.Lower.C0.Chunk0After32803.sound q (Nat.le_of_not_gt small) hi

#check direct_chunk0_iff_tail49169
#check direct_good2_below49169
#check chunk0_iff_tail49169
#check good2_below49169
#print axioms direct_chunk0_iff_tail49169
#print axioms direct_good2_below49169
#print axioms chunk0_iff_tail49169
#print axioms good2_below49169
end FM06.Chunk0
