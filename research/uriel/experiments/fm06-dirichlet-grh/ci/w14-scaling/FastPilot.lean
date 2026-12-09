import FastRouting
import TypedPilot

namespace FM06.FastPilot
open FM06.Raw FM06.Fast FM06.TypedPilot FM06.Obstruction
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def table : ℕ → Factors
  | 1 => ⟨[],fun _ => 0⟩
  | 2 => ⟨[2],fun _ => 1⟩
  | n => factors n

theorem blockLeft : blockFast 3 32 13 factors table certificates = true := by decide
theorem blockRight : blockFast 33 63 13 factors table certificates = true := by decide
theorem blockWhole : blockFast 3 63 13 factors table certificates = true := by decide
theorem missingFactor : blockFast 3 63 13
    (fun n => if n = 5 then emptyFactors else factors n) table certificates = false := by decide
theorem missingRank : blockFast 3 63 13 factors table
    (fun n l => if n = 7 ∧ l = 3 then invalidData else certificates n l) = false := by decide
theorem missingUnionTable : blockFast 3 63 13 factors
    (fun n => if n = 6 then emptyFactors else table n) certificates = false := by decide
theorem missingGcdTable : blockFast 3 63 13 factors
    (fun n => if n = 30 then emptyFactors else table n) certificates = false := by decide
theorem corruptUnionTable : blockFast 3 63 13 factors
    (fun n => if n = 6 then ⟨[6],fun _ => 1⟩ else table n) certificates = false := by decide
theorem ignoredSquareTables : tableCheck 9 13 (factors 9) (fun _ => emptyFactors) = true := by decide
def blocks : List (ℕ × ℕ) := [(3,32),(33,63)]
theorem covers (m : ℕ) (hm : 3 ≤ m) (hB : m ≤ 63) :
    ∃ b ∈ blocks, b.1 ≤ m ∧ m ≤ b.2 := by
  by_cases h : m ≤ 32
  · exact ⟨(3,32),by simp [blocks],hm,h⟩
  · exact ⟨(33,63),by simp [blocks],by omega,hB⟩
theorem acceptedBlocks (b : ℕ × ℕ) (hb : b ∈ blocks) :
    blockFast b.1 b.2 13 factors table certificates = true := by
  simp [blocks] at hb
  rcases hb with rfl | rfl
  · exact blockLeft
  · exact blockRight

theorem composedOddExclusion {n : ℕ} [NeZero n] (hn : n ≤ 63)
    (hq : ∀ f (χ : DirichletCharacter ℂ f), f ≠ 0 → χ.IsPrimitive →
      orderOf χ = 2 → ¬ obstructionCost f 13 χ ∣ n) :
    ¬ generationFails n 13 :=
  boundedGenerationFromFastBlocks 63 n 13 hn blocks factors table certificates covers acceptedBlocks hq

#print axioms blockLeft
#print axioms blockRight
#print axioms blockWhole
#print axioms missingFactor
#print axioms missingRank
#print axioms missingUnionTable
#print axioms missingGcdTable
#print axioms corruptUnionTable
#print axioms ignoredSquareTables
#print axioms covers
#print axioms acceptedBlocks
#print axioms composedOddExclusion
end FM06.FastPilot
