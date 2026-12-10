import OddSmallB3Y2
import OddSmallB5Y3
import OddSmallB11Y5
import OddSmallB19Y7
import OddSmallB69Y13
import OddSmallB713Y29
import OddSmallB22901Y71
import QuadPilot
import QuadraticIntegration
import OddBudget

namespace FM06.SmallBandIntegration
open FM06.Obstruction FM06.QuadraticFast FM06.SignedEnumerator
  FM06.QuadraticExecution FM06.QuadraticIntegration FM06.OddBudget
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem band1 {n : ℕ} [NeZero n] (hnA : 3≤n) (hnB : n≤3) :
    ¬ generationFails n 2 := by
  apply boundedGenerationFromConductorBudgets 3 n 2 hnB
  · intro f χ hf hp ho hd
    letI : NeZero f := ⟨hf⟩
    exact primitiveQuadraticCostExcluded χ hp ho
      (Nat.pos_of_ne_zero (NeZero.ne n)) hnA hnB
      (b1_0_8ps.map SignTable.p) (b1_0_8ts.map SignTable.p)
      b1_0_8nodup b1_0_8primeComplete (by decide)
      (fun q hq => of_decide_eq_true (List.all_eq_true.mp b1_0_8period q hq))
      b1_0_8empty hd
  · intro f l χ hf hfB hl hl3 hp ho
    letI : NeZero f := ⟨hf⟩
    exact FM06.OddScale.B3Y2.completeOdd hfB χ hl hl3 ho hp
#print axioms band1

theorem band2 {n : ℕ} [NeZero n] (hnA : 4≤n) (hnB : n≤5) :
    ¬ generationFails n 3 := by
  apply boundedGenerationFromConductorBudgets 5 n 3 hnB
  · intro f χ hf hp ho hd
    letI : NeZero f := ⟨hf⟩
    exact primitiveQuadraticCostExcluded χ hp ho
      (Nat.pos_of_ne_zero (NeZero.ne n)) hnA hnB
      (b2_0_24ps.map SignTable.p) (b2_0_24ts.map SignTable.p)
      b2_0_24nodup b2_0_24primeComplete (by decide)
      (fun q hq => of_decide_eq_true (List.all_eq_true.mp b2_0_24period q hq))
      b2_0_24empty hd
  · intro f l χ hf hfB hl hl3 hp ho
    letI : NeZero f := ⟨hf⟩
    exact FM06.OddScale.B5Y3.completeOdd hfB χ hl hl3 ho hp
#print axioms band2

theorem band3 {n : ℕ} [NeZero n] (hnA : 6≤n) (hnB : n≤11) :
    ¬ generationFails n 5 := by
  apply boundedGenerationFromConductorBudgets 11 n 5 hnB
  · intro f χ hf hp ho hd
    letI : NeZero f := ⟨hf⟩
    exact primitiveQuadraticCostExcluded χ hp ho
      (Nat.pos_of_ne_zero (NeZero.ne n)) hnA hnB
      (b3_0_120ps.map SignTable.p) (b3_0_120ts.map SignTable.p)
      b3_0_120nodup b3_0_120primeComplete (by decide)
      (fun q hq => of_decide_eq_true (List.all_eq_true.mp b3_0_120period q hq))
      b3_0_120empty hd
  · intro f l χ hf hfB hl hl3 hp ho
    letI : NeZero f := ⟨hf⟩
    exact FM06.OddScale.B11Y5.completeOdd hfB χ hl hl3 ho hp
#print axioms band3

theorem band4 {n : ℕ} [NeZero n] (hnA : 12≤n) (hnB : n≤19) :
    ¬ generationFails n 7 := by
  apply boundedGenerationFromConductorBudgets 19 n 7 hnB
  · intro f χ hf hp ho hd
    letI : NeZero f := ⟨hf⟩
    exact primitiveQuadraticCostExcluded χ hp ho
      (Nat.pos_of_ne_zero (NeZero.ne n)) hnA hnB
      (b4_0_840ps.map SignTable.p) (b4_0_840ts.map SignTable.p)
      b4_0_840nodup b4_0_840primeComplete (by decide)
      (fun q hq => of_decide_eq_true (List.all_eq_true.mp b4_0_840period q hq))
      b4_0_840empty hd
  · intro f l χ hf hfB hl hl3 hp ho
    letI : NeZero f := ⟨hf⟩
    exact FM06.OddScale.B19Y7.completeOdd hfB χ hl hl3 ho hp
#print axioms band4

theorem band5 {n : ℕ} [NeZero n] (hnA : 20≤n) (hnB : n≤69) :
    ¬ generationFails n 13 := by
  apply boundedGenerationFromConductorBudgets 69 n 13 hnB
  · intro f χ hf hp ho hd
    letI : NeZero f := ⟨hf⟩
    exact primitiveQuadraticCostExcluded χ hp ho
      (Nat.pos_of_ne_zero (NeZero.ne n)) hnA hnB
      (b5_0_840ps.map SignTable.p) (b5_0_840ts.map SignTable.p)
      b5_0_840nodup b5_0_840primeComplete (by decide)
      (fun q hq => of_decide_eq_true (List.all_eq_true.mp b5_0_840period q hq))
      b5_0_840empty hd
  · intro f l χ hf hfB hl hl3 hp ho
    letI : NeZero f := ⟨hf⟩
    exact FM06.OddScale.B69Y13.completeOdd hfB χ hl hl3 ho hp
#print axioms band5

theorem band6 {n : ℕ} [NeZero n] (hnA : 70≤n) (hnB : n≤713) :
    ¬ generationFails n 29 := by
  apply boundedGenerationFromConductorBudgets 713 n 29 hnB
  · intro f χ hf hp ho hd
    letI : NeZero f := ⟨hf⟩
    exact primitiveQuadraticCostExcluded χ hp ho
      (Nat.pos_of_ne_zero (NeZero.ne n)) hnA hnB
      (b6_0_840ps.map SignTable.p) (b6_0_840ts.map SignTable.p)
      b6_0_840nodup b6_0_840primeComplete (by decide)
      (fun q hq => of_decide_eq_true (List.all_eq_true.mp b6_0_840period q hq))
      b6_0_840empty hd
  · intro f l χ hf hfB hl hl3 hp ho
    letI : NeZero f := ⟨hf⟩
    exact FM06.OddScale.B713Y29.completeOdd hfB χ hl hl3 ho hp
#print axioms band6

theorem band7 {n : ℕ} [NeZero n] (hnA : 714≤n) (hnB : n≤22901) :
    ¬ generationFails n 71 := by
  apply boundedGenerationFromConductorBudgets 22901 n 71 hnB
  · intro f χ hf hp ho hd
    letI : NeZero f := ⟨hf⟩
    exact primitiveQuadraticCostExcluded χ hp ho
      (Nat.pos_of_ne_zero (NeZero.ne n)) hnA hnB
      (b7_0_9240ps.map SignTable.p) (b7_0_9240ts.map SignTable.p)
      b7_0_9240nodup b7_0_9240primeComplete (by decide)
      (fun q hq => of_decide_eq_true (List.all_eq_true.mp b7_0_9240period q hq))
      b7_0_9240empty hd
  · intro f l χ hf hfB hl hl3 hp ho
    letI : NeZero f := ⟨hf⟩
    exact FM06.OddScale.B22901Y71.completeOdd hfB χ hl hl3 ho hp
#print axioms band7
end FM06.SmallBandIntegration
