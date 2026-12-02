import ProofFamily1_00
import ProofFamily1_01
import ProofFamily1_02
import ProofFamily1_03
import ProofFamily1_04
import ProofFamily1_05
import ProofFamily1_06
import ProofFamily1_07
import ProofFamily1_08
import ProofFamily1_09
import ProofFamily1_10
import ProofFamily1_11
import ProofFamily1_12
import ProofFamily1_13
import ProofFamily1_14
import ProofFamily1_15
import ProofFamily1_16
import ProofFamily1_17
import ChunkTools
namespace FM06.Lower.C1
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem push {p : Nat × Nat} {xs : BlockList} (h : blockOK 1024 p.1 p.2 = true) (ht : accepted 1024 xs) : accepted 1024 (p::xs) := by
  intro z hz; rcases List.mem_cons.mp hz with rfl|hm; exact h; exact ht z hm
theorem join {xs ys : BlockList} (a : accepted 1024 xs) (b : accepted 1024 ys) : accepted 1024 (xs++ys) := by
  intro z hz; exact (List.mem_append.mp hz).elim (a z) (b z)
def part0 : BlockList := N277.blocks
theorem partOK0 : accepted 1024 part0 := N277.all_blocks
def part1 : BlockList := N278.blocks
theorem partOK1 : accepted 1024 part1 := N278.all_blocks
def part2 : BlockList := N279.blocks
theorem partOK2 : accepted 1024 part2 := N279.all_blocks
def part3 : BlockList := N280.blocks
theorem partOK3 : accepted 1024 part3 := N280.all_blocks
def part4 : BlockList := N281.blocks
theorem partOK4 : accepted 1024 part4 := N281.all_blocks
def part5 : BlockList := N282.blocks
theorem partOK5 : accepted 1024 part5 := N282.all_blocks
def part6 : BlockList := N283.blocks
theorem partOK6 : accepted 1024 part6 := N283.all_blocks
def part7 : BlockList := N284.blocks
theorem partOK7 : accepted 1024 part7 := N284.all_blocks
def part8 : BlockList := N285.blocks
theorem partOK8 : accepted 1024 part8 := N285.all_blocks
def part9 : BlockList := N286.blocks
theorem partOK9 : accepted 1024 part9 := N286.all_blocks
def part10 : BlockList := N287.blocks
theorem partOK10 : accepted 1024 part10 := N287.all_blocks
def part11 : BlockList := N288.blocks
theorem partOK11 : accepted 1024 part11 := N288.all_blocks
def part12 : BlockList := N289.blocks
theorem partOK12 : accepted 1024 part12 := N289.all_blocks
def part13 : BlockList := N290.blocks
theorem partOK13 : accepted 1024 part13 := N290.all_blocks
def part14 : BlockList := N291.blocks
theorem partOK14 : accepted 1024 part14 := N291.all_blocks
def part15 : BlockList := N292.blocks
theorem partOK15 : accepted 1024 part15 := N292.all_blocks
def part16 : BlockList := N293.blocks
theorem partOK16 : accepted 1024 part16 := N293.all_blocks
def part17 : BlockList := N294.blocks
theorem partOK17 : accepted 1024 part17 := N294.all_blocks
def part18 : BlockList := N295.blocks
theorem partOK18 : accepted 1024 part18 := N295.all_blocks
def part19 : BlockList := N296.blocks
theorem partOK19 : accepted 1024 part19 := N296.all_blocks
def part20 : BlockList := N297.blocks
theorem partOK20 : accepted 1024 part20 := N297.all_blocks
def part21 : BlockList := N298.blocks
theorem partOK21 : accepted 1024 part21 := N298.all_blocks
def part22 : BlockList := N299.blocks
theorem partOK22 : accepted 1024 part22 := N299.all_blocks
def part23 : BlockList := N300.blocks
theorem partOK23 : accepted 1024 part23 := N300.all_blocks
def part24 : BlockList := N301.blocks
theorem partOK24 : accepted 1024 part24 := N301.all_blocks
def part25 : BlockList := N302.blocks
theorem partOK25 : accepted 1024 part25 := N302.all_blocks
def part26 : BlockList := N303.blocks
theorem partOK26 : accepted 1024 part26 := N303.all_blocks
def part27 : BlockList := N304.blocks
theorem partOK27 : accepted 1024 part27 := N304.all_blocks
def part28 : BlockList := N305.blocks
theorem partOK28 : accepted 1024 part28 := N305.all_blocks
def part29 : BlockList := N306.blocks
theorem partOK29 : accepted 1024 part29 := N306.all_blocks
def part30 : BlockList := N307.blocks
theorem partOK30 : accepted 1024 part30 := N307.all_blocks
def part31 : BlockList := N308.blocks
theorem partOK31 : accepted 1024 part31 := N308.all_blocks
def part32 : BlockList := N309.blocks
theorem partOK32 : accepted 1024 part32 := N309.all_blocks
def part33 : BlockList := N310.blocks
theorem partOK33 : accepted 1024 part33 := N310.all_blocks
def part34 : BlockList := N311.blocks
theorem partOK34 : accepted 1024 part34 := N311.all_blocks
def schedule : BlockList := (((((part0 ++ part1) ++ (part2 ++ part3)) ++ ((part4 ++ part5) ++ (part6 ++ part7))) ++ (((part8 ++ part9) ++ (part10 ++ part11)) ++ ((part12 ++ part13) ++ (part14 ++ (part15 ++ part16))))) ++ ((((part17 ++ part18) ++ (part19 ++ part20)) ++ ((part21 ++ part22) ++ (part23 ++ (part24 ++ part25)))) ++ (((part26 ++ part27) ++ (part28 ++ part29)) ++ ((part30 ++ part31) ++ (part32 ++ (part33 ++ part34))))))
theorem all_blocks : accepted 1024 schedule := (join (join (join (join (join partOK0 partOK1) (join partOK2 partOK3)) (join (join partOK4 partOK5) (join partOK6 partOK7))) (join (join (join partOK8 partOK9) (join partOK10 partOK11)) (join (join partOK12 partOK13) (join partOK14 (join partOK15 partOK16))))) (join (join (join (join partOK17 partOK18) (join partOK19 partOK20)) (join (join partOK21 partOK22) (join partOK23 (join partOK24 partOK25)))) (join (join (join partOK26 partOK27) (join partOK28 partOK29)) (join (join partOK30 partOK31) (join partOK32 (join partOK33 partOK34))))))
theorem row_count : schedule.length = 713 := by decide +kernel
theorem closed : checkChunk 1024 10 131072 262144 = true :=
  chunk_of_linked _ _ _ _ schedule (by decide) (by decide) (by decide +kernel) all_blocks (by rw [row_count]; decide)
theorem sound : ∀ q : Nat, 131072 ≤ q → q < 262144 → LLS.Good2 q := checkChunk_sound closed
#check closed
#check sound
#print axioms all_blocks
#print axioms row_count
#print axioms closed
#print axioms sound
end FM06.Lower.C1
