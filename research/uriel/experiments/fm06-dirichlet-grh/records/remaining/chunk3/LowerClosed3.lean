import ProofFamily3_00
import ProofFamily3_01
import ProofFamily3_02
import ProofFamily3_03
import ProofFamily3_04
import ProofFamily3_05
import ProofFamily3_06
import ProofFamily3_07
import ProofFamily3_08
import ProofFamily3_09
import ProofFamily3_10
import ProofFamily3_11
import ProofFamily3_12
import ProofFamily3_13
import ProofFamily3_14
import ProofFamily3_15
import ProofFamily3_16
import ProofFamily3_17
import ProofFamily3_18
import ProofFamily3_19
import ChunkTools
namespace FM06.Lower.C3
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem push {p : Nat × Nat} {xs : BlockList} (h : blockOK 1024 p.1 p.2 = true) (ht : accepted 1024 xs) : accepted 1024 (p::xs) := by
  intro z hz; rcases List.mem_cons.mp hz with rfl|hm; exact h; exact ht z hm
theorem join {xs ys : BlockList} (a : accepted 1024 xs) (b : accepted 1024 ys) : accepted 1024 (xs++ys) := by
  intro z hz; exact (List.mem_append.mp hz).elim (a z) (b z)
def part0 : BlockList := N346.blocks
theorem partOK0 : accepted 1024 part0 := N346.all_blocks
def part1 : BlockList := N347.blocks
theorem partOK1 : accepted 1024 part1 := N347.all_blocks
def part2 : BlockList := N348.blocks
theorem partOK2 : accepted 1024 part2 := N348.all_blocks
def part3 : BlockList := N349.blocks
theorem partOK3 : accepted 1024 part3 := N349.all_blocks
def part4 : BlockList := N350.blocks
theorem partOK4 : accepted 1024 part4 := N350.all_blocks
def part5 : BlockList := N351.blocks
theorem partOK5 : accepted 1024 part5 := N351.all_blocks
def part6 : BlockList := N352.blocks
theorem partOK6 : accepted 1024 part6 := N352.all_blocks
def part7 : BlockList := N353.blocks
theorem partOK7 : accepted 1024 part7 := N353.all_blocks
def part8 : BlockList := N354.blocks
theorem partOK8 : accepted 1024 part8 := N354.all_blocks
def part9 : BlockList := N355.blocks
theorem partOK9 : accepted 1024 part9 := N355.all_blocks
def part10 : BlockList := N356.blocks
theorem partOK10 : accepted 1024 part10 := N356.all_blocks
def part11 : BlockList := N357.blocks
theorem partOK11 : accepted 1024 part11 := N357.all_blocks
def part12 : BlockList := N358.blocks
theorem partOK12 : accepted 1024 part12 := N358.all_blocks
def part13 : BlockList := N359.blocks
theorem partOK13 : accepted 1024 part13 := N359.all_blocks
def part14 : BlockList := N360.blocks
theorem partOK14 : accepted 1024 part14 := N360.all_blocks
def part15 : BlockList := N361.blocks
theorem partOK15 : accepted 1024 part15 := N361.all_blocks
def part16 : BlockList := N362.blocks
theorem partOK16 : accepted 1024 part16 := N362.all_blocks
def part17 : BlockList := N363.blocks
theorem partOK17 : accepted 1024 part17 := N363.all_blocks
def part18 : BlockList := N364.blocks
theorem partOK18 : accepted 1024 part18 := N364.all_blocks
def part19 : BlockList := N365.blocks
theorem partOK19 : accepted 1024 part19 := N365.all_blocks
def part20 : BlockList := N366.blocks
theorem partOK20 : accepted 1024 part20 := N366.all_blocks
def part21 : BlockList := N367.blocks
theorem partOK21 : accepted 1024 part21 := N367.all_blocks
def part22 : BlockList := N368.blocks
theorem partOK22 : accepted 1024 part22 := N368.all_blocks
def part23 : BlockList := N369.blocks
theorem partOK23 : accepted 1024 part23 := N369.all_blocks
def part24 : BlockList := N370.blocks
theorem partOK24 : accepted 1024 part24 := N370.all_blocks
def part25 : BlockList := N371.blocks
theorem partOK25 : accepted 1024 part25 := N371.all_blocks
def part26 : BlockList := N372.blocks
theorem partOK26 : accepted 1024 part26 := N372.all_blocks
def part27 : BlockList := N373.blocks
theorem partOK27 : accepted 1024 part27 := N373.all_blocks
def part28 : BlockList := N374.blocks
theorem partOK28 : accepted 1024 part28 := N374.all_blocks
def part29 : BlockList := N375.blocks
theorem partOK29 : accepted 1024 part29 := N375.all_blocks
def part30 : BlockList := N376.blocks
theorem partOK30 : accepted 1024 part30 := N376.all_blocks
def part31 : BlockList := N377.blocks
theorem partOK31 : accepted 1024 part31 := N377.all_blocks
def part32 : BlockList := N378.blocks
theorem partOK32 : accepted 1024 part32 := N378.all_blocks
def part33 : BlockList := N379.blocks
theorem partOK33 : accepted 1024 part33 := N379.all_blocks
def part34 : BlockList := N380.blocks
theorem partOK34 : accepted 1024 part34 := N380.all_blocks
def part35 : BlockList := N381.blocks
theorem partOK35 : accepted 1024 part35 := N381.all_blocks
def part36 : BlockList := N382.blocks
theorem partOK36 : accepted 1024 part36 := N382.all_blocks
def part37 : BlockList := N383.blocks
theorem partOK37 : accepted 1024 part37 := N383.all_blocks
def part38 : BlockList := N384.blocks
theorem partOK38 : accepted 1024 part38 := N384.all_blocks
def schedule : BlockList := (((((part0 ++ part1) ++ (part2 ++ part3)) ++ ((part4 ++ part5) ++ (part6 ++ (part7 ++ part8)))) ++ (((part9 ++ part10) ++ (part11 ++ (part12 ++ part13))) ++ ((part14 ++ part15) ++ (part16 ++ (part17 ++ part18))))) ++ ((((part19 ++ part20) ++ (part21 ++ (part22 ++ part23))) ++ ((part24 ++ part25) ++ (part26 ++ (part27 ++ part28)))) ++ (((part29 ++ part30) ++ (part31 ++ (part32 ++ part33))) ++ ((part34 ++ part35) ++ (part36 ++ (part37 ++ part38))))))
theorem all_blocks : accepted 1024 schedule := (join (join (join (join (join partOK0 partOK1) (join partOK2 partOK3)) (join (join partOK4 partOK5) (join partOK6 (join partOK7 partOK8)))) (join (join (join partOK9 partOK10) (join partOK11 (join partOK12 partOK13))) (join (join partOK14 partOK15) (join partOK16 (join partOK17 partOK18))))) (join (join (join (join partOK19 partOK20) (join partOK21 (join partOK22 partOK23))) (join (join partOK24 partOK25) (join partOK26 (join partOK27 partOK28)))) (join (join (join partOK29 partOK30) (join partOK31 (join partOK32 partOK33))) (join (join partOK34 partOK35) (join partOK36 (join partOK37 partOK38))))))
theorem row_count : schedule.length = 711 := by decide +kernel
theorem closed : checkChunk 1024 10 524288 1048576 = true :=
  chunk_of_linked _ _ _ _ schedule (by decide) (by decide) (by decide +kernel) all_blocks (by rw [row_count]; decide)
theorem sound : ∀ q : Nat, 524288 ≤ q → q < 1048576 → LLS.Good2 q := checkChunk_sound closed
#check closed
#check sound
#print axioms all_blocks
#print axioms row_count
#print axioms closed
#print axioms sound
end FM06.Lower.C3
