import ProofFamily2_00
import ProofFamily2_01
import ProofFamily2_02
import ProofFamily2_03
import ProofFamily2_04
import ProofFamily2_05
import ProofFamily2_06
import ProofFamily2_07
import ProofFamily2_08
import ProofFamily2_09
import ProofFamily2_10
import ProofFamily2_11
import ProofFamily2_12
import ProofFamily2_13
import ProofFamily2_14
import ProofFamily2_15
import ProofFamily2_16
import ProofFamily2_17
import ChunkTools
namespace FM06.Lower.C2
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem push {p : Nat × Nat} {xs : BlockList} (h : blockOK 1024 p.1 p.2 = true) (ht : accepted 1024 xs) : accepted 1024 (p::xs) := by
  intro z hz; rcases List.mem_cons.mp hz with rfl|hm; exact h; exact ht z hm
theorem join {xs ys : BlockList} (a : accepted 1024 xs) (b : accepted 1024 ys) : accepted 1024 (xs++ys) := by
  intro z hz; exact (List.mem_append.mp hz).elim (a z) (b z)
def part0 : BlockList := N311.blocks
theorem partOK0 : accepted 1024 part0 := N311.all_blocks
def part1 : BlockList := N312.blocks
theorem partOK1 : accepted 1024 part1 := N312.all_blocks
def part2 : BlockList := N313.blocks
theorem partOK2 : accepted 1024 part2 := N313.all_blocks
def part3 : BlockList := N314.blocks
theorem partOK3 : accepted 1024 part3 := N314.all_blocks
def part4 : BlockList := N315.blocks
theorem partOK4 : accepted 1024 part4 := N315.all_blocks
def part5 : BlockList := N316.blocks
theorem partOK5 : accepted 1024 part5 := N316.all_blocks
def part6 : BlockList := N317.blocks
theorem partOK6 : accepted 1024 part6 := N317.all_blocks
def part7 : BlockList := N318.blocks
theorem partOK7 : accepted 1024 part7 := N318.all_blocks
def part8 : BlockList := N319.blocks
theorem partOK8 : accepted 1024 part8 := N319.all_blocks
def part9 : BlockList := N320.blocks
theorem partOK9 : accepted 1024 part9 := N320.all_blocks
def part10 : BlockList := N321.blocks
theorem partOK10 : accepted 1024 part10 := N321.all_blocks
def part11 : BlockList := N322.blocks
theorem partOK11 : accepted 1024 part11 := N322.all_blocks
def part12 : BlockList := N323.blocks
theorem partOK12 : accepted 1024 part12 := N323.all_blocks
def part13 : BlockList := N324.blocks
theorem partOK13 : accepted 1024 part13 := N324.all_blocks
def part14 : BlockList := N325.blocks
theorem partOK14 : accepted 1024 part14 := N325.all_blocks
def part15 : BlockList := N326.blocks
theorem partOK15 : accepted 1024 part15 := N326.all_blocks
def part16 : BlockList := N327.blocks
theorem partOK16 : accepted 1024 part16 := N327.all_blocks
def part17 : BlockList := N328.blocks
theorem partOK17 : accepted 1024 part17 := N328.all_blocks
def part18 : BlockList := N329.blocks
theorem partOK18 : accepted 1024 part18 := N329.all_blocks
def part19 : BlockList := N330.blocks
theorem partOK19 : accepted 1024 part19 := N330.all_blocks
def part20 : BlockList := N331.blocks
theorem partOK20 : accepted 1024 part20 := N331.all_blocks
def part21 : BlockList := N332.blocks
theorem partOK21 : accepted 1024 part21 := N332.all_blocks
def part22 : BlockList := N333.blocks
theorem partOK22 : accepted 1024 part22 := N333.all_blocks
def part23 : BlockList := N334.blocks
theorem partOK23 : accepted 1024 part23 := N334.all_blocks
def part24 : BlockList := N335.blocks
theorem partOK24 : accepted 1024 part24 := N335.all_blocks
def part25 : BlockList := N336.blocks
theorem partOK25 : accepted 1024 part25 := N336.all_blocks
def part26 : BlockList := N337.blocks
theorem partOK26 : accepted 1024 part26 := N337.all_blocks
def part27 : BlockList := N338.blocks
theorem partOK27 : accepted 1024 part27 := N338.all_blocks
def part28 : BlockList := N339.blocks
theorem partOK28 : accepted 1024 part28 := N339.all_blocks
def part29 : BlockList := N340.blocks
theorem partOK29 : accepted 1024 part29 := N340.all_blocks
def part30 : BlockList := N341.blocks
theorem partOK30 : accepted 1024 part30 := N341.all_blocks
def part31 : BlockList := N342.blocks
theorem partOK31 : accepted 1024 part31 := N342.all_blocks
def part32 : BlockList := N343.blocks
theorem partOK32 : accepted 1024 part32 := N343.all_blocks
def part33 : BlockList := N344.blocks
theorem partOK33 : accepted 1024 part33 := N344.all_blocks
def part34 : BlockList := N345.blocks
theorem partOK34 : accepted 1024 part34 := N345.all_blocks
def part35 : BlockList := N346.blocks
theorem partOK35 : accepted 1024 part35 := N346.all_blocks
def schedule : BlockList := (((((part0 ++ part1) ++ (part2 ++ part3)) ++ ((part4 ++ part5) ++ (part6 ++ (part7 ++ part8)))) ++ (((part9 ++ part10) ++ (part11 ++ part12)) ++ ((part13 ++ part14) ++ (part15 ++ (part16 ++ part17))))) ++ ((((part18 ++ part19) ++ (part20 ++ part21)) ++ ((part22 ++ part23) ++ (part24 ++ (part25 ++ part26)))) ++ (((part27 ++ part28) ++ (part29 ++ part30)) ++ ((part31 ++ part32) ++ (part33 ++ (part34 ++ part35))))))
theorem all_blocks : accepted 1024 schedule := (join (join (join (join (join partOK0 partOK1) (join partOK2 partOK3)) (join (join partOK4 partOK5) (join partOK6 (join partOK7 partOK8)))) (join (join (join partOK9 partOK10) (join partOK11 partOK12)) (join (join partOK13 partOK14) (join partOK15 (join partOK16 partOK17))))) (join (join (join (join partOK18 partOK19) (join partOK20 partOK21)) (join (join partOK22 partOK23) (join partOK24 (join partOK25 partOK26)))) (join (join (join partOK27 partOK28) (join partOK29 partOK30)) (join (join partOK31 partOK32) (join partOK33 (join partOK34 partOK35))))))
theorem row_count : schedule.length = 712 := by decide +kernel
theorem closed : checkChunk 1024 10 262144 524288 = true :=
  chunk_of_linked _ _ _ _ schedule (by decide) (by decide) (by decide +kernel) all_blocks (by rw [row_count]; decide)
theorem sound : ∀ q : Nat, 262144 ≤ q → q < 524288 → LLS.Good2 q := checkChunk_sound closed
#check closed
#check sound
#print axioms all_blocks
#print axioms row_count
#print axioms closed
#print axioms sound
end FM06.Lower.C2
