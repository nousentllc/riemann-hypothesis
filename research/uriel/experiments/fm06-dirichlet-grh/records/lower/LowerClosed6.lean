import CertifiedFamily6_00
import CertifiedFamily6_01
import ChunkTools
namespace FM06.Lower.C6
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem push {p : Nat × Nat} {xs : BlockList} (h : blockOK 1024 p.1 p.2 = true) (ht : accepted 1024 xs) : accepted 1024 (p::xs) := by
  intro z hz; rcases List.mem_cons.mp hz with rfl|hm; exact h; exact ht z hm
theorem join {xs ys : BlockList} (a : accepted 1024 xs) (b : accepted 1024 ys) : accepted 1024 (xs++ys) := by
  intro z hz; exact (List.mem_append.mp hz).elim (a z) (b z)
def part0 : BlockList := N447.blocks
theorem partOK0 : accepted 1024 part0 := N447.all_blocks
def part1 : BlockList := N448.blocks
theorem partOK1 : accepted 1024 part1 := N448.all_blocks
def part2 : BlockList := N449.blocks
theorem partOK2 : accepted 1024 part2 := N449.all_blocks
def part3 : BlockList := N450.blocks
theorem partOK3 : accepted 1024 part3 := N450.all_blocks
def part4 : BlockList := N451.blocks
theorem partOK4 : accepted 1024 part4 := N451.all_blocks
def part5 : BlockList := N452.blocks
theorem partOK5 : accepted 1024 part5 := N452.all_blocks
def part6 : BlockList := N453.blocks
theorem partOK6 : accepted 1024 part6 := N453.all_blocks
def part7 : BlockList := N454.blocks
theorem partOK7 : accepted 1024 part7 := N454.all_blocks
def part8 : BlockList := N455.blocks
theorem partOK8 : accepted 1024 part8 := N455.all_blocks
def part9 : BlockList := N456.blocks
theorem partOK9 : accepted 1024 part9 := N456.all_blocks
def part10 : BlockList := N457.blocks
theorem partOK10 : accepted 1024 part10 := N457.all_blocks
def part11 : BlockList := N458.blocks
theorem partOK11 : accepted 1024 part11 := N458.all_blocks
def part12 : BlockList := N459.blocks
theorem partOK12 : accepted 1024 part12 := N459.all_blocks
def part13 : BlockList := N460.blocks
theorem partOK13 : accepted 1024 part13 := N460.all_blocks
def part14 : BlockList := N461.blocks
theorem partOK14 : accepted 1024 part14 := N461.all_blocks
def part15 : BlockList := N462.blocks
theorem partOK15 : accepted 1024 part15 := N462.all_blocks
def part16 : BlockList := N463.blocks
theorem partOK16 : accepted 1024 part16 := N463.all_blocks
def part17 : BlockList := N464.blocks
theorem partOK17 : accepted 1024 part17 := N464.all_blocks
def schedule : BlockList := ((((part0 ++ part1) ++ (part2 ++ part3)) ++ ((part4 ++ part5) ++ (part6 ++ (part7 ++ part8)))) ++ (((part9 ++ part10) ++ (part11 ++ part12)) ++ ((part13 ++ part14) ++ (part15 ++ (part16 ++ part17)))))
theorem all_blocks : accepted 1024 schedule := (join (join (join (join partOK0 partOK1) (join partOK2 partOK3)) (join (join partOK4 partOK5) (join partOK6 (join partOK7 partOK8)))) (join (join (join partOK9 partOK10) (join partOK11 partOK12)) (join (join partOK13 partOK14) (join partOK15 (join partOK16 partOK17)))))
theorem row_count : schedule.length = 295 := by decide +kernel
theorem closed : checkChunk 1024 10 3145728 4194304 = true :=
  chunk_of_linked _ _ _ _ schedule (by decide) (by decide) (by decide +kernel) all_blocks (by rw [row_count]; decide)
theorem sound : ∀ q : Nat, 3145728 ≤ q → q < 4194304 → LLS.Good2 q := checkChunk_sound closed
#check closed
#check sound
#print axioms all_blocks
#print axioms row_count
#print axioms closed
#print axioms sound
end FM06.Lower.C6
