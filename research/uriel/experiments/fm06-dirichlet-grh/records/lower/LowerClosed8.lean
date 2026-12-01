import CertifiedFamily8_00
import CertifiedFamily8_01
import ChunkTools
namespace FM06.Lower.C8
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem push {p : Nat × Nat} {xs : BlockList} (h : blockOK 1024 p.1 p.2 = true) (ht : accepted 1024 xs) : accepted 1024 (p::xs) := by
  intro z hz; rcases List.mem_cons.mp hz with rfl|hm; exact h; exact ht z hm
theorem join {xs ys : BlockList} (a : accepted 1024 xs) (b : accepted 1024 ys) : accepted 1024 (xs++ys) := by
  intro z hz; exact (List.mem_append.mp hz).elim (a z) (b z)
def part0 : BlockList := N490.blocks
theorem partOK0 : accepted 1024 part0 := N490.all_blocks
def part1 : BlockList := N491.blocks
theorem partOK1 : accepted 1024 part1 := N491.all_blocks
def part2 : BlockList := N492.blocks
theorem partOK2 : accepted 1024 part2 := N492.all_blocks
def part3 : BlockList := N493.blocks
theorem partOK3 : accepted 1024 part3 := N493.all_blocks
def part4 : BlockList := N494.blocks
theorem partOK4 : accepted 1024 part4 := N494.all_blocks
def part5 : BlockList := N495.blocks
theorem partOK5 : accepted 1024 part5 := N495.all_blocks
def part6 : BlockList := N496.blocks
theorem partOK6 : accepted 1024 part6 := N496.all_blocks
def part7 : BlockList := N497.blocks
theorem partOK7 : accepted 1024 part7 := N497.all_blocks
def part8 : BlockList := N498.blocks
theorem partOK8 : accepted 1024 part8 := N498.all_blocks
def part9 : BlockList := N499.blocks
theorem partOK9 : accepted 1024 part9 := N499.all_blocks
def part10 : BlockList := N500.blocks
theorem partOK10 : accepted 1024 part10 := N500.all_blocks
def part11 : BlockList := N501.blocks
theorem partOK11 : accepted 1024 part11 := N501.all_blocks
def part12 : BlockList := N502.blocks
theorem partOK12 : accepted 1024 part12 := N502.all_blocks
def part13 : BlockList := N503.blocks
theorem partOK13 : accepted 1024 part13 := N503.all_blocks
def part14 : BlockList := N504.blocks
theorem partOK14 : accepted 1024 part14 := N504.all_blocks
def part15 : BlockList := N505.blocks
theorem partOK15 : accepted 1024 part15 := N505.all_blocks
def part16 : BlockList := N506.blocks
theorem partOK16 : accepted 1024 part16 := N506.all_blocks
def part17 : BlockList := N507.blocks
theorem partOK17 : accepted 1024 part17 := N507.all_blocks
def part18 : BlockList := N508.blocks
theorem partOK18 : accepted 1024 part18 := N508.all_blocks
def schedule : BlockList := ((((part0 ++ part1) ++ (part2 ++ part3)) ++ ((part4 ++ part5) ++ (part6 ++ (part7 ++ part8)))) ++ (((part9 ++ part10) ++ (part11 ++ (part12 ++ part13))) ++ ((part14 ++ part15) ++ (part16 ++ (part17 ++ part18)))))
theorem all_blocks : accepted 1024 schedule := (join (join (join (join partOK0 partOK1) (join partOK2 partOK3)) (join (join partOK4 partOK5) (join partOK6 (join partOK7 partOK8)))) (join (join (join partOK9 partOK10) (join partOK11 (join partOK12 partOK13))) (join (join partOK14 partOK15) (join partOK16 (join partOK17 partOK18)))))
theorem row_count : schedule.length = 295 := by decide +kernel
theorem closed : checkChunk 1024 10 6291456 8388608 = true :=
  chunk_of_linked _ _ _ _ schedule (by decide) (by decide) (by decide +kernel) all_blocks (by rw [row_count]; decide)
theorem sound : ∀ q : Nat, 6291456 ≤ q → q < 8388608 → LLS.Good2 q := checkChunk_sound closed
#check closed
#check sound
#print axioms all_blocks
#print axioms row_count
#print axioms closed
#print axioms sound
end FM06.Lower.C8
