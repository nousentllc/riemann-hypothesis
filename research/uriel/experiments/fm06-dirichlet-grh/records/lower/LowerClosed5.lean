import CertifiedFamily5_00
import CertifiedFamily5_01
import ChunkTools
namespace FM06.Lower.C5
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem push {p : Nat × Nat} {xs : BlockList} (h : blockOK 1024 p.1 p.2 = true) (ht : accepted 1024 xs) : accepted 1024 (p::xs) := by
  intro z hz; rcases List.mem_cons.mp hz with rfl|hm; exact h; exact ht z hm
theorem join {xs ys : BlockList} (a : accepted 1024 xs) (b : accepted 1024 ys) : accepted 1024 (xs++ys) := by
  intro z hz; exact (List.mem_append.mp hz).elim (a z) (b z)
def part0 : BlockList := N423.blocks
theorem partOK0 : accepted 1024 part0 := N423.all_blocks
def part1 : BlockList := N424.blocks
theorem partOK1 : accepted 1024 part1 := N424.all_blocks
def part2 : BlockList := N425.blocks
theorem partOK2 : accepted 1024 part2 := N425.all_blocks
def part3 : BlockList := N426.blocks
theorem partOK3 : accepted 1024 part3 := N426.all_blocks
def part4 : BlockList := N427.blocks
theorem partOK4 : accepted 1024 part4 := N427.all_blocks
def part5 : BlockList := N428.blocks
theorem partOK5 : accepted 1024 part5 := N428.all_blocks
def part6 : BlockList := N429.blocks
theorem partOK6 : accepted 1024 part6 := N429.all_blocks
def part7 : BlockList := N430.blocks
theorem partOK7 : accepted 1024 part7 := N430.all_blocks
def part8 : BlockList := N431.blocks
theorem partOK8 : accepted 1024 part8 := N431.all_blocks
def part9 : BlockList := N432.blocks
theorem partOK9 : accepted 1024 part9 := N432.all_blocks
def part10 : BlockList := N433.blocks
theorem partOK10 : accepted 1024 part10 := N433.all_blocks
def part11 : BlockList := N434.blocks
theorem partOK11 : accepted 1024 part11 := N434.all_blocks
def part12 : BlockList := N435.blocks
theorem partOK12 : accepted 1024 part12 := N435.all_blocks
def part13 : BlockList := N436.blocks
theorem partOK13 : accepted 1024 part13 := N436.all_blocks
def part14 : BlockList := N437.blocks
theorem partOK14 : accepted 1024 part14 := N437.all_blocks
def part15 : BlockList := N438.blocks
theorem partOK15 : accepted 1024 part15 := N438.all_blocks
def part16 : BlockList := N439.blocks
theorem partOK16 : accepted 1024 part16 := N439.all_blocks
def part17 : BlockList := N440.blocks
theorem partOK17 : accepted 1024 part17 := N440.all_blocks
def part18 : BlockList := N441.blocks
theorem partOK18 : accepted 1024 part18 := N441.all_blocks
def part19 : BlockList := N442.blocks
theorem partOK19 : accepted 1024 part19 := N442.all_blocks
def part20 : BlockList := N443.blocks
theorem partOK20 : accepted 1024 part20 := N443.all_blocks
def part21 : BlockList := N444.blocks
theorem partOK21 : accepted 1024 part21 := N444.all_blocks
def part22 : BlockList := N445.blocks
theorem partOK22 : accepted 1024 part22 := N445.all_blocks
def part23 : BlockList := N446.blocks
theorem partOK23 : accepted 1024 part23 := N446.all_blocks
def part24 : BlockList := N447.blocks
theorem partOK24 : accepted 1024 part24 := N447.all_blocks
def schedule : BlockList := ((((part0 ++ (part1 ++ part2)) ++ (part3 ++ (part4 ++ part5))) ++ ((part6 ++ (part7 ++ part8)) ++ (part9 ++ (part10 ++ part11)))) ++ (((part12 ++ (part13 ++ part14)) ++ (part15 ++ (part16 ++ part17))) ++ ((part18 ++ (part19 ++ part20)) ++ ((part21 ++ part22) ++ (part23 ++ part24)))))
theorem all_blocks : accepted 1024 schedule := (join (join (join (join partOK0 (join partOK1 partOK2)) (join partOK3 (join partOK4 partOK5))) (join (join partOK6 (join partOK7 partOK8)) (join partOK9 (join partOK10 partOK11)))) (join (join (join partOK12 (join partOK13 partOK14)) (join partOK15 (join partOK16 partOK17))) (join (join partOK18 (join partOK19 partOK20)) (join (join partOK21 partOK22) (join partOK23 partOK24)))))
theorem row_count : schedule.length = 416 := by decide +kernel
theorem closed : checkChunk 1024 10 2097152 3145728 = true :=
  chunk_of_linked _ _ _ _ schedule (by decide) (by decide) (by decide +kernel) all_blocks (by rw [row_count]; decide)
theorem sound : ∀ q : Nat, 2097152 ≤ q → q < 3145728 → LLS.Good2 q := checkChunk_sound closed
#check closed
#check sound
#print axioms all_blocks
#print axioms row_count
#print axioms closed
#print axioms sound
end FM06.Lower.C5
