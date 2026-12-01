import CertifiedFamily7_00
import CertifiedFamily7_01
import ChunkTools
namespace FM06.Lower.C7
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem push {p : Nat × Nat} {xs : BlockList} (h : blockOK 1024 p.1 p.2 = true) (ht : accepted 1024 xs) : accepted 1024 (p::xs) := by
  intro z hz; rcases List.mem_cons.mp hz with rfl|hm; exact h; exact ht z hm
theorem join {xs ys : BlockList} (a : accepted 1024 xs) (b : accepted 1024 ys) : accepted 1024 (xs++ys) := by
  intro z hz; exact (List.mem_append.mp hz).elim (a z) (b z)
def part0 : BlockList := N465.blocks
theorem partOK0 : accepted 1024 part0 := N465.all_blocks
def part1 : BlockList := N466.blocks
theorem partOK1 : accepted 1024 part1 := N466.all_blocks
def part2 : BlockList := N467.blocks
theorem partOK2 : accepted 1024 part2 := N467.all_blocks
def part3 : BlockList := N468.blocks
theorem partOK3 : accepted 1024 part3 := N468.all_blocks
def part4 : BlockList := N469.blocks
theorem partOK4 : accepted 1024 part4 := N469.all_blocks
def part5 : BlockList := N470.blocks
theorem partOK5 : accepted 1024 part5 := N470.all_blocks
def part6 : BlockList := N471.blocks
theorem partOK6 : accepted 1024 part6 := N471.all_blocks
def part7 : BlockList := N472.blocks
theorem partOK7 : accepted 1024 part7 := N472.all_blocks
def part8 : BlockList := N473.blocks
theorem partOK8 : accepted 1024 part8 := N473.all_blocks
def part9 : BlockList := N474.blocks
theorem partOK9 : accepted 1024 part9 := N474.all_blocks
def part10 : BlockList := N475.blocks
theorem partOK10 : accepted 1024 part10 := N475.all_blocks
def part11 : BlockList := N476.blocks
theorem partOK11 : accepted 1024 part11 := N476.all_blocks
def part12 : BlockList := N477.blocks
theorem partOK12 : accepted 1024 part12 := N477.all_blocks
def part13 : BlockList := N478.blocks
theorem partOK13 : accepted 1024 part13 := N478.all_blocks
def part14 : BlockList := N479.blocks
theorem partOK14 : accepted 1024 part14 := N479.all_blocks
def part15 : BlockList := N480.blocks
theorem partOK15 : accepted 1024 part15 := N480.all_blocks
def part16 : BlockList := N481.blocks
theorem partOK16 : accepted 1024 part16 := N481.all_blocks
def part17 : BlockList := N482.blocks
theorem partOK17 : accepted 1024 part17 := N482.all_blocks
def part18 : BlockList := N483.blocks
theorem partOK18 : accepted 1024 part18 := N483.all_blocks
def part19 : BlockList := N484.blocks
theorem partOK19 : accepted 1024 part19 := N484.all_blocks
def part20 : BlockList := N485.blocks
theorem partOK20 : accepted 1024 part20 := N485.all_blocks
def part21 : BlockList := N486.blocks
theorem partOK21 : accepted 1024 part21 := N486.all_blocks
def part22 : BlockList := N487.blocks
theorem partOK22 : accepted 1024 part22 := N487.all_blocks
def part23 : BlockList := N488.blocks
theorem partOK23 : accepted 1024 part23 := N488.all_blocks
def part24 : BlockList := N489.blocks
theorem partOK24 : accepted 1024 part24 := N489.all_blocks
def part25 : BlockList := N490.blocks
theorem partOK25 : accepted 1024 part25 := N490.all_blocks
def schedule : BlockList := ((((part0 ++ (part1 ++ part2)) ++ (part3 ++ (part4 ++ part5))) ++ ((part6 ++ (part7 ++ part8)) ++ ((part9 ++ part10) ++ (part11 ++ part12)))) ++ (((part13 ++ (part14 ++ part15)) ++ (part16 ++ (part17 ++ part18))) ++ ((part19 ++ (part20 ++ part21)) ++ ((part22 ++ part23) ++ (part24 ++ part25)))))
theorem all_blocks : accepted 1024 schedule := (join (join (join (join partOK0 (join partOK1 partOK2)) (join partOK3 (join partOK4 partOK5))) (join (join partOK6 (join partOK7 partOK8)) (join (join partOK9 partOK10) (join partOK11 partOK12)))) (join (join (join partOK13 (join partOK14 partOK15)) (join partOK16 (join partOK17 partOK18))) (join (join partOK19 (join partOK20 partOK21)) (join (join partOK22 partOK23) (join partOK24 partOK25)))))
theorem row_count : schedule.length = 416 := by decide +kernel
theorem closed : checkChunk 1024 10 4194304 6291456 = true :=
  chunk_of_linked _ _ _ _ schedule (by decide) (by decide) (by decide +kernel) all_blocks (by rw [row_count]; decide)
theorem sound : ∀ q : Nat, 4194304 ≤ q → q < 6291456 → LLS.Good2 q := checkChunk_sound closed
#check closed
#check sound
#print axioms all_blocks
#print axioms row_count
#print axioms closed
#print axioms sound
end FM06.Lower.C7
