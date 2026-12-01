import LowerExtended
import ProofFamily4_00
import ProofFamily4_01
import ProofFamily4_02
import ProofFamily4_03
import ProofFamily4_04
import ProofFamily4_05
import ProofFamily4_06
import ProofFamily4_07
import ProofFamily4_08
import ProofFamily4_09
import ProofFamily4_10
import ProofFamily4_11
import ProofFamily4_12
import ProofFamily4_13
import ProofFamily4_14
import ProofFamily4_15
import ProofFamily4_16
import ProofFamily4_17
import ProofFamily4_18
import ProofFamily4_19
namespace FM06.Lower.C4
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem push {p : Nat × Nat} {xs : BlockList} (h : blockOK 1024 p.1 p.2 = true) (ht : accepted 1024 xs) : accepted 1024 (p::xs) := by
  intro z hz; rcases List.mem_cons.mp hz with rfl|hm; exact h; exact ht z hm
theorem join {xs ys : BlockList} (a : accepted 1024 xs) (b : accepted 1024 ys) : accepted 1024 (xs++ys) := by
  intro z hz; exact (List.mem_append.mp hz).elim (a z) (b z)
def part0 : BlockList := N384.blocks
theorem partOK0 : accepted 1024 part0 := N384.all_blocks
def part1 : BlockList := N385.blocks
theorem partOK1 : accepted 1024 part1 := N385.all_blocks
def part2 : BlockList := N386.blocks
theorem partOK2 : accepted 1024 part2 := N386.all_blocks
def part3 : BlockList := N387.blocks
theorem partOK3 : accepted 1024 part3 := N387.all_blocks
def part4 : BlockList := N388.blocks
theorem partOK4 : accepted 1024 part4 := N388.all_blocks
def part5 : BlockList := N389.blocks
theorem partOK5 : accepted 1024 part5 := N389.all_blocks
def part6 : BlockList := N390.blocks
theorem partOK6 : accepted 1024 part6 := N390.all_blocks
def part7 : BlockList := N391.blocks
theorem partOK7 : accepted 1024 part7 := N391.all_blocks
def part8 : BlockList := N392.blocks
theorem partOK8 : accepted 1024 part8 := N392.all_blocks
def part9 : BlockList := N393.blocks
theorem partOK9 : accepted 1024 part9 := N393.all_blocks
def part10 : BlockList := N394.blocks
theorem partOK10 : accepted 1024 part10 := N394.all_blocks
def part11 : BlockList := N395.blocks
theorem partOK11 : accepted 1024 part11 := N395.all_blocks
def part12 : BlockList := N396.blocks
theorem partOK12 : accepted 1024 part12 := N396.all_blocks
def part13 : BlockList := N397.blocks
theorem partOK13 : accepted 1024 part13 := N397.all_blocks
def part14 : BlockList := N398.blocks
theorem partOK14 : accepted 1024 part14 := N398.all_blocks
def part15 : BlockList := N399.blocks
theorem partOK15 : accepted 1024 part15 := N399.all_blocks
def part16 : BlockList := N400.blocks
theorem partOK16 : accepted 1024 part16 := N400.all_blocks
def part17 : BlockList := N401.blocks
theorem partOK17 : accepted 1024 part17 := N401.all_blocks
def part18 : BlockList := N402.blocks
theorem partOK18 : accepted 1024 part18 := N402.all_blocks
def part19 : BlockList := N403.blocks
theorem partOK19 : accepted 1024 part19 := N403.all_blocks
def part20 : BlockList := N404.blocks
theorem partOK20 : accepted 1024 part20 := N404.all_blocks
def part21 : BlockList := N405.blocks
theorem partOK21 : accepted 1024 part21 := N405.all_blocks
def part22 : BlockList := N406.blocks
theorem partOK22 : accepted 1024 part22 := N406.all_blocks
def part23 : BlockList := N407.blocks
theorem partOK23 : accepted 1024 part23 := N407.all_blocks
def part24 : BlockList := N408.blocks
theorem partOK24 : accepted 1024 part24 := N408.all_blocks
def part25 : BlockList := N409.blocks
theorem partOK25 : accepted 1024 part25 := N409.all_blocks
def part26 : BlockList := N410.blocks
theorem partOK26 : accepted 1024 part26 := N410.all_blocks
def part27 : BlockList := N411.blocks
theorem partOK27 : accepted 1024 part27 := N411.all_blocks
def part28 : BlockList := N412.blocks
theorem partOK28 : accepted 1024 part28 := N412.all_blocks
def part29 : BlockList := N413.blocks
theorem partOK29 : accepted 1024 part29 := N413.all_blocks
def part30 : BlockList := N414.blocks
theorem partOK30 : accepted 1024 part30 := N414.all_blocks
def part31 : BlockList := N415.blocks
theorem partOK31 : accepted 1024 part31 := N415.all_blocks
def part32 : BlockList := N416.blocks
theorem partOK32 : accepted 1024 part32 := N416.all_blocks
def part33 : BlockList := N417.blocks
theorem partOK33 : accepted 1024 part33 := N417.all_blocks
def part34 : BlockList := N418.blocks
theorem partOK34 : accepted 1024 part34 := N418.all_blocks
def part35 : BlockList := N419.blocks
theorem partOK35 : accepted 1024 part35 := N419.all_blocks
def part36 : BlockList := N420.blocks
theorem partOK36 : accepted 1024 part36 := N420.all_blocks
def part37 : BlockList := N421.blocks
theorem partOK37 : accepted 1024 part37 := N421.all_blocks
def part38 : BlockList := N422.blocks
theorem partOK38 : accepted 1024 part38 := N422.all_blocks
def part39 : BlockList := N423.blocks
theorem partOK39 : accepted 1024 part39 := N423.all_blocks
def schedule : BlockList := (((((part0 ++ part1) ++ (part2 ++ (part3 ++ part4))) ++ ((part5 ++ part6) ++ (part7 ++ (part8 ++ part9)))) ++ (((part10 ++ part11) ++ (part12 ++ (part13 ++ part14))) ++ ((part15 ++ part16) ++ (part17 ++ (part18 ++ part19))))) ++ ((((part20 ++ part21) ++ (part22 ++ (part23 ++ part24))) ++ ((part25 ++ part26) ++ (part27 ++ (part28 ++ part29)))) ++ (((part30 ++ part31) ++ (part32 ++ (part33 ++ part34))) ++ ((part35 ++ part36) ++ (part37 ++ (part38 ++ part39))))))
theorem all_blocks : accepted 1024 schedule := (join (join (join (join (join partOK0 partOK1) (join partOK2 (join partOK3 partOK4))) (join (join partOK5 partOK6) (join partOK7 (join partOK8 partOK9)))) (join (join (join partOK10 partOK11) (join partOK12 (join partOK13 partOK14))) (join (join partOK15 partOK16) (join partOK17 (join partOK18 partOK19))))) (join (join (join (join partOK20 partOK21) (join partOK22 (join partOK23 partOK24))) (join (join partOK25 partOK26) (join partOK27 (join partOK28 partOK29)))) (join (join (join partOK30 partOK31) (join partOK32 (join partOK33 partOK34))) (join (join partOK35 partOK36) (join partOK37 (join partOK38 partOK39))))))
theorem row_count : schedule.length = 711 := by decide +kernel
theorem closed : checkChunk 1024 10 1048576 2097152 = true :=
  chunk_of_linked _ _ _ _ schedule (by decide) (by decide) (by decide +kernel) all_blocks (by rw [row_count]; decide)
theorem sound : ∀ q : Nat, 1048576 ≤ q → q < 2097152 → LLS.Good2 q := checkChunk_sound closed
#check closed
#check sound
#print axioms all_blocks
#print axioms row_count
#print axioms closed
#print axioms sound
end FM06.Lower.C4
namespace FM06.LowerC4
theorem contiguous_good (q : Nat) (lo : 1048576 ≤ q) (hi : q < 2^2500) : LLS.Good2 q := by
  rcases lt_or_ge q 2097152 with h | h
  · exact FM06.Lower.C4.sound q lo h
  exact FM06.LowerExtended.contiguous_good q h hi
#check contiguous_good
#print axioms contiguous_good
end FM06.LowerC4
