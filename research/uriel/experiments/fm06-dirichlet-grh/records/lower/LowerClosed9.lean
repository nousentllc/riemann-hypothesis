import CertifiedFamily9_00
import CertifiedFamily9_01
import CertifiedFamily9_02
import CertifiedFamily9_03
import ChunkTools
namespace FM06.Lower.C9
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem push {p : Nat × Nat} {xs : BlockList} (h : blockOK 1024 p.1 p.2 = true) (ht : accepted 1024 xs) : accepted 1024 (p::xs) := by
  intro z hz; rcases List.mem_cons.mp hz with rfl|hm; exact h; exact ht z hm
theorem join {xs ys : BlockList} (a : accepted 1024 xs) (b : accepted 1024 ys) : accepted 1024 (xs++ys) := by
  intro z hz; exact (List.mem_append.mp hz).elim (a z) (b z)
def part0 : BlockList := N508.blocks
theorem partOK0 : accepted 1024 part0 := N508.all_blocks
def part1 : BlockList := N509.blocks
theorem partOK1 : accepted 1024 part1 := N509.all_blocks
def part2 : BlockList := N510.blocks
theorem partOK2 : accepted 1024 part2 := N510.all_blocks
def part3 : BlockList := N511.blocks
theorem partOK3 : accepted 1024 part3 := N511.all_blocks
def part4 : BlockList := N512.blocks
theorem partOK4 : accepted 1024 part4 := N512.all_blocks
def part5 : BlockList := N513.blocks
theorem partOK5 : accepted 1024 part5 := N513.all_blocks
def part6 : BlockList := N514.blocks
theorem partOK6 : accepted 1024 part6 := N514.all_blocks
def part7 : BlockList := N515.blocks
theorem partOK7 : accepted 1024 part7 := N515.all_blocks
def part8 : BlockList := N516.blocks
theorem partOK8 : accepted 1024 part8 := N516.all_blocks
def part9 : BlockList := N517.blocks
theorem partOK9 : accepted 1024 part9 := N517.all_blocks
def part10 : BlockList := N518.blocks
theorem partOK10 : accepted 1024 part10 := N518.all_blocks
def part11 : BlockList := N519.blocks
theorem partOK11 : accepted 1024 part11 := N519.all_blocks
def part12 : BlockList := N520.blocks
theorem partOK12 : accepted 1024 part12 := N520.all_blocks
def part13 : BlockList := N521.blocks
theorem partOK13 : accepted 1024 part13 := N521.all_blocks
def part14 : BlockList := N522.blocks
theorem partOK14 : accepted 1024 part14 := N522.all_blocks
def part15 : BlockList := N523.blocks
theorem partOK15 : accepted 1024 part15 := N523.all_blocks
def part16 : BlockList := N524.blocks
theorem partOK16 : accepted 1024 part16 := N524.all_blocks
def part17 : BlockList := N525.blocks
theorem partOK17 : accepted 1024 part17 := N525.all_blocks
def part18 : BlockList := N526.blocks
theorem partOK18 : accepted 1024 part18 := N526.all_blocks
def part19 : BlockList := N527.blocks
theorem partOK19 : accepted 1024 part19 := N527.all_blocks
def part20 : BlockList := N528.blocks
theorem partOK20 : accepted 1024 part20 := N528.all_blocks
def part21 : BlockList := N529.blocks
theorem partOK21 : accepted 1024 part21 := N529.all_blocks
def part22 : BlockList := N530.blocks
theorem partOK22 : accepted 1024 part22 := N530.all_blocks
def part23 : BlockList := N531.blocks
theorem partOK23 : accepted 1024 part23 := N531.all_blocks
def part24 : BlockList := N532.blocks
theorem partOK24 : accepted 1024 part24 := N532.all_blocks
def part25 : BlockList := N533.blocks
theorem partOK25 : accepted 1024 part25 := N533.all_blocks
def part26 : BlockList := N534.blocks
theorem partOK26 : accepted 1024 part26 := N534.all_blocks
def part27 : BlockList := N535.blocks
theorem partOK27 : accepted 1024 part27 := N535.all_blocks
def part28 : BlockList := N536.blocks
theorem partOK28 : accepted 1024 part28 := N536.all_blocks
def part29 : BlockList := N537.blocks
theorem partOK29 : accepted 1024 part29 := N537.all_blocks
def part30 : BlockList := N538.blocks
theorem partOK30 : accepted 1024 part30 := N538.all_blocks
def part31 : BlockList := N539.blocks
theorem partOK31 : accepted 1024 part31 := N539.all_blocks
def part32 : BlockList := N540.blocks
theorem partOK32 : accepted 1024 part32 := N540.all_blocks
def part33 : BlockList := N541.blocks
theorem partOK33 : accepted 1024 part33 := N541.all_blocks
def part34 : BlockList := N542.blocks
theorem partOK34 : accepted 1024 part34 := N542.all_blocks
def part35 : BlockList := N543.blocks
theorem partOK35 : accepted 1024 part35 := N543.all_blocks
def part36 : BlockList := N544.blocks
theorem partOK36 : accepted 1024 part36 := N544.all_blocks
def part37 : BlockList := N545.blocks
theorem partOK37 : accepted 1024 part37 := N545.all_blocks
def part38 : BlockList := N546.blocks
theorem partOK38 : accepted 1024 part38 := N546.all_blocks
def part39 : BlockList := N547.blocks
theorem partOK39 : accepted 1024 part39 := N547.all_blocks
def part40 : BlockList := N548.blocks
theorem partOK40 : accepted 1024 part40 := N548.all_blocks
def part41 : BlockList := N549.blocks
theorem partOK41 : accepted 1024 part41 := N549.all_blocks
def part42 : BlockList := N550.blocks
theorem partOK42 : accepted 1024 part42 := N550.all_blocks
def part43 : BlockList := N551.blocks
theorem partOK43 : accepted 1024 part43 := N551.all_blocks
def part44 : BlockList := N552.blocks
theorem partOK44 : accepted 1024 part44 := N552.all_blocks
def part45 : BlockList := N553.blocks
theorem partOK45 : accepted 1024 part45 := N553.all_blocks
def schedule : BlockList := (((((part0 ++ part1) ++ (part2 ++ (part3 ++ part4))) ++ ((part5 ++ (part6 ++ part7)) ++ (part8 ++ (part9 ++ part10)))) ++ (((part11 ++ (part12 ++ part13)) ++ (part14 ++ (part15 ++ part16))) ++ ((part17 ++ (part18 ++ part19)) ++ (part20 ++ (part21 ++ part22))))) ++ ((((part23 ++ part24) ++ (part25 ++ (part26 ++ part27))) ++ ((part28 ++ (part29 ++ part30)) ++ (part31 ++ (part32 ++ part33)))) ++ (((part34 ++ (part35 ++ part36)) ++ (part37 ++ (part38 ++ part39))) ++ ((part40 ++ (part41 ++ part42)) ++ (part43 ++ (part44 ++ part45))))))
theorem all_blocks : accepted 1024 schedule := (join (join (join (join (join partOK0 partOK1) (join partOK2 (join partOK3 partOK4))) (join (join partOK5 (join partOK6 partOK7)) (join partOK8 (join partOK9 partOK10)))) (join (join (join partOK11 (join partOK12 partOK13)) (join partOK14 (join partOK15 partOK16))) (join (join partOK17 (join partOK18 partOK19)) (join partOK20 (join partOK21 partOK22))))) (join (join (join (join partOK23 partOK24) (join partOK25 (join partOK26 partOK27))) (join (join partOK28 (join partOK29 partOK30)) (join partOK31 (join partOK32 partOK33)))) (join (join (join partOK34 (join partOK35 partOK36)) (join partOK37 (join partOK38 partOK39))) (join (join partOK40 (join partOK41 partOK42)) (join partOK43 (join partOK44 partOK45))))))
theorem row_count : schedule.length = 711 := by decide +kernel
theorem closed : checkChunk 1024 10 8388608 16777216 = true :=
  chunk_of_linked _ _ _ _ schedule (by decide) (by decide) (by decide +kernel) all_blocks (by rw [row_count]; decide)
theorem sound : ∀ q : Nat, 8388608 ≤ q → q < 16777216 → LLS.Good2 q := checkChunk_sound closed
#check closed
#check sound
#print axioms all_blocks
#print axioms row_count
#print axioms closed
#print axioms sound
end FM06.Lower.C9
