import CertifiedFamily10_00
import CertifiedFamily10_01
import CertifiedFamily10_02
import CertifiedFamily10_03
import ChunkTools
namespace FM06.Lower.C10
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem push {p : Nat × Nat} {xs : BlockList} (h : blockOK 1024 p.1 p.2 = true) (ht : accepted 1024 xs) : accepted 1024 (p::xs) := by
  intro z hz; rcases List.mem_cons.mp hz with rfl|hm; exact h; exact ht z hm
theorem join {xs ys : BlockList} (a : accepted 1024 xs) (b : accepted 1024 ys) : accepted 1024 (xs++ys) := by
  intro z hz; exact (List.mem_append.mp hz).elim (a z) (b z)
def part0 : BlockList := N553.blocks
theorem partOK0 : accepted 1024 part0 := N553.all_blocks
def part1 : BlockList := N554.blocks
theorem partOK1 : accepted 1024 part1 := N554.all_blocks
def part2 : BlockList := N555.blocks
theorem partOK2 : accepted 1024 part2 := N555.all_blocks
def part3 : BlockList := N556.blocks
theorem partOK3 : accepted 1024 part3 := N556.all_blocks
def part4 : BlockList := N557.blocks
theorem partOK4 : accepted 1024 part4 := N557.all_blocks
def part5 : BlockList := N558.blocks
theorem partOK5 : accepted 1024 part5 := N558.all_blocks
def part6 : BlockList := N559.blocks
theorem partOK6 : accepted 1024 part6 := N559.all_blocks
def part7 : BlockList := N560.blocks
theorem partOK7 : accepted 1024 part7 := N560.all_blocks
def part8 : BlockList := N561.blocks
theorem partOK8 : accepted 1024 part8 := N561.all_blocks
def part9 : BlockList := N562.blocks
theorem partOK9 : accepted 1024 part9 := N562.all_blocks
def part10 : BlockList := N563.blocks
theorem partOK10 : accepted 1024 part10 := N563.all_blocks
def part11 : BlockList := N564.blocks
theorem partOK11 : accepted 1024 part11 := N564.all_blocks
def part12 : BlockList := N565.blocks
theorem partOK12 : accepted 1024 part12 := N565.all_blocks
def part13 : BlockList := N566.blocks
theorem partOK13 : accepted 1024 part13 := N566.all_blocks
def part14 : BlockList := N567.blocks
theorem partOK14 : accepted 1024 part14 := N567.all_blocks
def part15 : BlockList := N568.blocks
theorem partOK15 : accepted 1024 part15 := N568.all_blocks
def part16 : BlockList := N569.blocks
theorem partOK16 : accepted 1024 part16 := N569.all_blocks
def part17 : BlockList := N570.blocks
theorem partOK17 : accepted 1024 part17 := N570.all_blocks
def part18 : BlockList := N571.blocks
theorem partOK18 : accepted 1024 part18 := N571.all_blocks
def part19 : BlockList := N572.blocks
theorem partOK19 : accepted 1024 part19 := N572.all_blocks
def part20 : BlockList := N573.blocks
theorem partOK20 : accepted 1024 part20 := N573.all_blocks
def part21 : BlockList := N574.blocks
theorem partOK21 : accepted 1024 part21 := N574.all_blocks
def part22 : BlockList := N575.blocks
theorem partOK22 : accepted 1024 part22 := N575.all_blocks
def part23 : BlockList := N576.blocks
theorem partOK23 : accepted 1024 part23 := N576.all_blocks
def part24 : BlockList := N577.blocks
theorem partOK24 : accepted 1024 part24 := N577.all_blocks
def part25 : BlockList := N578.blocks
theorem partOK25 : accepted 1024 part25 := N578.all_blocks
def part26 : BlockList := N579.blocks
theorem partOK26 : accepted 1024 part26 := N579.all_blocks
def part27 : BlockList := N580.blocks
theorem partOK27 : accepted 1024 part27 := N580.all_blocks
def part28 : BlockList := N581.blocks
theorem partOK28 : accepted 1024 part28 := N581.all_blocks
def part29 : BlockList := N582.blocks
theorem partOK29 : accepted 1024 part29 := N582.all_blocks
def part30 : BlockList := N583.blocks
theorem partOK30 : accepted 1024 part30 := N583.all_blocks
def part31 : BlockList := N584.blocks
theorem partOK31 : accepted 1024 part31 := N584.all_blocks
def part32 : BlockList := N585.blocks
theorem partOK32 : accepted 1024 part32 := N585.all_blocks
def part33 : BlockList := N586.blocks
theorem partOK33 : accepted 1024 part33 := N586.all_blocks
def part34 : BlockList := N587.blocks
theorem partOK34 : accepted 1024 part34 := N587.all_blocks
def part35 : BlockList := N588.blocks
theorem partOK35 : accepted 1024 part35 := N588.all_blocks
def part36 : BlockList := N589.blocks
theorem partOK36 : accepted 1024 part36 := N589.all_blocks
def part37 : BlockList := N590.blocks
theorem partOK37 : accepted 1024 part37 := N590.all_blocks
def part38 : BlockList := N591.blocks
theorem partOK38 : accepted 1024 part38 := N591.all_blocks
def part39 : BlockList := N592.blocks
theorem partOK39 : accepted 1024 part39 := N592.all_blocks
def part40 : BlockList := N593.blocks
theorem partOK40 : accepted 1024 part40 := N593.all_blocks
def part41 : BlockList := N594.blocks
theorem partOK41 : accepted 1024 part41 := N594.all_blocks
def part42 : BlockList := N595.blocks
theorem partOK42 : accepted 1024 part42 := N595.all_blocks
def part43 : BlockList := N596.blocks
theorem partOK43 : accepted 1024 part43 := N596.all_blocks
def part44 : BlockList := N597.blocks
theorem partOK44 : accepted 1024 part44 := N597.all_blocks
def part45 : BlockList := N598.blocks
theorem partOK45 : accepted 1024 part45 := N598.all_blocks
def part46 : BlockList := N599.blocks
theorem partOK46 : accepted 1024 part46 := N599.all_blocks
def part47 : BlockList := N600.blocks
theorem partOK47 : accepted 1024 part47 := N600.all_blocks
def schedule : BlockList := (((((part0 ++ (part1 ++ part2)) ++ (part3 ++ (part4 ++ part5))) ++ ((part6 ++ (part7 ++ part8)) ++ (part9 ++ (part10 ++ part11)))) ++ (((part12 ++ (part13 ++ part14)) ++ (part15 ++ (part16 ++ part17))) ++ ((part18 ++ (part19 ++ part20)) ++ (part21 ++ (part22 ++ part23))))) ++ ((((part24 ++ (part25 ++ part26)) ++ (part27 ++ (part28 ++ part29))) ++ ((part30 ++ (part31 ++ part32)) ++ (part33 ++ (part34 ++ part35)))) ++ (((part36 ++ (part37 ++ part38)) ++ (part39 ++ (part40 ++ part41))) ++ ((part42 ++ (part43 ++ part44)) ++ (part45 ++ (part46 ++ part47))))))
theorem all_blocks : accepted 1024 schedule := (join (join (join (join (join partOK0 (join partOK1 partOK2)) (join partOK3 (join partOK4 partOK5))) (join (join partOK6 (join partOK7 partOK8)) (join partOK9 (join partOK10 partOK11)))) (join (join (join partOK12 (join partOK13 partOK14)) (join partOK15 (join partOK16 partOK17))) (join (join partOK18 (join partOK19 partOK20)) (join partOK21 (join partOK22 partOK23))))) (join (join (join (join partOK24 (join partOK25 partOK26)) (join partOK27 (join partOK28 partOK29))) (join (join partOK30 (join partOK31 partOK32)) (join partOK33 (join partOK34 partOK35)))) (join (join (join partOK36 (join partOK37 partOK38)) (join partOK39 (join partOK40 partOK41))) (join (join partOK42 (join partOK43 partOK44)) (join partOK45 (join partOK46 partOK47))))))
theorem row_count : schedule.length = 711 := by decide +kernel
theorem closed : checkChunk 1024 10 16777216 33554432 = true :=
  chunk_of_linked _ _ _ _ schedule (by decide) (by decide) (by decide +kernel) all_blocks (by rw [row_count]; decide)
theorem sound : ∀ q : Nat, 16777216 ≤ q → q < 33554432 → LLS.Good2 q := checkChunk_sound closed
#check closed
#check sound
#print axioms all_blocks
#print axioms row_count
#print axioms closed
#print axioms sound
end FM06.Lower.C10
