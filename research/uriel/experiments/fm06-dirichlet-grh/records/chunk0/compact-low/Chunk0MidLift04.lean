import Chunk0Stage

namespace FM06.OrderWitness
open Ankeny.Checker
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096

private theorem card37 : Nat.card (ZMod 37)ˣ = 36 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (37 ^ (0 + 1)) = 36
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 37)]
  decide

private theorem card41 : Nat.card (ZMod 41)ˣ = 40 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (41 ^ (0 + 1)) = 40
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 41)]
  decide

private theorem card53 : Nat.card (ZMod 53)ˣ = 52 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (53 ^ (0 + 1)) = 52
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 53)]
  decide

private theorem card83 : Nat.card (ZMod 83)ˣ = 82 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (83 ^ (0 + 1)) = 82
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 83)]
  decide

private theorem card89 : Nat.card (ZMod 89)ˣ = 88 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (89 ^ (0 + 1)) = 88
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 89)]
  decide

private theorem card125 : Nat.card (ZMod 125)ˣ = 100 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (5 ^ (2 + 1)) = 100
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 5)]
  decide

private theorem card243 : Nat.card (ZMod 243)ˣ = 162 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (3 ^ (4 + 1)) = 162
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 3)]
  decide

theorem reaches_Q486_N243 : reachesAll 243 [5] = true := by
  apply reaches_of_primitive_tests (a:=5) (by decide) (by decide) (by decide)
  rw [card243]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (3 * (3)))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q486_N243

theorem reaches_Q492_N41 : reachesAll 41 [13] = true := by
  apply reaches_of_primitive_tests (a:=13) (by decide) (by decide) (by decide)
  rw [card41]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q492_N41

theorem reaches_Q498_N83 : reachesAll 83 [13] = true := by
  apply reaches_of_primitive_tests (a:=13) (by decide) (by decide) (by decide)
  rw [card83]
  intro p hp hd
  have expanded : p ∣ 2 * (41) := hd
  have possible : p = 2 ∨ p = 41 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 41))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q498_N83

theorem reaches_Q500_N125 : reachesAll 125 [13] = true := by
  apply reaches_of_primitive_tests (a:=13) (by decide) (by decide) (by decide)
  rw [card125]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q500_N125

theorem reaches_Q518_N37 : reachesAll 37 [15] = true := by
  apply reaches_of_primitive_tests (a:=15) (by decide) (by decide) (by decide)
  rw [card37]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (3))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q518_N37

theorem reaches_Q530_N53 : reachesAll 53 [21] = true := by
  apply reaches_of_primitive_tests (a:=21) (by decide) (by decide) (by decide)
  rw [card53]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (13)) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q530_N53

theorem reaches_Q534_N89 : reachesAll 89 [7] = true := by
  apply reaches_of_primitive_tests (a:=7) (by decide) (by decide) (by decide)
  rw [card89]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (11))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q534_N89

end FM06.OrderWitness
namespace FM06.Lower.C0.Chunk0Mid
open LLS.Check Ankeny.Checker FM06.Search
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q476
def allowed : List Nat := [3, 5, 29]
abbrev gs := gensFor 476 76 476
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 476 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[3]]
theorem level4 : Covers 476 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level28 : Covers 476 gs 28 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words28 : List (List Nat) := [[29]]
theorem level476 : Covers 476 gs 476 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words28)
    level28 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 476 76 = true := check_of_cover (by decide) level476
end Q476
namespace Q480
def allowed : List Nat := [7, 11, 17, 23, 29, 53]
abbrev gs := gensFor 480 76 480
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 480 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level32 : Covers 480 gs 32 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=32) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words32 : List (List Nat) := [[7, 23]]
theorem level96 : Covers 480 gs 96 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words32)
    level32 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words96 : List (List Nat) := [[17, 17], [29, 53]]
theorem level480 : Covers 480 gs 480 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words96)
    level96 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 480 76 = true := check_of_cover (by decide) level480
end Q480
namespace Q486
def allowed : List Nat := [5]
abbrev gs := gensFor 486 76 486
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 486 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 486 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level486 : Covers 486 gs 486 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=243) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q486_N243
theorem fallback : checkGen 486 76 = true := check_of_cover (by decide) level486
end Q486
namespace Q490
def allowed : List Nat := [3, 11, 31]
abbrev gs := gensFor 490 76 490
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 490 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 490 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[3]]
theorem level10 : Covers 490 gs 10 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words10 : List (List Nat) := [[11], [31]]
theorem level490 : Covers 490 gs 490 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=3) (words:=words10)
    level10 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 490 76 = true := check_of_cover (by decide) level490
end Q490
namespace Q492
def allowed : List Nat := [5, 7, 13]
abbrev gs := gensFor 492 76 492
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 492 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 492 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 492 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level492 : Covers 492 gs 492 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=41) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q492_N41
theorem fallback : checkGen 492 76 = true := check_of_cover (by decide) level492
end Q492
namespace Q494
def allowed : List Nat := [3, 5, 53]
abbrev gs := gensFor 494 76 494
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 494 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 494 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[3], [5]]
theorem level26 : Covers 494 gs 26 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words26 : List (List Nat) := [[3, 3, 3], [53]]
theorem level494 : Covers 494 gs 494 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words26)
    level26 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 494 76 = true := check_of_cover (by decide) level494
end Q494
namespace Q498
def allowed : List Nat := [5, 13]
abbrev gs := gensFor 498 77 498
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 498 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 498 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 498 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level498 : Covers 498 gs 498 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=83) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q498_N83
theorem fallback : checkGen 498 77 = true := check_of_cover (by decide) level498
end Q498
namespace Q500
def allowed : List Nat := [3, 13]
abbrev gs := gensFor 500 77 500
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 500 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[3]]
theorem level4 : Covers 500 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13]]
theorem level500 : Covers 500 gs 500 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=125) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q500_N125
theorem fallback : checkGen 500 77 = true := check_of_cover (by decide) level500
end Q500
namespace Q504
def allowed : List Nat := [5, 11, 17, 73]
abbrev gs := gensFor 504 77 504
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 504 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [11]]
theorem level8 : Covers 504 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17], [5, 5]]
theorem level72 : Covers 504 gs 72 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level504 : Covers 504 gs 504 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words72)
    level72 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 504 77 = true := check_of_cover (by decide) level504
end Q504
namespace Q506
def allowed : List Nat := [3, 5, 7, 67]
abbrev gs := gensFor 506 77 506
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 506 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 506 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[3], [7]]
theorem level22 : Covers 506 gs 22 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words22 : List (List Nat) := [[3, 3, 5], [67]]
theorem level506 : Covers 506 gs 506 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=5) (words:=words22)
    level22 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 506 77 = true := check_of_cover (by decide) level506
end Q506
namespace Q510
def allowed : List Nat := [7, 11, 31]
abbrev gs := gensFor 510 77 510
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 510 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 510 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 510 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 510 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level510 : Covers 510 gs 510 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=8) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 510 77 = true := check_of_cover (by decide) level510
end Q510
namespace Q516
def allowed : List Nat := [5, 7, 13, 37]
abbrev gs := gensFor 516 78 516
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 516 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 516 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 516 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13], [37]]
theorem level516 : Covers 516 gs 516 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=43) (rounds:=5) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 516 78 = true := check_of_cover (by decide) level516
end Q516
namespace Q518
def allowed : List Nat := [3, 5]
abbrev gs := gensFor 518 78 518
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 518 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 518 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[3]]
theorem level14 : Covers 518 gs 14 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words14 : List (List Nat) := [[3, 5]]
theorem level518 : Covers 518 gs 518 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=37) (words:=words14)
    level14 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q518_N37
theorem fallback : checkGen 518 78 = true := check_of_cover (by decide) level518
end Q518
namespace Q520
def allowed : List Nat := [3, 7, 17, 41]
abbrev gs := gensFor 520 78 520
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 520 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[3], [7]]
theorem level8 : Covers 520 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[3, 3], [17]]
theorem level40 : Covers 520 gs 40 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words40 : List (List Nat) := [[41]]
theorem level520 : Covers 520 gs 520 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words40)
    level40 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 520 78 = true := check_of_cover (by decide) level520
end Q520
namespace Q522
def allowed : List Nat := [5, 19]
abbrev gs := gensFor 522 78 522
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 522 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 522 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level18 : Covers 522 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19]]
theorem level522 : Covers 522 gs 522 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=14) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 522 78 = true := check_of_cover (by decide) level522
end Q522
namespace Q525
def allowed : List Nat := [2, 13, 19, 47]
abbrev gs := gensFor 525 78 525
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 525 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[2]]
theorem level3 : Covers 525 gs 3 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words3 : List (List Nat) := [[2, 2], [13]]
theorem level75 : Covers 525 gs 75 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=3) (words:=words3)
    level3 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words75 : List (List Nat) := [[2, 2, 19], [2, 2, 2, 47]]
theorem level525 : Covers 525 gs 525 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words75)
    level75 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 525 78 = true := check_of_cover (by decide) level525
end Q525
namespace Q528
def allowed : List Nat := [5, 7, 17, 29]
abbrev gs := gensFor 528 78 528
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 528 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [7]]
theorem level16 : Covers 528 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 528 gs 48 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words48 : List (List Nat) := [[7, 7], [5, 29]]
theorem level528 : Covers 528 gs 528 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=1) (words:=words48)
    level48 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 528 78 = true := check_of_cover (by decide) level528
end Q528
namespace Q530
def allowed : List Nat := [3, 7]
abbrev gs := gensFor 530 78 530
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 530 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 530 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[3]]
theorem level10 : Covers 530 gs 10 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words10 : List (List Nat) := [[3, 7]]
theorem level530 : Covers 530 gs 530 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=53) (words:=words10)
    level10 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q530_N53
theorem fallback : checkGen 530 78 = true := check_of_cover (by decide) level530
end Q530
namespace Q532
def allowed : List Nat := [3, 5, 29]
abbrev gs := gensFor 532 78 532
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 532 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[3]]
theorem level4 : Covers 532 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level28 : Covers 532 gs 28 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words28 : List (List Nat) := [[29]]
theorem level532 : Covers 532 gs 532 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=8) (words:=words28)
    level28 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 532 78 = true := check_of_cover (by decide) level532
end Q532
namespace Q534
def allowed : List Nat := [5, 7]
abbrev gs := gensFor 534 78 534
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 534 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 534 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 534 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level534 : Covers 534 gs 534 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=89) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q534_N89
theorem fallback : checkGen 534 78 = true := check_of_cover (by decide) level534
end Q534
end FM06.Lower.C0.Chunk0Mid
