import Chunk0Stage

namespace FM06.OrderWitness
open Ankeny.Checker
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096

private theorem card47 : Nat.card (ZMod 47)ˣ = 46 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (47 ^ (0 + 1)) = 46
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 47)]
  decide

private theorem card49 : Nat.card (ZMod 49)ˣ = 42 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (7 ^ (1 + 1)) = 42
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 7)]
  decide

private theorem card61 : Nat.card (ZMod 61)ˣ = 60 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (61 ^ (0 + 1)) = 60
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 61)]
  decide

private theorem card73 : Nat.card (ZMod 73)ˣ = 72 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (73 ^ (0 + 1)) = 72
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 73)]
  decide

private theorem card79 : Nat.card (ZMod 79)ˣ = 78 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (79 ^ (0 + 1)) = 78
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 79)]
  decide

private theorem card81 : Nat.card (ZMod 81)ˣ = 54 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (3 ^ (3 + 1)) = 54
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 3)]
  decide

private theorem card103 : Nat.card (ZMod 103)ˣ = 102 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (103 ^ (0 + 1)) = 102
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 103)]
  decide

private theorem card113 : Nat.card (ZMod 113)ˣ = 112 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (113 ^ (0 + 1)) = 112
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 113)]
  decide

private theorem card125 : Nat.card (ZMod 125)ˣ = 100 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (5 ^ (2 + 1)) = 100
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 5)]
  decide

private theorem card127 : Nat.card (ZMod 127)ˣ = 126 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (127 ^ (0 + 1)) = 126
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 127)]
  decide

private theorem card131 : Nat.card (ZMod 131)ˣ = 130 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (131 ^ (0 + 1)) = 130
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 131)]
  decide

private theorem card243 : Nat.card (ZMod 243)ˣ = 162 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (3 ^ (4 + 1)) = 162
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 3)]
  decide

theorem reaches_Q217140_N47 : reachesAll 47 [43] = true := by
  apply reaches_of_primitive_tests (a:=43) (by decide) (by decide) (by decide)
  rw [card47]
  intro p hp hd
  have expanded : p ∣ 2 * (23) := hd
  have possible : p = 2 ∨ p = 23 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q217140_N47

theorem reaches_Q215670_N79 : reachesAll 79 [63] = true := by
  apply reaches_of_primitive_tests (a:=63) (by decide) (by decide) (by decide)
  rw [card79]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (13)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q215670_N79

theorem reaches_Q215460_N81 : reachesAll 81 [59] = true := by
  apply reaches_of_primitive_tests (a:=59) (by decide) (by decide) (by decide)
  rw [card81]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (3))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q215460_N81

theorem reaches_Q215250_N125 : reachesAll 125 [13] = true := by
  apply reaches_of_primitive_tests (a:=13) (by decide) (by decide) (by decide)
  rw [card125]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q215250_N125

theorem reaches_Q214620_N49 : reachesAll 49 [12] = true := by
  apply reaches_of_primitive_tests (a:=12) (by decide) (by decide) (by decide)
  rw [card49]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q214620_N49

theorem reaches_Q214620_N73 : reachesAll 73 [28] = true := by
  apply reaches_of_primitive_tests (a:=28) (by decide) (by decide) (by decide)
  rw [card73]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (3 * (3)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q214620_N73

theorem reaches_Q216300_N103 : reachesAll 103 [75] = true := by
  apply reaches_of_primitive_tests (a:=75) (by decide) (by decide) (by decide)
  rw [card103]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (17)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 17 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q216300_N103

theorem reaches_Q213570_N113 : reachesAll 113 [21] = true := by
  apply reaches_of_primitive_tests (a:=21) (by decide) (by decide) (by decide)
  rw [card113]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (2 * (7)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q213570_N113

theorem reaches_Q213360_N127 : reachesAll 127 [55] = true := by
  apply reaches_of_primitive_tests (a:=55) (by decide) (by decide) (by decide)
  rw [card127]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (7))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q213360_N127

theorem reaches_Q214500_N125 : reachesAll 125 [37] = true := by
  apply reaches_of_primitive_tests (a:=37) (by decide) (by decide) (by decide)
  rw [card125]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q214500_N125

theorem reaches_Q221130_N243 : reachesAll 243 [11] = true := by
  apply reaches_of_primitive_tests (a:=11) (by decide) (by decide) (by decide)
  rw [card243]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (3 * (3)))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q221130_N243

theorem reaches_Q217770_N61 : reachesAll 61 [2] = true := by
  apply reaches_of_primitive_tests (a:=2) (by decide) (by decide) (by decide)
  rw [card61]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q217770_N61

theorem reaches_Q220080_N131 : reachesAll 131 [40] = true := by
  apply reaches_of_primitive_tests (a:=40) (by decide) (by decide) (by decide)
  rw [card131]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (13)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q220080_N131

theorem reaches_Q219912_N49 : reachesAll 49 [24] = true := by
  apply reaches_of_primitive_tests (a:=24) (by decide) (by decide) (by decide)
  rw [card49]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q219912_N49

end FM06.OrderWitness
namespace FM06.Lower.C1
open LLS.Check Ankeny.Checker FM06.Search
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q214830
def allowed : List Nat := [13, 17, 19, 29, 37, 67, 97, 107, 181, 239, 271]
abbrev gs := gensFor 214830 301 214830
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 214830 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 214830 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[13], [17]]
theorem level18 : Covers 214830 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 214830 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 214830 gs 630 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level6930 : Covers 214830 gs 6930 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words630)
    level630 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6930 : List (List Nat) := [[29, 239], [29, 67, 107]]
theorem level214830 : Covers 214830 gs 214830 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=4) (words:=words6930)
    level6930 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 214830 301 = true := check_of_cover (by decide) level214830
end Q214830
namespace Q217140
def allowed : List Nat := [13, 17, 19, 29, 61, 83, 97, 167]
abbrev gs := gensFor 217140 301 217140
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 217140 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 217140 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 217140 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 217140 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 217140 gs 420 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words420 : List (List Nat) := [[29, 29], [13, 97]]
theorem level4620 : Covers 217140 gs 4620 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words420)
    level420 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167]]
theorem level217140 : Covers 217140 gs 217140 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=47) (words:=words4620)
    level4620 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q217140_N47
theorem fallback : checkGen 217140 301 = true := check_of_cover (by decide) level217140
end Q217140
namespace Q215670
def allowed : List Nat := [11, 17, 19, 31, 37, 41, 61, 73, 211]
abbrev gs := gensFor 215670 301 215670
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 215670 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 215670 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 215670 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 215670 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 215670 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[211], [41, 41], [31, 61]]
theorem level2730 : Covers 215670 gs 2730 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=1) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2730 : List (List Nat) := [[11, 17, 73]]
theorem level215670 : Covers 215670 gs 215670 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=79) (words:=words2730)
    level2730 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q215670_N79
theorem fallback : checkGen 215670 301 = true := check_of_cover (by decide) level215670
end Q215670
namespace Q214200
def allowed : List Nat := [11, 13, 29, 41, 73, 79, 277]
abbrev gs := gensFor 214200 301 214200
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 214200 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level8 : Covers 214200 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level72 : Covers 214200 gs 72 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level1800 : Covers 214200 gs 1800 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=9) (words:=words72)
    level72 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1800 : List (List Nat) := [[13, 277]]
theorem level12600 : Covers 214200 gs 12600 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words1800)
    level1800 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12600 : List (List Nat) := [[11, 29, 79]]
theorem level214200 : Covers 214200 gs 214200 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words12600)
    level12600 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 214200 301 = true := check_of_cover (by decide) level214200
end Q214200
namespace Q215460
def allowed : List Nat := [11, 13, 17, 31, 47, 59, 71, 83, 89, 131, 139, 251]
abbrev gs := gensFor 215460 301 215460
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 215460 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 215460 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13, 17]]
theorem level324 : Covers 215460 gs 324 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=81) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q215460_N81
def words324 : List (List Nat) := [[11, 59], [47, 131]]
theorem level1620 : Covers 215460 gs 1620 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words324)
    level324 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1620 : List (List Nat) := [[71, 251], [17, 31, 83]]
theorem level11340 : Covers 215460 gs 11340 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words1620)
    level1620 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words11340 : List (List Nat) := [[11, 89, 139]]
theorem level215460 : Covers 215460 gs 215460 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=8) (words:=words11340)
    level11340 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 215460 301 = true := check_of_cover (by decide) level215460
end Q215460
namespace Q213150
def allowed : List Nat := [11, 13, 41, 61, 151, 241]
abbrev gs := gensFor 213150 301 213150
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 213150 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 213150 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 213150 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level150 : Covers 213150 gs 150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=9) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words150 : List (List Nat) := [[151], [11, 41]]
theorem level7350 : Covers 213150 gs 7350 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=5) (words:=words150)
    level150 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words7350 : List (List Nat) := [[61, 241]]
theorem level213150 : Covers 213150 gs 213150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=13) (words:=words7350)
    level7350 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 213150 301 = true := check_of_cover (by decide) level213150
end Q213150
namespace Q215250
def allowed : List Nat := [11, 13, 17, 19, 59, 79, 89, 109]
abbrev gs := gensFor 215250 301 215250
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 215250 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 215250 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 215250 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level750 : Covers 215250 gs 750 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=125) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q215250_N125
def words750 : List (List Nat) := [[19, 79]]
theorem level5250 : Covers 215250 gs 5250 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words750)
    level750 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words5250 : List (List Nat) := [[59, 89], [17, 17, 109]]
theorem level215250 : Covers 215250 gs 215250 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=41) (rounds:=4) (words:=words5250)
    level5250 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 215250 301 = true := check_of_cover (by decide) level215250
end Q215250
namespace Q216720
def allowed : List Nat := [11, 13, 17, 29, 37, 71, 79, 97, 109, 131, 277]
abbrev gs := gensFor 216720 301 216720
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 216720 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level16 : Covers 216720 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17], [97]]
theorem level144 : Covers 216720 gs 144 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words144 : List (List Nat) := [[17, 17], [37, 109]]
theorem level720 : Covers 216720 gs 720 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words144)
    level144 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words720 : List (List Nat) := [[11, 131], [13, 277]]
theorem level5040 : Covers 216720 gs 5040 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words720)
    level720 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words5040 : List (List Nat) := [[71, 71], [11, 29, 79]]
theorem level216720 : Covers 216720 gs 216720 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=43) (rounds:=4) (words:=words5040)
    level5040 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 216720 301 = true := check_of_cover (by decide) level216720
end Q216720
namespace Q214620
def allowed : List Nat := [11, 13, 17, 61, 241]
abbrev gs := gensFor 214620 301 214620
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 214620 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 214620 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 214620 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 214620 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level2940 : Covers 214620 gs 2940 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=49) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q214620_N49
def words2940 : List (List Nat) := [[61, 241]]
theorem level214620 : Covers 214620 gs 214620 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=73) (words:=words2940)
    level2940 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q214620_N73
theorem fallback : checkGen 214620 301 = true := check_of_cover (by decide) level214620
end Q214620
namespace Q216300
def allowed : List Nat := [11, 13, 17, 53, 61, 241]
abbrev gs := gensFor 216300 301 216300
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 216300 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 216300 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 216300 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level300 : Covers 216300 gs 300 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=9) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words300 : List (List Nat) := [[17, 53]]
theorem level2100 : Covers 216300 gs 2100 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words300)
    level300 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2100 : List (List Nat) := [[61, 241]]
theorem level216300 : Covers 216300 gs 216300 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=103) (words:=words2100)
    level2100 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q216300_N103
theorem fallback : checkGen 216300 301 = true := check_of_cover (by decide) level216300
end Q216300
namespace Q213570
def allowed : List Nat := [11, 53, 107, 109, 163, 271]
abbrev gs := gensFor 213570 301 213570
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 213570 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 213570 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level54 : Covers 213570 gs 54 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=8) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level270 : Covers 213570 gs 270 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words54)
    level54 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words270 : List (List Nat) := [[271]]
theorem level1890 : Covers 213570 gs 1890 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words270)
    level270 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1890 : List (List Nat) := [[53, 107]]
theorem level213570 : Covers 213570 gs 213570 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=113) (words:=words1890)
    level1890 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q213570_N113
theorem fallback : checkGen 213570 301 = true := check_of_cover (by decide) level213570
end Q213570
namespace Q213360
def allowed : List Nat := [11, 13, 17, 29, 79, 97, 241]
abbrev gs := gensFor 213360 301 213360
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 213360 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level16 : Covers 213360 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 213360 gs 48 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words48 : List (List Nat) := [[97]]
theorem level240 : Covers 213360 gs 240 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words48)
    level48 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words240 : List (List Nat) := [[241]]
theorem level1680 : Covers 213360 gs 1680 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words240)
    level240 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1680 : List (List Nat) := [[11, 29, 79]]
theorem level213360 : Covers 213360 gs 213360 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=127) (words:=words1680)
    level1680 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q213360_N127
theorem fallback : checkGen 213360 301 = true := check_of_cover (by decide) level213360
end Q213360
namespace Q214500
def allowed : List Nat := [7, 17, 19, 23, 37, 79, 109, 211, 229]
abbrev gs := gensFor 214500 301 214500
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 214500 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 214500 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 214500 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level1500 : Covers 214500 gs 1500 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=125) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q214500_N125
def words1500 : List (List Nat) := [[19, 79], [17, 17, 109]]
theorem level16500 : Covers 214500 gs 16500 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words1500)
    level1500 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16500 : List (List Nat) := [[17, 23, 211], [37, 37, 229]]
theorem level214500 : Covers 214500 gs 214500 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words16500)
    level16500 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 214500 301 = true := check_of_cover (by decide) level214500
end Q214500
namespace Q213180
def allowed : List Nat := [7, 13, 23, 29, 41, 53, 61, 73, 179, 197, 229, 283]
abbrev gs := gensFor 213180 301 213180
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 213180 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 213180 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 213180 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 213180 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level660 : Covers 213180 gs 660 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words660 : List (List Nat) := [[7, 283], [7, 23, 41]]
theorem level11220 : Covers 213180 gs 11220 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=2) (words:=words660)
    level660 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words11220 : List (List Nat) := [[7, 7, 229], [29, 53, 73], [7, 179, 197]]
theorem level213180 : Covers 213180 gs 213180 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=2) (words:=words11220)
    level11220 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 213180 301 = true := check_of_cover (by decide) level213180
end Q213180
namespace Q214890
def allowed : List Nat := [7, 11, 17, 23, 31, 43, 47, 61, 67, 71, 79]
abbrev gs := gensFor 214890 301 214890
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 214890 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 214890 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 214890 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 214890 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level390 : Covers 214890 gs 390 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words390 : List (List Nat) := [[17, 23], [11, 71]]
theorem level7410 : Covers 214890 gs 7410 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=2) (words:=words390)
    level390 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words7410 : List (List Nat) := [[11, 43, 47], [7, 67, 79]]
theorem level214890 : Covers 214890 gs 214890 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=4) (words:=words7410)
    level7410 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 214890 301 = true := check_of_cover (by decide) level214890
end Q214890
namespace Q215280
def allowed : List Nat := [7, 11, 17, 37, 71, 97, 103, 109, 113, 193]
abbrev gs := gensFor 215280 301 215280
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 215280 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level16 : Covers 215280 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17], [7, 7]]
theorem level144 : Covers 215280 gs 144 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words144 : List (List Nat) := [[17, 17], [37, 109]]
theorem level720 : Covers 215280 gs 720 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words144)
    level144 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words720 : List (List Nat) := [[7, 103]]
theorem level9360 : Covers 215280 gs 9360 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=6) (words:=words720)
    level720 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words9360 : List (List Nat) := [[97, 193], [7, 71, 113]]
theorem level215280 : Covers 215280 gs 215280 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=5) (words:=words9360)
    level9360 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 215280 301 = true := check_of_cover (by decide) level215280
end Q215280
namespace Q216216
def allowed : List Nat := [5, 17, 19, 23, 47, 89, 149, 173]
abbrev gs := gensFor 216216 301 216216
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 216216 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [19]]
theorem level8 : Covers 216216 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17], [5, 5]]
theorem level216 : Covers 216216 gs 216 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=2) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words216 : List (List Nat) := [[5, 173], [23, 47]]
theorem level1512 : Covers 216216 gs 1512 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words216)
    level216 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1512 : List (List Nat) := [[17, 89]]
theorem level16632 : Covers 216216 gs 16632 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words1512)
    level1512 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16632 : List (List Nat) := [[19, 47, 149]]
theorem level216216 : Covers 216216 gs 216216 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words16632)
    level16632 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 216216 301 = true := check_of_cover (by decide) level216216
end Q216216
namespace Q213486
def allowed : List Nat := [5, 11, 19, 43, 47, 61, 79, 83, 101, 149]
abbrev gs := gensFor 213486 301 213486
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 213486 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 213486 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 213486 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[19]]
theorem level42 : Covers 213486 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[43], [5, 101]]
theorem level546 : Covers 213486 gs 546 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words546 : List (List Nat) := [[11, 149]]
theorem level9282 : Covers 213486 gs 9282 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words546)
    level546 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words9282 : List (List Nat) := [[5, 47, 79], [11, 61, 83]]
theorem level213486 : Covers 213486 gs 213486 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=3) (words:=words9282)
    level9282 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 213486 301 = true := check_of_cover (by decide) level213486
end Q213486
namespace Q219450
def allowed : List Nat := [13, 17, 23, 31, 53, 137, 151, 263, 271]
abbrev gs := gensFor 219450 302 219450
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 219450 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 219450 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 219450 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level150 : Covers 219450 gs 150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=9) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words150 : List (List Nat) := [[151], [17, 53]]
theorem level1050 : Covers 219450 gs 1050 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words150)
    level150 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1050 : List (List Nat) := [[23, 137], [31, 271]]
theorem level11550 : Covers 219450 gs 11550 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words1050)
    level1050 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words11550 : List (List Nat) := [[17, 31, 263]]
theorem level219450 : Covers 219450 gs 219450 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=9) (words:=words11550)
    level11550 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 219450 302 = true := check_of_cover (by decide) level219450
end Q219450
namespace Q218400
def allowed : List Nat := [11, 17, 23, 29, 41, 43, 59, 67, 97, 109, 137, 179, 257]
abbrev gs := gensFor 218400 302 218400
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 218400 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [23]]
theorem level32 : Covers 218400 gs 32 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=32) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words32 : List (List Nat) := [[257]]
theorem level96 : Covers 218400 gs 96 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words32)
    level32 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words96 : List (List Nat) := [[97]]
theorem level2400 : Covers 218400 gs 2400 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=9) (words:=words96)
    level96 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2400 : List (List Nat) := [[11, 43, 137], [29, 41, 109]]
theorem level16800 : Covers 218400 gs 16800 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words2400)
    level2400 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16800 : List (List Nat) := [[17, 59, 67], [11, 23, 23, 179]]
theorem level218400 : Covers 218400 gs 218400 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=3) (words:=words16800)
    level16800 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 218400 302 = true := check_of_cover (by decide) level218400
end Q218400
namespace Q221130
def allowed : List Nat := [11, 17, 23, 31, 41, 43, 47, 83, 101, 167, 241]
abbrev gs := gensFor 221130 302 221130
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 221130 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 221130 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level486 : Covers 221130 gs 486 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=243) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q221130_N243
def words486 : List (List Nat) := [[41, 83]]
theorem level2430 : Covers 221130 gs 2430 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words486)
    level486 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2430 : List (List Nat) := [[11, 11, 241], [17, 31, 83]]
theorem level17010 : Covers 221130 gs 17010 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words2430)
    level2430 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words17010 : List (List Nat) := [[23, 31, 167], [43, 47, 101]]
theorem level221130 : Covers 221130 gs 221130 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=1) (words:=words17010)
    level17010 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 221130 302 = true := check_of_cover (by decide) level221130
end Q221130
namespace Q221340
def allowed : List Nat := [11, 13, 29, 37, 61, 97, 193]
abbrev gs := gensFor 221340 302 221340
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 221340 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 221340 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 221340 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 221340 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 221340 gs 420 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words420 : List (List Nat) := [[29, 29], [13, 97]]
theorem level7140 : Covers 221340 gs 7140 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=2) (words:=words420)
    level420 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words7140 : List (List Nat) := [[37, 193]]
theorem level221340 : Covers 221340 gs 221340 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=15) (words:=words7140)
    level7140 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 221340 302 = true := check_of_cover (by decide) level221340
end Q221340
namespace Q217770
def allowed : List Nat := [11, 13, 31, 73, 79, 211]
abbrev gs := gensFor 217770 302 217770
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 217770 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 217770 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 217770 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 217770 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 217770 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level3570 : Covers 217770 gs 3570 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words3570 : List (List Nat) := [[13, 73, 79]]
theorem level217770 : Covers 217770 gs 217770 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=61) (words:=words3570)
    level3570 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q217770_N61
theorem fallback : checkGen 217770 302 = true := check_of_cover (by decide) level217770
end Q217770
namespace Q217350
def allowed : List Nat := [11, 37, 43, 71, 73, 109, 157, 163]
abbrev gs := gensFor 217350 302 217350
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 217350 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 217350 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level54 : Covers 217350 gs 54 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=8) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level1350 : Covers 217350 gs 1350 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=2) (words:=words54)
    level54 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1350 : List (List Nat) := [[37, 73], [43, 157]]
theorem level9450 : Covers 217350 gs 9450 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words1350)
    level1350 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words9450 : List (List Nat) := [[11, 11, 11, 71]]
theorem level217350 : Covers 217350 gs 217350 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=11) (words:=words9450)
    level9450 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 217350 302 = true := check_of_cover (by decide) level217350
end Q217350
namespace Q219240
def allowed : List Nat := [11, 13, 17, 19, 23, 41, 47, 59, 89, 173, 283]
abbrev gs := gensFor 219240 302 219240
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 219240 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level8 : Covers 219240 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17], [41]]
theorem level216 : Covers 219240 gs 216 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=3) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words216 : List (List Nat) := [[11, 59], [17, 89]]
theorem level1080 : Covers 219240 gs 1080 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words216)
    level216 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1080 : List (List Nat) := [[23, 47]]
theorem level7560 : Covers 219240 gs 7560 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words1080)
    level1080 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words7560 : List (List Nat) := [[11, 17, 283], [19, 23, 173]]
theorem level219240 : Covers 219240 gs 219240 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=3) (words:=words7560)
    level7560 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 219240 302 = true := check_of_cover (by decide) level219240
end Q219240
namespace Q217560
def allowed : List Nat := [11, 13, 17, 19, 23, 59, 67, 73, 97, 241]
abbrev gs := gensFor 217560 302 217560
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 217560 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level8 : Covers 217560 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 217560 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 217560 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[11, 11], [241]]
theorem level5880 : Covers 217560 gs 5880 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=5) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words5880 : List (List Nat) := [[13, 23, 59], [19, 67, 97]]
theorem level217560 : Covers 217560 gs 217560 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=37) (rounds:=3) (words:=words5880)
    level5880 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 217560 302 = true := check_of_cover (by decide) level217560
end Q217560
namespace Q220080
def allowed : List Nat := [11, 13, 17, 47, 97, 241]
abbrev gs := gensFor 220080 302 220080
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 220080 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level16 : Covers 220080 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 220080 gs 48 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words48 : List (List Nat) := [[97]]
theorem level240 : Covers 220080 gs 240 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words48)
    level48 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words240 : List (List Nat) := [[241]]
theorem level1680 : Covers 220080 gs 1680 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words240)
    level240 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1680 : List (List Nat) := [[11, 13, 47]]
theorem level220080 : Covers 220080 gs 220080 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=131) (words:=words1680)
    level1680 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q220080_N131
theorem fallback : checkGen 220080 302 = true := check_of_cover (by decide) level220080
end Q220080
namespace Q218790
def allowed : List Nat := [7, 19, 23, 29, 31, 37, 47, 53, 61, 181, 211, 239, 271, 283]
abbrev gs := gensFor 218790 302 218790
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 218790 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 218790 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [23]]
theorem level18 : Covers 218790 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 218790 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level990 : Covers 218790 gs 990 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words990 : List (List Nat) := [[7, 283], [29, 239]]
theorem level12870 : Covers 218790 gs 12870 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=1) (words:=words990)
    level990 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12870 : List (List Nat) := [[61, 211], [31, 47, 53]]
theorem level218790 : Covers 218790 gs 218790 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=2) (words:=words12870)
    level12870 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 218790 302 = true := check_of_cover (by decide) level218790
end Q218790
namespace Q220110
def allowed : List Nat := [7, 13, 17, 19, 31, 47, 61, 127, 139]
abbrev gs := gensFor 220110 302 220110
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 220110 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 220110 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 220110 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 220110 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level330 : Covers 220110 gs 330 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words330 : List (List Nat) := [[13, 127], [19, 139]]
theorem level7590 : Covers 220110 gs 7590 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=3) (words:=words330)
    level330 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words7590 : List (List Nat) := [[17, 19, 47]]
theorem level220110 : Covers 220110 gs 220110 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=14) (words:=words7590)
    level7590 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 220110 302 = true := check_of_cover (by decide) level220110
end Q220110
namespace Q219780
def allowed : List Nat := [7, 13, 17, 19, 23, 31, 47, 71, 109, 199, 251]
abbrev gs := gensFor 219780 302 219780
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 219780 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 219780 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level108 : Covers 219780 gs 108 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=2) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words108 : List (List Nat) := [[109], [7, 31]]
theorem level540 : Covers 219780 gs 540 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words108)
    level108 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words540 : List (List Nat) := [[23, 47], [19, 199]]
theorem level5940 : Covers 219780 gs 5940 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words540)
    level540 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words5940 : List (List Nat) := [[109, 109], [71, 251]]
theorem level219780 : Covers 219780 gs 219780 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=37) (rounds:=4) (words:=words5940)
    level5940 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 219780 302 = true := check_of_cover (by decide) level219780
end Q219780
namespace Q219912
def allowed : List Nat := [5, 13, 19, 41, 73, 79, 97, 131, 181, 197]
abbrev gs := gensFor 219912 302 219912
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 219912 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [19]]
theorem level8 : Covers 219912 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level24 : Covers 219912 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level1176 : Covers 219912 gs 1176 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=49) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q219912_N49
def words1176 : List (List Nat) := [[13, 181], [97, 97]]
theorem level12936 : Covers 219912 gs 12936 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words1176)
    level1176 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12936 : List (List Nat) := [[197, 197], [5, 79, 131]]
theorem level219912 : Covers 219912 gs 219912 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=3) (words:=words12936)
    level12936 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 219912 302 = true := check_of_cover (by decide) level219912
end Q219912
end FM06.Lower.C1
