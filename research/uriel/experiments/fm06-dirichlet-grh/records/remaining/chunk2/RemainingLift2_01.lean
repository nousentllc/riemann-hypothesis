import Chunk0Stage
import RemainingFrontier

namespace FM06.OrderWitness
open Ankeny.Checker
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096

private theorem card43 : Nat.card (ZMod 43)ˣ = 42 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (43 ^ (0 + 1)) = 42
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 43)]
  decide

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

private theorem card59 : Nat.card (ZMod 59)ˣ = 58 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (59 ^ (0 + 1)) = 58
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 59)]
  decide

private theorem card61 : Nat.card (ZMod 61)ˣ = 60 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (61 ^ (0 + 1)) = 60
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 61)]
  decide

private theorem card79 : Nat.card (ZMod 79)ˣ = 78 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (79 ^ (0 + 1)) = 78
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 79)]
  decide

private theorem card101 : Nat.card (ZMod 101)ˣ = 100 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (101 ^ (0 + 1)) = 100
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 101)]
  decide

private theorem card103 : Nat.card (ZMod 103)ˣ = 102 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (103 ^ (0 + 1)) = 102
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 103)]
  decide

private theorem card121 : Nat.card (ZMod 121)ˣ = 110 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (11 ^ (1 + 1)) = 110
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 11)]
  decide

private theorem card125 : Nat.card (ZMod 125)ˣ = 100 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (5 ^ (2 + 1)) = 100
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 5)]
  decide

private theorem card169 : Nat.card (ZMod 169)ˣ = 156 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (13 ^ (1 + 1)) = 156
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 13)]
  decide

theorem reaches_Q272580_N59 : reachesAll 59 [55] = true := by
  apply reaches_of_primitive_tests (a:=55) (by decide) (by decide) (by decide)
  rw [card59]
  intro p hp hd
  have expanded : p ∣ 2 * (29) := hd
  have possible : p = 2 ∨ p = 29 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 29))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q272580_N59

theorem reaches_Q275730_N101 : reachesAll 101 [7] = true := by
  apply reaches_of_primitive_tests (a:=7) (by decide) (by decide) (by decide)
  rw [card101]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q275730_N101

theorem reaches_Q273000_N125 : reachesAll 125 [73] = true := by
  apply reaches_of_primitive_tests (a:=73) (by decide) (by decide) (by decide)
  rw [card125]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q273000_N125

theorem reaches_Q273420_N49 : reachesAll 49 [24] = true := by
  apply reaches_of_primitive_tests (a:=24) (by decide) (by decide) (by decide)
  rw [card49]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q273420_N49

theorem reaches_Q276360_N47 : reachesAll 47 [31] = true := by
  apply reaches_of_primitive_tests (a:=31) (by decide) (by decide) (by decide)
  rw [card47]
  intro p hp hd
  have expanded : p ∣ 2 * (23) := hd
  have possible : p = 2 ∨ p = 23 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q276360_N47

theorem reaches_Q275880_N121 : reachesAll 121 [116] = true := by
  apply reaches_of_primitive_tests (a:=116) (by decide) (by decide) (by decide)
  rw [card121]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (11)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q275880_N121

theorem reaches_Q281820_N61 : reachesAll 61 [17] = true := by
  apply reaches_of_primitive_tests (a:=17) (by decide) (by decide) (by decide)
  rw [card61]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q281820_N61

theorem reaches_Q281190_N103 : reachesAll 103 [6] = true := by
  apply reaches_of_primitive_tests (a:=6) (by decide) (by decide) (by decide)
  rw [card103]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (17)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 17 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q281190_N103

theorem reaches_Q282030_N79 : reachesAll 79 [29] = true := by
  apply reaches_of_primitive_tests (a:=29) (by decide) (by decide) (by decide)
  rw [card79]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (13)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q282030_N79

theorem reaches_Q279930_N43 : reachesAll 43 [34] = true := by
  apply reaches_of_primitive_tests (a:=34) (by decide) (by decide) (by decide)
  rw [card43]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q279930_N43

theorem reaches_Q278250_N125 : reachesAll 125 [13] = true := by
  apply reaches_of_primitive_tests (a:=13) (by decide) (by decide) (by decide)
  rw [card125]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q278250_N125

theorem reaches_Q278850_N169 : reachesAll 169 [41] = true := by
  apply reaches_of_primitive_tests (a:=41) (by decide) (by decide) (by decide)
  rw [card169]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (13))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q278850_N169

theorem reaches_Q280500_N125 : reachesAll 125 [13] = true := by
  apply reaches_of_primitive_tests (a:=13) (by decide) (by decide) (by decide)
  rw [card125]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q280500_N125

end FM06.OrderWitness
namespace FM06.Lower.C2
open LLS.Check Ankeny.Checker FM06.Search
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q274890
def allowed : List Nat := [13, 19, 23, 29, 31, 41, 47, 61, 71, 103, 157, 193, 251]
abbrev gs := gensFor 274890 313 274890
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 274890 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 274890 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 274890 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 274890 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level1470 : Covers 274890 gs 1470 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=4) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1470 : List (List Nat) := [[41, 251]]
theorem level16170 : Covers 274890 gs 16170 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words1470)
    level1470 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16170 : List (List Nat) := [[103, 157], [41, 47, 193], [19, 29, 31, 71]]
theorem level274890 : Covers 274890 gs 274890 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=2) (words:=words16170)
    level16170 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 274890 313 = true := check_of_cover (by decide) level274890
end Q274890
namespace Q272580
def allowed : List Nat := [13, 17, 19, 29, 61, 83, 97, 167]
abbrev gs := gensFor 272580 313 272580
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 272580 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 272580 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 272580 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 272580 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 272580 gs 420 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words420 : List (List Nat) := [[29, 29], [13, 97]]
theorem level4620 : Covers 272580 gs 4620 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words420)
    level420 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167]]
theorem level272580 : Covers 272580 gs 272580 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=59) (words:=words4620)
    level4620 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q272580_N59
theorem fallback : checkGen 272580 313 = true := check_of_cover (by decide) level272580
end Q272580
namespace Q275730
def allowed : List Nat := [11, 19, 31, 37, 41, 43, 61, 127, 211]
abbrev gs := gensFor 275730 313 275730
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 275730 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 275730 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 275730 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 275730 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 275730 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[211], [41, 41], [31, 61]]
theorem level2730 : Covers 275730 gs 2730 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=1) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127]]
theorem level275730 : Covers 275730 gs 275730 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=101) (words:=words2730)
    level2730 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q275730_N101
theorem fallback : checkGen 275730 313 = true := check_of_cover (by decide) level275730
end Q275730
namespace Q273000
def allowed : List Nat := [11, 17, 19, 23, 29, 37, 59, 73, 137, 241, 251, 281]
abbrev gs := gensFor 273000 313 273000
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 273000 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [23]]
theorem level8 : Covers 273000 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 273000 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level3000 : Covers 273000 gs 3000 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=125) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q273000_N125
def words3000 : List (List Nat) := [[19, 19, 241]]
theorem level21000 : Covers 273000 gs 21000 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words3000)
    level3000 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words21000 : List (List Nat) := [[251, 251], [29, 37, 137], [19, 59, 281]]
theorem level273000 : Covers 273000 gs 273000 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=1) (words:=words21000)
    level21000 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 273000 313 = true := check_of_cover (by decide) level273000
end Q273000
namespace Q271320
def allowed : List Nat := [11, 13, 29, 41, 47, 73, 97, 241]
abbrev gs := gensFor 271320 313 271320
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 271320 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level8 : Covers 271320 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level24 : Covers 271320 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 271320 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[11, 11], [241]]
theorem level840 : Covers 271320 gs 840 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words840 : List (List Nat) := [[29, 29], [11, 13, 47]]
theorem level14280 : Covers 271320 gs 14280 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=3) (words:=words840)
    level840 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words14280 : List (List Nat) := [[13, 13, 13, 13], [11, 11, 73, 97]]
theorem level271320 : Covers 271320 gs 271320 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words14280)
    level14280 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 271320 313 = true := check_of_cover (by decide) level271320
end Q271320
namespace Q275310
def allowed : List Nat := [11, 13, 31, 37, 61, 89, 97, 181, 269, 271]
abbrev gs := gensFor 275310 313 275310
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 275310 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 275310 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 275310 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[37]]
theorem level90 : Covers 275310 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 275310 gs 630 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97], [31, 61]]
theorem level11970 : Covers 275310 gs 11970 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words630)
    level630 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words11970 : List (List Nat) := [[89, 269]]
theorem level275310 : Covers 275310 gs 275310 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=11) (words:=words11970)
    level11970 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 275310 313 = true := check_of_cover (by decide) level275310
end Q275310
namespace Q274050
def allowed : List Nat := [11, 19, 23, 37, 43, 73, 109, 157, 163, 173]
abbrev gs := gensFor 274050 313 274050
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 274050 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 274050 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level54 : Covers 274050 gs 54 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=8) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level1350 : Covers 274050 gs 1350 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=2) (words:=words54)
    level54 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1350 : List (List Nat) := [[37, 73], [43, 157]]
theorem level9450 : Covers 274050 gs 9450 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words1350)
    level1350 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words9450 : List (List Nat) := [[19, 23, 173]]
theorem level274050 : Covers 274050 gs 274050 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=13) (words:=words9450)
    level9450 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 274050 313 = true := check_of_cover (by decide) level274050
end Q274050
namespace Q273420
def allowed : List Nat := [11, 13, 17, 19, 23, 37, 59, 79, 157, 181, 233]
abbrev gs := gensFor 273420 313 273420
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 273420 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 273420 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level36 : Covers 273420 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 273420 gs 180 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words180 : List (List Nat) := [[181, 19, 19]]
theorem level8820 : Covers 273420 gs 8820 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=49) (words:=words180)
    level180 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q273420_N49
def words8820 : List (List Nat) := [[13, 23, 59], [11, 11, 13, 157], [23, 79, 233]]
theorem level273420 : Covers 273420 gs 273420 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=2) (words:=words8820)
    level8820 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 273420 313 = true := check_of_cover (by decide) level273420
end Q273420
namespace Q271950
def allowed : List Nat := [11, 13, 19, 41, 47, 61, 107, 151, 241]
abbrev gs := gensFor 271950 313 271950
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 271950 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 271950 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 271950 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level150 : Covers 271950 gs 150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=9) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words150 : List (List Nat) := [[151], [11, 41]]
theorem level7350 : Covers 271950 gs 7350 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=5) (words:=words150)
    level150 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words7350 : List (List Nat) := [[61, 241], [19, 47, 107]]
theorem level271950 : Covers 271950 gs 271950 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=37) (rounds:=4) (words:=words7350)
    level7350 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 271950 313 = true := check_of_cover (by decide) level271950
end Q271950
namespace Q275520
def allowed : List Nat := [11, 13, 17, 31, 47, 59, 67, 113, 193, 257]
abbrev gs := gensFor 275520 313 275520
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 275520 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level64 : Covers 275520 gs 64 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=64) (rounds:=3) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words64 : List (List Nat) := [[257]]
theorem level192 : Covers 275520 gs 192 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words64)
    level64 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words192 : List (List Nat) := [[193]]
theorem level960 : Covers 275520 gs 960 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words192)
    level192 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words960 : List (List Nat) := [[31, 31], [17, 113]]
theorem level6720 : Covers 275520 gs 6720 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words960)
    level960 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6720 : List (List Nat) := [[11, 13, 47], [17, 59, 67]]
theorem level275520 : Covers 275520 gs 275520 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=41) (rounds:=3) (words:=words6720)
    level6720 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 275520 313 = true := check_of_cover (by decide) level275520
end Q275520
namespace Q276360
def allowed : List Nat := [11, 13, 17, 23, 59, 73, 241, 283]
abbrev gs := gensFor 276360 313 276360
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 276360 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level8 : Covers 276360 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 276360 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 276360 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[11, 11], [241]]
theorem level5880 : Covers 276360 gs 5880 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=5) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words5880 : List (List Nat) := [[13, 23, 59, 11, 17, 283]]
theorem level276360 : Covers 276360 gs 276360 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=47) (words:=words5880)
    level5880 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q276360_N47
theorem fallback : checkGen 276360 313 = true := check_of_cover (by decide) level276360
end Q276360
namespace Q274560
def allowed : List Nat := [7, 17, 19, 23, 29, 31, 53, 73, 83, 113, 197, 239, 257]
abbrev gs := gensFor 274560 313 274560
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 274560 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [19]]
def gens1 : List Nat := words1.map fun w => w.prod % 128
theorem sweep1_1 : FM06.Chunk0.sweep 128 gens1 2 = 166194262517508356960159323793129634 := by decide +kernel
theorem mask1_1 : FM06.Chunk0.closeN 128 gens1 1 2 = 166194262517508356960159323793129634 := by
  exact sweep1_1
theorem sweep1_2 : FM06.Chunk0.sweep 128 gens1 166194262517508356960159323793129634 = 226146152615084455311028084167534059682 := by decide +kernel
theorem mask1_2 : FM06.Chunk0.closeN 128 gens1 2 2 = 226146152615084455311028084167534059682 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_1, sweep1_2]
theorem sweep1_3 : FM06.Chunk0.sweep 128 gens1 226146152615084455311028084167534059682 = 226854911280625491183208930169303214754 := by decide +kernel
theorem mask1_3 : FM06.Chunk0.closeN 128 gens1 3 2 = 226854911280625491183208930169303214754 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_2, sweep1_3]
theorem sweep1_4 : FM06.Chunk0.sweep 128 gens1 226854911280625491183208930169303214754 = 226854911280625642308916404954510011050 := by decide +kernel
theorem mask1_4 : FM06.Chunk0.closeN 128 gens1 4 2 = 226854911280625642308916404954510011050 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_3, sweep1_4]
theorem sweep1_5 : FM06.Chunk0.sweep 128 gens1 226854911280625642308916404954510011050 = 226854911280625642308916404954512140970 := by decide +kernel
theorem mask1_5 : FM06.Chunk0.closeN 128 gens1 5 2 = 226854911280625642308916404954512140970 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_4, sweep1_5]
theorem level128 : Covers 274560 gs 128 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=128) (rounds:=5) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by change FM06.Chunk0.coversUnits 128 (FM06.Chunk0.closeN 128 gens1 5 2) = true; rw [mask1_5]; decide +kernel)
def words128 : List (List Nat) := [[257]]
theorem level384 : Covers 274560 gs 384 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words128)
    level128 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words384 : List (List Nat) := [[29, 53]]
theorem level1920 : Covers 274560 gs 1920 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words384)
    level384 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1920 : List (List Nat) := [[17, 113]]
theorem level21120 : Covers 274560 gs 21120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words1920)
    level1920 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words21120 : List (List Nat) := [[23, 73, 239], [31, 83, 197]]
theorem level274560 : Covers 274560 gs 274560 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=3) (words:=words21120)
    level21120 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 274560 313 = true := check_of_cover (by decide) level274560
end Q274560
namespace Q275880
def allowed : List Nat := [7, 13, 17, 73, 103, 113, 127, 257]
abbrev gs := gensFor 275880 313 275880
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 275880 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [13]]
theorem level8 : Covers 275880 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 275880 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[7, 7], [73]]
theorem level120 : Covers 275880 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[7, 103]]
theorem level14520 : Covers 275880 gs 14520 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=121) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q275880_N121
def words14520 : List (List Nat) := [[113, 257], [7, 7, 7, 127]]
theorem level275880 : Covers 275880 gs 275880 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words14520)
    level14520 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 275880 313 = true := check_of_cover (by decide) level275880
end Q275880
namespace Q273240
def allowed : List Nat := [7, 13, 17, 29, 31, 41, 43, 61, 109, 149, 191, 311]
abbrev gs := gensFor 273240 313 273240
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 273240 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [13]]
theorem level8 : Covers 273240 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17], [41]]
theorem level216 : Covers 273240 gs 216 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=3) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words216 : List (List Nat) := [[7, 31]]
theorem level1080 : Covers 273240 gs 1080 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words216)
    level216 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1080 : List (List Nat) := [[29, 149], [7, 43, 61]]
theorem level11880 : Covers 273240 gs 11880 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words1080)
    level1080 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words11880 : List (List Nat) := [[109, 109], [191, 311]]
theorem level273240 : Covers 273240 gs 273240 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=3) (words:=words11880)
    level11880 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 273240 313 = true := check_of_cover (by decide) level273240
end Q273240
namespace Q271830
def allowed : List Nat := [7, 11, 29, 31, 59, 61, 71, 89, 149, 223]
abbrev gs := gensFor 271830 313 271830
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 271830 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 271830 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 271830 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 271830 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level390 : Covers 271830 gs 390 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words390 : List (List Nat) := [[11, 71], [7, 223]]
theorem level6630 : Covers 271830 gs 6630 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=4) (words:=words390)
    level390 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6630 : List (List Nat) := [[89, 149], [29, 31, 59]]
theorem level271830 : Covers 271830 gs 271830 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=41) (rounds:=4) (words:=words6630)
    level6630 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 271830 313 = true := check_of_cover (by decide) level271830
end Q271830
namespace Q274170
def allowed : List Nat := [7, 11, 17, 23, 31, 43, 47, 61, 67, 71, 79, 173, 257]
abbrev gs := gensFor 274170 313 274170
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 274170 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 274170 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 274170 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 274170 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level390 : Covers 274170 gs 390 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words390 : List (List Nat) := [[17, 23], [11, 71]]
theorem level7410 : Covers 274170 gs 7410 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=2) (words:=words390)
    level390 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words7410 : List (List Nat) := [[11, 43, 47], [7, 67, 79], [173, 257]]
theorem level274170 : Covers 274170 gs 274170 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=37) (rounds:=2) (words:=words7410)
    level7410 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 274170 313 = true := check_of_cover (by decide) level274170
end Q274170
namespace Q276276
def allowed : List Nat := [5, 17, 19, 37, 41, 61, 293]
abbrev gs := gensFor 276276 313 276276
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 276276 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 276276 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 276276 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[5, 5], [61]]
theorem level84 : Covers 276276 gs 84 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words84 : List (List Nat) := [[5, 17]]
theorem level924 : Covers 276276 gs 924 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words84)
    level84 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words924 : List (List Nat) := [[5, 5, 37]]
theorem level12012 : Covers 276276 gs 12012 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words924)
    level924 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12012 : List (List Nat) := [[41, 293]]
theorem level276276 : Covers 276276 gs 276276 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=11) (words:=words12012)
    level12012 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 276276 313 = true := check_of_cover (by decide) level276276
end Q276276
namespace Q272118
def allowed : List Nat := [5, 13, 17, 37, 43, 97, 181]
abbrev gs := gensFor 272118 313 272118
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 272118 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 272118 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 272118 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [5, 5]]
theorem level42 : Covers 272118 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[43], [5, 17]]
theorem level462 : Covers 272118 gs 462 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words462 : List (List Nat) := [[5, 5, 37]]
theorem level8778 : Covers 272118 gs 8778 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=8) (words:=words462)
    level462 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8778 : List (List Nat) := [[97, 181]]
theorem level272118 : Covers 272118 gs 272118 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=15) (words:=words8778)
    level8778 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 272118 313 = true := check_of_cover (by decide) level272118
end Q272118
namespace Q281820
def allowed : List Nat := [13, 17, 19, 29, 37, 43, 83, 97, 151, 167, 181, 241]
abbrev gs := gensFor 281820 314 281820
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 281820 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 281820 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 281820 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 281820 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[181], [241]]
theorem level420 : Covers 281820 gs 420 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words420 : List (List Nat) := [[29, 29], [13, 97]]
theorem level4620 : Covers 281820 gs 4620 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words420)
    level420 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167, 37, 43, 151]]
theorem level281820 : Covers 281820 gs 281820 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=61) (words:=words4620)
    level4620 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q281820_N61
theorem fallback : checkGen 281820 314 = true := check_of_cover (by decide) level281820
end Q281820
namespace Q277200
def allowed : List Nat := [13, 17, 19, 23, 29, 37, 97, 109, 167, 173, 277, 307]
abbrev gs := gensFor 277200 314 277200
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 277200 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level16 : Covers 277200 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17], [97]]
theorem level144 : Covers 277200 gs 144 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words144 : List (List Nat) := [[17, 17], [37, 109]]
theorem level3600 : Covers 277200 gs 3600 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=4) (words:=words144)
    level144 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words3600 : List (List Nat) := [[13, 277]]
theorem level25200 : Covers 277200 gs 25200 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words3600)
    level3600 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words25200 : List (List Nat) := [[19, 23, 173], [29, 167, 307]]
theorem level277200 : Covers 277200 gs 277200 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=3) (words:=words25200)
    level25200 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 277200 314 = true := check_of_cover (by decide) level277200
end Q277200
namespace Q279510
def allowed : List Nat := [13, 17, 31, 211]
abbrev gs := gensFor 279510 314 279510
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 279510 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 279510 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 279510 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 279510 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 279510 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level279510 : Covers 279510 gs 279510 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=1331) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q279510_N1331
theorem fallback : checkGen 279510 314 = true := check_of_cover (by decide) level279510
end Q279510
namespace Q278460
def allowed : List Nat := [11, 19, 29, 37, 157, 181, 199, 313]
abbrev gs := gensFor 278460 314 278460
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 278460 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 278460 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level36 : Covers 278460 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 278460 gs 180 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words180 : List (List Nat) := [[181], [19, 19]]
theorem level1260 : Covers 278460 gs 1260 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words180)
    level180 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1260 : List (List Nat) := [[19, 199]]
theorem level16380 : Covers 278460 gs 16380 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words1260)
    level1260 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16380 : List (List Nat) := [[181, 181], [157, 313]]
theorem level278460 : Covers 278460 gs 278460 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=3) (words:=words16380)
    level16380 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 278460 314 = true := check_of_cover (by decide) level278460
end Q278460
namespace Q281190
def allowed : List Nat := [11, 19, 31, 37, 41, 43, 61, 67, 127, 163, 211]
abbrev gs := gensFor 281190 314 281190
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 281190 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 281190 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 281190 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 281190 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 281190 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[211], [41, 41], [31, 61]]
theorem level2730 : Covers 281190 gs 2730 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=1) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127, 67, 163]]
theorem level281190 : Covers 281190 gs 281190 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=103) (words:=words2730)
    level2730 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q281190_N103
theorem fallback : checkGen 281190 314 = true := check_of_cover (by decide) level281190
end Q281190
namespace Q282030
def allowed : List Nat := [11, 13, 23, 31, 37, 127, 193, 211]
abbrev gs := gensFor 282030 314 282030
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 282030 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 282030 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 282030 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 282030 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 282030 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level3570 : Covers 282030 gs 3570 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words3570 : List (List Nat) := [[37, 193, 11, 23, 127]]
theorem level282030 : Covers 282030 gs 282030 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=79) (words:=words3570)
    level3570 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q282030_N79
theorem fallback : checkGen 282030 314 = true := check_of_cover (by decide) level282030
end Q282030
namespace Q279300
def allowed : List Nat := [11, 13, 17, 53, 61, 191, 241]
abbrev gs := gensFor 279300 314 279300
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 279300 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 279300 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 279300 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level300 : Covers 279300 gs 300 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=9) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words300 : List (List Nat) := [[17, 53], [11, 191]]
theorem level14700 : Covers 279300 gs 14700 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=3) (words:=words300)
    level300 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words14700 : List (List Nat) := [[61, 241]]
theorem level279300 : Covers 279300 gs 279300 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=8) (words:=words14700)
    level14700 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 279300 314 = true := check_of_cover (by decide) level279300
end Q279300
namespace Q280140
def allowed : List Nat := [11, 13, 17, 37, 61, 97, 139, 241]
abbrev gs := gensFor 280140 314 280140
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 280140 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 280140 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 280140 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 280140 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 280140 gs 420 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words420 : List (List Nat) := [[13, 97]]
theorem level9660 : Covers 280140 gs 9660 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=11) (words:=words420)
    level420 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words9660 : List (List Nat) := [[139, 139], [13, 37, 241]]
theorem level280140 : Covers 280140 gs 280140 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=4) (words:=words9660)
    level9660 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 280140 314 = true := check_of_cover (by decide) level280140
end Q280140
namespace Q279930
def allowed : List Nat := [11, 13, 29, 61, 97, 199, 211, 229]
abbrev gs := gensFor 279930 314 279930
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 279930 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 279930 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 279930 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 279930 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level210 : Covers 279930 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[211], [29, 29], [13, 97]]
theorem level6510 : Covers 279930 gs 6510 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=2) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6510 : List (List Nat) := [[199, 229]]
theorem level279930 : Covers 279930 gs 279930 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=43) (words:=words6510)
    level6510 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q279930_N43
theorem fallback : checkGen 279930 314 = true := check_of_cover (by decide) level279930
end Q279930
namespace Q279720
def allowed : List Nat := [11, 13, 17, 23, 41, 47, 59, 89, 139, 283]
abbrev gs := gensFor 279720 314 279720
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 279720 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level8 : Covers 279720 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17], [41]]
theorem level216 : Covers 279720 gs 216 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=3) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words216 : List (List Nat) := [[11, 59], [17, 89]]
theorem level1080 : Covers 279720 gs 1080 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words216)
    level216 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1080 : List (List Nat) := [[23, 47]]
theorem level7560 : Covers 279720 gs 7560 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words1080)
    level1080 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words7560 : List (List Nat) := [[11, 17, 283], [11, 89, 139]]
theorem level279720 : Covers 279720 gs 279720 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=37) (rounds:=4) (words:=words7560)
    level7560 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 279720 314 = true := check_of_cover (by decide) level279720
end Q279720
namespace Q278250
def allowed : List Nat := [11, 13, 17, 19, 59, 79, 89, 109]
abbrev gs := gensFor 278250 314 278250
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 278250 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 278250 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 278250 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level750 : Covers 278250 gs 750 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=125) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q278250_N125
def words750 : List (List Nat) := [[19, 79]]
theorem level5250 : Covers 278250 gs 5250 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words750)
    level750 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words5250 : List (List Nat) := [[59, 89], [17, 17, 109]]
theorem level278250 : Covers 278250 gs 278250 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=53) (rounds:=4) (words:=words5250)
    level5250 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 278250 314 = true := check_of_cover (by decide) level278250
end Q278250
namespace Q278850
def allowed : List Nat := [7, 17, 19, 23, 41, 43, 151, 307]
abbrev gs := gensFor 278850 314 278850
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 278850 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 278850 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 278850 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7], [19]]
theorem level150 : Covers 278850 gs 150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words150 : List (List Nat) := [[151]]
theorem level1650 : Covers 278850 gs 1650 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words150)
    level150 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1650 : List (List Nat) := [[7, 23, 41, 7, 23, 41, 43, 307]]
theorem level278850 : Covers 278850 gs 278850 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=169) (words:=words1650)
    level1650 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q278850_N169
theorem fallback : checkGen 278850 314 = true := check_of_cover (by decide) level278850
end Q278850
namespace Q280500
def allowed : List Nat := [7, 13, 19, 29, 31, 37, 67, 79, 101, 229]
abbrev gs := gensFor 280500 314 280500
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 280500 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 280500 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 280500 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level1500 : Covers 280500 gs 1500 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=125) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q280500_N125
def words1500 : List (List Nat) := [[19, 79], [13, 31, 67]]
theorem level16500 : Covers 280500 gs 16500 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words1500)
    level1500 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16500 : List (List Nat) := [[37, 37, 229], [13, 13, 29, 101]]
theorem level280500 : Covers 280500 gs 280500 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=3) (words:=words16500)
    level16500 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 280500 314 = true := check_of_cover (by decide) level280500
end Q280500
namespace Q282150
def allowed : List Nat := [7, 13, 17, 23, 37, 73, 109, 149, 163, 193]
abbrev gs := gensFor 282150 314 282150
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 282150 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 282150 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [17]]
theorem level54 : Covers 282150 gs 54 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=3) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level1350 : Covers 282150 gs 1350 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=2) (words:=words54)
    level54 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1350 : List (List Nat) := [[7, 193], [37, 73]]
theorem level14850 : Covers 282150 gs 14850 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words1350)
    level1350 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words14850 : List (List Nat) := [[13, 23, 149]]
theorem level282150 : Covers 282150 gs 282150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=9) (words:=words14850)
    level14850 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 282150 314 = true := check_of_cover (by decide) level282150
end Q282150
namespace Q280830
def allowed : List Nat := [7, 13, 17, 19, 31, 41, 47, 61, 97, 127, 139, 193, 313]
abbrev gs := gensFor 280830 314 280830
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 280830 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 280830 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 280830 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 280830 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level330 : Covers 280830 gs 330 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words330 : List (List Nat) := [[13, 127], [19, 139]]
theorem level7590 : Covers 280830 gs 7590 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=3) (words:=words330)
    level330 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words7590 : List (List Nat) := [[17, 19, 47], [97, 313], [41, 47, 193]]
theorem level280830 : Covers 280830 gs 280830 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=37) (rounds:=3) (words:=words7590)
    level7590 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 280830 314 = true := check_of_cover (by decide) level280830
end Q280830
namespace Q278070
def allowed : List Nat := [7, 11, 29, 61, 71, 101, 151, 223, 233]
abbrev gs := gensFor 278070 314 278070
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 278070 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 278070 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 278070 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 278070 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[61], [11, 11], [151]]
theorem level390 : Covers 278070 gs 390 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=1) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words390 : List (List Nat) := [[11, 71], [7, 223]]
theorem level8970 : Covers 278070 gs 8970 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=6) (words:=words390)
    level390 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8970 : List (List Nat) := [[7, 11, 233], [7, 7, 29, 101]]
theorem level278070 : Covers 278070 gs 278070 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=4) (words:=words8970)
    level8970 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 278070 314 = true := check_of_cover (by decide) level278070
end Q278070
namespace Q281010
def allowed : List Nat := [7, 11, 13, 31, 73, 109, 127, 157]
abbrev gs := gensFor 281010 314 281010
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 281010 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 281010 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 281010 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 281010 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level510 : Covers 281010 gs 510 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=8) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words510 : List (List Nat) := [[7, 73], [13, 157]]
theorem level9690 : Covers 281010 gs 9690 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=2) (words:=words510)
    level510 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words9690 : List (List Nat) := [[7, 109, 127], [11, 11, 31, 31]]
theorem level281010 : Covers 281010 gs 281010 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=3) (words:=words9690)
    level9690 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 281010 314 = true := check_of_cover (by decide) level281010
end Q281010
namespace Q282282
def allowed : List Nat := [5, 17, 19, 37, 41, 43, 127, 227, 293]
abbrev gs := gensFor 282282 314 282282
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 282282 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 282282 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 282282 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[19]]
theorem level42 : Covers 282282 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[43], [5, 17]]
theorem level462 : Covers 282282 gs 462 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words462 : List (List Nat) := [[5, 5, 37]]
theorem level6006 : Covers 282282 gs 6006 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words462)
    level462 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6006 : List (List Nat) := [[41, 293], [5, 127, 227]]
theorem level282282 : Covers 282282 gs 282282 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=47) (rounds:=5) (words:=words6006)
    level6006 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 282282 314 = true := check_of_cover (by decide) level282282
end Q282282
namespace Q277134
def allowed : List Nat := [5, 7, 23, 31, 37, 59, 67, 89, 97, 103, 109]
abbrev gs := gensFor 277134 314 277134
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 277134 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 277134 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 277134 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level66 : Covers 277134 gs 66 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words66 : List (List Nat) := [[67]]
theorem level858 : Covers 277134 gs 858 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words66)
    level66 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words858 : List (List Nat) := [[5, 5, 103], [5, 23, 97]]
theorem level14586 : Covers 277134 gs 14586 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=2) (words:=words858)
    level858 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words14586 : List (List Nat) := [[5, 5, 59, 89], [7, 31, 37, 109]]
theorem level277134 : Covers 277134 gs 277134 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words14586)
    level14586 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 277134 314 = true := check_of_cover (by decide) level277134
end Q277134
end FM06.Lower.C2
