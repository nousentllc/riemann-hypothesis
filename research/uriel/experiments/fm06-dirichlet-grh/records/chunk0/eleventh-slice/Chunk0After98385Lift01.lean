import Chunk0Stage
import Chunk0EvenProbe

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

private theorem card53 : Nat.card (ZMod 53)ˣ = 52 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (53 ^ (0 + 1)) = 52
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 53)]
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

private theorem card67 : Nat.card (ZMod 67)ˣ = 66 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (67 ^ (0 + 1)) = 66
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 67)]
  decide

private theorem card71 : Nat.card (ZMod 71)ˣ = 70 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (71 ^ (0 + 1)) = 70
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 71)]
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

private theorem card83 : Nat.card (ZMod 83)ˣ = 82 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (83 ^ (0 + 1)) = 82
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 83)]
  decide

private theorem card97 : Nat.card (ZMod 97)ˣ = 96 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (97 ^ (0 + 1)) = 96
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 97)]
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

private theorem card107 : Nat.card (ZMod 107)ˣ = 106 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (107 ^ (0 + 1)) = 106
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 107)]
  decide

private theorem card109 : Nat.card (ZMod 109)ˣ = 108 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (109 ^ (0 + 1)) = 108
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 109)]
  decide

private theorem card113 : Nat.card (ZMod 113)ˣ = 112 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (113 ^ (0 + 1)) = 112
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 113)]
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

private theorem card137 : Nat.card (ZMod 137)ˣ = 136 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (137 ^ (0 + 1)) = 136
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 137)]
  decide

private theorem card139 : Nat.card (ZMod 139)ˣ = 138 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (139 ^ (0 + 1)) = 138
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 139)]
  decide

private theorem card163 : Nat.card (ZMod 163)ˣ = 162 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (163 ^ (0 + 1)) = 162
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 163)]
  decide

private theorem card167 : Nat.card (ZMod 167)ˣ = 166 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (167 ^ (0 + 1)) = 166
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 167)]
  decide

private theorem card169 : Nat.card (ZMod 169)ˣ = 156 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (13 ^ (1 + 1)) = 156
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 13)]
  decide

private theorem card173 : Nat.card (ZMod 173)ˣ = 172 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (173 ^ (0 + 1)) = 172
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 173)]
  decide

private theorem card251 : Nat.card (ZMod 251)ˣ = 250 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (251 ^ (0 + 1)) = 250
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 251)]
  decide

private theorem card257 : Nat.card (ZMod 257)ˣ = 256 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (257 ^ (0 + 1)) = 256
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 257)]
  decide

private theorem card263 : Nat.card (ZMod 263)ˣ = 262 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (263 ^ (0 + 1)) = 262
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 263)]
  decide

private theorem card499 : Nat.card (ZMod 499)ˣ = 498 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (499 ^ (0 + 1)) = 498
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 499)]
  decide

private theorem card503 : Nat.card (ZMod 503)ˣ = 502 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (503 ^ (0 + 1)) = 502
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 503)]
  decide

private theorem card509 : Nat.card (ZMod 509)ˣ = 508 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (509 ^ (0 + 1)) = 508
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 509)]
  decide

private theorem card521 : Nat.card (ZMod 521)ˣ = 520 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (521 ^ (0 + 1)) = 520
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 521)]
  decide

private theorem card523 : Nat.card (ZMod 523)ˣ = 522 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (523 ^ (0 + 1)) = 522
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 523)]
  decide

private theorem card529 : Nat.card (ZMod 529)ˣ = 506 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (23 ^ (1 + 1)) = 506
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 23)]
  decide

private theorem card625 : Nat.card (ZMod 625)ˣ = 500 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (5 ^ (3 + 1)) = 500
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 5)]
  decide

theorem reaches_Q104310_N61 : reachesAll 61 [31] = true := by
  apply reaches_of_primitive_tests (a:=31) (by decide) (by decide) (by decide)
  rw [card61]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q104310_N61

theorem reaches_Q104370_N71 : reachesAll 71 [67] = true := by
  apply reaches_of_primitive_tests (a:=67) (by decide) (by decide) (by decide)
  rw [card71]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (7)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q104370_N71

theorem reaches_Q104412_N113 : reachesAll 113 [21] = true := by
  apply reaches_of_primitive_tests (a:=21) (by decide) (by decide) (by decide)
  rw [card113]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (2 * (7)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q104412_N113

theorem reaches_Q104520_N67 : reachesAll 67 [20] = true := by
  apply reaches_of_primitive_tests (a:=20) (by decide) (by decide) (by decide)
  rw [card67]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (11)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q104520_N67

theorem reaches_Q104550_N41 : reachesAll 41 [22] = true := by
  apply reaches_of_primitive_tests (a:=22) (by decide) (by decide) (by decide)
  rw [card41]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q104550_N41

theorem reaches_Q104580_N83 : reachesAll 83 [46] = true := by
  apply reaches_of_primitive_tests (a:=46) (by decide) (by decide) (by decide)
  rw [card83]
  intro p hp hd
  have expanded : p ∣ 2 * (41) := hd
  have possible : p = 2 ∨ p = 41 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 41))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q104580_N83

theorem reaches_Q104790_N499 : reachesAll 499 [394] = true := by
  apply reaches_of_primitive_tests (a:=394) (by decide) (by decide) (by decide)
  rw [card499]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (83)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 83 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 83))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q104790_N499

theorem reaches_Q104940_N53 : reachesAll 53 [39] = true := by
  apply reaches_of_primitive_tests (a:=39) (by decide) (by decide) (by decide)
  rw [card53]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (13)) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q104940_N53

theorem reaches_Q105000_N625 : reachesAll 625 [73] = true := by
  apply reaches_of_primitive_tests (a:=73) (by decide) (by decide) (by decide)
  rw [card625]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5 * (5)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q105000_N625

theorem reaches_Q105060_N103 : reachesAll 103 [84] = true := by
  apply reaches_of_primitive_tests (a:=84) (by decide) (by decide) (by decide)
  rw [card103]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (17)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 17 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q105060_N103

theorem reaches_Q105210_N167 : reachesAll 167 [92] = true := by
  apply reaches_of_primitive_tests (a:=92) (by decide) (by decide) (by decide)
  rw [card167]
  intro p hp hd
  have expanded : p ∣ 2 * (83) := hd
  have possible : p = 2 ∨ p = 83 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 83))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q105210_N167

theorem reaches_Q105270_N121 : reachesAll 121 [61] = true := by
  apply reaches_of_primitive_tests (a:=61) (by decide) (by decide) (by decide)
  rw [card121]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (11)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q105270_N121

theorem reaches_Q105420_N251 : reachesAll 251 [6] = true := by
  apply reaches_of_primitive_tests (a:=6) (by decide) (by decide) (by decide)
  rw [card251]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q105420_N251

theorem reaches_Q105630_N503 : reachesAll 503 [211] = true := by
  apply reaches_of_primitive_tests (a:=211) (by decide) (by decide) (by decide)
  rw [card503]
  intro p hp hd
  have expanded : p ∣ 2 * (251) := hd
  have possible : p = 2 ∨ p = 251 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 251))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q105630_N503

theorem reaches_Q105672_N37 : reachesAll 37 [15] = true := by
  apply reaches_of_primitive_tests (a:=15) (by decide) (by decide) (by decide)
  rw [card37]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (3))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q105672_N37

theorem reaches_Q105930_N107 : reachesAll 107 [2] = true := by
  apply reaches_of_primitive_tests (a:=2) (by decide) (by decide) (by decide)
  rw [card107]
  intro p hp hd
  have expanded : p ∣ 2 * (53) := hd
  have possible : p = 2 ∨ p = 53 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 53))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q105930_N107

theorem reaches_Q106050_N101 : reachesAll 101 [90] = true := by
  apply reaches_of_primitive_tests (a:=90) (by decide) (by decide) (by decide)
  rw [card101]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q106050_N101

theorem reaches_Q106470_N169 : reachesAll 169 [32] = true := by
  apply reaches_of_primitive_tests (a:=32) (by decide) (by decide) (by decide)
  rw [card169]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (13))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q106470_N169

theorem reaches_Q106680_N127 : reachesAll 127 [48] = true := by
  apply reaches_of_primitive_tests (a:=48) (by decide) (by decide) (by decide)
  rw [card127]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (7))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q106680_N127

theorem reaches_Q106860_N137 : reachesAll 137 [54] = true := by
  apply reaches_of_primitive_tests (a:=54) (by decide) (by decide) (by decide)
  rw [card137]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (17))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 17 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q106860_N137

theorem reaches_Q106890_N509 : reachesAll 509 [243] = true := by
  apply reaches_of_primitive_tests (a:=243) (by decide) (by decide) (by decide)
  rw [card509]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (127)) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 127 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 127))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q106890_N509

theorem reaches_Q107160_N47 : reachesAll 47 [5] = true := by
  apply reaches_of_primitive_tests (a:=5) (by decide) (by decide) (by decide)
  rw [card47]
  intro p hp hd
  have expanded : p ∣ 2 * (23) := hd
  have possible : p = 2 ∨ p = 23 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q107160_N47

theorem reaches_Q107250_N125 : reachesAll 125 [8] = true := by
  apply reaches_of_primitive_tests (a:=8) (by decide) (by decide) (by decide)
  rw [card125]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q107250_N125

theorem reaches_Q107310_N73 : reachesAll 73 [31] = true := by
  apply reaches_of_primitive_tests (a:=31) (by decide) (by decide) (by decide)
  rw [card73]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (3 * (3)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q107310_N73

theorem reaches_Q107580_N163 : reachesAll 163 [89] = true := by
  apply reaches_of_primitive_tests (a:=89) (by decide) (by decide) (by decide)
  rw [card163]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (3 * (3)))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q107580_N163

theorem reaches_Q107730_N81 : reachesAll 81 [11] = true := by
  apply reaches_of_primitive_tests (a:=11) (by decide) (by decide) (by decide)
  rw [card81]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (3))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q107730_N81

theorem reaches_Q107910_N109 : reachesAll 109 [37] = true := by
  apply reaches_of_primitive_tests (a:=37) (by decide) (by decide) (by decide)
  rw [card109]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (3 * (3)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q107910_N109

theorem reaches_Q107940_N257 : reachesAll 257 [233] = true := by
  apply reaches_of_primitive_tests (a:=233) (by decide) (by decide) (by decide)
  rw [card257]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (2 * (2 * (2 * (2 * (2))))))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q107940_N257

theorem reaches_Q108120_N53 : reachesAll 53 [27] = true := by
  apply reaches_of_primitive_tests (a:=27) (by decide) (by decide) (by decide)
  rw [card53]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (13)) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q108120_N53

theorem reaches_Q108150_N103 : reachesAll 103 [101] = true := by
  apply reaches_of_primitive_tests (a:=101) (by decide) (by decide) (by decide)
  rw [card103]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (17)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 17 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q108150_N103

theorem reaches_Q108240_N41 : reachesAll 41 [17] = true := by
  apply reaches_of_primitive_tests (a:=17) (by decide) (by decide) (by decide)
  rw [card41]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q108240_N41

theorem reaches_Q108420_N139 : reachesAll 139 [32] = true := by
  apply reaches_of_primitive_tests (a:=32) (by decide) (by decide) (by decide)
  rw [card139]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (23)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 23 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q108420_N139

theorem reaches_Q108570_N47 : reachesAll 47 [22] = true := by
  apply reaches_of_primitive_tests (a:=22) (by decide) (by decide) (by decide)
  rw [card47]
  intro p hp hd
  have expanded : p ∣ 2 * (23) := hd
  have possible : p = 2 ∨ p = 23 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q108570_N47

theorem reaches_Q108630_N71 : reachesAll 71 [55] = true := by
  apply reaches_of_primitive_tests (a:=55) (by decide) (by decide) (by decide)
  rw [card71]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (7)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q108630_N71

theorem reaches_Q108780_N49 : reachesAll 49 [12] = true := by
  apply reaches_of_primitive_tests (a:=12) (by decide) (by decide) (by decide)
  rw [card49]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q108780_N49

theorem reaches_Q108780_N37 : reachesAll 37 [18] = true := by
  apply reaches_of_primitive_tests (a:=18) (by decide) (by decide) (by decide)
  rw [card37]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (3))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q108780_N37

theorem reaches_Q108990_N173 : reachesAll 173 [50] = true := by
  apply reaches_of_primitive_tests (a:=50) (by decide) (by decide) (by decide)
  rw [card173]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (43)) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 43 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 43))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q108990_N173

theorem reaches_Q109032_N59 : reachesAll 59 [8] = true := by
  apply reaches_of_primitive_tests (a:=8) (by decide) (by decide) (by decide)
  rw [card59]
  intro p hp hd
  have expanded : p ∣ 2 * (29) := hd
  have possible : p = 2 ∨ p = 29 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 29))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q109032_N59

theorem reaches_Q109140_N107 : reachesAll 107 [8] = true := by
  apply reaches_of_primitive_tests (a:=8) (by decide) (by decide) (by decide)
  rw [card107]
  intro p hp hd
  have expanded : p ∣ 2 * (53) := hd
  have possible : p = 2 ∨ p = 53 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 53))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q109140_N107

theorem reaches_Q109410_N521 : reachesAll 521 [328] = true := by
  apply reaches_of_primitive_tests (a:=328) (by decide) (by decide) (by decide)
  rw [card521]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (5 * (13)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q109410_N521

theorem reaches_Q109494_N79 : reachesAll 79 [29] = true := by
  apply reaches_of_primitive_tests (a:=29) (by decide) (by decide) (by decide)
  rw [card79]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (13)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q109494_N79

theorem reaches_Q109560_N83 : reachesAll 83 [60] = true := by
  apply reaches_of_primitive_tests (a:=60) (by decide) (by decide) (by decide)
  rw [card83]
  intro p hp hd
  have expanded : p ∣ 2 * (41) := hd
  have possible : p = 2 ∨ p = 41 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 41))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q109560_N83

theorem reaches_Q109650_N43 : reachesAll 43 [20] = true := by
  apply reaches_of_primitive_tests (a:=20) (by decide) (by decide) (by decide)
  rw [card43]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q109650_N43

theorem reaches_Q109746_N67 : reachesAll 67 [31] = true := by
  apply reaches_of_primitive_tests (a:=31) (by decide) (by decide) (by decide)
  rw [card67]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (11)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q109746_N67

theorem reaches_Q109830_N523 : reachesAll 523 [211] = true := by
  apply reaches_of_primitive_tests (a:=211) (by decide) (by decide) (by decide)
  rw [card523]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (29))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 29 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 29))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q109830_N523

theorem reaches_Q110040_N131 : reachesAll 131 [40] = true := by
  apply reaches_of_primitive_tests (a:=40) (by decide) (by decide) (by decide)
  rw [card131]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (13)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q110040_N131

theorem reaches_Q110220_N167 : reachesAll 167 [136] = true := by
  apply reaches_of_primitive_tests (a:=136) (by decide) (by decide) (by decide)
  rw [card167]
  intro p hp hd
  have expanded : p ∣ 2 * (83) := hd
  have possible : p = 2 ∨ p = 83 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 83))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q110220_N167

theorem reaches_Q110250_N125 : reachesAll 125 [37] = true := by
  apply reaches_of_primitive_tests (a:=37) (by decide) (by decide) (by decide)
  rw [card125]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q110250_N125

theorem reaches_Q110250_N49 : reachesAll 49 [38] = true := by
  apply reaches_of_primitive_tests (a:=38) (by decide) (by decide) (by decide)
  rw [card49]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q110250_N49

theorem reaches_Q110460_N263 : reachesAll 263 [209] = true := by
  apply reaches_of_primitive_tests (a:=209) (by decide) (by decide) (by decide)
  rw [card263]
  intro p hp hd
  have expanded : p ∣ 2 * (131) := hd
  have possible : p = 2 ∨ p = 131 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 131))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q110460_N263

theorem reaches_Q110550_N67 : reachesAll 67 [31] = true := by
  apply reaches_of_primitive_tests (a:=31) (by decide) (by decide) (by decide)
  rw [card67]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (11)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q110550_N67

theorem reaches_Q110580_N97 : reachesAll 97 [74] = true := by
  apply reaches_of_primitive_tests (a:=74) (by decide) (by decide) (by decide)
  rw [card97]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (2 * (2 * (3))))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q110580_N97

theorem reaches_Q110760_N71 : reachesAll 71 [7] = true := by
  apply reaches_of_primitive_tests (a:=7) (by decide) (by decide) (by decide)
  rw [card71]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (7)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q110760_N71

theorem reaches_Q111090_N529 : reachesAll 529 [203] = true := by
  apply reaches_of_primitive_tests (a:=203) (by decide) (by decide) (by decide)
  rw [card529]
  intro p hp hd
  have expanded : p ∣ 2 * (11 * (23)) := hd
  have possible : p = 2 ∨ p = 11 ∨ p = 23 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q111090_N529

theorem reaches_Q111180_N109 : reachesAll 109 [79] = true := by
  apply reaches_of_primitive_tests (a:=79) (by decide) (by decide) (by decide)
  rw [card109]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (3 * (3)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q111180_N109

end FM06.OrderWitness
namespace FM06.Lower.C0.Chunk0After98385
open LLS.Check Ankeny.Checker FM06.Search
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q104310
def allowed : List Nat := [7, 11, 13, 37, 113, 227]
abbrev gs := gensFor 104310 267 104310
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 104310 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 104310 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level18 : Covers 104310 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[37]]
theorem level90 : Covers 104310 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[7, 13]]
theorem level1710 : Covers 104310 gs 1710 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=9) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1710 : List (List Nat) := [[113, 227]]
theorem level104310 : Covers 104310 gs 104310 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=61) (words:=words1710)
    level1710 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q104310_N61
theorem fallback : checkGen 104310 267 = true := check_of_cover (by decide) level104310
end Q104310
namespace Q104370
def allowed : List Nat := [11, 13, 31, 41, 61, 251]
abbrev gs := gensFor 104370 267 104370
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 104370 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 104370 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 104370 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 104370 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level1470 : Covers 104370 gs 1470 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=4) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1470 : List (List Nat) := [[41, 251]]
theorem level104370 : Covers 104370 gs 104370 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=71) (words:=words1470)
    level1470 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q104370_N71
theorem fallback : checkGen 104370 267 = true := check_of_cover (by decide) level104370
end Q104370
namespace Q104412
def allowed : List Nat := [5, 13, 17, 19, 37]
abbrev gs := gensFor 104412 267 104412
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 104412 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 104412 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 104412 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13], [5, 5]]
theorem level84 : Covers 104412 gs 84 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words84 : List (List Nat) := [[5, 17]]
theorem level924 : Covers 104412 gs 924 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words84)
    level84 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words924 : List (List Nat) := [[5, 5, 37]]
theorem level104412 : Covers 104412 gs 104412 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=113) (words:=words924)
    level924 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q104412_N113
theorem fallback : checkGen 104412 267 = true := check_of_cover (by decide) level104412
end Q104412
namespace Q104520
def allowed : List Nat := [7, 11, 17, 73, 223, 241]
abbrev gs := gensFor 104520 267 104520
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 104520 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level8 : Covers 104520 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 104520 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[7, 7], [73]]
theorem level120 : Covers 104520 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[11, 11], [241]]
theorem level1560 : Covers 104520 gs 1560 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1560 : List (List Nat) := [[7, 223]]
theorem level104520 : Covers 104520 gs 104520 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=67) (words:=words1560)
    level1560 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q104520_N67
theorem fallback : checkGen 104520 267 = true := check_of_cover (by decide) level104520
end Q104520
namespace Q104550
def allowed : List Nat := [7, 11, 13, 43, 151, 197, 233]
abbrev gs := gensFor 104550 267 104550
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 104550 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 104550 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 104550 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7], [13]]
theorem level150 : Covers 104550 gs 150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words150 : List (List Nat) := [[151], [7, 43]]
theorem level2550 : Covers 104550 gs 2550 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=3) (words:=words150)
    level150 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2550 : List (List Nat) := [[197, 233]]
theorem level104550 : Covers 104550 gs 104550 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=41) (words:=words2550)
    level2550 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q104550_N41
theorem fallback : checkGen 104550 267 = true := check_of_cover (by decide) level104550
end Q104550
namespace Q104580
def allowed : List Nat := [11, 13, 17, 19, 37, 181, 199]
abbrev gs := gensFor 104580 267 104580
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 104580 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 104580 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level36 : Covers 104580 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 104580 gs 180 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words180 : List (List Nat) := [[181], [19, 19]]
theorem level1260 : Covers 104580 gs 1260 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words180)
    level180 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1260 : List (List Nat) := [[19, 199]]
theorem level104580 : Covers 104580 gs 104580 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=83) (words:=words1260)
    level1260 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q104580_N83
theorem fallback : checkGen 104580 267 = true := check_of_cover (by decide) level104580
end Q104580
namespace Q104790
def allowed : List Nat := [11, 13, 31, 61]
abbrev gs := gensFor 104790 267 104790
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 104790 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 104790 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 104790 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 104790 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 104790 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[31, 61]]
theorem level104790 : Covers 104790 gs 104790 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=499) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q104790_N499
theorem fallback : checkGen 104790 267 = true := check_of_cover (by decide) level104790
end Q104790
namespace Q104880
def allowed : List Nat := [7, 11, 17, 29, 37, 97, 137, 233, 241]
abbrev gs := gensFor 104880 267 104880
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 104880 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level16 : Covers 104880 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 104880 gs 48 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words48 : List (List Nat) := [[7, 7], [97]]
theorem level240 : Covers 104880 gs 240 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words48)
    level48 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words240 : List (List Nat) := [[241]]
theorem level4560 : Covers 104880 gs 4560 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=8) (words:=words240)
    level240 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4560 : List (List Nat) := [[17, 29, 37], [137, 233]]
theorem level104880 : Covers 104880 gs 104880 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=2) (words:=words4560)
    level4560 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 104880 267 = true := check_of_cover (by decide) level104880
end Q104880
namespace Q104940
def allowed : List Nat := [7, 13, 17, 37, 103, 181, 233]
abbrev gs := gensFor 104940 267 104940
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 104940 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 104940 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level36 : Covers 104940 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 104940 gs 180 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words180 : List (List Nat) := [[181], [7, 103]]
theorem level1980 : Covers 104940 gs 1980 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words180)
    level180 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1980 : List (List Nat) := [[17, 233]]
theorem level104940 : Covers 104940 gs 104940 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=53) (words:=words1980)
    level1980 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q104940_N53
theorem fallback : checkGen 104940 267 = true := check_of_cover (by decide) level104940
end Q104940
namespace Q105000
def allowed : List Nat := [11, 13, 17, 29, 73, 101]
abbrev gs := gensFor 105000 267 105000
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 105000 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level8 : Covers 105000 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 105000 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level15000 : Covers 105000 gs 15000 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=625) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q105000_N625
def words15000 : List (List Nat) := [[13, 13, 29, 101]]
theorem level105000 : Covers 105000 gs 105000 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words15000)
    level15000 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 105000 267 = true := check_of_cover (by decide) level105000
end Q105000
namespace Q105060
def allowed : List Nat := [7, 13, 29, 61, 157]
abbrev gs := gensFor 105060 267 105060
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 105060 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 105060 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 105060 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 105060 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level1020 : Covers 105060 gs 1020 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=8) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1020 : List (List Nat) := [[13, 157]]
theorem level105060 : Covers 105060 gs 105060 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=103) (words:=words1020)
    level1020 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q105060_N103
theorem fallback : checkGen 105060 267 = true := check_of_cover (by decide) level105060
end Q105060
namespace Q105210
def allowed : List Nat := [11, 13, 19, 37, 97, 181]
abbrev gs := gensFor 105210 267 105210
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 105210 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 105210 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 105210 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 105210 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[181], [19, 19]]
theorem level630 : Covers 105210 gs 630 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level105210 : Covers 105210 gs 105210 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=167) (words:=words630)
    level630 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q105210_N167
theorem fallback : checkGen 105210 267 = true := check_of_cover (by decide) level105210
end Q105210
namespace Q105270
def allowed : List Nat := [7, 17, 53, 61, 137]
abbrev gs := gensFor 105270 267 105270
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 105270 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 105270 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 105270 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 105270 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level3630 : Covers 105270 gs 3630 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=121) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q105270_N121
def words3630 : List (List Nat) := [[53, 137]]
theorem level105270 : Covers 105270 gs 105270 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=14) (words:=words3630)
    level3630 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 105270 267 = true := check_of_cover (by decide) level105270
end Q105270
namespace Q105336
def allowed : List Nat := [5, 17, 23, 73, 89, 101, 113, 157, 197]
abbrev gs := gensFor 105336 267 105336
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 105336 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [23]]
theorem level8 : Covers 105336 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17], [5, 5]]
theorem level72 : Covers 105336 gs 72 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level504 : Covers 105336 gs 504 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words72)
    level72 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words504 : List (List Nat) := [[5, 101], [17, 89]]
theorem level5544 : Covers 105336 gs 5544 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words504)
    level504 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words5544 : List (List Nat) := [[197, 197], [5, 113, 157]]
theorem level105336 : Covers 105336 gs 105336 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words5544)
    level5544 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 105336 267 = true := check_of_cover (by decide) level105336
end Q105336
namespace Q105420
def allowed : List Nat := [11, 13, 17, 61, 97]
abbrev gs := gensFor 105420 267 105420
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 105420 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 105420 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 105420 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 105420 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 105420 gs 420 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words420 : List (List Nat) := [[13, 97]]
theorem level105420 : Covers 105420 gs 105420 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=251) (words:=words420)
    level420 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q105420_N251
theorem fallback : checkGen 105420 267 = true := check_of_cover (by decide) level105420
end Q105420
namespace Q105450
def allowed : List Nat := [7, 11, 13, 43, 67, 79, 151]
abbrev gs := gensFor 105450 267 105450
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 105450 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 105450 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 105450 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7], [13]]
theorem level150 : Covers 105450 gs 150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words150 : List (List Nat) := [[151], [7, 43]]
theorem level2850 : Covers 105450 gs 2850 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=5) (words:=words150)
    level150 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2850 : List (List Nat) := [[151, 151], [7, 67, 79]]
theorem level105450 : Covers 105450 gs 105450 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=37) (rounds:=3) (words:=words2850)
    level2850 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 105450 267 = true := check_of_cover (by decide) level105450
end Q105450
namespace Q105570
def allowed : List Nat := [7, 11, 19, 43, 61, 109, 163, 193, 199]
abbrev gs := gensFor 105570 267 105570
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 105570 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 105570 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level54 : Covers 105570 gs 54 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=3) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level270 : Covers 105570 gs 270 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words54)
    level54 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words270 : List (List Nat) := [[7, 193], [19, 199]]
theorem level4590 : Covers 105570 gs 4590 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=3) (words:=words270)
    level270 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4590 : List (List Nat) := [[7, 43, 61]]
theorem level105570 : Covers 105570 gs 105570 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=11) (words:=words4590)
    level4590 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 105570 267 = true := check_of_cover (by decide) level105570
end Q105570
namespace Q105630
def allowed : List Nat := [11, 13, 31, 211]
abbrev gs := gensFor 105630 267 105630
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 105630 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 105630 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 105630 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 105630 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 105630 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level105630 : Covers 105630 gs 105630 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=503) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q105630_N503
theorem fallback : checkGen 105630 267 = true := check_of_cover (by decide) level105630
end Q105630
namespace Q105672
def allowed : List Nat := [5, 11, 13, 29, 41, 73, 101, 197]
abbrev gs := gensFor 105672 267 105672
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 105672 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [11]]
theorem level8 : Covers 105672 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level24 : Covers 105672 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[5, 5], [73]]
theorem level168 : Covers 105672 gs 168 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words168 : List (List Nat) := [[13, 13], [5, 101]]
theorem level2856 : Covers 105672 gs 2856 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=4) (words:=words168)
    level168 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2856 : List (List Nat) := [[29, 197]]
theorem level105672 : Covers 105672 gs 105672 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=37) (words:=words2856)
    level2856 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q105672_N37
theorem fallback : checkGen 105672 267 = true := check_of_cover (by decide) level105672
end Q105672
namespace Q105840
def allowed : List Nat := [11, 13, 17, 29, 41, 97, 109, 137, 149]
abbrev gs := gensFor 105840 267 105840
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 105840 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level16 : Covers 105840 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17], [97]]
theorem level432 : Covers 105840 gs 432 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=2) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words432 : List (List Nat) := [[41, 137]]
theorem level2160 : Covers 105840 gs 2160 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words432)
    level432 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2160 : List (List Nat) := [[29, 149], [29, 41, 109]]
theorem level105840 : Covers 105840 gs 105840 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=4) (words:=words2160)
    level2160 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 105840 267 = true := check_of_cover (by decide) level105840
end Q105840
namespace Q105930
def allowed : List Nat := [7, 13, 17, 19, 37, 103, 233]
abbrev gs := gensFor 105930 267 105930
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 105930 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 105930 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [17]]
theorem level18 : Covers 105930 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 105930 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[7, 13], [7, 103]]
theorem level990 : Covers 105930 gs 990 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words990 : List (List Nat) := [[17, 233]]
theorem level105930 : Covers 105930 gs 105930 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=107) (words:=words990)
    level990 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q105930_N107
theorem fallback : checkGen 105930 267 = true := check_of_cover (by decide) level105930
end Q105930
namespace Q106020
def allowed : List Nat := [7, 11, 13, 17, 29, 37, 41, 61, 181]
abbrev gs := gensFor 106020 267 106020
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 106020 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 106020 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level36 : Covers 106020 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 106020 gs 180 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words180 : List (List Nat) := [[181]]
theorem level3420 : Covers 106020 gs 3420 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=8) (words:=words180)
    level180 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words3420 : List (List Nat) := [[7, 11, 13, 41], [29, 29, 61]]
theorem level106020 : Covers 106020 gs 106020 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=3) (words:=words3420)
    level3420 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 106020 267 = true := check_of_cover (by decide) level106020
end Q106020
namespace Q106050
def allowed : List Nat := [11, 13, 17, 41, 109, 151]
abbrev gs := gensFor 106050 267 106050
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 106050 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 106050 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 106050 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level150 : Covers 106050 gs 150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=9) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words150 : List (List Nat) := [[151], [11, 41]]
theorem level1050 : Covers 106050 gs 1050 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words150)
    level150 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1050 : List (List Nat) := [[17, 17, 109]]
theorem level106050 : Covers 106050 gs 106050 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=101) (words:=words1050)
    level1050 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q106050_N101
theorem fallback : checkGen 106050 267 = true := check_of_cover (by decide) level106050
end Q106050
namespace Q106080
def allowed : List Nat := [7, 11, 23, 31, 79, 97, 109, 131, 229]
abbrev gs := gensFor 106080 267 106080
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 106080 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level32 : Covers 106080 gs 32 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=32) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words32 : List (List Nat) := [[7, 23]]
theorem level96 : Covers 106080 gs 96 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words32)
    level32 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words96 : List (List Nat) := [[97]]
theorem level480 : Covers 106080 gs 480 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words96)
    level96 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words480 : List (List Nat) := [[31, 31], [11, 131]]
theorem level6240 : Covers 106080 gs 6240 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=3) (words:=words480)
    level480 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6240 : List (List Nat) := [[79, 79], [109, 229]]
theorem level106080 : Covers 106080 gs 106080 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=2) (words:=words6240)
    level6240 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 106080 267 = true := check_of_cover (by decide) level106080
end Q106080
namespace Q106260
def allowed : List Nat := [13, 17, 19, 29, 61, 83, 97, 167]
abbrev gs := gensFor 106260 267 106260
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 106260 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 106260 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 106260 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 106260 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 106260 gs 420 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words420 : List (List Nat) := [[29, 29], [13, 97]]
theorem level4620 : Covers 106260 gs 4620 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words420)
    level420 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167]]
theorem level106260 : Covers 106260 gs 106260 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=11) (words:=words4620)
    level4620 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 106260 267 = true := check_of_cover (by decide) level106260
end Q106260
namespace Q106470
def allowed : List Nat := [11, 19, 31, 37, 61, 181]
abbrev gs := gensFor 106470 267 106470
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 106470 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 106470 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 106470 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 106470 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[181], [19, 19]]
theorem level630 : Covers 106470 gs 630 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words630 : List (List Nat) := [[31, 61]]
theorem level106470 : Covers 106470 gs 106470 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=169) (words:=words630)
    level630 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q106470_N169
theorem fallback : checkGen 106470 267 = true := check_of_cover (by decide) level106470
end Q106470
namespace Q106590
def allowed : List Nat := [7, 13, 23, 31, 41, 47, 61, 101, 127, 181]
abbrev gs := gensFor 106590 267 106590
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 106590 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 106590 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 106590 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 106590 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level330 : Covers 106590 gs 330 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words330 : List (List Nat) := [[13, 127], [7, 23, 41]]
theorem level5610 : Covers 106590 gs 5610 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=2) (words:=words330)
    level330 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words5610 : List (List Nat) := [[31, 181], [13, 47, 101]]
theorem level106590 : Covers 106590 gs 106590 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=4) (words:=words5610)
    level5610 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 106590 267 = true := check_of_cover (by decide) level106590
end Q106590
namespace Q106680
def allowed : List Nat := [11, 13, 17, 29, 67, 73, 163, 241]
abbrev gs := gensFor 106680 268 106680
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 106680 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level8 : Covers 106680 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 106680 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 106680 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[11, 11], [241]]
theorem level840 : Covers 106680 gs 840 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words840 : List (List Nat) := [[29, 29, 67, 163]]
theorem level106680 : Covers 106680 gs 106680 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=127) (words:=words840)
    level840 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q106680_N127
theorem fallback : checkGen 106680 268 = true := check_of_cover (by decide) level106680
end Q106680
namespace Q106860
def allowed : List Nat := [7, 11, 17, 37, 61, 223, 241]
abbrev gs := gensFor 106860 268 106860
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 106860 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 106860 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 106860 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 106860 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61], [11, 11], [241]]
theorem level780 : Covers 106860 gs 780 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=1) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words780 : List (List Nat) := [[7, 223]]
theorem level106860 : Covers 106860 gs 106860 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=137) (words:=words780)
    level780 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q106860_N137
theorem fallback : checkGen 106860 268 = true := check_of_cover (by decide) level106860
end Q106860
namespace Q106890
def allowed : List Nat := [11, 13, 31, 97]
abbrev gs := gensFor 106890 268 106890
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 106890 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 106890 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 106890 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 106890 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 106890 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[13, 97]]
theorem level106890 : Covers 106890 gs 106890 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=509) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q106890_N509
theorem fallback : checkGen 106890 268 = true := check_of_cover (by decide) level106890
end Q106890
namespace Q106950
def allowed : List Nat := [7, 11, 13, 17, 29, 41, 127, 151, 163]
abbrev gs := gensFor 106950 268 106950
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 106950 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 106950 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 106950 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7], [13]]
theorem level150 : Covers 106950 gs 150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words150 : List (List Nat) := [[151], [11, 41]]
theorem level3450 : Covers 106950 gs 3450 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=4) (words:=words150)
    level150 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words3450 : List (List Nat) := [[7, 17, 29], [127, 163]]
theorem level106950 : Covers 106950 gs 106950 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=4) (words:=words3450)
    level3450 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 106950 268 = true := check_of_cover (by decide) level106950
end Q106950
namespace Q107010
def allowed : List Nat := [7, 11, 13, 17, 19, 23, 37, 53, 151, 227]
abbrev gs := gensFor 107010 268 107010
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 107010 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 107010 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level18 : Covers 107010 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 107010 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[7, 13], [17, 53]]
theorem level2610 : Covers 107010 gs 2610 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=7) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2610 : List (List Nat) := [[23, 227], [11, 11, 151]]
theorem level107010 : Covers 107010 gs 107010 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=41) (rounds:=4) (words:=words2610)
    level2610 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 107010 268 = true := check_of_cover (by decide) level107010
end Q107010
namespace Q107100
def allowed : List Nat := [11, 13, 29, 37, 73, 79, 127, 163]
abbrev gs := gensFor 107100 268 107100
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 107100 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 107100 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13], [29]]
theorem level36 : Covers 107100 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level900 : Covers 107100 gs 900 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=10) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words900 : List (List Nat) := [[37, 73], [127, 163]]
theorem level6300 : Covers 107100 gs 6300 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words900)
    level900 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6300 : List (List Nat) := [[11, 29, 79]]
theorem level107100 : Covers 107100 gs 107100 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words6300)
    level6300 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 107100 268 = true := check_of_cover (by decide) level107100
end Q107100
namespace Q107160
def allowed : List Nat := [7, 11, 17, 29, 37, 73, 241]
abbrev gs := gensFor 107160 268 107160
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 107160 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level8 : Covers 107160 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 107160 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[7, 7], [73]]
theorem level120 : Covers 107160 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[11, 11], [241]]
theorem level2280 : Covers 107160 gs 2280 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2280 : List (List Nat) := [[17, 29, 37]]
theorem level107160 : Covers 107160 gs 107160 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=47) (words:=words2280)
    level2280 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q107160_N47
theorem fallback : checkGen 107160 268 = true := check_of_cover (by decide) level107160
end Q107160
namespace Q107184
def allowed : List Nat := [5, 13, 17, 19, 31, 41, 43, 61, 79, 97, 131, 181, 193]
abbrev gs := gensFor 107184 268 107184
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 107184 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [19]]
theorem level16 : Covers 107184 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 107184 gs 48 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words48 : List (List Nat) := [[97], [193]]
theorem level336 : Covers 107184 gs 336 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words48)
    level48 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words336 : List (List Nat) := [[41, 41], [13, 181]]
theorem level3696 : Covers 107184 gs 3696 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=3) (words:=words336)
    level336 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words3696 : List (List Nat) := [[5, 79, 131], [31, 43, 61]]
theorem level107184 : Covers 107184 gs 107184 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=5) (words:=words3696)
    level3696 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 107184 268 = true := check_of_cover (by decide) level107184
end Q107184
namespace Q107250
def allowed : List Nat := [7, 17, 19, 37, 43, 71, 79, 83, 157, 223]
abbrev gs := gensFor 107250 268 107250
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 107250 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 107250 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 107250 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7, 19]]
theorem level750 : Covers 107250 gs 750 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=125) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q107250_N125
def words750 : List (List Nat) := [[19, 79], [43, 157]]
theorem level8250 : Covers 107250 gs 8250 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words750)
    level750 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8250 : List (List Nat) := [[37, 223], [7, 71, 83]]
theorem level107250 : Covers 107250 gs 107250 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=1) (words:=words8250)
    level8250 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 107250 268 = true := check_of_cover (by decide) level107250
end Q107250
namespace Q107310
def allowed : List Nat := [11, 13, 17, 31, 41, 61, 173, 251]
abbrev gs := gensFor 107310 268 107310
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 107310 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 107310 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 107310 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 107310 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level1470 : Covers 107310 gs 1470 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=4) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1470 : List (List Nat) := [[17, 173, 41, 251]]
theorem level107310 : Covers 107310 gs 107310 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=73) (words:=words1470)
    level1470 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q107310_N73
theorem fallback : checkGen 107310 268 = true := check_of_cover (by decide) level107310
end Q107310
namespace Q107520
theorem fallback : checkGen 107520 268 = true := FM06.Chunk0.EvenProbe.Q107520.fallback
end Q107520
namespace Q107580
def allowed : List Nat := [7, 13, 17, 53, 61, 137]
abbrev gs := gensFor 107580 268 107580
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 107580 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 107580 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 107580 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 107580 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level660 : Covers 107580 gs 660 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words660 : List (List Nat) := [[53, 137]]
theorem level107580 : Covers 107580 gs 107580 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=163) (words:=words660)
    level660 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q107580_N163
theorem fallback : checkGen 107580 268 = true := check_of_cover (by decide) level107580
end Q107580
namespace Q107640
def allowed : List Nat := [7, 11, 17, 19, 31, 41, 73, 97, 103, 151, 193]
abbrev gs := gensFor 107640 268 107640
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 107640 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level8 : Covers 107640 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17], [41]]
theorem level72 : Covers 107640 gs 72 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level360 : Covers 107640 gs 360 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words72)
    level72 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words360 : List (List Nat) := [[19, 19], [7, 103]]
theorem level4680 : Covers 107640 gs 4680 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words360)
    level360 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4680 : List (List Nat) := [[31, 151], [97, 193]]
theorem level107640 : Covers 107640 gs 107640 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=5) (words:=words4680)
    level4680 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 107640 268 = true := check_of_cover (by decide) level107640
end Q107640
namespace Q107730
def allowed : List Nat := [11, 13, 17, 53, 71, 89, 107, 139, 163, 251]
abbrev gs := gensFor 107730 268 107730
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 107730 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 107730 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level162 : Covers 107730 gs 162 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=81) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q107730_N81
def words162 : List (List Nat) := [[163]]
theorem level810 : Covers 107730 gs 810 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words162)
    level162 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words810 : List (List Nat) := [[11, 13, 17], [71, 251]]
theorem level5670 : Covers 107730 gs 5670 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words810)
    level810 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words5670 : List (List Nat) := [[53, 107], [11, 89, 139]]
theorem level107730 : Covers 107730 gs 107730 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=4) (words:=words5670)
    level5670 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 107730 268 = true := check_of_cover (by decide) level107730
end Q107730
namespace Q107880
def allowed : List Nat := [7, 11, 13, 17, 37, 59, 61, 73, 163]
abbrev gs := gensFor 107880 268 107880
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 107880 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level8 : Covers 107880 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 107880 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[7, 7], [73]]
theorem level120 : Covers 107880 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[11, 11], [13, 37]]
theorem level3480 : Covers 107880 gs 3480 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=4) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words3480 : List (List Nat) := [[59, 59], [7, 61, 163]]
theorem level107880 : Covers 107880 gs 107880 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=3) (words:=words3480)
    level3480 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 107880 268 = true := check_of_cover (by decide) level107880
end Q107880
namespace Q107910
def allowed : List Nat := [7, 13, 17, 19, 37, 103, 233]
abbrev gs := gensFor 107910 268 107910
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 107910 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 107910 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [17]]
theorem level18 : Covers 107910 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 107910 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[7, 13], [7, 103]]
theorem level990 : Covers 107910 gs 990 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words990 : List (List Nat) := [[17, 233]]
theorem level107910 : Covers 107910 gs 107910 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=109) (words:=words990)
    level990 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q107910_N109
theorem fallback : checkGen 107910 268 = true := check_of_cover (by decide) level107910
end Q107910
namespace Q107940
def allowed : List Nat := [11, 13, 17, 61, 97]
abbrev gs := gensFor 107940 268 107940
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 107940 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 107940 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 107940 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 107940 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 107940 gs 420 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words420 : List (List Nat) := [[13, 97]]
theorem level107940 : Covers 107940 gs 107940 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=257) (words:=words420)
    level420 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q107940_N257
theorem fallback : checkGen 107940 268 = true := check_of_cover (by decide) level107940
end Q107940
namespace Q108108
def allowed : List Nat := [5, 17, 19, 23, 47, 89, 109, 149]
abbrev gs := gensFor 108108 268 108108
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 108108 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 108108 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level108 : Covers 108108 gs 108 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=8) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words108 : List (List Nat) := [[109], [23, 47]]
theorem level756 : Covers 108108 gs 756 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words108)
    level108 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words756 : List (List Nat) := [[17, 89]]
theorem level8316 : Covers 108108 gs 8316 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words756)
    level756 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8316 : List (List Nat) := [[19, 47, 149]]
theorem level108108 : Covers 108108 gs 108108 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words8316)
    level8316 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 108108 268 = true := check_of_cover (by decide) level108108
end Q108108
namespace Q108120
def allowed : List Nat := [7, 11, 13, 41, 73, 157, 241]
abbrev gs := gensFor 108120 268 108120
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 108120 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level8 : Covers 108120 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level24 : Covers 108120 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[7, 7], [73]]
theorem level120 : Covers 108120 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[11, 11], [241]]
theorem level2040 : Covers 108120 gs 2040 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=2) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2040 : List (List Nat) := [[13, 157]]
theorem level108120 : Covers 108120 gs 108120 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=53) (words:=words2040)
    level2040 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q108120_N53
theorem fallback : checkGen 108120 268 = true := check_of_cover (by decide) level108120
end Q108120
namespace Q108150
def allowed : List Nat := [11, 13, 41, 59, 89, 151]
abbrev gs := gensFor 108150 268 108150
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 108150 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 108150 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 108150 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level150 : Covers 108150 gs 150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=9) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words150 : List (List Nat) := [[151], [11, 41]]
theorem level1050 : Covers 108150 gs 1050 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words150)
    level150 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1050 : List (List Nat) := [[59, 89]]
theorem level108150 : Covers 108150 gs 108150 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=103) (words:=words1050)
    level1050 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q108150_N103
theorem fallback : checkGen 108150 268 = true := check_of_cover (by decide) level108150
end Q108150
namespace Q108240
def allowed : List Nat := [7, 13, 17, 19, 37, 97, 139, 241]
abbrev gs := gensFor 108240 268 108240
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 108240 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [13]]
theorem level16 : Covers 108240 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 108240 gs 48 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words48 : List (List Nat) := [[7, 7], [97]]
theorem level240 : Covers 108240 gs 240 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words48)
    level48 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words240 : List (List Nat) := [[241], [13, 37]]
theorem level2640 : Covers 108240 gs 2640 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words240)
    level240 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2640 : List (List Nat) := [[19, 139]]
theorem level108240 : Covers 108240 gs 108240 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=41) (words:=words2640)
    level2640 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q108240_N41
theorem fallback : checkGen 108240 268 = true := check_of_cover (by decide) level108240
end Q108240
namespace Q108360
def allowed : List Nat := [11, 13, 17, 19, 23, 29, 41, 47, 71, 73, 79]
abbrev gs := gensFor 108360 268 108360
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 108360 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level8 : Covers 108360 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17], [41]]
theorem level72 : Covers 108360 gs 72 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level360 : Covers 108360 gs 360 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words72)
    level72 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words360 : List (List Nat) := [[19, 19], [23, 47]]
theorem level2520 : Covers 108360 gs 2520 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words360)
    level360 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2520 : List (List Nat) := [[71, 71], [11, 29, 79]]
theorem level108360 : Covers 108360 gs 108360 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=43) (rounds:=4) (words:=words2520)
    level2520 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 108360 268 = true := check_of_cover (by decide) level108360
end Q108360
namespace Q108420
def allowed : List Nat := [7, 11, 17, 37, 61, 223, 241]
abbrev gs := gensFor 108420 268 108420
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 108420 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 108420 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 108420 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 108420 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61], [11, 11], [241]]
theorem level780 : Covers 108420 gs 780 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=1) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words780 : List (List Nat) := [[7, 223]]
theorem level108420 : Covers 108420 gs 108420 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=139) (words:=words780)
    level780 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q108420_N139
theorem fallback : checkGen 108420 268 = true := check_of_cover (by decide) level108420
end Q108420
namespace Q108528
def allowed : List Nat := [5, 11, 13, 29, 41, 97, 181, 197]
abbrev gs := gensFor 108528 268 108528
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 108528 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [11]]
theorem level16 : Covers 108528 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[5, 13]]
theorem level48 : Covers 108528 gs 48 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words48 : List (List Nat) := [[97], [5, 29]]
theorem level336 : Covers 108528 gs 336 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words48)
    level48 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words336 : List (List Nat) := [[41, 41], [13, 181]]
theorem level5712 : Covers 108528 gs 5712 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=4) (words:=words336)
    level336 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words5712 : List (List Nat) := [[29, 197]]
theorem level108528 : Covers 108528 gs 108528 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=8) (words:=words5712)
    level5712 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 108528 268 = true := check_of_cover (by decide) level108528
end Q108528
namespace Q108570
def allowed : List Nat := [13, 17, 29, 31, 211, 239]
abbrev gs := gensFor 108570 268 108570
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 108570 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 108570 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 108570 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 108570 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 108570 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 108570 gs 2310 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level108570 : Covers 108570 gs 108570 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=47) (words:=words2310)
    level2310 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q108570_N47
theorem fallback : checkGen 108570 268 = true := check_of_cover (by decide) level108570
end Q108570
namespace Q108630
def allowed : List Nat := [7, 11, 13, 19, 23, 37, 107, 127]
abbrev gs := gensFor 108630 268 108630
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 108630 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 108630 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level18 : Covers 108630 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 108630 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[7, 13]]
theorem level1530 : Covers 108630 gs 1530 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1530 : List (List Nat) := [[11, 13, 107, 11, 23, 127]]
theorem level108630 : Covers 108630 gs 108630 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=71) (words:=words1530)
    level1530 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q108630_N71
theorem fallback : checkGen 108630 268 = true := check_of_cover (by decide) level108630
end Q108630
namespace Q108780
def allowed : List Nat := [11, 13, 17, 61, 173]
abbrev gs := gensFor 108780 268 108780
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 108780 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 108780 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 108780 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 108780 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level2940 : Covers 108780 gs 2940 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=49) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q108780_N49
def words2940 : List (List Nat) := [[17, 173]]
theorem level108780 : Covers 108780 gs 108780 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=37) (words:=words2940)
    level2940 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q108780_N37
theorem fallback : checkGen 108780 268 = true := check_of_cover (by decide) level108780
end Q108780
namespace Q108810
def allowed : List Nat := [7, 11, 17, 23, 47, 59, 71, 109, 113, 163]
abbrev gs := gensFor 108810 268 108810
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 108810 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 108810 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level54 : Covers 108810 gs 54 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=3) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level270 : Covers 108810 gs 270 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words54)
    level54 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words270 : List (List Nat) := [[23, 47]]
theorem level3510 : Covers 108810 gs 3510 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words270)
    level270 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words3510 : List (List Nat) := [[7, 17, 59], [7, 71, 113]]
theorem level108810 : Covers 108810 gs 108810 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=3) (words:=words3510)
    level3510 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 108810 268 = true := check_of_cover (by decide) level108810
end Q108810
namespace Q108990
def allowed : List Nat := [11, 13, 19, 37, 97, 181]
abbrev gs := gensFor 108990 269 108990
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 108990 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 108990 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 108990 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 108990 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[181], [19, 19]]
theorem level630 : Covers 108990 gs 630 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level108990 : Covers 108990 gs 108990 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=173) (words:=words630)
    level630 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q108990_N173
theorem fallback : checkGen 108990 269 = true := check_of_cover (by decide) level108990
end Q108990
namespace Q109032
def allowed : List Nat := [5, 13, 17, 19, 37, 73, 101]
abbrev gs := gensFor 109032 269 109032
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 109032 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [19]]
theorem level8 : Covers 109032 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 109032 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[5, 5], [73]]
theorem level168 : Covers 109032 gs 168 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words168 : List (List Nat) := [[13, 13], [5, 101]]
theorem level1848 : Covers 109032 gs 1848 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words168)
    level168 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1848 : List (List Nat) := [[13, 37, 73]]
theorem level109032 : Covers 109032 gs 109032 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=59) (words:=words1848)
    level1848 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q109032_N59
theorem fallback : checkGen 109032 269 = true := check_of_cover (by decide) level109032
end Q109032
namespace Q109140
def allowed : List Nat := [7, 13, 29, 61, 157]
abbrev gs := gensFor 109140 269 109140
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 109140 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 109140 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 109140 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 109140 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level1020 : Covers 109140 gs 1020 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=8) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1020 : List (List Nat) := [[13, 157]]
theorem level109140 : Covers 109140 gs 109140 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=107) (words:=words1020)
    level1020 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q109140_N107
theorem fallback : checkGen 109140 269 = true := check_of_cover (by decide) level109140
end Q109140
namespace Q109200
def allowed : List Nat := [11, 17, 23, 29, 37, 41, 53, 79, 97, 151]
abbrev gs := gensFor 109200 269 109200
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 109200 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [23]]
theorem level16 : Covers 109200 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 109200 gs 48 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words48 : List (List Nat) := [[97]]
theorem level1200 : Covers 109200 gs 1200 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=9) (words:=words48)
    level48 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1200 : List (List Nat) := [[151, 151], [37, 41, 53]]
theorem level8400 : Covers 109200 gs 8400 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words1200)
    level1200 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8400 : List (List Nat) := [[11, 29, 79]]
theorem level109200 : Covers 109200 gs 109200 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words8400)
    level8400 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 109200 269 = true := check_of_cover (by decide) level109200
end Q109200
namespace Q109410
def allowed : List Nat := [11, 13, 31, 61]
abbrev gs := gensFor 109410 269 109410
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 109410 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 109410 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 109410 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 109410 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 109410 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[31, 61]]
theorem level109410 : Covers 109410 gs 109410 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=521) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q109410_N521
theorem fallback : checkGen 109410 269 = true := check_of_cover (by decide) level109410
end Q109410
namespace Q109494
def allowed : List Nat := [5, 19, 29, 73, 127, 239]
abbrev gs := gensFor 109494 269 109494
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 109494 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 109494 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level18 : Covers 109494 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19]]
theorem level126 : Covers 109494 gs 126 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words126 : List (List Nat) := [[127]]
theorem level1386 : Covers 109494 gs 1386 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words126)
    level126 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1386 : List (List Nat) := [[19, 73, 19, 73, 29, 239]]
theorem level109494 : Covers 109494 gs 109494 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=79) (words:=words1386)
    level1386 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q109494_N79
theorem fallback : checkGen 109494 269 = true := check_of_cover (by decide) level109494
end Q109494
namespace Q109560
def allowed : List Nat := [7, 13, 17, 19, 73, 233, 241]
abbrev gs := gensFor 109560 269 109560
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 109560 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [13]]
theorem level8 : Covers 109560 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 109560 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[7, 7], [73]]
theorem level120 : Covers 109560 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[241], [19, 19]]
theorem level1320 : Covers 109560 gs 1320 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=3) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1320 : List (List Nat) := [[17, 233]]
theorem level109560 : Covers 109560 gs 109560 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=83) (words:=words1320)
    level1320 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q109560_N83
theorem fallback : checkGen 109560 269 = true := check_of_cover (by decide) level109560
end Q109560
namespace Q109620
def allowed : List Nat := [11, 13, 17, 19, 23, 47, 89, 109, 199]
abbrev gs := gensFor 109620 269 109620
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 109620 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 109620 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level108 : Covers 109620 gs 108 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=2) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words108 : List (List Nat) := [[109], [17, 89]]
theorem level540 : Covers 109620 gs 540 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words108)
    level108 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words540 : List (List Nat) := [[23, 47]]
theorem level3780 : Covers 109620 gs 3780 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words540)
    level540 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words3780 : List (List Nat) := [[19, 199]]
theorem level109620 : Covers 109620 gs 109620 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=14) (words:=words3780)
    level3780 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 109620 269 = true := check_of_cover (by decide) level109620
end Q109620
namespace Q109650
def allowed : List Nat := [7, 11, 13, 19, 79, 151, 197, 233]
abbrev gs := gensFor 109650 269 109650
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 109650 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 109650 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 109650 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7], [13]]
theorem level150 : Covers 109650 gs 150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words150 : List (List Nat) := [[151], [19, 79]]
theorem level2550 : Covers 109650 gs 2550 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=2) (words:=words150)
    level150 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2550 : List (List Nat) := [[197, 233]]
theorem level109650 : Covers 109650 gs 109650 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=43) (words:=words2550)
    level2550 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q109650_N43
theorem fallback : checkGen 109650 269 = true := check_of_cover (by decide) level109650
end Q109650
namespace Q109710
def allowed : List Nat := [7, 11, 13, 19, 37, 109, 127, 163, 181]
abbrev gs := gensFor 109710 269 109710
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 109710 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 109710 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level18 : Covers 109710 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 109710 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[7, 13], [181]]
theorem level2070 : Covers 109710 gs 2070 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=6) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2070 : List (List Nat) := [[19, 109], [127, 163]]
theorem level109710 : Covers 109710 gs 109710 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=53) (rounds:=4) (words:=words2070)
    level2070 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 109710 269 = true := check_of_cover (by decide) level109710
end Q109710
namespace Q109746
def allowed : List Nat := [5, 11, 19, 23, 127, 149]
abbrev gs := gensFor 109746 269 109746
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 109746 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 109746 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level18 : Covers 109746 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19]]
theorem level126 : Covers 109746 gs 126 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words126 : List (List Nat) := [[127], [11, 23]]
theorem level1638 : Covers 109746 gs 1638 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words126)
    level126 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1638 : List (List Nat) := [[11, 149]]
theorem level109746 : Covers 109746 gs 109746 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=67) (words:=words1638)
    level1638 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q109746_N67
theorem fallback : checkGen 109746 269 = true := check_of_cover (by decide) level109746
end Q109746
namespace Q109830
def allowed : List Nat := [11, 13, 31, 211]
abbrev gs := gensFor 109830 269 109830
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 109830 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 109830 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 109830 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 109830 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 109830 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level109830 : Covers 109830 gs 109830 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=523) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q109830_N523
theorem fallback : checkGen 109830 269 = true := check_of_cover (by decide) level109830
end Q109830
namespace Q109890
def allowed : List Nat := [7, 17, 19, 23, 31, 47, 61, 67, 109, 163]
abbrev gs := gensFor 109890 269 109890
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 109890 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 109890 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [17]]
theorem level54 : Covers 109890 gs 54 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=3) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level270 : Covers 109890 gs 270 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words54)
    level54 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words270 : List (List Nat) := [[23, 47], [31, 61]]
theorem level2970 : Covers 109890 gs 2970 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words270)
    level270 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2970 : List (List Nat) := [[7, 19, 67], [109, 109]]
theorem level109890 : Covers 109890 gs 109890 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=37) (rounds:=3) (words:=words2970)
    level2970 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 109890 269 = true := check_of_cover (by decide) level109890
end Q109890
namespace Q109956
def allowed : List Nat := [5, 13, 19, 31, 79, 131, 197]
abbrev gs := gensFor 109956 269 109956
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 109956 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 109956 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 109956 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13], [5, 5]]
theorem level588 : Covers 109956 gs 588 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=5) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words588 : List (List Nat) := [[19, 31]]
theorem level6468 : Covers 109956 gs 6468 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words588)
    level588 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6468 : List (List Nat) := [[197, 197], [5, 79, 131]]
theorem level109956 : Covers 109956 gs 109956 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=3) (words:=words6468)
    level6468 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 109956 269 = true := check_of_cover (by decide) level109956
end Q109956
namespace Q109980
def allowed : List Nat := [7, 17, 19, 29, 31, 37, 97, 103, 151, 181, 193]
abbrev gs := gensFor 109980 269 109980
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 109980 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 109980 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17], [29]]
theorem level36 : Covers 109980 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 109980 gs 180 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words180 : List (List Nat) := [[181], [19, 19], [7, 103]]
theorem level2340 : Covers 109980 gs 2340 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words180)
    level180 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2340 : List (List Nat) := [[31, 151], [97, 193]]
theorem level109980 : Covers 109980 gs 109980 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=47) (rounds:=5) (words:=words2340)
    level2340 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 109980 269 = true := check_of_cover (by decide) level109980
end Q109980
namespace Q110040
def allowed : List Nat := [11, 13, 17, 47, 73, 241]
abbrev gs := gensFor 110040 269 110040
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 110040 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level8 : Covers 110040 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 110040 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 110040 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[11, 11], [241]]
theorem level840 : Covers 110040 gs 840 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words840 : List (List Nat) := [[11, 13, 47]]
theorem level110040 : Covers 110040 gs 110040 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=131) (words:=words840)
    level840 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q110040_N131
theorem fallback : checkGen 110040 269 = true := check_of_cover (by decide) level110040
end Q110040
namespace Q110124
def allowed : List Nat := [5, 11, 17, 37, 61, 73, 89, 101, 107, 157, 179]
abbrev gs := gensFor 110124 269 110124
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 110124 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 110124 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level36 : Covers 110124 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37], [73]]
theorem level252 : Covers 110124 gs 252 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words252 : List (List Nat) := [[5, 101], [17, 89], [5, 5, 11, 11]]
theorem level4788 : Covers 110124 gs 4788 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=1) (words:=words252)
    level252 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4788 : List (List Nat) := [[61, 157], [107, 179]]
theorem level110124 : Covers 110124 gs 110124 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=3) (words:=words4788)
    level4788 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 110124 269 = true := check_of_cover (by decide) level110124
end Q110124
namespace Q110220
def allowed : List Nat := [7, 13, 17, 19, 61, 139]
abbrev gs := gensFor 110220 269 110220
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 110220 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 110220 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 110220 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 110220 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level660 : Covers 110220 gs 660 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words660 : List (List Nat) := [[19, 139]]
theorem level110220 : Covers 110220 gs 110220 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=167) (words:=words660)
    level660 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q110220_N167
theorem fallback : checkGen 110220 269 = true := check_of_cover (by decide) level110220
end Q110220
namespace Q110250
def allowed : List Nat := [11, 37, 43, 157]
abbrev gs := gensFor 110250 269 110250
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 110250 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 110250 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 110250 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[37]]
theorem level2250 : Covers 110250 gs 2250 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=125) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q110250_N125
def words2250 : List (List Nat) := [[43, 157]]
theorem level110250 : Covers 110250 gs 110250 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=49) (words:=words2250)
    level2250 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q110250_N49
theorem fallback : checkGen 110250 269 = true := check_of_cover (by decide) level110250
end Q110250
namespace Q110460
def allowed : List Nat := [11, 13, 17, 61, 97]
abbrev gs := gensFor 110460 269 110460
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 110460 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 110460 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 110460 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 110460 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 110460 gs 420 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words420 : List (List Nat) := [[13, 97]]
theorem level110460 : Covers 110460 gs 110460 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=263) (words:=words420)
    level420 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q110460_N263
theorem fallback : checkGen 110460 269 = true := check_of_cover (by decide) level110460
end Q110460
namespace Q110550
def allowed : List Nat := [7, 13, 17, 23, 41, 127, 151]
abbrev gs := gensFor 110550 269 110550
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 110550 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 110550 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 110550 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7], [13]]
theorem level150 : Covers 110550 gs 150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words150 : List (List Nat) := [[151]]
theorem level1650 : Covers 110550 gs 1650 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words150)
    level150 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1650 : List (List Nat) := [[13, 127, 7, 23, 41]]
theorem level110550 : Covers 110550 gs 110550 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=67) (words:=words1650)
    level1650 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q110550_N67
theorem fallback : checkGen 110550 269 = true := check_of_cover (by decide) level110550
end Q110550
namespace Q110580
def allowed : List Nat := [7, 13, 17, 61, 163, 181]
abbrev gs := gensFor 110580 269 110580
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 110580 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 110580 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 110580 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 110580 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61], [181]]
theorem level1140 : Covers 110580 gs 1140 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1140 : List (List Nat) := [[7, 163]]
theorem level110580 : Covers 110580 gs 110580 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=97) (words:=words1140)
    level1140 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q110580_N97
theorem fallback : checkGen 110580 269 = true := check_of_cover (by decide) level110580
end Q110580
namespace Q110670
def allowed : List Nat := [11, 13, 37, 61, 193, 211]
abbrev gs := gensFor 110670 269 110670
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 110670 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 110670 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 110670 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 110670 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level210 : Covers 110670 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level3570 : Covers 110670 gs 3570 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words3570 : List (List Nat) := [[37, 193]]
theorem level110670 : Covers 110670 gs 110670 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=15) (words:=words3570)
    level3570 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 110670 269 = true := check_of_cover (by decide) level110670
end Q110670
namespace Q110760
def allowed : List Nat := [7, 11, 17, 73, 79, 223, 241]
abbrev gs := gensFor 110760 269 110760
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 110760 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level8 : Covers 110760 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 110760 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[7, 7], [73]]
theorem level120 : Covers 110760 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[11, 11], [241]]
theorem level1560 : Covers 110760 gs 1560 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1560 : List (List Nat) := [[7, 223, 79, 79]]
theorem level110760 : Covers 110760 gs 110760 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=71) (words:=words1560)
    level1560 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q110760_N71
theorem fallback : checkGen 110760 269 = true := check_of_cover (by decide) level110760
end Q110760
namespace Q110838
def allowed : List Nat := [5, 11, 19, 31, 59, 107, 139]
abbrev gs := gensFor 110838 269 110838
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 110838 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 110838 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 110838 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[19], [5, 5]]
theorem level294 : Covers 110838 gs 294 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=4) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words294 : List (List Nat) := [[5, 59], [19, 31], [11, 107]]
theorem level3822 : Covers 110838 gs 3822 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=1) (words:=words294)
    level294 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words3822 : List (List Nat) := [[5, 11, 139]]
theorem level110838 : Covers 110838 gs 110838 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=14) (words:=words3822)
    level3822 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 110838 269 = true := check_of_cover (by decide) level110838
end Q110838
namespace Q110880
def allowed : List Nat := [13, 17, 19, 37, 43, 67, 71, 97, 109, 193, 257, 269]
abbrev gs := gensFor 110880 269 110880
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 110880 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level32 : Covers 110880 gs 32 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=32) (rounds:=3) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words32 : List (List Nat) := [[97], [257]]
theorem level288 : Covers 110880 gs 288 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words32)
    level32 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words288 : List (List Nat) := [[17, 17], [37, 109]]
theorem level1440 : Covers 110880 gs 1440 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words288)
    level288 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1440 : List (List Nat) := [[43, 67], [97, 193]]
theorem level10080 : Covers 110880 gs 10080 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words1440)
    level1440 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words10080 : List (List Nat) := [[13, 13, 43, 43], [19, 71, 269]]
theorem level110880 : Covers 110880 gs 110880 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words10080)
    level10080 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 110880 269 = true := check_of_cover (by decide) level110880
end Q110880
namespace Q111090
def allowed : List Nat := [11, 13, 31, 97]
abbrev gs := gensFor 111090 269 111090
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 111090 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 111090 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 111090 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 111090 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 111090 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[13, 97]]
theorem level111090 : Covers 111090 gs 111090 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=529) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q111090_N529
theorem fallback : checkGen 111090 269 = true := check_of_cover (by decide) level111090
end Q111090
namespace Q111150
def allowed : List Nat := [7, 11, 17, 23, 37, 41, 53, 61, 67, 73, 97, 137, 149]
abbrev gs := gensFor 111150 269 111150
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 111150 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 111150 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level18 : Covers 111150 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[37]]
theorem level450 : Covers 111150 gs 450 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=10) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words450 : List (List Nat) := [[11, 41], [17, 53], [23, 137]]
theorem level5850 : Covers 111150 gs 5850 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=1) (words:=words450)
    level450 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words5850 : List (List Nat) := [[17, 97, 149], [61, 67, 73]]
theorem level111150 : Covers 111150 gs 111150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words5850)
    level5850 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 111150 269 = true := check_of_cover (by decide) level111150
end Q111150
namespace Q111180
def allowed : List Nat := [7, 13, 29, 61, 157]
abbrev gs := gensFor 111180 269 111180
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 111180 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 111180 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 111180 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 111180 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level1020 : Covers 111180 gs 1020 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=8) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1020 : List (List Nat) := [[13, 157]]
theorem level111180 : Covers 111180 gs 111180 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=109) (words:=words1020)
    level1020 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q111180_N109
theorem fallback : checkGen 111180 269 = true := check_of_cover (by decide) level111180
end Q111180
end FM06.Lower.C0.Chunk0After98385
