import Chunk0Stage

namespace FM06.OrderWitness
open Ankeny.Checker
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096

private theorem card41 : Nat.card (ZMod 41)ˣ = 40 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (41 ^ (0 + 1)) = 40
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 41)]
  decide

private theorem card47 : Nat.card (ZMod 47)ˣ = 46 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (47 ^ (0 + 1)) = 46
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 47)]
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

private theorem card89 : Nat.card (ZMod 89)ˣ = 88 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (89 ^ (0 + 1)) = 88
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 89)]
  decide

private theorem card97 : Nat.card (ZMod 97)ˣ = 96 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (97 ^ (0 + 1)) = 96
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 97)]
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

private theorem card157 : Nat.card (ZMod 157)ˣ = 156 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (157 ^ (0 + 1)) = 156
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 157)]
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

private theorem card179 : Nat.card (ZMod 179)ˣ = 178 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (179 ^ (0 + 1)) = 178
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 179)]
  decide

private theorem card233 : Nat.card (ZMod 233)ˣ = 232 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (233 ^ (0 + 1)) = 232
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 233)]
  decide

private theorem card239 : Nat.card (ZMod 239)ˣ = 238 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (239 ^ (0 + 1)) = 238
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 239)]
  decide

private theorem card241 : Nat.card (ZMod 241)ˣ = 240 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (241 ^ (0 + 1)) = 240
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 241)]
  decide

private theorem card467 : Nat.card (ZMod 467)ˣ = 466 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (467 ^ (0 + 1)) = 466
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 467)]
  decide

private theorem card479 : Nat.card (ZMod 479)ˣ = 478 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (479 ^ (0 + 1)) = 478
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 479)]
  decide

private theorem card487 : Nat.card (ZMod 487)ˣ = 486 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (487 ^ (0 + 1)) = 486
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 487)]
  decide

private theorem card491 : Nat.card (ZMod 491)ˣ = 490 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (491 ^ (0 + 1)) = 490
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 491)]
  decide

private theorem card499 : Nat.card (ZMod 499)ˣ = 498 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (499 ^ (0 + 1)) = 498
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 499)]
  decide

private theorem card625 : Nat.card (ZMod 625)ˣ = 500 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (5 ^ (3 + 1)) = 500
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 5)]
  decide

private theorem card729 : Nat.card (ZMod 729)ˣ = 486 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (3 ^ (5 + 1)) = 486
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 3)]
  decide

theorem reaches_Q13944_N83 : reachesAll 83 [15] = true := by
  apply reaches_of_primitive_tests (a:=15) (by decide) (by decide) (by decide)
  rw [card83]
  intro p hp hd
  have expanded : p ∣ 2 * (41) := hd
  have possible : p = 2 ∨ p = 41 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 41))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q13944_N83

theorem reaches_Q13980_N233 : reachesAll 233 [61] = true := by
  apply reaches_of_primitive_tests (a:=61) (by decide) (by decide) (by decide)
  rw [card233]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (29))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 29 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 29))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q13980_N233

theorem reaches_Q13992_N53 : reachesAll 53 [51] = true := by
  apply reaches_of_primitive_tests (a:=51) (by decide) (by decide) (by decide)
  rw [card53]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (13)) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q13992_N53

theorem reaches_Q14010_N467 : reachesAll 467 [31] = true := by
  apply reaches_of_primitive_tests (a:=31) (by decide) (by decide) (by decide)
  rw [card467]
  intro p hp hd
  have expanded : p ∣ 2 * (233) := hd
  have possible : p = 2 ∨ p = 233 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 233))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q14010_N467

theorem reaches_Q14022_N41 : reachesAll 41 [15] = true := by
  apply reaches_of_primitive_tests (a:=15) (by decide) (by decide) (by decide)
  rw [card41]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q14022_N41

theorem reaches_Q14028_N167 : reachesAll 167 [86] = true := by
  apply reaches_of_primitive_tests (a:=86) (by decide) (by decide) (by decide)
  rw [card167]
  intro p hp hd
  have expanded : p ∣ 2 * (83) := hd
  have possible : p = 2 ∨ p = 83 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 83))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q14028_N167

theorem reaches_Q14058_N71 : reachesAll 71 [53] = true := by
  apply reaches_of_primitive_tests (a:=53) (by decide) (by decide) (by decide)
  rw [card71]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (7)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q14058_N71

theorem reaches_Q14100_N47 : reachesAll 47 [19] = true := by
  apply reaches_of_primitive_tests (a:=19) (by decide) (by decide) (by decide)
  rw [card47]
  intro p hp hd
  have expanded : p ∣ 2 * (23) := hd
  have possible : p = 2 ∨ p = 23 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q14100_N47

theorem reaches_Q14124_N107 : reachesAll 107 [26] = true := by
  apply reaches_of_primitive_tests (a:=26) (by decide) (by decide) (by decide)
  rw [card107]
  intro p hp hd
  have expanded : p ∣ 2 * (53) := hd
  have possible : p = 2 ∨ p = 53 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 53))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q14124_N107

theorem reaches_Q14130_N157 : reachesAll 157 [91] = true := by
  apply reaches_of_primitive_tests (a:=91) (by decide) (by decide) (by decide)
  rw [card157]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (13))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q14130_N157

theorem reaches_Q14160_N59 : reachesAll 59 [13] = true := by
  apply reaches_of_primitive_tests (a:=13) (by decide) (by decide) (by decide)
  rw [card59]
  intro p hp hd
  have expanded : p ∣ 2 * (29) := hd
  have possible : p = 2 ∨ p = 29 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 29))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q14160_N59

theorem reaches_Q14196_N169 : reachesAll 169 [85] = true := by
  apply reaches_of_primitive_tests (a:=85) (by decide) (by decide) (by decide)
  rw [card169]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (13))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q14196_N169

theorem reaches_Q14220_N79 : reachesAll 79 [54] = true := by
  apply reaches_of_primitive_tests (a:=54) (by decide) (by decide) (by decide)
  rw [card79]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (13)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q14220_N79

theorem reaches_Q14238_N113 : reachesAll 113 [27] = true := by
  apply reaches_of_primitive_tests (a:=27) (by decide) (by decide) (by decide)
  rw [card113]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (2 * (7)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q14238_N113

theorem reaches_Q14250_N125 : reachesAll 125 [13] = true := by
  apply reaches_of_primitive_tests (a:=13) (by decide) (by decide) (by decide)
  rw [card125]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q14250_N125

theorem reaches_Q14310_N53 : reachesAll 53 [21] = true := by
  apply reaches_of_primitive_tests (a:=21) (by decide) (by decide) (by decide)
  rw [card53]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (13)) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q14310_N53

theorem reaches_Q14340_N239 : reachesAll 239 [181] = true := by
  apply reaches_of_primitive_tests (a:=181) (by decide) (by decide) (by decide)
  rw [card239]
  intro p hp hd
  have expanded : p ∣ 2 * (7 * (17)) := hd
  have possible : p = 2 ∨ p = 7 ∨ p = 17 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q14340_N239

theorem reaches_Q14370_N479 : reachesAll 479 [31] = true := by
  apply reaches_of_primitive_tests (a:=31) (by decide) (by decide) (by decide)
  rw [card479]
  intro p hp hd
  have expanded : p ∣ 2 * (239) := hd
  have possible : p = 2 ∨ p = 239 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 239))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q14370_N479

theorem reaches_Q14388_N109 : reachesAll 109 [24] = true := by
  apply reaches_of_primitive_tests (a:=24) (by decide) (by decide) (by decide)
  rw [card109]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (3 * (3)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q14388_N109

theorem reaches_Q14454_N73 : reachesAll 73 [11] = true := by
  apply reaches_of_primitive_tests (a:=11) (by decide) (by decide) (by decide)
  rw [card73]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (3 * (3)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q14454_N73

theorem reaches_Q14460_N241 : reachesAll 241 [13] = true := by
  apply reaches_of_primitive_tests (a:=13) (by decide) (by decide) (by decide)
  rw [card241]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (2 * (3 * (5))))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q14460_N241

theorem reaches_Q14520_N121 : reachesAll 121 [6] = true := by
  apply reaches_of_primitive_tests (a:=6) (by decide) (by decide) (by decide)
  rw [card121]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (11)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q14520_N121

theorem reaches_Q14532_N173 : reachesAll 173 [53] = true := by
  apply reaches_of_primitive_tests (a:=53) (by decide) (by decide) (by decide)
  rw [card173]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (43)) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 43 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 43))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q14532_N173

theorem reaches_Q14550_N97 : reachesAll 97 [10] = true := by
  apply reaches_of_primitive_tests (a:=10) (by decide) (by decide) (by decide)
  rw [card97]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (2 * (2 * (3))))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q14550_N97

theorem reaches_Q14580_N729 : reachesAll 729 [221] = true := by
  apply reaches_of_primitive_tests (a:=221) (by decide) (by decide) (by decide)
  rw [card729]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (3 * (3 * (3))))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 3 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q14580_N729

theorem reaches_Q14610_N487 : reachesAll 487 [151] = true := by
  apply reaches_of_primitive_tests (a:=151) (by decide) (by decide) (by decide)
  rw [card487]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (3 * (3 * (3))))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 3 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q14610_N487

theorem reaches_Q14640_N61 : reachesAll 61 [54] = true := by
  apply reaches_of_primitive_tests (a:=54) (by decide) (by decide) (by decide)
  rw [card61]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q14640_N61

theorem reaches_Q14670_N163 : reachesAll 163 [18] = true := by
  apply reaches_of_primitive_tests (a:=18) (by decide) (by decide) (by decide)
  rw [card163]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (3 * (3)))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q14670_N163

theorem reaches_Q14730_N491 : reachesAll 491 [366] = true := by
  apply reaches_of_primitive_tests (a:=366) (by decide) (by decide) (by decide)
  rw [card491]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (7 * (7))) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 7 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q14730_N491

theorem reaches_Q14742_N81 : reachesAll 81 [5] = true := by
  apply reaches_of_primitive_tests (a:=5) (by decide) (by decide) (by decide)
  rw [card81]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (3))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q14742_N81

theorem reaches_Q14910_N71 : reachesAll 71 [68] = true := by
  apply reaches_of_primitive_tests (a:=68) (by decide) (by decide) (by decide)
  rw [card71]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (7)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q14910_N71

theorem reaches_Q14916_N113 : reachesAll 113 [20] = true := by
  apply reaches_of_primitive_tests (a:=20) (by decide) (by decide) (by decide)
  rw [card113]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (2 * (7)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q14916_N113

theorem reaches_Q14940_N83 : reachesAll 83 [15] = true := by
  apply reaches_of_primitive_tests (a:=15) (by decide) (by decide) (by decide)
  rw [card83]
  intro p hp hd
  have expanded : p ∣ 2 * (41) := hd
  have possible : p = 2 ∨ p = 41 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 41))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q14940_N83

theorem reaches_Q14952_N89 : reachesAll 89 [60] = true := by
  apply reaches_of_primitive_tests (a:=60) (by decide) (by decide) (by decide)
  rw [card89]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (11))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q14952_N89

theorem reaches_Q14970_N499 : reachesAll 499 [61] = true := by
  apply reaches_of_primitive_tests (a:=61) (by decide) (by decide) (by decide)
  rw [card499]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (83)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 83 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 83))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q14970_N499

theorem reaches_Q15000_N625 : reachesAll 625 [73] = true := by
  apply reaches_of_primitive_tests (a:=73) (by decide) (by decide) (by decide)
  rw [card625]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5 * (5)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q15000_N625

theorem reaches_Q15030_N167 : reachesAll 167 [91] = true := by
  apply reaches_of_primitive_tests (a:=91) (by decide) (by decide) (by decide)
  rw [card167]
  intro p hp hd
  have expanded : p ∣ 2 * (83) := hd
  have possible : p = 2 ∨ p = 83 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 83))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q15030_N167

theorem reaches_Q15036_N179 : reachesAll 179 [30] = true := by
  apply reaches_of_primitive_tests (a:=30) (by decide) (by decide) (by decide)
  rw [card179]
  intro p hp hd
  have expanded : p ∣ 2 * (89) := hd
  have possible : p = 2 ∨ p = 89 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 89))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q15036_N179

end FM06.OrderWitness
namespace FM06.Lower.C0.Chunk0After10245
open LLS.Check Ankeny.Checker FM06.Search
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q13920
def allowed : List Nat := [7, 11, 13, 23, 31, 37, 97]
abbrev gs := gensFor 13920 182 13920
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 13920 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level32 : Covers 13920 gs 32 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=32) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words32 : List (List Nat) := [[7, 23]]
theorem level96 : Covers 13920 gs 96 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words32)
    level32 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words96 : List (List Nat) := [[97]]
theorem level480 : Covers 13920 gs 480 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words96)
    level96 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words480 : List (List Nat) := [[13, 37], [31, 31]]
theorem level13920 : Covers 13920 gs 13920 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=2) (words:=words480)
    level480 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 13920 182 = true := check_of_cover (by decide) level13920
end Q13920
namespace Q13944
def allowed : List Nat := [5, 11, 17, 73, 107]
abbrev gs := gensFor 13944 182 13944
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 13944 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [11]]
theorem level8 : Covers 13944 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 13944 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[5, 5], [73]]
theorem level168 : Covers 13944 gs 168 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words168 : List (List Nat) := [[11, 107]]
theorem level13944 : Covers 13944 gs 13944 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=83) (words:=words168)
    level168 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q13944_N83
theorem fallback : checkGen 13944 182 = true := check_of_cover (by decide) level13944
end Q13944
namespace Q13950
def allowed : List Nat := [7, 11, 19, 37, 41]
abbrev gs := gensFor 13950 182 13950
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 13950 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 13950 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level18 : Covers 13950 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level450 : Covers 13950 gs 450 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=3) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words450 : List (List Nat) := [[11, 41]]
theorem level13950 : Covers 13950 gs 13950 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=14) (words:=words450)
    level450 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 13950 182 = true := check_of_cover (by decide) level13950
end Q13950
namespace Q13980
def allowed : List Nat := [7, 13, 17, 61]
abbrev gs := gensFor 13980 182 13980
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 13980 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 13980 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 13980 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 13980 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level13980 : Covers 13980 gs 13980 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=233) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q13980_N233
theorem fallback : checkGen 13980 182 = true := check_of_cover (by decide) level13980
end Q13980
namespace Q13986
def allowed : List Nat := [5, 11, 17, 31, 61, 67, 79, 89, 109]
abbrev gs := gensFor 13986 182 13986
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 13986 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 13986 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level54 : Covers 13986 gs 54 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=8) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words54 : List (List Nat) := [[5, 11], [109]]
theorem level378 : Covers 13986 gs 378 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words54)
    level54 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words378 : List (List Nat) := [[17, 89], [31, 61], [67, 79]]
theorem level13986 : Covers 13986 gs 13986 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=37) (rounds:=3) (words:=words378)
    level378 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 13986 182 = true := check_of_cover (by decide) level13986
end Q13986
namespace Q13992
def allowed : List Nat := [5, 7, 13, 17, 61, 73]
abbrev gs := gensFor 13992 182 13992
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 13992 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [7]]
theorem level8 : Covers 13992 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 13992 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[5, 5], [73]]
theorem level264 : Covers 13992 gs 264 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words264 : List (List Nat) := [[13, 61]]
theorem level13992 : Covers 13992 gs 13992 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=53) (words:=words264)
    level264 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q13992_N53
theorem fallback : checkGen 13992 182 = true := check_of_cover (by decide) level13992
end Q13992
namespace Q14010
def allowed : List Nat := [7, 11, 31]
abbrev gs := gensFor 14010 182 14010
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14010 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 14010 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 14010 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 14010 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level14010 : Covers 14010 gs 14010 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=467) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q14010_N467
theorem fallback : checkGen 14010 182 = true := check_of_cover (by decide) level14010
end Q14010
namespace Q14022
def allowed : List Nat := [5, 7, 11, 37]
abbrev gs := gensFor 14022 182 14022
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14022 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 14022 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level18 : Covers 14022 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[37], [5, 11]]
theorem level342 : Covers 14022 gs 342 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=4) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words342 : List (List Nat) := [[7, 7, 7]]
theorem level14022 : Covers 14022 gs 14022 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=41) (words:=words342)
    level342 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q14022_N41
theorem fallback : checkGen 14022 182 = true := check_of_cover (by decide) level14022
end Q14022
namespace Q14028
def allowed : List Nat := [5, 11, 13, 23]
abbrev gs := gensFor 14028 182 14028
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14028 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 14028 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 14028 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13], [5, 5]]
theorem level84 : Covers 14028 gs 84 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words84 : List (List Nat) := [[11, 23]]
theorem level14028 : Covers 14028 gs 14028 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=167) (words:=words84)
    level84 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q14028_N167
theorem fallback : checkGen 14028 182 = true := check_of_cover (by decide) level14028
end Q14028
namespace Q14040
def allowed : List Nat := [7, 11, 17, 23, 31, 41, 47]
abbrev gs := gensFor 14040 182 14040
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14040 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level8 : Covers 14040 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17], [41]]
theorem level216 : Covers 14040 gs 216 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=3) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words216 : List (List Nat) := [[7, 31]]
theorem level1080 : Covers 14040 gs 1080 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words216)
    level216 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1080 : List (List Nat) := [[23, 47]]
theorem level14040 : Covers 14040 gs 14040 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words1080)
    level1080 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 14040 182 = true := check_of_cover (by decide) level14040
end Q14040
namespace Q14058
def allowed : List Nat := [5, 19, 29, 41]
abbrev gs := gensFor 14058 182 14058
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14058 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 14058 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level18 : Covers 14058 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19]]
theorem level198 : Covers 14058 gs 198 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words198 : List (List Nat) := [[29, 41]]
theorem level14058 : Covers 14058 gs 14058 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=71) (words:=words198)
    level198 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q14058_N71
theorem fallback : checkGen 14058 182 = true := check_of_cover (by decide) level14058
end Q14058
namespace Q14070
def allowed : List Nat := [11, 13, 23, 29, 31, 97, 137]
abbrev gs := gensFor 14070 182 14070
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14070 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 14070 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 14070 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 14070 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 14070 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[29, 29], [13, 97], [23, 137]]
theorem level14070 : Covers 14070 gs 14070 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=67) (rounds:=2) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 14070 182 = true := check_of_cover (by decide) level14070
end Q14070
namespace Q14076
def allowed : List Nat := [5, 7, 11, 37, 167]
abbrev gs := gensFor 14076 182 14076
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14076 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 14076 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level36 : Covers 14076 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level612 : Covers 14076 gs 612 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=8) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words612 : List (List Nat) := [[5, 5, 7, 7], [11, 167]]
theorem level14076 : Covers 14076 gs 14076 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=3) (words:=words612)
    level612 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 14076 182 = true := check_of_cover (by decide) level14076
end Q14076
namespace Q14100
def allowed : List Nat := [7, 13, 17, 43]
abbrev gs := gensFor 14100 182 14100
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14100 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 14100 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 14100 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level300 : Covers 14100 gs 300 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=9) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words300 : List (List Nat) := [[7, 43]]
theorem level14100 : Covers 14100 gs 14100 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=47) (words:=words300)
    level300 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q14100_N47
theorem fallback : checkGen 14100 182 = true := check_of_cover (by decide) level14100
end Q14100
namespace Q14124
def allowed : List Nat := [5, 7, 13, 19]
abbrev gs := gensFor 14124 182 14124
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14124 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 14124 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 14124 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level132 : Covers 14124 gs 132 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words132 : List (List Nat) := [[7, 19]]
theorem level14124 : Covers 14124 gs 14124 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=107) (words:=words132)
    level132 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q14124_N107
theorem fallback : checkGen 14124 182 = true := check_of_cover (by decide) level14124
end Q14124
namespace Q14130
def allowed : List Nat := [7, 11, 13, 19, 37]
abbrev gs := gensFor 14130 182 14130
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14130 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 14130 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level18 : Covers 14130 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 14130 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[7, 13]]
theorem level14130 : Covers 14130 gs 14130 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=157) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q14130_N157
theorem fallback : checkGen 14130 182 = true := check_of_cover (by decide) level14130
end Q14130
namespace Q14136
def allowed : List Nat := [5, 7, 11, 17, 73, 83, 97]
abbrev gs := gensFor 14136 182 14136
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14136 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [7]]
theorem level8 : Covers 14136 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 14136 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[5, 5], [97]]
theorem level456 : Covers 14136 gs 456 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=2) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words456 : List (List Nat) := [[11, 83], [5, 5, 73]]
theorem level14136 : Covers 14136 gs 14136 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=5) (words:=words456)
    level456 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 14136 182 = true := check_of_cover (by decide) level14136
end Q14136
namespace Q14160
def allowed : List Nat := [7, 11, 17, 97, 103]
abbrev gs := gensFor 14160 182 14160
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14160 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level16 : Covers 14160 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 14160 gs 48 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words48 : List (List Nat) := [[7, 7], [97]]
theorem level240 : Covers 14160 gs 240 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words48)
    level48 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words240 : List (List Nat) := [[7, 103]]
theorem level14160 : Covers 14160 gs 14160 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=59) (words:=words240)
    level240 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q14160_N59
theorem fallback : checkGen 14160 182 = true := check_of_cover (by decide) level14160
end Q14160
namespace Q14190
def allowed : List Nat := [7, 13, 17, 19, 31, 61, 127, 139]
abbrev gs := gensFor 14190 182 14190
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14190 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 14190 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 14190 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 14190 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level330 : Covers 14190 gs 330 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words330 : List (List Nat) := [[13, 127], [19, 139]]
theorem level14190 : Covers 14190 gs 14190 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=43) (rounds:=4) (words:=words330)
    level330 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 14190 182 = true := check_of_cover (by decide) level14190
end Q14190
namespace Q14196
def allowed : List Nat := [5, 11, 17, 61]
abbrev gs := gensFor 14196 182 14196
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14196 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 14196 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 14196 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[5, 5], [61]]
theorem level84 : Covers 14196 gs 84 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words84 : List (List Nat) := [[5, 17]]
theorem level14196 : Covers 14196 gs 14196 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=169) (words:=words84)
    level84 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q14196_N169
theorem fallback : checkGen 14196 182 = true := check_of_cover (by decide) level14196
end Q14196
namespace Q14220
def allowed : List Nat := [7, 13, 17, 23, 37, 47]
abbrev gs := gensFor 14220 182 14220
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14220 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 14220 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level36 : Covers 14220 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 14220 gs 180 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words180 : List (List Nat) := [[23, 47]]
theorem level14220 : Covers 14220 gs 14220 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=79) (words:=words180)
    level180 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q14220_N79
theorem fallback : checkGen 14220 182 = true := check_of_cover (by decide) level14220
end Q14220
namespace Q14238
def allowed : List Nat := [5, 11, 19, 23]
abbrev gs := gensFor 14238 182 14238
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14238 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 14238 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level18 : Covers 14238 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19]]
theorem level126 : Covers 14238 gs 126 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words126 : List (List Nat) := [[11, 23]]
theorem level14238 : Covers 14238 gs 14238 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=113) (words:=words126)
    level126 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q14238_N113
theorem fallback : checkGen 14238 182 = true := check_of_cover (by decide) level14238
end Q14238
namespace Q14250
def allowed : List Nat := [11, 13, 31, 43, 157]
abbrev gs := gensFor 14250 182 14250
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14250 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 14250 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 14250 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level750 : Covers 14250 gs 750 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=125) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q14250_N125
def words750 : List (List Nat) := [[11, 11, 31], [43, 157]]
theorem level14250 : Covers 14250 gs 14250 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words750)
    level750 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 14250 182 = true := check_of_cover (by decide) level14250
end Q14250
namespace Q14274
def allowed : List Nat := [5, 7, 19, 37, 47, 67]
abbrev gs := gensFor 14274 182 14274
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14274 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 14274 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level18 : Covers 14274 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19]]
theorem level234 : Covers 14274 gs 234 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=6) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words234 : List (List Nat) := [[5, 47], [7, 67], [19, 37]]
theorem level14274 : Covers 14274 gs 14274 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=61) (rounds:=2) (words:=words234)
    level234 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 14274 182 = true := check_of_cover (by decide) level14274
end Q14274
namespace Q14280
def allowed : List Nat := [11, 13, 29, 37, 41, 47, 73]
abbrev gs := gensFor 14280 182 14280
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14280 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level8 : Covers 14280 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level24 : Covers 14280 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 14280 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[11, 11], [13, 37]]
theorem level840 : Covers 14280 gs 840 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words840 : List (List Nat) := [[29, 29], [11, 13, 47]]
theorem level14280 : Covers 14280 gs 14280 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=3) (words:=words840)
    level840 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 14280 182 = true := check_of_cover (by decide) level14280
end Q14280
namespace Q14310
def allowed : List Nat := [7, 11, 23, 47, 109, 163]
abbrev gs := gensFor 14310 183 14310
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14310 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 14310 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level54 : Covers 14310 gs 54 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=3) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level270 : Covers 14310 gs 270 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words54)
    level54 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words270 : List (List Nat) := [[23, 47]]
theorem level14310 : Covers 14310 gs 14310 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=53) (words:=words270)
    level270 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q14310_N53
theorem fallback : checkGen 14310 183 = true := check_of_cover (by decide) level14310
end Q14310
namespace Q14322
def allowed : List Nat := [5, 13, 17, 19, 37, 43, 73]
abbrev gs := gensFor 14322 183 14322
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14322 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 14322 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 14322 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [19]]
theorem level42 : Covers 14322 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[43], [5, 17]]
theorem level462 : Covers 14322 gs 462 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words462 : List (List Nat) := [[5, 5, 37], [19, 73]]
theorem level14322 : Covers 14322 gs 14322 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=3) (words:=words462)
    level462 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 14322 183 = true := check_of_cover (by decide) level14322
end Q14322
namespace Q14340
def allowed : List Nat := [7, 13, 17, 181]
abbrev gs := gensFor 14340 183 14340
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14340 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 14340 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 14340 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 14340 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[181]]
theorem level14340 : Covers 14340 gs 14340 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=239) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q14340_N239
theorem fallback : checkGen 14340 183 = true := check_of_cover (by decide) level14340
end Q14340
namespace Q14352
def allowed : List Nat := [5, 7, 17, 97, 107]
abbrev gs := gensFor 14352 183 14352
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14352 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [7]]
theorem level16 : Covers 14352 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 14352 gs 48 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words48 : List (List Nat) := [[7, 7], [97]]
theorem level624 : Covers 14352 gs 624 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words48)
    level48 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words624 : List (List Nat) := [[5, 5, 5, 5], [5, 7, 107]]
theorem level14352 : Covers 14352 gs 14352 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=3) (words:=words624)
    level624 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 14352 183 = true := check_of_cover (by decide) level14352
end Q14352
namespace Q14364
def allowed : List Nat := [5, 11, 13, 17, 89, 109]
abbrev gs := gensFor 14364 183 14364
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14364 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 14364 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level108 : Covers 14364 gs 108 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=8) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words108 : List (List Nat) := [[109], [5, 5, 13]]
theorem level756 : Covers 14364 gs 756 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words108)
    level108 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words756 : List (List Nat) := [[17, 89], [5, 5, 11, 11]]
theorem level14364 : Covers 14364 gs 14364 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=2) (words:=words756)
    level756 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 14364 183 = true := check_of_cover (by decide) level14364
end Q14364
namespace Q14370
def allowed : List Nat := [7, 11, 31]
abbrev gs := gensFor 14370 183 14370
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14370 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 14370 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 14370 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 14370 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level14370 : Covers 14370 gs 14370 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=479) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q14370_N479
theorem fallback : checkGen 14370 183 = true := check_of_cover (by decide) level14370
end Q14370
namespace Q14388
def allowed : List Nat := [5, 7, 13, 19]
abbrev gs := gensFor 14388 183 14388
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14388 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 14388 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 14388 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level132 : Covers 14388 gs 132 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words132 : List (List Nat) := [[7, 19]]
theorem level14388 : Covers 14388 gs 14388 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=109) (words:=words132)
    level132 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q14388_N109
theorem fallback : checkGen 14388 183 = true := check_of_cover (by decide) level14388
end Q14388
namespace Q14400
def allowed : List Nat := [7, 11, 13, 17, 19, 37, 109]
abbrev gs := gensFor 14400 183 14400
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14400 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level64 : Covers 14400 gs 64 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=64) (rounds:=3) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words64 : List (List Nat) := [[7, 7, 17]]
theorem level576 : Covers 14400 gs 576 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words64)
    level64 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words576 : List (List Nat) := [[7, 13, 19], [37, 109]]
theorem level14400 : Covers 14400 gs 14400 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=3) (words:=words576)
    level576 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 14400 183 = true := check_of_cover (by decide) level14400
end Q14400
namespace Q14430
def allowed : List Nat := [7, 11, 17, 23, 31, 61, 151]
abbrev gs := gensFor 14430 183 14430
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14430 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 14430 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 14430 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 14430 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level390 : Covers 14430 gs 390 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words390 : List (List Nat) := [[17, 23], [31, 151]]
theorem level14430 : Covers 14430 gs 14430 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=37) (rounds:=4) (words:=words390)
    level390 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 14430 183 = true := check_of_cover (by decide) level14430
end Q14430
namespace Q14448
def allowed : List Nat := [5, 11, 13, 17, 29, 37, 41, 97, 109, 181]
abbrev gs := gensFor 14448 183 14448
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14448 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [11]]
theorem level16 : Covers 14448 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 14448 gs 48 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words48 : List (List Nat) := [[97], [5, 29]]
theorem level336 : Covers 14448 gs 336 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words48)
    level48 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words336 : List (List Nat) := [[41, 41], [13, 181], [37, 109]]
theorem level14448 : Covers 14448 gs 14448 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=43) (rounds:=2) (words:=words336)
    level336 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 14448 183 = true := check_of_cover (by decide) level14448
end Q14448
namespace Q14454
def allowed : List Nat := [5, 7, 17, 19]
abbrev gs := gensFor 14454 183 14454
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14454 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 14454 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level18 : Covers 14454 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19]]
theorem level198 : Covers 14454 gs 198 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words198 : List (List Nat) := [[5, 7, 17]]
theorem level14454 : Covers 14454 gs 14454 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=73) (words:=words198)
    level198 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q14454_N73
theorem fallback : checkGen 14454 183 = true := check_of_cover (by decide) level14454
end Q14454
namespace Q14460
def allowed : List Nat := [7, 13, 17, 53, 61]
abbrev gs := gensFor 14460 183 14460
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14460 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 14460 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 14460 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 14460 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61, 17, 53]]
theorem level14460 : Covers 14460 gs 14460 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=241) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q14460_N241
theorem fallback : checkGen 14460 183 = true := check_of_cover (by decide) level14460
end Q14460
namespace Q14490
def allowed : List Nat := [11, 13, 19, 37, 97, 181]
abbrev gs := gensFor 14490 183 14490
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14490 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 14490 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 14490 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 14490 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[181], [19, 19]]
theorem level630 : Covers 14490 gs 630 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level14490 : Covers 14490 gs 14490 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=11) (words:=words630)
    level630 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 14490 183 = true := check_of_cover (by decide) level14490
end Q14490
namespace Q14508
def allowed : List Nat := [5, 7, 29, 37, 53, 67, 113]
abbrev gs := gensFor 14508 183 14508
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14508 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 14508 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level36 : Covers 14508 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level468 : Covers 14508 gs 468 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words468 : List (List Nat) := [[7, 67], [53, 53], [29, 113]]
theorem level14508 : Covers 14508 gs 14508 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=2) (words:=words468)
    level468 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 14508 183 = true := check_of_cover (by decide) level14508
end Q14508
namespace Q14520
def allowed : List Nat := [7, 13, 17, 19, 37, 73]
abbrev gs := gensFor 14520 183 14520
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14520 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [13]]
theorem level8 : Covers 14520 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 14520 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[7, 7], [73]]
theorem level120 : Covers 14520 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[19, 19, 13, 37]]
theorem level14520 : Covers 14520 gs 14520 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=121) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q14520_N121
theorem fallback : checkGen 14520 183 = true := check_of_cover (by decide) level14520
end Q14520
namespace Q14532
def allowed : List Nat := [5, 11, 13, 17, 23]
abbrev gs := gensFor 14532 183 14532
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14532 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 14532 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 14532 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13], [5, 5]]
theorem level84 : Covers 14532 gs 84 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words84 : List (List Nat) := [[5, 17, 11, 23]]
theorem level14532 : Covers 14532 gs 14532 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=173) (words:=words84)
    level84 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q14532_N173
theorem fallback : checkGen 14532 183 = true := check_of_cover (by decide) level14532
end Q14532
namespace Q14550
def allowed : List Nat := [7, 11, 13, 43]
abbrev gs := gensFor 14550 183 14550
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14550 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 14550 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 14550 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7], [13]]
theorem level150 : Covers 14550 gs 150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words150 : List (List Nat) := [[7, 43]]
theorem level14550 : Covers 14550 gs 14550 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=97) (words:=words150)
    level150 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q14550_N97
theorem fallback : checkGen 14550 183 = true := check_of_cover (by decide) level14550
end Q14550
namespace Q14580
def allowed : List Nat := [7, 13, 17, 137, 149]
abbrev gs := gensFor 14580 183 14580
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14580 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 14580 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13, 17]]
theorem level2916 : Covers 14580 gs 2916 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=729) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q14580_N729
def words2916 : List (List Nat) := [[137, 149]]
theorem level14580 : Covers 14580 gs 14580 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words2916)
    level2916 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 14580 183 = true := check_of_cover (by decide) level14580
end Q14580
namespace Q14586
def allowed : List Nat := [5, 7, 23, 67, 97, 103]
abbrev gs := gensFor 14586 183 14586
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14586 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 14586 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 14586 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level66 : Covers 14586 gs 66 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words66 : List (List Nat) := [[67]]
theorem level858 : Covers 14586 gs 858 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words66)
    level66 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words858 : List (List Nat) := [[5, 5, 103], [5, 23, 97]]
theorem level14586 : Covers 14586 gs 14586 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=2) (words:=words858)
    level858 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 14586 183 = true := check_of_cover (by decide) level14586
end Q14586
namespace Q14610
def allowed : List Nat := [7, 11, 151]
abbrev gs := gensFor 14610 183 14610
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14610 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 14610 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 14610 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 14610 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[151]]
theorem level14610 : Covers 14610 gs 14610 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=487) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q14610_N487
theorem fallback : checkGen 14610 183 = true := check_of_cover (by decide) level14610
end Q14610
namespace Q14616
def allowed : List Nat := [5, 11, 17, 73, 89, 101]
abbrev gs := gensFor 14616 183 14616
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14616 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [11]]
theorem level8 : Covers 14616 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17], [5, 5]]
theorem level72 : Covers 14616 gs 72 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level504 : Covers 14616 gs 504 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words72)
    level72 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words504 : List (List Nat) := [[5, 101], [17, 89]]
theorem level14616 : Covers 14616 gs 14616 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=3) (words:=words504)
    level504 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 14616 183 = true := check_of_cover (by decide) level14616
end Q14616
namespace Q14630
def allowed : List Nat := [3, 13, 23, 31, 67, 71]
abbrev gs := gensFor 14630 183 14630
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14630 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 14630 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[3]]
theorem level10 : Covers 14630 gs 10 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words10 : List (List Nat) := [[31]]
theorem level70 : Covers 14630 gs 70 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words10)
    level10 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words70 : List (List Nat) := [[71], [3, 3, 3, 13]]
theorem level770 : Covers 14630 gs 770 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words70)
    level70 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words770 : List (List Nat) := [[23, 67]]
theorem level14630 : Covers 14630 gs 14630 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=9) (words:=words770)
    level770 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 14630 183 = true := check_of_cover (by decide) level14630
end Q14630
namespace Q14640
def allowed : List Nat := [7, 11, 13, 17, 37, 97]
abbrev gs := gensFor 14640 183 14640
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14640 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level16 : Covers 14640 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 14640 gs 48 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words48 : List (List Nat) := [[7, 7], [97]]
theorem level240 : Covers 14640 gs 240 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words48)
    level48 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words240 : List (List Nat) := [[13, 37]]
theorem level14640 : Covers 14640 gs 14640 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=61) (words:=words240)
    level240 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q14640_N61
theorem fallback : checkGen 14640 183 = true := check_of_cover (by decide) level14640
end Q14640
namespace Q14652
def allowed : List Nat := [5, 7, 13, 29, 41, 61, 73]
abbrev gs := gensFor 14652 183 14652
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14652 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 14652 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level36 : Covers 14652 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[73]]
theorem level396 : Covers 14652 gs 396 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words396 : List (List Nat) := [[13, 61], [29, 41]]
theorem level14652 : Covers 14652 gs 14652 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=37) (rounds:=3) (words:=words396)
    level396 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 14652 183 = true := check_of_cover (by decide) level14652
end Q14652
namespace Q14664
def allowed : List Nat := [5, 7, 17, 19, 23, 73]
abbrev gs := gensFor 14664 184 14664
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14664 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [7]]
theorem level8 : Covers 14664 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 14664 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[5, 5], [7, 7], [73]]
theorem level312 : Covers 14664 gs 312 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words312 : List (List Nat) := [[5, 5, 5, 5], [5, 19, 23]]
theorem level14664 : Covers 14664 gs 14664 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=47) (rounds:=4) (words:=words312)
    level312 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 14664 184 = true := check_of_cover (by decide) level14664
end Q14664
namespace Q14670
def allowed : List Nat := [7, 11, 19, 37, 181]
abbrev gs := gensFor 14670 184 14670
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14670 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 14670 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level18 : Covers 14670 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 14670 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[181]]
theorem level14670 : Covers 14670 gs 14670 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=163) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q14670_N163
theorem fallback : checkGen 14670 184 = true := check_of_cover (by decide) level14670
end Q14670
namespace Q14700
def allowed : List Nat := [11, 13, 17, 37, 53, 73]
abbrev gs := gensFor 14700 184 14700
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14700 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 14700 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 14700 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level300 : Covers 14700 gs 300 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=9) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words300 : List (List Nat) := [[17, 53], [37, 73]]
theorem level14700 : Covers 14700 gs 14700 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=3) (words:=words300)
    level300 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 14700 184 = true := check_of_cover (by decide) level14700
end Q14700
namespace Q14730
def allowed : List Nat := [7, 11, 13, 31]
abbrev gs := gensFor 14730 184 14730
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14730 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 14730 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 14730 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 14730 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31, 7, 13]]
theorem level14730 : Covers 14730 gs 14730 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=491) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q14730_N491
theorem fallback : checkGen 14730 184 = true := check_of_cover (by decide) level14730
end Q14730
namespace Q14742
def allowed : List Nat := [5, 11, 41, 59, 83, 163, 173]
abbrev gs := gensFor 14742 184 14742
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14742 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 14742 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level162 : Covers 14742 gs 162 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=81) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q14742_N81
def words162 : List (List Nat) := [[163], [11, 59]]
theorem level1134 : Covers 14742 gs 1134 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words162)
    level162 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1134 : List (List Nat) := [[41, 83], [59, 173]]
theorem level14742 : Covers 14742 gs 14742 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words1134)
    level1134 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 14742 184 = true := check_of_cover (by decide) level14742
end Q14742
namespace Q14760
def allowed : List Nat := [7, 11, 17, 19, 73, 103]
abbrev gs := gensFor 14760 184 14760
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14760 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level8 : Covers 14760 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17], [7, 7]]
theorem level72 : Covers 14760 gs 72 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level360 : Covers 14760 gs 360 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words72)
    level72 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words360 : List (List Nat) := [[19, 19], [7, 103]]
theorem level14760 : Covers 14760 gs 14760 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=41) (rounds:=4) (words:=words360)
    level360 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 14760 184 = true := check_of_cover (by decide) level14760
end Q14760
namespace Q14784
def allowed : List Nat := [5, 13, 17, 19, 31, 37, 109, 113]
abbrev gs := gensFor 14784 184 14784
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14784 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [19]]
def gens1 : List Nat := words1.map fun w => w.prod % 64
theorem sweep1_1 : FM06.Chunk0.sweep 64 gens1 2 = 2306408160506161314 := by decide +kernel
theorem mask1_1 : FM06.Chunk0.closeN 64 gens1 1 2 = 2306408160506161314 := by
  exact sweep1_1
theorem sweep1_2 : FM06.Chunk0.sweep 64 gens1 2306408160506161314 = 2351593724723243690 := by decide +kernel
theorem mask1_2 : FM06.Chunk0.closeN 64 gens1 2 2 = 2351593724723243690 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_1, sweep1_2]
theorem sweep1_3 : FM06.Chunk0.sweep 64 gens1 2351593724723243690 = 3072205545804573354 := by decide +kernel
theorem mask1_3 : FM06.Chunk0.closeN 64 gens1 3 2 = 3072205545804573354 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_2, sweep1_3]
theorem sweep1_4 : FM06.Chunk0.sweep 64 gens1 3072205545804573354 = 12297829382473034410 := by decide +kernel
theorem mask1_4 : FM06.Chunk0.closeN 64 gens1 4 2 = 12297829382473034410 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_3, sweep1_4]
theorem level64 : Covers 14784 gs 64 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=64) (rounds:=4) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by change FM06.Chunk0.coversUnits 64 (FM06.Chunk0.closeN 64 gens1 4 2) = true; rw [mask1_4]; decide +kernel)
def words64 : List (List Nat) := [[5, 13]]
theorem level192 : Covers 14784 gs 192 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words64)
    level64 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words192 : List (List Nat) := [[31, 31], [17, 113]]
theorem level1344 : Covers 14784 gs 1344 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words192)
    level192 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1344 : List (List Nat) := [[37, 109]]
theorem level14784 : Covers 14784 gs 14784 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words1344)
    level1344 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 14784 184 = true := check_of_cover (by decide) level14784
end Q14784
namespace Q14790
def allowed : List Nat := [7, 11, 31, 73]
abbrev gs := gensFor 14790 184 14790
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14790 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 14790 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 14790 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 14790 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level510 : Covers 14790 gs 510 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=8) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words510 : List (List Nat) := [[7, 73]]
theorem level14790 : Covers 14790 gs 14790 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=14) (words:=words510)
    level510 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 14790 184 = true := check_of_cover (by decide) level14790
end Q14790
namespace Q14820
def allowed : List Nat := [7, 11, 17, 37, 43, 61, 71]
abbrev gs := gensFor 14820 184 14820
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14820 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 14820 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 14820 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 14820 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61], [11, 11], [7, 43]]
theorem level780 : Covers 14820 gs 780 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=1) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words780 : List (List Nat) := [[11, 71]]
theorem level14820 : Covers 14820 gs 14820 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=9) (words:=words780)
    level780 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 14820 184 = true := check_of_cover (by decide) level14820
end Q14820
namespace Q14850
def allowed : List Nat := [7, 17, 37, 73, 109, 163]
abbrev gs := gensFor 14850 184 14850
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14850 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 14850 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [17]]
theorem level54 : Covers 14850 gs 54 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=3) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level1350 : Covers 14850 gs 1350 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=2) (words:=words54)
    level54 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1350 : List (List Nat) := [[37, 73]]
theorem level14850 : Covers 14850 gs 14850 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words1350)
    level1350 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 14850 184 = true := check_of_cover (by decide) level14850
end Q14850
namespace Q14868
def allowed : List Nat := [5, 11, 23, 37, 73, 101]
abbrev gs := gensFor 14868 184 14868
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14868 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 14868 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level36 : Covers 14868 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37], [73]]
theorem level252 : Covers 14868 gs 252 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words252 : List (List Nat) := [[11, 23], [5, 101]]
theorem level14868 : Covers 14868 gs 14868 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=59) (rounds:=4) (words:=words252)
    level252 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 14868 184 = true := check_of_cover (by decide) level14868
end Q14868
namespace Q14880
def allowed : List Nat := [7, 11, 13, 23, 37, 97, 131]
abbrev gs := gensFor 14880 184 14880
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14880 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level32 : Covers 14880 gs 32 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=32) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words32 : List (List Nat) := [[7, 23]]
theorem level96 : Covers 14880 gs 96 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words32)
    level32 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words96 : List (List Nat) := [[97]]
theorem level480 : Covers 14880 gs 480 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words96)
    level96 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words480 : List (List Nat) := [[13, 37], [11, 131], [7, 7, 7, 7]]
theorem level14880 : Covers 14880 gs 14880 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=2) (words:=words480)
    level480 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 14880 184 = true := check_of_cover (by decide) level14880
end Q14880
namespace Q14910
def allowed : List Nat := [11, 13, 31, 59, 89]
abbrev gs := gensFor 14910 184 14910
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14910 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 14910 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 14910 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 14910 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 14910 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[59, 89]]
theorem level14910 : Covers 14910 gs 14910 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=71) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q14910_N71
theorem fallback : checkGen 14910 184 = true := check_of_cover (by decide) level14910
end Q14910
namespace Q14916
def allowed : List Nat := [5, 7, 13, 19]
abbrev gs := gensFor 14916 184 14916
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14916 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 14916 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 14916 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level132 : Covers 14916 gs 132 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words132 : List (List Nat) := [[7, 19]]
theorem level14916 : Covers 14916 gs 14916 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=113) (words:=words132)
    level132 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q14916_N113
theorem fallback : checkGen 14916 184 = true := check_of_cover (by decide) level14916
end Q14916
namespace Q14940
def allowed : List Nat := [7, 13, 17, 37, 181]
abbrev gs := gensFor 14940 184 14940
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14940 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 14940 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level36 : Covers 14940 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 14940 gs 180 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words180 : List (List Nat) := [[181]]
theorem level14940 : Covers 14940 gs 14940 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=83) (words:=words180)
    level180 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q14940_N83
theorem fallback : checkGen 14940 184 = true := check_of_cover (by decide) level14940
end Q14940
namespace Q14952
def allowed : List Nat := [5, 11, 17, 73, 101]
abbrev gs := gensFor 14952 184 14952
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14952 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [11]]
theorem level8 : Covers 14952 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 14952 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[5, 5], [73]]
theorem level168 : Covers 14952 gs 168 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words168 : List (List Nat) := [[5, 101]]
theorem level14952 : Covers 14952 gs 14952 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=89) (words:=words168)
    level168 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q14952_N89
theorem fallback : checkGen 14952 184 = true := check_of_cover (by decide) level14952
end Q14952
namespace Q14970
def allowed : List Nat := [7, 11, 61]
abbrev gs := gensFor 14970 184 14970
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14970 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 14970 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 14970 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 14970 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level14970 : Covers 14970 gs 14970 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=499) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q14970_N499
theorem fallback : checkGen 14970 184 = true := check_of_cover (by decide) level14970
end Q14970
namespace Q14994
def allowed : List Nat := [5, 19, 37, 67, 79]
abbrev gs := gensFor 14994 184 14994
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 14994 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 14994 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level18 : Covers 14994 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level882 : Covers 14994 gs 882 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=5) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words882 : List (List Nat) := [[67, 79]]
theorem level14994 : Covers 14994 gs 14994 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words882)
    level882 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 14994 184 = true := check_of_cover (by decide) level14994
end Q14994
namespace Q15000
def allowed : List Nat := [7, 11, 17, 73]
abbrev gs := gensFor 15000 184 15000
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 15000 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level8 : Covers 15000 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 15000 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level15000 : Covers 15000 gs 15000 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=625) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q15000_N625
theorem fallback : checkGen 15000 184 = true := check_of_cover (by decide) level15000
end Q15000
namespace Q15030
def allowed : List Nat := [7, 11, 13, 19, 37]
abbrev gs := gensFor 15030 184 15030
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 15030 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 15030 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level18 : Covers 15030 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 15030 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[7, 13]]
theorem level15030 : Covers 15030 gs 15030 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=167) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q15030_N167
theorem fallback : checkGen 15030 184 = true := check_of_cover (by decide) level15030
end Q15030
namespace Q15036
def allowed : List Nat := [5, 11, 13, 37]
abbrev gs := gensFor 15036 184 15036
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 15036 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 15036 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 15036 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13], [5, 5]]
theorem level84 : Covers 15036 gs 84 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words84 : List (List Nat) := [[5, 5, 37]]
theorem level15036 : Covers 15036 gs 15036 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=179) (words:=words84)
    level84 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q15036_N179
theorem fallback : checkGen 15036 184 = true := check_of_cover (by decide) level15036
end Q15036
end FM06.Lower.C0.Chunk0After10245
