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

private theorem card89 : Nat.card (ZMod 89)ˣ = 88 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (89 ^ (0 + 1)) = 88
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 89)]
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

private theorem card149 : Nat.card (ZMod 149)ˣ = 148 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (149 ^ (0 + 1)) = 148
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 149)]
  decide

private theorem card151 : Nat.card (ZMod 151)ˣ = 150 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (151 ^ (0 + 1)) = 150
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 151)]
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

private theorem card181 : Nat.card (ZMod 181)ˣ = 180 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (181 ^ (0 + 1)) = 180
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 181)]
  decide

private theorem card269 : Nat.card (ZMod 269)ˣ = 268 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (269 ^ (0 + 1)) = 268
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 269)]
  decide

private theorem card271 : Nat.card (ZMod 271)ˣ = 270 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (271 ^ (0 + 1)) = 270
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 271)]
  decide

private theorem card277 : Nat.card (ZMod 277)ˣ = 276 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (277 ^ (0 + 1)) = 276
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 277)]
  decide

private theorem card281 : Nat.card (ZMod 281)ˣ = 280 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (281 ^ (0 + 1)) = 280
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 281)]
  decide

private theorem card283 : Nat.card (ZMod 283)ˣ = 282 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (283 ^ (0 + 1)) = 282
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 283)]
  decide

theorem reaches_Q56070_N89 : reachesAll 89 [15] = true := by
  apply reaches_of_primitive_tests (a:=15) (by decide) (by decide) (by decide)
  rw [card89]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (11))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q56070_N89

theorem reaches_Q56166_N37 : reachesAll 37 [2] = true := by
  apply reaches_of_primitive_tests (a:=2) (by decide) (by decide) (by decide)
  rw [card37]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (3))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q56166_N37

theorem reaches_Q56238_N103 : reachesAll 103 [84] = true := by
  apply reaches_of_primitive_tests (a:=84) (by decide) (by decide) (by decide)
  rw [card103]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (17)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 17 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q56238_N103

theorem reaches_Q56280_N67 : reachesAll 67 [20] = true := by
  apply reaches_of_primitive_tests (a:=20) (by decide) (by decide) (by decide)
  rw [card67]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (11)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q56280_N67

theorem reaches_Q56364_N61 : reachesAll 61 [10] = true := by
  apply reaches_of_primitive_tests (a:=10) (by decide) (by decide) (by decide)
  rw [card61]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q56364_N61

theorem reaches_Q56406_N79 : reachesAll 79 [37] = true := by
  apply reaches_of_primitive_tests (a:=37) (by decide) (by decide) (by decide)
  rw [card79]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (13)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q56406_N79

theorem reaches_Q56490_N269 : reachesAll 269 [8] = true := by
  apply reaches_of_primitive_tests (a:=8) (by decide) (by decide) (by decide)
  rw [card269]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (67)) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 67 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 67))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q56490_N269

theorem reaches_Q56580_N41 : reachesAll 41 [13] = true := by
  apply reaches_of_primitive_tests (a:=13) (by decide) (by decide) (by decide)
  rw [card41]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q56580_N41

theorem reaches_Q56610_N37 : reachesAll 37 [20] = true := by
  apply reaches_of_primitive_tests (a:=20) (by decide) (by decide) (by decide)
  rw [card37]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (3))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q56610_N37

theorem reaches_Q56658_N71 : reachesAll 71 [69] = true := by
  apply reaches_of_primitive_tests (a:=69) (by decide) (by decide) (by decide)
  rw [card71]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (7)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q56658_N71

theorem reaches_Q56700_N81 : reachesAll 81 [59] = true := by
  apply reaches_of_primitive_tests (a:=59) (by decide) (by decide) (by decide)
  rw [card81]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (3))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q56700_N81

theorem reaches_Q56760_N43 : reachesAll 43 [18] = true := by
  apply reaches_of_primitive_tests (a:=18) (by decide) (by decide) (by decide)
  rw [card43]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q56760_N43

theorem reaches_Q56826_N41 : reachesAll 41 [34] = true := by
  apply reaches_of_primitive_tests (a:=34) (by decide) (by decide) (by decide)
  rw [card41]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q56826_N41

theorem reaches_Q56910_N271 : reachesAll 271 [204] = true := by
  apply reaches_of_primitive_tests (a:=204) (by decide) (by decide) (by decide)
  rw [card271]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (3 * (5)))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 3 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q56910_N271

theorem reaches_Q56940_N73 : reachesAll 73 [28] = true := by
  apply reaches_of_primitive_tests (a:=28) (by decide) (by decide) (by decide)
  rw [card73]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (3 * (3)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q56940_N73

theorem reaches_Q56994_N59 : reachesAll 59 [8] = true := by
  apply reaches_of_primitive_tests (a:=8) (by decide) (by decide) (by decide)
  rw [card59]
  intro p hp hd
  have expanded : p ∣ 2 * (29) := hd
  have possible : p = 2 ∨ p = 29 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 29))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q56994_N59

theorem reaches_Q57000_N125 : reachesAll 125 [73] = true := by
  apply reaches_of_primitive_tests (a:=73) (by decide) (by decide) (by decide)
  rw [card125]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q57000_N125

theorem reaches_Q57090_N173 : reachesAll 173 [94] = true := by
  apply reaches_of_primitive_tests (a:=94) (by decide) (by decide) (by decide)
  rw [card173]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (43)) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 43 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 43))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q57090_N173

theorem reaches_Q57246_N47 : reachesAll 47 [44] = true := by
  apply reaches_of_primitive_tests (a:=44) (by decide) (by decide) (by decide)
  rw [card47]
  intro p hp hd
  have expanded : p ∣ 2 * (23) := hd
  have possible : p = 2 ∨ p = 23 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q57246_N47

theorem reaches_Q57270_N83 : reachesAll 83 [79] = true := by
  apply reaches_of_primitive_tests (a:=79) (by decide) (by decide) (by decide)
  rw [card83]
  intro p hp hd
  have expanded : p ∣ 2 * (41) := hd
  have possible : p = 2 ∨ p = 41 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 41))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q57270_N83

theorem reaches_Q57330_N49 : reachesAll 49 [24] = true := by
  apply reaches_of_primitive_tests (a:=24) (by decide) (by decide) (by decide)
  rw [card49]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q57330_N49

theorem reaches_Q57486_N67 : reachesAll 67 [12] = true := by
  apply reaches_of_primitive_tests (a:=12) (by decide) (by decide) (by decide)
  rw [card67]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (11)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q57486_N67

theorem reaches_Q57540_N137 : reachesAll 137 [46] = true := by
  apply reaches_of_primitive_tests (a:=46) (by decide) (by decide) (by decide)
  rw [card137]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (17))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 17 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q57540_N137

theorem reaches_Q57570_N101 : reachesAll 101 [61] = true := by
  apply reaches_of_primitive_tests (a:=61) (by decide) (by decide) (by decide)
  rw [card101]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q57570_N101

theorem reaches_Q57630_N113 : reachesAll 113 [59] = true := by
  apply reaches_of_primitive_tests (a:=59) (by decide) (by decide) (by decide)
  rw [card113]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (2 * (7)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q57630_N113

theorem reaches_Q57750_N125 : reachesAll 125 [13] = true := by
  apply reaches_of_primitive_tests (a:=13) (by decide) (by decide) (by decide)
  rw [card125]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q57750_N125

theorem reaches_Q57876_N53 : reachesAll 53 [12] = true := by
  apply reaches_of_primitive_tests (a:=12) (by decide) (by decide) (by decide)
  rw [card53]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (13)) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q57876_N53

theorem reaches_Q58080_N121 : reachesAll 121 [95] = true := by
  apply reaches_of_primitive_tests (a:=95) (by decide) (by decide) (by decide)
  rw [card121]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (11)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q58080_N121

theorem reaches_Q58110_N149 : reachesAll 149 [93] = true := by
  apply reaches_of_primitive_tests (a:=93) (by decide) (by decide) (by decide)
  rw [card149]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (37)) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 37 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 37))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q58110_N149

theorem reaches_Q58170_N277 : reachesAll 277 [153] = true := by
  apply reaches_of_primitive_tests (a:=153) (by decide) (by decide) (by decide)
  rw [card277]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (23))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 23 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q58170_N277

theorem reaches_Q58254_N73 : reachesAll 73 [39] = true := by
  apply reaches_of_primitive_tests (a:=39) (by decide) (by decide) (by decide)
  rw [card73]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (3 * (3)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q58254_N73

theorem reaches_Q58290_N67 : reachesAll 67 [63] = true := by
  apply reaches_of_primitive_tests (a:=63) (by decide) (by decide) (by decide)
  rw [card67]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (11)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q58290_N67

theorem reaches_Q58380_N139 : reachesAll 139 [70] = true := by
  apply reaches_of_primitive_tests (a:=70) (by decide) (by decide) (by decide)
  rw [card139]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (23)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 23 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q58380_N139

theorem reaches_Q58410_N59 : reachesAll 59 [8] = true := by
  apply reaches_of_primitive_tests (a:=8) (by decide) (by decide) (by decide)
  rw [card59]
  intro p hp hd
  have expanded : p ∣ 2 * (29) := hd
  have possible : p = 2 ∨ p = 29 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 29))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q58410_N59

theorem reaches_Q58422_N107 : reachesAll 107 [45] = true := by
  apply reaches_of_primitive_tests (a:=45) (by decide) (by decide) (by decide)
  rw [card107]
  intro p hp hd
  have expanded : p ∣ 2 * (53) := hd
  have possible : p = 2 ∨ p = 53 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 53))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q58422_N107

theorem reaches_Q58500_N125 : reachesAll 125 [37] = true := by
  apply reaches_of_primitive_tests (a:=37) (by decide) (by decide) (by decide)
  rw [card125]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q58500_N125

theorem reaches_Q58674_N127 : reachesAll 127 [106] = true := by
  apply reaches_of_primitive_tests (a:=106) (by decide) (by decide) (by decide)
  rw [card127]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (7))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q58674_N127

theorem reaches_Q58710_N103 : reachesAll 103 [12] = true := by
  apply reaches_of_primitive_tests (a:=12) (by decide) (by decide) (by decide)
  rw [card103]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (17)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 17 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q58710_N103

theorem reaches_Q58740_N89 : reachesAll 89 [60] = true := by
  apply reaches_of_primitive_tests (a:=60) (by decide) (by decide) (by decide)
  rw [card89]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (11))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q58740_N89

theorem reaches_Q58830_N53 : reachesAll 53 [51] = true := by
  apply reaches_of_primitive_tests (a:=51) (by decide) (by decide) (by decide)
  rw [card53]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (13)) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q58830_N53

theorem reaches_Q58890_N151 : reachesAll 151 [89] = true := by
  apply reaches_of_primitive_tests (a:=89) (by decide) (by decide) (by decide)
  rw [card151]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q58890_N151

theorem reaches_Q58926_N61 : reachesAll 61 [2] = true := by
  apply reaches_of_primitive_tests (a:=2) (by decide) (by decide) (by decide)
  rw [card61]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q58926_N61

theorem reaches_Q59010_N281 : reachesAll 281 [205] = true := by
  apply reaches_of_primitive_tests (a:=205) (by decide) (by decide) (by decide)
  rw [card281]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (5 * (7)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q59010_N281

theorem reaches_Q59070_N179 : reachesAll 179 [40] = true := by
  apply reaches_of_primitive_tests (a:=40) (by decide) (by decide) (by decide)
  rw [card179]
  intro p hp hd
  have expanded : p ∣ 2 * (89) := hd
  have possible : p = 2 ∨ p = 89 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 89))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q59070_N179

theorem reaches_Q59220_N47 : reachesAll 47 [39] = true := by
  apply reaches_of_primitive_tests (a:=39) (by decide) (by decide) (by decide)
  rw [card47]
  intro p hp hd
  have expanded : p ∣ 2 * (23) := hd
  have possible : p = 2 ∨ p = 23 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q59220_N47

theorem reaches_Q59262_N83 : reachesAll 83 [20] = true := by
  apply reaches_of_primitive_tests (a:=20) (by decide) (by decide) (by decide)
  rw [card83]
  intro p hp hd
  have expanded : p ∣ 2 * (41) := hd
  have possible : p = 2 ∨ p = 41 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 41))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q59262_N83

theorem reaches_Q59430_N283 : reachesAll 283 [193] = true := by
  apply reaches_of_primitive_tests (a:=193) (by decide) (by decide) (by decide)
  rw [card283]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (47)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 47 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 47))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q59430_N283

theorem reaches_Q59514_N109 : reachesAll 109 [11] = true := by
  apply reaches_of_primitive_tests (a:=11) (by decide) (by decide) (by decide)
  rw [card109]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (3 * (3)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q59514_N109

theorem reaches_Q59640_N71 : reachesAll 71 [47] = true := by
  apply reaches_of_primitive_tests (a:=47) (by decide) (by decide) (by decide)
  rw [card71]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (7)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q59640_N71

theorem reaches_Q59730_N181 : reachesAll 181 [160] = true := by
  apply reaches_of_primitive_tests (a:=160) (by decide) (by decide) (by decide)
  rw [card181]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (3 * (5)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q59730_N181

end FM06.OrderWitness
namespace FM06.Lower.C0.Chunk0After49169
open LLS.Check Ankeny.Checker FM06.Search
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q55986
def allowed : List Nat := [5, 13, 17, 19, 127, 233]
abbrev gs := gensFor 55986 239 55986
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 55986 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 55986 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 55986 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [19]]
theorem level42 : Covers 55986 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[5, 17], [127]]
theorem level1302 : Covers 55986 gs 1302 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=4) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1302 : List (List Nat) := [[5, 5, 5, 5, 5, 5], [5, 19, 233]]
theorem level55986 : Covers 55986 gs 55986 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=43) (rounds:=4) (words:=words1302)
    level1302 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 55986 239 = true := check_of_cover (by decide) level55986
end Q55986
namespace Q56028
def allowed : List Nat := [5, 11, 13, 17, 31, 101]
abbrev gs := gensFor 56028 239 56028
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 56028 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 56028 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 56028 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13], [5, 5]]
theorem level84 : Covers 56028 gs 84 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words84 : List (List Nat) := [[5, 17], [5, 101]]
theorem level1932 : Covers 56028 gs 1932 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=5) (words:=words84)
    level84 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1932 : List (List Nat) := [[11, 17, 31]]
theorem level56028 : Covers 56028 gs 56028 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=14) (words:=words1932)
    level1932 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 56028 239 = true := check_of_cover (by decide) level56028
end Q56028
namespace Q56070
def allowed : List Nat := [11, 13, 19, 37, 97, 181]
abbrev gs := gensFor 56070 239 56070
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 56070 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 56070 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 56070 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 56070 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[181], [19, 19]]
theorem level630 : Covers 56070 gs 630 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level56070 : Covers 56070 gs 56070 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=89) (words:=words630)
    level630 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q56070_N89
theorem fallback : checkGen 56070 239 = true := check_of_cover (by decide) level56070
end Q56070
namespace Q56100
def allowed : List Nat := [7, 13, 23, 29, 37, 41, 43, 73]
abbrev gs := gensFor 56100 239 56100
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 56100 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 56100 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 56100 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level300 : Covers 56100 gs 300 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=9) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words300 : List (List Nat) := [[7, 43], [37, 73]]
theorem level3300 : Covers 56100 gs 3300 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=1) (words:=words300)
    level300 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words3300 : List (List Nat) := [[7, 23, 41]]
theorem level56100 : Covers 56100 gs 56100 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words3300)
    level3300 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 56100 239 = true := check_of_cover (by decide) level56100
end Q56100
namespace Q56160
def allowed : List Nat := [7, 11, 17, 19, 23, 29, 31, 97, 107, 149, 223]
abbrev gs := gensFor 56160 239 56160
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 56160 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level32 : Covers 56160 gs 32 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=32) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words32 : List (List Nat) := [[97], [7, 23]]
theorem level864 : Covers 56160 gs 864 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=5) (words:=words32)
    level32 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words864 : List (List Nat) := [[31, 223]]
theorem level4320 : Covers 56160 gs 4320 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words864)
    level864 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4320 : List (List Nat) := [[29, 149], [17, 19, 107]]
theorem level56160 : Covers 56160 gs 56160 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words4320)
    level4320 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 56160 239 = true := check_of_cover (by decide) level56160
end Q56160
namespace Q56166
def allowed : List Nat := [5, 7, 31, 67]
abbrev gs := gensFor 56166 239 56166
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 56166 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 56166 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 56166 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level66 : Covers 56166 gs 66 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words66 : List (List Nat) := [[67]]
theorem level1518 : Covers 56166 gs 1518 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=11) (words:=words66)
    level66 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1518 : List (List Nat) := [[7, 7, 31]]
theorem level56166 : Covers 56166 gs 56166 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=37) (words:=words1518)
    level1518 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q56166_N37
theorem fallback : checkGen 56166 239 = true := check_of_cover (by decide) level56166
end Q56166
namespace Q56202
def allowed : List Nat := [5, 7, 11, 41, 67, 71, 103]
abbrev gs := gensFor 56202 239 56202
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 56202 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 56202 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 56202 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level102 : Covers 56202 gs 102 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words102 : List (List Nat) := [[103], [5, 41]]
theorem level1938 : Covers 56202 gs 1938 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words102)
    level102 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1938 : List (List Nat) := [[11, 67, 71]]
theorem level56202 : Covers 56202 gs 56202 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=14) (words:=words1938)
    level1938 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 56202 239 = true := check_of_cover (by decide) level56202
end Q56202
namespace Q56238
def allowed : List Nat := [5, 17, 19, 29, 43, 113]
abbrev gs := gensFor 56238 239 56238
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 56238 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 56238 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 56238 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[19]]
theorem level42 : Covers 56238 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[43], [5, 17]]
theorem level546 : Covers 56238 gs 546 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words546 : List (List Nat) := [[29, 113]]
theorem level56238 : Covers 56238 gs 56238 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=103) (words:=words546)
    level546 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q56238_N103
theorem fallback : checkGen 56238 239 = true := check_of_cover (by decide) level56238
end Q56238
namespace Q56280
def allowed : List Nat := [11, 13, 17, 23, 37, 59, 73]
abbrev gs := gensFor 56280 239 56280
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 56280 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level8 : Covers 56280 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 56280 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 56280 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[11, 11], [13, 37]]
theorem level840 : Covers 56280 gs 840 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words840 : List (List Nat) := [[13, 23, 59]]
theorem level56280 : Covers 56280 gs 56280 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=67) (words:=words840)
    level840 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q56280_N67
theorem fallback : checkGen 56280 239 = true := check_of_cover (by decide) level56280
end Q56280
namespace Q56364
def allowed : List Nat := [5, 13, 17, 19, 37]
abbrev gs := gensFor 56364 239 56364
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 56364 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 56364 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 56364 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13], [5, 5]]
theorem level84 : Covers 56364 gs 84 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words84 : List (List Nat) := [[5, 17]]
theorem level924 : Covers 56364 gs 924 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words84)
    level84 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words924 : List (List Nat) := [[5, 5, 37]]
theorem level56364 : Covers 56364 gs 56364 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=61) (words:=words924)
    level924 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q56364_N61
theorem fallback : checkGen 56364 239 = true := check_of_cover (by decide) level56364
end Q56364
namespace Q56406
def allowed : List Nat := [5, 11, 13, 19, 41, 43, 211]
abbrev gs := gensFor 56406 239 56406
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 56406 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 56406 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 56406 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [19]]
theorem level42 : Covers 56406 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[43], [211]]
theorem level714 : Covers 56406 gs 714 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=2) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words714 : List (List Nat) := [[11, 19, 41]]
theorem level56406 : Covers 56406 gs 56406 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=79) (words:=words714)
    level714 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q56406_N79
theorem fallback : checkGen 56406 239 = true := check_of_cover (by decide) level56406
end Q56406
namespace Q56430
def allowed : List Nat := [7, 13, 17, 23, 31, 47, 61, 109, 149, 163]
abbrev gs := gensFor 56430 239 56430
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 56430 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 56430 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [17]]
theorem level54 : Covers 56430 gs 54 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=3) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level270 : Covers 56430 gs 270 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words54)
    level54 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words270 : List (List Nat) := [[23, 47], [31, 61]]
theorem level2970 : Covers 56430 gs 2970 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words270)
    level270 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2970 : List (List Nat) := [[109, 109], [13, 23, 149]]
theorem level56430 : Covers 56430 gs 56430 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words2970)
    level2970 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 56430 239 = true := check_of_cover (by decide) level56430
end Q56430
namespace Q56490
def allowed : List Nat := [11, 13, 31, 61]
abbrev gs := gensFor 56490 239 56490
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 56490 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 56490 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 56490 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 56490 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 56490 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[31, 61]]
theorem level56490 : Covers 56490 gs 56490 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=269) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q56490_N269
theorem fallback : checkGen 56490 239 = true := check_of_cover (by decide) level56490
end Q56490
namespace Q56550
def allowed : List Nat := [7, 11, 19, 43, 47, 83, 151]
abbrev gs := gensFor 56550 239 56550
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 56550 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 56550 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 56550 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7], [19]]
theorem level150 : Covers 56550 gs 150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words150 : List (List Nat) := [[151], [7, 43]]
theorem level1950 : Covers 56550 gs 1950 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=1) (words:=words150)
    level150 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1950 : List (List Nat) := [[47, 83]]
theorem level56550 : Covers 56550 gs 56550 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=13) (words:=words1950)
    level1950 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 56550 239 = true := check_of_cover (by decide) level56550
end Q56550
namespace Q56580
def allowed : List Nat := [7, 13, 17, 61, 67, 103]
abbrev gs := gensFor 56580 239 56580
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 56580 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 56580 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 56580 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 56580 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level1380 : Covers 56580 gs 1380 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=11) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1380 : List (List Nat) := [[67, 103]]
theorem level56580 : Covers 56580 gs 56580 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=41) (words:=words1380)
    level1380 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q56580_N41
theorem fallback : checkGen 56580 239 = true := check_of_cover (by decide) level56580
end Q56580
namespace Q56610
def allowed : List Nat := [7, 11, 13, 19, 73, 107]
abbrev gs := gensFor 56610 239 56610
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 56610 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 56610 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level18 : Covers 56610 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [73]]
theorem level90 : Covers 56610 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[7, 13]]
theorem level1530 : Covers 56610 gs 1530 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1530 : List (List Nat) := [[11, 13, 107]]
theorem level56610 : Covers 56610 gs 56610 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=37) (words:=words1530)
    level1530 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q56610_N37
theorem fallback : checkGen 56610 239 = true := check_of_cover (by decide) level56610
end Q56610
namespace Q56658
def allowed : List Nat := [5, 13, 31, 43, 103, 127]
abbrev gs := gensFor 56658 239 56658
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 56658 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 56658 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 56658 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [5, 5]]
theorem level42 : Covers 56658 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[43], [127]]
theorem level798 : Covers 56658 gs 798 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=2) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words798 : List (List Nat) := [[31, 103]]
theorem level56658 : Covers 56658 gs 56658 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=71) (words:=words798)
    level798 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q56658_N71
theorem fallback : checkGen 56658 239 = true := check_of_cover (by decide) level56658
end Q56658
namespace Q56700
def allowed : List Nat := [11, 13, 17, 29, 41, 43, 47, 59, 109, 131, 137, 211]
abbrev gs := gensFor 56700 239 56700
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 56700 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 56700 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13, 17]]
theorem level324 : Covers 56700 gs 324 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=81) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q56700_N81
def words324 : List (List Nat) := [[11, 59], [47, 131], [43, 211]]
theorem level8100 : Covers 56700 gs 8100 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=2) (words:=words324)
    level324 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8100 : List (List Nat) := [[11, 43, 137], [29, 41, 109]]
theorem level56700 : Covers 56700 gs 56700 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words8100)
    level8100 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 56700 239 = true := check_of_cover (by decide) level56700
end Q56700
namespace Q56730
def allowed : List Nat := [7, 11, 13, 19, 71, 131]
abbrev gs := gensFor 56730 239 56730
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 56730 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 56730 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 56730 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 56730 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[7, 13], [11, 11]]
theorem level930 : Covers 56730 gs 930 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=4) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words930 : List (List Nat) := [[7, 7, 19], [71, 131]]
theorem level56730 : Covers 56730 gs 56730 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=61) (rounds:=4) (words:=words930)
    level930 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 56730 239 = true := check_of_cover (by decide) level56730
end Q56730
namespace Q56760
def allowed : List Nat := [7, 13, 17, 19, 37, 73, 139]
abbrev gs := gensFor 56760 239 56760
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 56760 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [13]]
theorem level8 : Covers 56760 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 56760 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[7, 7], [73]]
theorem level120 : Covers 56760 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[19, 19], [13, 37]]
theorem level1320 : Covers 56760 gs 1320 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=3) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1320 : List (List Nat) := [[19, 139]]
theorem level56760 : Covers 56760 gs 56760 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=43) (words:=words1320)
    level1320 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q56760_N43
theorem fallback : checkGen 56760 239 = true := check_of_cover (by decide) level56760
end Q56760
namespace Q56826
def allowed : List Nat := [5, 19, 73, 127]
abbrev gs := gensFor 56826 239 56826
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 56826 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 56826 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level18 : Covers 56826 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19]]
theorem level126 : Covers 56826 gs 126 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words126 : List (List Nat) := [[127]]
theorem level1386 : Covers 56826 gs 1386 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words126)
    level126 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1386 : List (List Nat) := [[19, 73]]
theorem level56826 : Covers 56826 gs 56826 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=41) (words:=words1386)
    level1386 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q56826_N41
theorem fallback : checkGen 56826 239 = true := check_of_cover (by decide) level56826
end Q56826
namespace Q56910
def allowed : List Nat := [11, 13, 31, 191]
abbrev gs := gensFor 56910 239 56910
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 56910 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 56910 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 56910 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 56910 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 56910 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[11, 191]]
theorem level56910 : Covers 56910 gs 56910 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=271) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q56910_N271
theorem fallback : checkGen 56910 239 = true := check_of_cover (by decide) level56910
end Q56910
namespace Q56940
def allowed : List Nat := [7, 11, 17, 37, 43, 61, 223]
abbrev gs := gensFor 56940 239 56940
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 56940 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 56940 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 56940 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 56940 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61], [11, 11], [7, 43]]
theorem level780 : Covers 56940 gs 780 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=1) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words780 : List (List Nat) := [[7, 223]]
theorem level56940 : Covers 56940 gs 56940 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=73) (words:=words780)
    level780 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q56940_N73
theorem fallback : checkGen 56940 239 = true := check_of_cover (by decide) level56940
end Q56940
namespace Q56994
def allowed : List Nat := [5, 13, 19, 43, 223]
abbrev gs := gensFor 56994 239 56994
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 56994 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 56994 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 56994 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [19]]
theorem level42 : Covers 56994 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[43]]
theorem level966 : Covers 56994 gs 966 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=10) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words966 : List (List Nat) := [[13, 223]]
theorem level56994 : Covers 56994 gs 56994 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=59) (words:=words966)
    level966 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q56994_N59
theorem fallback : checkGen 56994 239 = true := check_of_cover (by decide) level56994
end Q56994
namespace Q57000
def allowed : List Nat := [7, 11, 13, 17, 31, 67, 73]
abbrev gs := gensFor 57000 239 57000
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 57000 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level8 : Covers 57000 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 57000 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level3000 : Covers 57000 gs 3000 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=125) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q57000_N125
def words3000 : List (List Nat) := [[13, 31, 67]]
theorem level57000 : Covers 57000 gs 57000 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=9) (words:=words3000)
    level3000 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 57000 239 = true := check_of_cover (by decide) level57000
end Q57000
namespace Q57018
def allowed : List Nat := [5, 7, 23, 73, 79, 109, 173]
abbrev gs := gensFor 57018 239 57018
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 57018 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 57018 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 57018 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level78 : Covers 57018 gs 78 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words78 : List (List Nat) := [[79]]
theorem level1326 : Covers 57018 gs 1326 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=8) (words:=words78)
    level78 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1326 : List (List Nat) := [[23, 173], [73, 109]]
theorem level57018 : Covers 57018 gs 57018 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=43) (rounds:=2) (words:=words1326)
    level1326 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 57018 239 = true := check_of_cover (by decide) level57018
end Q57018
namespace Q57090
def allowed : List Nat := [7, 13, 17, 31, 61, 127]
abbrev gs := gensFor 57090 239 57090
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 57090 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 57090 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 57090 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 57090 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level330 : Covers 57090 gs 330 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words330 : List (List Nat) := [[13, 127]]
theorem level57090 : Covers 57090 gs 57090 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=173) (words:=words330)
    level330 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q57090_N173
theorem fallback : checkGen 57090 239 = true := check_of_cover (by decide) level57090
end Q57090
namespace Q57120
def allowed : List Nat := [11, 13, 37, 47, 67, 97]
abbrev gs := gensFor 57120 239 57120
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 57120 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level32 : Covers 57120 gs 32 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=32) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words32 : List (List Nat) := [[11, 67]]
theorem level96 : Covers 57120 gs 96 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words32)
    level32 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words96 : List (List Nat) := [[97]]
theorem level480 : Covers 57120 gs 480 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words96)
    level96 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words480 : List (List Nat) := [[13, 37]]
theorem level3360 : Covers 57120 gs 3360 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words480)
    level480 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words3360 : List (List Nat) := [[11, 13, 47]]
theorem level57120 : Covers 57120 gs 57120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words3360)
    level3360 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 57120 239 = true := check_of_cover (by decide) level57120
end Q57120
namespace Q57246
def allowed : List Nat := [5, 13, 19, 23, 43, 53]
abbrev gs := gensFor 57246 239 57246
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 57246 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 57246 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 57246 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [19]]
theorem level42 : Covers 57246 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[43]]
theorem level1218 : Covers 57246 gs 1218 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=14) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1218 : List (List Nat) := [[23, 53]]
theorem level57246 : Covers 57246 gs 57246 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=47) (words:=words1218)
    level1218 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q57246_N47
theorem fallback : checkGen 57246 239 = true := check_of_cover (by decide) level57246
end Q57246
namespace Q57270
def allowed : List Nat := [7, 11, 19, 31, 61, 109]
abbrev gs := gensFor 57270 239 57270
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 57270 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 57270 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 57270 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 57270 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level690 : Covers 57270 gs 690 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=4) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words690 : List (List Nat) := [[19, 109]]
theorem level57270 : Covers 57270 gs 57270 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=83) (words:=words690)
    level690 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q57270_N83
theorem fallback : checkGen 57270 239 = true := check_of_cover (by decide) level57270
end Q57270
namespace Q57288
def allowed : List Nat := [5, 13, 17, 19, 37, 43, 73, 101]
abbrev gs := gensFor 57288 240 57288
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 57288 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [19]]
theorem level8 : Covers 57288 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 57288 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[5, 5], [73]]
theorem level168 : Covers 57288 gs 168 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words168 : List (List Nat) := [[13, 13], [5, 101]]
theorem level1848 : Covers 57288 gs 1848 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words168)
    level168 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1848 : List (List Nat) := [[43, 43], [13, 37, 73]]
theorem level57288 : Covers 57288 gs 57288 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=3) (words:=words1848)
    level1848 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 57288 240 = true := check_of_cover (by decide) level57288
end Q57288
namespace Q57330
def allowed : List Nat := [11, 19, 37, 67, 97, 101, 131, 181]
abbrev gs := gensFor 57330 240 57330
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 57330 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 57330 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 57330 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 57330 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[181, 19, 19]]
theorem level4410 : Covers 57330 gs 4410 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=49) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q57330_N49
def words4410 : List (List Nat) := [[101, 131], [19, 67, 97]]
theorem level57330 : Covers 57330 gs 57330 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=3) (words:=words4410)
    level4410 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 57330 240 = true := check_of_cover (by decide) level57330
end Q57330
namespace Q57420
def allowed : List Nat := [7, 13, 17, 37, 89, 103, 181, 233]
abbrev gs := gensFor 57420 240 57420
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 57420 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 57420 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level36 : Covers 57420 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 57420 gs 180 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words180 : List (List Nat) := [[181], [7, 103]]
theorem level1980 : Covers 57420 gs 1980 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words180)
    level180 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1980 : List (List Nat) := [[17, 233], [89, 89]]
theorem level57420 : Covers 57420 gs 57420 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=2) (words:=words1980)
    level1980 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 57420 240 = true := check_of_cover (by decide) level57420
end Q57420
namespace Q57486
def allowed : List Nat := [5, 7, 17, 19, 53, 101, 103, 199]
abbrev gs := gensFor 57486 240 57486
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 57486 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 57486 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 57486 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level66 : Covers 57486 gs 66 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words66 : List (List Nat) := [[7, 19], [199], [5, 53]]
theorem level858 : Covers 57486 gs 858 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=1) (words:=words66)
    level66 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words858 : List (List Nat) := [[17, 101, 5, 5, 103]]
theorem level57486 : Covers 57486 gs 57486 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=67) (words:=words858)
    level858 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q57486_N67
theorem fallback : checkGen 57486 240 = true := check_of_cover (by decide) level57486
end Q57486
namespace Q57540
def allowed : List Nat := [11, 13, 17, 61, 191]
abbrev gs := gensFor 57540 240 57540
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 57540 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 57540 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 57540 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 57540 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 57540 gs 420 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words420 : List (List Nat) := [[11, 191]]
theorem level57540 : Covers 57540 gs 57540 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=137) (words:=words420)
    level420 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q57540_N137
theorem fallback : checkGen 57540 240 = true := check_of_cover (by decide) level57540
end Q57540
namespace Q57570
def allowed : List Nat := [7, 11, 17, 29, 31, 37, 61]
abbrev gs := gensFor 57570 240 57570
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 57570 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 57570 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 57570 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 57570 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level570 : Covers 57570 gs 570 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=2) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words570 : List (List Nat) := [[17, 29, 37]]
theorem level57570 : Covers 57570 gs 57570 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=101) (words:=words570)
    level570 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q57570_N101
theorem fallback : checkGen 57570 240 = true := check_of_cover (by decide) level57570
end Q57570
namespace Q57630
def allowed : List Nat := [7, 11, 31, 73]
abbrev gs := gensFor 57630 240 57630
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 57630 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 57630 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 57630 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 57630 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level510 : Covers 57630 gs 510 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=8) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words510 : List (List Nat) := [[7, 73]]
theorem level57630 : Covers 57630 gs 57630 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=113) (words:=words510)
    level510 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q57630_N113
theorem fallback : checkGen 57630 240 = true := check_of_cover (by decide) level57630
end Q57630
namespace Q57684
def allowed : List Nat := [5, 7, 13, 53, 61, 79, 127, 193]
abbrev gs := gensFor 57684 240 57684
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 57684 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 57684 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 57684 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level132 : Covers 57684 gs 132 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words132 : List (List Nat) := [[5, 53], [13, 61]]
theorem level2508 : Covers 57684 gs 2508 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=4) (words:=words132)
    level132 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2508 : List (List Nat) := [[13, 193], [79, 127]]
theorem level57684 : Covers 57684 gs 57684 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=4) (words:=words2508)
    level2508 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 57684 240 = true := check_of_cover (by decide) level57684
end Q57684
namespace Q57720
def allowed : List Nat := [7, 11, 17, 31, 73, 103, 151, 223]
abbrev gs := gensFor 57720 240 57720
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 57720 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level8 : Covers 57720 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 57720 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[7, 7], [73]]
theorem level120 : Covers 57720 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[11, 11], [7, 103]]
theorem level1560 : Covers 57720 gs 1560 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1560 : List (List Nat) := [[7, 223], [31, 151]]
theorem level57720 : Covers 57720 gs 57720 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=37) (rounds:=4) (words:=words1560)
    level1560 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 57720 240 = true := check_of_cover (by decide) level57720
end Q57720
namespace Q57750
def allowed : List Nat := [13, 17, 19, 59, 79, 89, 109]
abbrev gs := gensFor 57750 240 57750
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 57750 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 57750 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 57750 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level750 : Covers 57750 gs 750 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=125) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q57750_N125
def words750 : List (List Nat) := [[19, 79]]
theorem level5250 : Covers 57750 gs 5250 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words750)
    level750 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words5250 : List (List Nat) := [[59, 89], [17, 17, 109]]
theorem level57750 : Covers 57750 gs 57750 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words5250)
    level5250 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 57750 240 = true := check_of_cover (by decide) level57750
end Q57750
namespace Q57810
def allowed : List Nat := [7, 11, 19, 23, 31, 37, 61, 107, 151]
abbrev gs := gensFor 57810 240 57810
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 57810 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 57810 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 57810 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 57810 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61], [151]]
theorem level1230 : Covers 57810 gs 1230 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=41) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1230 : List (List Nat) := [[23, 107], [7, 19, 37]]
theorem level57810 : Covers 57810 gs 57810 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=47) (rounds:=5) (words:=words1230)
    level1230 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 57810 240 = true := check_of_cover (by decide) level57810
end Q57810
namespace Q57876
def allowed : List Nat := [5, 11, 17, 19, 23, 61]
abbrev gs := gensFor 57876 240 57876
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 57876 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 57876 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 57876 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[5, 5], [61]]
theorem level84 : Covers 57876 gs 84 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words84 : List (List Nat) := [[5, 17]]
theorem level1092 : Covers 57876 gs 1092 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words84)
    level84 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1092 : List (List Nat) := [[5, 19, 23]]
theorem level57876 : Covers 57876 gs 57876 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=53) (words:=words1092)
    level1092 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q57876_N53
theorem fallback : checkGen 57876 240 = true := check_of_cover (by decide) level57876
end Q57876
namespace Q57960
def allowed : List Nat := [11, 13, 17, 19, 41, 67, 71, 73, 97, 131]
abbrev gs := gensFor 57960 240 57960
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 57960 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level8 : Covers 57960 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17], [41]]
theorem level72 : Covers 57960 gs 72 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level360 : Covers 57960 gs 360 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words72)
    level72 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words360 : List (List Nat) := [[19, 19], [11, 131]]
theorem level2520 : Covers 57960 gs 2520 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words360)
    level360 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2520 : List (List Nat) := [[71, 71], [19, 67, 97]]
theorem level57960 : Covers 57960 gs 57960 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=3) (words:=words2520)
    level2520 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 57960 240 = true := check_of_cover (by decide) level57960
end Q57960
namespace Q58080
def allowed : List Nat := [7, 13, 23, 31, 37, 97]
abbrev gs := gensFor 58080 240 58080
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 58080 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [13]]
theorem level32 : Covers 58080 gs 32 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=32) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words32 : List (List Nat) := [[7, 23]]
theorem level96 : Covers 58080 gs 96 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words32)
    level32 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words96 : List (List Nat) := [[97]]
theorem level480 : Covers 58080 gs 480 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words96)
    level96 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words480 : List (List Nat) := [[13, 37, 31, 31, 31, 31]]
theorem level58080 : Covers 58080 gs 58080 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=121) (words:=words480)
    level480 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q58080_N121
theorem fallback : checkGen 58080 240 = true := check_of_cover (by decide) level58080
end Q58080
namespace Q58110
def allowed : List Nat := [7, 11, 17, 23, 31, 61]
abbrev gs := gensFor 58110 240 58110
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 58110 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 58110 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 58110 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 58110 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level390 : Covers 58110 gs 390 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words390 : List (List Nat) := [[17, 23]]
theorem level58110 : Covers 58110 gs 58110 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=149) (words:=words390)
    level390 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q58110_N149
theorem fallback : checkGen 58110 240 = true := check_of_cover (by decide) level58110
end Q58110
namespace Q58140
def allowed : List Nat := [7, 11, 13, 29, 37, 67, 79, 107, 181]
abbrev gs := gensFor 58140 240 58140
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 58140 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 58140 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13], [29]]
theorem level36 : Covers 58140 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 58140 gs 180 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words180 : List (List Nat) := [[181]]
theorem level3060 : Covers 58140 gs 3060 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=8) (words:=words180)
    level180 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words3060 : List (List Nat) := [[11, 13, 107], [37, 67, 79]]
theorem level58140 : Covers 58140 gs 58140 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words3060)
    level3060 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 58140 240 = true := check_of_cover (by decide) level58140
end Q58140
namespace Q58170
def allowed : List Nat := [11, 13, 31, 97]
abbrev gs := gensFor 58170 240 58170
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 58170 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 58170 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 58170 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 58170 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 58170 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[13, 97]]
theorem level58170 : Covers 58170 gs 58170 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=277) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q58170_N277
theorem fallback : checkGen 58170 240 = true := check_of_cover (by decide) level58170
end Q58170
namespace Q58212
def allowed : List Nat := [5, 13, 19, 67, 79, 109]
abbrev gs := gensFor 58212 240 58212
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 58212 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 58212 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level108 : Covers 58212 gs 108 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=8) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words108 : List (List Nat) := [[109], [5, 5, 13]]
theorem level5292 : Covers 58212 gs 5292 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=3) (words:=words108)
    level108 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words5292 : List (List Nat) := [[67, 79]]
theorem level58212 : Covers 58212 gs 58212 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words5292)
    level5292 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 58212 240 = true := check_of_cover (by decide) level58212
end Q58212
namespace Q58254
def allowed : List Nat := [5, 13, 37, 43, 127, 151]
abbrev gs := gensFor 58254 240 58254
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 58254 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 58254 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 58254 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [5, 5]]
theorem level42 : Covers 58254 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[43], [127]]
theorem level798 : Covers 58254 gs 798 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=2) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words798 : List (List Nat) := [[37, 151]]
theorem level58254 : Covers 58254 gs 58254 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=73) (words:=words798)
    level798 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q58254_N73
theorem fallback : checkGen 58254 240 = true := check_of_cover (by decide) level58254
end Q58254
namespace Q58290
def allowed : List Nat := [7, 11, 19, 31, 229]
abbrev gs := gensFor 58290 240 58290
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 58290 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 58290 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 58290 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 58290 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level870 : Covers 58290 gs 870 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=13) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words870 : List (List Nat) := [[19, 229]]
theorem level58290 : Covers 58290 gs 58290 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=67) (words:=words870)
    level870 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q58290_N67
theorem fallback : checkGen 58290 240 = true := check_of_cover (by decide) level58290
end Q58290
namespace Q58344
def allowed : List Nat := [5, 7, 23, 41, 53, 73, 131, 191]
abbrev gs := gensFor 58344 240 58344
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 58344 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [7]]
theorem level8 : Covers 58344 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level24 : Covers 58344 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[5, 5], [73]]
theorem level264 : Covers 58344 gs 264 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words264 : List (List Nat) := [[5, 53], [23, 23]]
theorem level3432 : Covers 58344 gs 3432 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words264)
    level264 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words3432 : List (List Nat) := [[131, 131], [5, 5, 23, 191]]
theorem level58344 : Covers 58344 gs 58344 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=4) (words:=words3432)
    level3432 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 58344 240 = true := check_of_cover (by decide) level58344
end Q58344
namespace Q58380
def allowed : List Nat := [11, 13, 17, 29, 61, 97]
abbrev gs := gensFor 58380 240 58380
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 58380 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 58380 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 58380 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 58380 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 58380 gs 420 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words420 : List (List Nat) := [[29, 29, 13, 97]]
theorem level58380 : Covers 58380 gs 58380 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=139) (words:=words420)
    level420 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q58380_N139
theorem fallback : checkGen 58380 240 = true := check_of_cover (by decide) level58380
end Q58380
namespace Q58410
def allowed : List Nat := [7, 13, 17, 19, 37, 103, 233]
abbrev gs := gensFor 58410 240 58410
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 58410 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 58410 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [17]]
theorem level18 : Covers 58410 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 58410 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[7, 13], [7, 103]]
theorem level990 : Covers 58410 gs 990 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words990 : List (List Nat) := [[17, 233]]
theorem level58410 : Covers 58410 gs 58410 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=59) (words:=words990)
    level990 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q58410_N59
theorem fallback : checkGen 58410 240 = true := check_of_cover (by decide) level58410
end Q58410
namespace Q58422
def allowed : List Nat := [5, 17, 19, 23, 43]
abbrev gs := gensFor 58422 240 58422
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 58422 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 58422 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 58422 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[19]]
theorem level42 : Covers 58422 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[43], [5, 17]]
theorem level546 : Covers 58422 gs 546 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words546 : List (List Nat) := [[5, 19, 23]]
theorem level58422 : Covers 58422 gs 58422 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=107) (words:=words546)
    level546 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q58422_N107
theorem fallback : checkGen 58422 240 = true := check_of_cover (by decide) level58422
end Q58422
namespace Q58500
def allowed : List Nat := [7, 17, 29, 37, 109]
abbrev gs := gensFor 58500 240 58500
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 58500 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 58500 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17], [29]]
theorem level36 : Covers 58500 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level4500 : Covers 58500 gs 4500 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=125) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q58500_N125
def words4500 : List (List Nat) := [[17, 17, 109]]
theorem level58500 : Covers 58500 gs 58500 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words4500)
    level4500 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 58500 240 = true := check_of_cover (by decide) level58500
end Q58500
namespace Q58548
def allowed : List Nat := [5, 11, 13, 23, 29, 37, 101, 193, 197]
abbrev gs := gensFor 58548 240 58548
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 58548 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 58548 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 58548 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13], [5, 5]]
theorem level84 : Covers 58548 gs 84 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words84 : List (List Nat) := [[13, 13], [11, 23], [5, 101]]
theorem level1428 : Covers 58548 gs 1428 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=2) (words:=words84)
    level84 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1428 : List (List Nat) := [[29, 197], [37, 193]]
theorem level58548 : Covers 58548 gs 58548 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=41) (rounds:=4) (words:=words1428)
    level1428 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 58548 240 = true := check_of_cover (by decide) level58548
end Q58548
namespace Q58590
def allowed : List Nat := [11, 19, 23, 47, 53, 101, 107, 109, 131, 163, 199]
abbrev gs := gensFor 58590 241 58590
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 58590 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 58590 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level54 : Covers 58590 gs 54 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=8) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level270 : Covers 58590 gs 270 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words54)
    level54 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words270 : List (List Nat) := [[23, 47]]
theorem level1890 : Covers 58590 gs 1890 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words270)
    level270 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1890 : List (List Nat) := [[19, 199], [53, 107], [101, 131]]
theorem level58590 : Covers 58590 gs 58590 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=3) (words:=words1890)
    level1890 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 58590 241 = true := check_of_cover (by decide) level58590
end Q58590
namespace Q58650
def allowed : List Nat := [7, 11, 13, 19, 43, 101, 103, 151]
abbrev gs := gensFor 58650 241 58650
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 58650 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 58650 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 58650 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7], [13]]
theorem level150 : Covers 58650 gs 150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words150 : List (List Nat) := [[151], [7, 43]]
theorem level2550 : Covers 58650 gs 2550 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=3) (words:=words150)
    level150 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2550 : List (List Nat) := [[101, 101], [19, 43, 103]]
theorem level58650 : Covers 58650 gs 58650 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=3) (words:=words2550)
    level2550 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 58650 241 = true := check_of_cover (by decide) level58650
end Q58650
namespace Q58674
def allowed : List Nat := [5, 13, 17, 19, 43, 47, 59]
abbrev gs := gensFor 58674 241 58674
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 58674 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 58674 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 58674 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [19]]
theorem level42 : Covers 58674 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[43], [5, 17]]
theorem level462 : Covers 58674 gs 462 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words462 : List (List Nat) := [[47, 59]]
theorem level58674 : Covers 58674 gs 58674 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=127) (words:=words462)
    level462 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q58674_N127
theorem fallback : checkGen 58674 241 = true := check_of_cover (by decide) level58674
end Q58674
namespace Q58710
def allowed : List Nat := [7, 11, 17, 29, 31, 37, 59, 61]
abbrev gs := gensFor 58710 241 58710
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 58710 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 58710 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 58710 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 58710 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level570 : Covers 58710 gs 570 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=2) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words570 : List (List Nat) := [[29, 59, 17, 29, 37]]
theorem level58710 : Covers 58710 gs 58710 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=103) (words:=words570)
    level570 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q58710_N103
theorem fallback : checkGen 58710 241 = true := check_of_cover (by decide) level58710
end Q58710
namespace Q58740
def allowed : List Nat := [7, 13, 17, 19, 61, 139]
abbrev gs := gensFor 58740 241 58740
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 58740 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 58740 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 58740 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 58740 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level660 : Covers 58740 gs 660 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words660 : List (List Nat) := [[19, 139]]
theorem level58740 : Covers 58740 gs 58740 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=89) (words:=words660)
    level660 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q58740_N89
theorem fallback : checkGen 58740 241 = true := check_of_cover (by decide) level58740
end Q58740
namespace Q58800
def allowed : List Nat := [11, 13, 17, 37, 41, 53, 97, 151]
abbrev gs := gensFor 58800 241 58800
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 58800 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level16 : Covers 58800 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 58800 gs 48 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words48 : List (List Nat) := [[97]]
theorem level1200 : Covers 58800 gs 1200 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=9) (words:=words48)
    level48 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1200 : List (List Nat) := [[151, 151], [37, 41, 53]]
theorem level58800 : Covers 58800 gs 58800 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=4) (words:=words1200)
    level1200 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 58800 241 = true := check_of_cover (by decide) level58800
end Q58800
namespace Q58830
def allowed : List Nat := [7, 11, 31, 61, 101]
abbrev gs := gensFor 58830 241 58830
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 58830 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 58830 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 58830 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 58830 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level1110 : Covers 58830 gs 1110 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=37) (rounds:=4) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1110 : List (List Nat) := [[11, 101]]
theorem level58830 : Covers 58830 gs 58830 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=53) (words:=words1110)
    level1110 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q58830_N53
theorem fallback : checkGen 58830 241 = true := check_of_cover (by decide) level58830
end Q58830
namespace Q58890
def allowed : List Nat := [7, 11, 17, 23, 31, 61]
abbrev gs := gensFor 58890 241 58890
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 58890 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 58890 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 58890 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 58890 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level390 : Covers 58890 gs 390 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words390 : List (List Nat) := [[17, 23]]
theorem level58890 : Covers 58890 gs 58890 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=151) (words:=words390)
    level390 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q58890_N151
theorem fallback : checkGen 58890 241 = true := check_of_cover (by decide) level58890
end Q58890
namespace Q58926
def allowed : List Nat := [5, 11, 13, 17, 19, 31, 43]
abbrev gs := gensFor 58926 241 58926
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 58926 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 58926 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 58926 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [19]]
theorem level42 : Covers 58926 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[43]]
theorem level966 : Covers 58926 gs 966 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=10) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words966 : List (List Nat) := [[11, 17, 31]]
theorem level58926 : Covers 58926 gs 58926 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=61) (words:=words966)
    level966 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q58926_N61
theorem fallback : checkGen 58926 241 = true := check_of_cover (by decide) level58926
end Q58926
namespace Q58938
def allowed : List Nat := [5, 7, 13, 29, 67, 173, 193]
abbrev gs := gensFor 58938 241 58938
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 58938 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 58938 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 58938 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level66 : Covers 58938 gs 66 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words66 : List (List Nat) := [[67]]
theorem level1254 : Covers 58938 gs 1254 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=8) (words:=words66)
    level66 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1254 : List (List Nat) := [[13, 193], [29, 173]]
theorem level58938 : Covers 58938 gs 58938 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=47) (rounds:=4) (words:=words1254)
    level1254 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 58938 241 = true := check_of_cover (by decide) level58938
end Q58938
namespace Q59010
def allowed : List Nat := [11, 13, 31, 61]
abbrev gs := gensFor 59010 241 59010
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 59010 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 59010 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 59010 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 59010 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 59010 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[31, 61]]
theorem level59010 : Covers 59010 gs 59010 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=281) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q59010_N281
theorem fallback : checkGen 59010 241 = true := check_of_cover (by decide) level59010
end Q59010
namespace Q59052
def allowed : List Nat := [5, 11, 13, 17, 31, 61, 103, 107, 113, 157]
abbrev gs := gensFor 59052 241 59052
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 59052 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 59052 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 59052 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13], [5, 5]]
theorem level84 : Covers 59052 gs 84 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words84 : List (List Nat) := [[5, 17], [11, 107]]
theorem level1596 : Covers 59052 gs 1596 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=4) (words:=words84)
    level84 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1596 : List (List Nat) := [[31, 103], [61, 157], [113, 113]]
theorem level59052 : Covers 59052 gs 59052 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=37) (rounds:=2) (words:=words1596)
    level1596 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 59052 241 = true := check_of_cover (by decide) level59052
end Q59052
namespace Q59070
def allowed : List Nat := [7, 13, 17, 31, 61, 127]
abbrev gs := gensFor 59070 241 59070
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 59070 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 59070 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 59070 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 59070 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level330 : Covers 59070 gs 330 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words330 : List (List Nat) := [[13, 127]]
theorem level59070 : Covers 59070 gs 59070 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=179) (words:=words330)
    level330 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q59070_N179
theorem fallback : checkGen 59070 241 = true := check_of_cover (by decide) level59070
end Q59070
namespace Q59136
def allowed : List Nat := [5, 17, 19, 23, 29, 41, 53, 61, 127, 167, 197]
abbrev gs := gensFor 59136 241 59136
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 59136 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [19]]
def gens1 : List Nat := words1.map fun w => w.prod % 256
theorem sweep1_1 : FM06.Chunk0.sweep 256 gens1 2 = 226156425137435392154116057684952065599680548725331993372132207198093320226 := by decide +kernel
theorem mask1_1 : FM06.Chunk0.closeN 256 gens1 1 2 = 226156425137435392154116057684952065599680548725331993372132207198093320226 := by
  exact sweep1_1
theorem sweep1_2 : FM06.Chunk0.sweep 256 gens1 226156425137435392154116057684952065599680548725331993372132207198093320226 = 1131665549206350695256478985832701353967843692793764332823467282453926387874 := by decide +kernel
theorem mask1_2 : FM06.Chunk0.closeN 256 gens1 2 2 = 1131665549206350695256478985832701353967843692793764332823467282453926387874 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_1, sweep1_2]
theorem sweep1_3 : FM06.Chunk0.sweep 256 gens1 1131665549206350695256478985832701353967843692793764332823467282453926387874 = 15609224214973099610033983540525670774839729786880687397517471298152313823914 := by decide +kernel
theorem mask1_3 : FM06.Chunk0.closeN 256 gens1 3 2 = 15609224214973099610033983540525670774839729786880687397517471298152313823914 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_2, sweep1_3]
theorem sweep1_4 : FM06.Chunk0.sweep 256 gens1 15609224214973099610033983540525670774839729786880687397517471298152313823914 = 77180532716847747976938636516879942424336180930846392997221839613112579959466 := by decide +kernel
theorem mask1_4 : FM06.Chunk0.closeN 256 gens1 4 2 = 77180532716847747976938636516879942424336180930846392997221839613112579959466 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_3, sweep1_4]
theorem sweep1_5 : FM06.Chunk0.sweep 256 gens1 77180532716847747976938636516879942424336180930846392997221839613112579959466 = 77180591381692569871026906617632537521403604009812131770910342289619908471466 := by decide +kernel
theorem mask1_5 : FM06.Chunk0.closeN 256 gens1 5 2 = 77180591381692569871026906617632537521403604009812131770910342289619908471466 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_4, sweep1_5]
theorem sweep1_6 : FM06.Chunk0.sweep 256 gens1 77180591381692569871026906617632537521403604009812131770910342289619908471466 = 77194726158210796949047323339125271902179989777093709359638389338608753093290 := by decide +kernel
theorem mask1_6 : FM06.Chunk0.closeN 256 gens1 6 2 = 77194726158210796949047323339125271902179989777093709359638389338608753093290 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_5, sweep1_6]
theorem level256 : Covers 59136 gs 256 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=256) (rounds:=6) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by change FM06.Chunk0.coversUnits 256 (FM06.Chunk0.closeN 256 gens1 6 2) = true; rw [mask1_6]; decide +kernel)
def words256 : List (List Nat) := [[5, 5, 41]]
theorem level768 : Covers 59136 gs 768 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words256)
    level256 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words768 : List (List Nat) := [[29, 53], [23, 167]]
theorem level5376 : Covers 59136 gs 5376 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words768)
    level768 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words5376 : List (List Nat) := [[127, 127], [17, 61, 197]]
theorem level59136 : Covers 59136 gs 59136 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words5376)
    level5376 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 59136 241 = true := check_of_cover (by decide) level59136
end Q59136
namespace Q59160
def allowed : List Nat := [7, 11, 13, 41, 73, 157, 241]
abbrev gs := gensFor 59160 241 59160
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 59160 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level8 : Covers 59160 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level24 : Covers 59160 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[7, 7], [73]]
theorem level120 : Covers 59160 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[11, 11], [241]]
theorem level2040 : Covers 59160 gs 2040 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=2) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2040 : List (List Nat) := [[13, 157]]
theorem level59160 : Covers 59160 gs 59160 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=14) (words:=words2040)
    level2040 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 59160 241 = true := check_of_cover (by decide) level59160
end Q59160
namespace Q59202
def allowed : List Nat := [5, 19, 29, 41, 61, 103, 199, 211]
abbrev gs := gensFor 59202 241 59202
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 59202 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 59202 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level18 : Covers 59202 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19]]
theorem level198 : Covers 59202 gs 198 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words198 : List (List Nat) := [[199], [29, 41]]
theorem level2574 : Covers 59202 gs 2574 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words198)
    level198 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2574 : List (List Nat) := [[5, 5, 103], [61, 211]]
theorem level59202 : Covers 59202 gs 59202 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=5) (words:=words2574)
    level2574 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 59202 241 = true := check_of_cover (by decide) level59202
end Q59202
namespace Q59220
def allowed : List Nat := [11, 13, 17, 19, 37, 97, 181]
abbrev gs := gensFor 59220 241 59220
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 59220 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 59220 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level36 : Covers 59220 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 59220 gs 180 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words180 : List (List Nat) := [[181], [19, 19]]
theorem level1260 : Covers 59220 gs 1260 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words180)
    level180 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1260 : List (List Nat) := [[13, 97]]
theorem level59220 : Covers 59220 gs 59220 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=47) (words:=words1260)
    level1260 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q59220_N47
theorem fallback : checkGen 59220 241 = true := check_of_cover (by decide) level59220
end Q59220
namespace Q59262
def allowed : List Nat := [5, 11, 13, 19, 41, 43, 211]
abbrev gs := gensFor 59262 241 59262
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 59262 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 59262 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 59262 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [19]]
theorem level42 : Covers 59262 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[43], [211]]
theorem level714 : Covers 59262 gs 714 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=2) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words714 : List (List Nat) := [[11, 19, 41]]
theorem level59262 : Covers 59262 gs 59262 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=83) (words:=words714)
    level714 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q59262_N83
theorem fallback : checkGen 59262 241 = true := check_of_cover (by decide) level59262
end Q59262
namespace Q59280
def allowed : List Nat := [7, 11, 17, 23, 37, 79, 97, 241]
abbrev gs := gensFor 59280 241 59280
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 59280 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level16 : Covers 59280 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 59280 gs 48 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words48 : List (List Nat) := [[7, 7], [97]]
theorem level240 : Covers 59280 gs 240 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words48)
    level48 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words240 : List (List Nat) := [[241]]
theorem level3120 : Covers 59280 gs 3120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words240)
    level240 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words3120 : List (List Nat) := [[79, 79], [11, 23, 37]]
theorem level59280 : Covers 59280 gs 59280 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words3120)
    level3120 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 59280 241 = true := check_of_cover (by decide) level59280
end Q59280
namespace Q59334
def allowed : List Nat := [5, 7, 19, 23, 67, 107]
abbrev gs := gensFor 59334 241 59334
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 59334 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 59334 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 59334 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level66 : Covers 59334 gs 66 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words66 : List (List Nat) := [[67], [7, 19]]
theorem level1914 : Covers 59334 gs 1914 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=4) (words:=words66)
    level66 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1914 : List (List Nat) := [[7, 23, 107]]
theorem level59334 : Covers 59334 gs 59334 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=15) (words:=words1914)
    level1914 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 59334 241 = true := check_of_cover (by decide) level59334
end Q59334
namespace Q59340
def allowed : List Nat := [7, 13, 17, 41, 61, 101, 181]
abbrev gs := gensFor 59340 241 59340
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 59340 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 59340 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 59340 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 59340 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level1380 : Covers 59340 gs 1380 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=11) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1380 : List (List Nat) := [[41, 101], [61, 181]]
theorem level59340 : Covers 59340 gs 59340 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=43) (rounds:=5) (words:=words1380)
    level1380 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 59340 241 = true := check_of_cover (by decide) level59340
end Q59340
namespace Q59400
def allowed : List Nat := [7, 13, 17, 31, 41, 67]
abbrev gs := gensFor 59400 241 59400
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 59400 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [13]]
theorem level8 : Covers 59400 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17], [41]]
theorem level216 : Covers 59400 gs 216 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=3) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words216 : List (List Nat) := [[7, 31]]
theorem level5400 : Covers 59400 gs 5400 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=9) (words:=words216)
    level216 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words5400 : List (List Nat) := [[13, 31, 67]]
theorem level59400 : Covers 59400 gs 59400 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words5400)
    level5400 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 59400 241 = true := check_of_cover (by decide) level59400
end Q59400
namespace Q59430
def allowed : List Nat := [11, 13, 31, 61]
abbrev gs := gensFor 59430 241 59430
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 59430 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 59430 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 59430 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 59430 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 59430 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[31, 61]]
theorem level59430 : Covers 59430 gs 59430 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=283) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q59430_N283
theorem fallback : checkGen 59430 241 = true := check_of_cover (by decide) level59430
end Q59430
namespace Q59466
def allowed : List Nat := [5, 7, 13, 19, 37, 47, 67, 191]
abbrev gs := gensFor 59466 241 59466
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 59466 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 59466 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 59466 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level66 : Covers 59466 gs 66 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words66 : List (List Nat) := [[67], [7, 19]]
theorem level1122 : Covers 59466 gs 1122 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=4) (words:=words66)
    level66 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1122 : List (List Nat) := [[7, 13, 37], [67, 67], [47, 191]]
theorem level59466 : Covers 59466 gs 59466 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=53) (rounds:=3) (words:=words1122)
    level1122 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 59466 241 = true := check_of_cover (by decide) level59466
end Q59466
namespace Q59514
def allowed : List Nat := [5, 17, 19, 43, 127]
abbrev gs := gensFor 59514 241 59514
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 59514 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 59514 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 59514 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[19]]
theorem level42 : Covers 59514 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[43], [5, 17]]
theorem level546 : Covers 59514 gs 546 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words546 : List (List Nat) := [[43, 127]]
theorem level59514 : Covers 59514 gs 59514 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=109) (words:=words546)
    level546 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q59514_N109
theorem fallback : checkGen 59514 241 = true := check_of_cover (by decide) level59514
end Q59514
namespace Q59598
def allowed : List Nat := [5, 19, 29, 73, 83, 127, 167, 239]
abbrev gs := gensFor 59598 241 59598
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 59598 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 59598 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level18 : Covers 59598 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19]]
theorem level126 : Covers 59598 gs 126 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words126 : List (List Nat) := [[127]]
theorem level1386 : Covers 59598 gs 1386 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words126)
    level126 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1386 : List (List Nat) := [[19, 73], [29, 239], [83, 167]]
theorem level59598 : Covers 59598 gs 59598 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=43) (rounds:=2) (words:=words1386)
    level1386 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 59598 241 = true := check_of_cover (by decide) level59598
end Q59598
namespace Q59640
def allowed : List Nat := [11, 13, 17, 47, 73, 241]
abbrev gs := gensFor 59640 241 59640
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 59640 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level8 : Covers 59640 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 59640 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 59640 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[11, 11], [241]]
theorem level840 : Covers 59640 gs 840 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words840 : List (List Nat) := [[11, 13, 47]]
theorem level59640 : Covers 59640 gs 59640 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=71) (words:=words840)
    level840 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q59640_N71
theorem fallback : checkGen 59640 241 = true := check_of_cover (by decide) level59640
end Q59640
namespace Q59670
def allowed : List Nat := [7, 11, 23, 47, 71, 109, 113, 163]
abbrev gs := gensFor 59670 241 59670
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 59670 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 59670 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level54 : Covers 59670 gs 54 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=3) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level270 : Covers 59670 gs 270 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words54)
    level54 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words270 : List (List Nat) := [[23, 47]]
theorem level3510 : Covers 59670 gs 3510 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words270)
    level270 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words3510 : List (List Nat) := [[7, 71, 113]]
theorem level59670 : Covers 59670 gs 59670 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=8) (words:=words3510)
    level3510 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 59670 241 = true := check_of_cover (by decide) level59670
end Q59670
namespace Q59730
def allowed : List Nat := [7, 17, 31, 61, 233]
abbrev gs := gensFor 59730 241 59730
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 59730 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 59730 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 59730 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 59730 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level330 : Covers 59730 gs 330 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words330 : List (List Nat) := [[17, 233]]
theorem level59730 : Covers 59730 gs 59730 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=181) (words:=words330)
    level330 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q59730_N181
theorem fallback : checkGen 59730 241 = true := check_of_cover (by decide) level59730
end Q59730
namespace Q59850
def allowed : List Nat := [11, 17, 23, 37, 41, 109, 137]
abbrev gs := gensFor 59850 241 59850
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 59850 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 59850 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 59850 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[37]]
theorem level450 : Covers 59850 gs 450 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=10) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words450 : List (List Nat) := [[11, 41]]
theorem level3150 : Covers 59850 gs 3150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words450)
    level450 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words3150 : List (List Nat) := [[23, 137], [17, 17, 109]]
theorem level59850 : Covers 59850 gs 59850 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=5) (words:=words3150)
    level3150 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 59850 241 = true := check_of_cover (by decide) level59850
end Q59850
namespace Q59892
def allowed : List Nat := [5, 11, 13, 17, 29, 59, 101, 131]
abbrev gs := gensFor 59892 241 59892
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 59892 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 59892 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 59892 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13], [5, 5]]
theorem level84 : Covers 59892 gs 84 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words84 : List (List Nat) := [[5, 17], [5, 101]]
theorem level1932 : Covers 59892 gs 1932 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=5) (words:=words84)
    level84 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1932 : List (List Nat) := [[59, 131], [5, 17, 29, 29]]
theorem level59892 : Covers 59892 gs 59892 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=6) (words:=words1932)
    level1932 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 59892 241 = true := check_of_cover (by decide) level59892
end Q59892
end FM06.Lower.C0.Chunk0After49169
