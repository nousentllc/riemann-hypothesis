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

private theorem card157 : Nat.card (ZMod 157)ˣ = 156 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (157 ^ (0 + 1)) = 156
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 157)]
  decide

private theorem card211 : Nat.card (ZMod 211)ˣ = 210 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (211 ^ (0 + 1)) = 210
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 211)]
  decide

private theorem card223 : Nat.card (ZMod 223)ˣ = 222 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (223 ^ (0 + 1)) = 222
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 223)]
  decide

private theorem card227 : Nat.card (ZMod 227)ˣ = 226 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (227 ^ (0 + 1)) = 226
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 227)]
  decide

private theorem card307 : Nat.card (ZMod 307)ˣ = 306 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (307 ^ (0 + 1)) = 306
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 307)]
  decide

private theorem card311 : Nat.card (ZMod 311)ˣ = 310 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (311 ^ (0 + 1)) = 310
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 311)]
  decide

private theorem card313 : Nat.card (ZMod 313)ˣ = 312 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (313 ^ (0 + 1)) = 312
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 313)]
  decide

private theorem card317 : Nat.card (ZMod 317)ˣ = 316 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (317 ^ (0 + 1)) = 316
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 317)]
  decide

theorem reaches_Q8814_N113 : reachesAll 113 [79] = true := by
  apply reaches_of_primitive_tests (a:=79) (by decide) (by decide) (by decide)
  rw [card113]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (2 * (7)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8814_N113

theorem reaches_Q8844_N67 : reachesAll 67 [7] = true := by
  apply reaches_of_primitive_tests (a:=7) (by decide) (by decide) (by decide)
  rw [card67]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (11)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8844_N67

theorem reaches_Q8850_N59 : reachesAll 59 [33] = true := by
  apply reaches_of_primitive_tests (a:=33) (by decide) (by decide) (by decide)
  rw [card59]
  intro p hp hd
  have expanded : p ∣ 2 * (29) := hd
  have possible : p = 2 ∨ p = 29 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 29))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q8850_N59

theorem reaches_Q8862_N211 : reachesAll 211 [85] = true := by
  apply reaches_of_primitive_tests (a:=85) (by decide) (by decide) (by decide)
  rw [card211]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (5 * (7))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8862_N211

theorem reaches_Q8880_N37 : reachesAll 37 [18] = true := by
  apply reaches_of_primitive_tests (a:=18) (by decide) (by decide) (by decide)
  rw [card37]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (3))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8880_N37

theorem reaches_Q8910_N81 : reachesAll 81 [38] = true := by
  apply reaches_of_primitive_tests (a:=38) (by decide) (by decide) (by decide)
  rw [card81]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (3))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8910_N81

theorem reaches_Q8940_N149 : reachesAll 149 [3] = true := by
  apply reaches_of_primitive_tests (a:=3) (by decide) (by decide) (by decide)
  rw [card149]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (37)) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 37 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 37))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8940_N149

theorem reaches_Q8946_N71 : reachesAll 71 [56] = true := by
  apply reaches_of_primitive_tests (a:=56) (by decide) (by decide) (by decide)
  rw [card71]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (7)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8946_N71

theorem reaches_Q8988_N107 : reachesAll 107 [77] = true := by
  apply reaches_of_primitive_tests (a:=77) (by decide) (by decide) (by decide)
  rw [card107]
  intro p hp hd
  have expanded : p ∣ 2 * (53) := hd
  have possible : p = 2 ∨ p = 53 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 53))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q8988_N107

theorem reaches_Q9000_N125 : reachesAll 125 [73] = true := by
  apply reaches_of_primitive_tests (a:=73) (by decide) (by decide) (by decide)
  rw [card125]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q9000_N125

theorem reaches_Q9006_N79 : reachesAll 79 [74] = true := by
  apply reaches_of_primitive_tests (a:=74) (by decide) (by decide) (by decide)
  rw [card79]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (13)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q9006_N79

theorem reaches_Q9030_N43 : reachesAll 43 [19] = true := by
  apply reaches_of_primitive_tests (a:=19) (by decide) (by decide) (by decide)
  rw [card43]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q9030_N43

theorem reaches_Q9042_N137 : reachesAll 137 [67] = true := by
  apply reaches_of_primitive_tests (a:=67) (by decide) (by decide) (by decide)
  rw [card137]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (17))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 17 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q9042_N137

theorem reaches_Q9060_N151 : reachesAll 151 [61] = true := by
  apply reaches_of_primitive_tests (a:=61) (by decide) (by decide) (by decide)
  rw [card151]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q9060_N151

theorem reaches_Q9072_N81 : reachesAll 81 [65] = true := by
  apply reaches_of_primitive_tests (a:=65) (by decide) (by decide) (by decide)
  rw [card81]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (3))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q9072_N81

theorem reaches_Q9078_N89 : reachesAll 89 [14] = true := by
  apply reaches_of_primitive_tests (a:=14) (by decide) (by decide) (by decide)
  rw [card89]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (11))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q9078_N89

theorem reaches_Q9090_N101 : reachesAll 101 [26] = true := by
  apply reaches_of_primitive_tests (a:=26) (by decide) (by decide) (by decide)
  rw [card101]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q9090_N101

theorem reaches_Q9102_N41 : reachesAll 41 [35] = true := by
  apply reaches_of_primitive_tests (a:=35) (by decide) (by decide) (by decide)
  rw [card41]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q9102_N41

theorem reaches_Q9150_N61 : reachesAll 61 [6] = true := by
  apply reaches_of_primitive_tests (a:=6) (by decide) (by decide) (by decide)
  rw [card61]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q9150_N61

theorem reaches_Q9156_N109 : reachesAll 109 [85] = true := by
  apply reaches_of_primitive_tests (a:=85) (by decide) (by decide) (by decide)
  rw [card109]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (3 * (3)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q9156_N109

theorem reaches_Q9174_N139 : reachesAll 139 [15] = true := by
  apply reaches_of_primitive_tests (a:=15) (by decide) (by decide) (by decide)
  rw [card139]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (23)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 23 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q9174_N139

theorem reaches_Q9198_N73 : reachesAll 73 [34] = true := by
  apply reaches_of_primitive_tests (a:=34) (by decide) (by decide) (by decide)
  rw [card73]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (3 * (3)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q9198_N73

theorem reaches_Q9204_N59 : reachesAll 59 [39] = true := by
  apply reaches_of_primitive_tests (a:=39) (by decide) (by decide) (by decide)
  rw [card59]
  intro p hp hd
  have expanded : p ∣ 2 * (29) := hd
  have possible : p = 2 ∨ p = 29 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 29))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q9204_N59

theorem reaches_Q9210_N307 : reachesAll 307 [31] = true := by
  apply reaches_of_primitive_tests (a:=31) (by decide) (by decide) (by decide)
  rw [card307]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (17))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 17 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q9210_N307

theorem reaches_Q9222_N53 : reachesAll 53 [8] = true := by
  apply reaches_of_primitive_tests (a:=8) (by decide) (by decide) (by decide)
  rw [card53]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (13)) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q9222_N53

theorem reaches_Q9246_N67 : reachesAll 67 [13] = true := by
  apply reaches_of_primitive_tests (a:=13) (by decide) (by decide) (by decide)
  rw [card67]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (11)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q9246_N67

theorem reaches_Q9270_N103 : reachesAll 103 [54] = true := by
  apply reaches_of_primitive_tests (a:=54) (by decide) (by decide) (by decide)
  rw [card103]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (17)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 17 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q9270_N103

theorem reaches_Q9306_N47 : reachesAll 47 [31] = true := by
  apply reaches_of_primitive_tests (a:=31) (by decide) (by decide) (by decide)
  rw [card47]
  intro p hp hd
  have expanded : p ∣ 2 * (23) := hd
  have possible : p = 2 ∨ p = 23 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q9306_N47

theorem reaches_Q9330_N311 : reachesAll 311 [31] = true := by
  apply reaches_of_primitive_tests (a:=31) (by decide) (by decide) (by decide)
  rw [card311]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (31)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 31 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 31))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q9330_N311

theorem reaches_Q9348_N41 : reachesAll 41 [29] = true := by
  apply reaches_of_primitive_tests (a:=29) (by decide) (by decide) (by decide)
  rw [card41]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q9348_N41

theorem reaches_Q9366_N223 : reachesAll 223 [85] = true := by
  apply reaches_of_primitive_tests (a:=85) (by decide) (by decide) (by decide)
  rw [card223]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (37)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 37 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 37))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q9366_N223

theorem reaches_Q9372_N71 : reachesAll 71 [62] = true := by
  apply reaches_of_primitive_tests (a:=62) (by decide) (by decide) (by decide)
  rw [card71]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (7)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q9372_N71

theorem reaches_Q9390_N313 : reachesAll 313 [31] = true := by
  apply reaches_of_primitive_tests (a:=31) (by decide) (by decide) (by decide)
  rw [card313]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (3 * (13)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q9390_N313

theorem reaches_Q9408_N49 : reachesAll 49 [10] = true := by
  apply reaches_of_primitive_tests (a:=10) (by decide) (by decide) (by decide)
  rw [card49]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q9408_N49

theorem reaches_Q9420_N157 : reachesAll 157 [61] = true := by
  apply reaches_of_primitive_tests (a:=61) (by decide) (by decide) (by decide)
  rw [card157]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (13))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q9420_N157

theorem reaches_Q9438_N121 : reachesAll 121 [7] = true := by
  apply reaches_of_primitive_tests (a:=7) (by decide) (by decide) (by decide)
  rw [card121]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (11)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q9438_N121

theorem reaches_Q9462_N83 : reachesAll 83 [32] = true := by
  apply reaches_of_primitive_tests (a:=32) (by decide) (by decide) (by decide)
  rw [card83]
  intro p hp hd
  have expanded : p ∣ 2 * (41) := hd
  have possible : p = 2 ∨ p = 41 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 41))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q9462_N83

theorem reaches_Q9480_N79 : reachesAll 79 [7] = true := by
  apply reaches_of_primitive_tests (a:=7) (by decide) (by decide) (by decide)
  rw [card79]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (13)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q9480_N79

theorem reaches_Q9492_N113 : reachesAll 113 [27] = true := by
  apply reaches_of_primitive_tests (a:=27) (by decide) (by decide) (by decide)
  rw [card113]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (2 * (7)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q9492_N113

theorem reaches_Q9510_N317 : reachesAll 317 [91] = true := by
  apply reaches_of_primitive_tests (a:=91) (by decide) (by decide) (by decide)
  rw [card317]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (79)) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 79 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 79))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q9510_N317

theorem reaches_Q9516_N61 : reachesAll 61 [35] = true := by
  apply reaches_of_primitive_tests (a:=35) (by decide) (by decide) (by decide)
  rw [card61]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q9516_N61

theorem reaches_Q9534_N227 : reachesAll 227 [127] = true := by
  apply reaches_of_primitive_tests (a:=127) (by decide) (by decide) (by decide)
  rw [card227]
  intro p hp hd
  have expanded : p ∣ 2 * (113) := hd
  have possible : p = 2 ∨ p = 113 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 113))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q9534_N227

theorem reaches_Q9540_N53 : reachesAll 53 [32] = true := by
  apply reaches_of_primitive_tests (a:=32) (by decide) (by decide) (by decide)
  rw [card53]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (13)) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q9540_N53

end FM06.OrderWitness
namespace FM06.Lower.C0.Chunk0After8195
open LLS.Check Ankeny.Checker FM06.Search
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q8814
def allowed : List Nat := [5, 7, 79]
abbrev gs := gensFor 8814 165 8814
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8814 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8814 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 8814 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level78 : Covers 8814 gs 78 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words78 : List (List Nat) := [[79]]
theorem level8814 : Covers 8814 gs 8814 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=113) (words:=words78)
    level78 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8814_N113
theorem fallback : checkGen 8814 165 = true := check_of_cover (by decide) level8814
end Q8814
namespace Q8820
def allowed : List Nat := [11, 13, 17, 19, 23, 37, 47, 53]
abbrev gs := gensFor 8820 165 8820
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8820 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 8820 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level36 : Covers 8820 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 8820 gs 180 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words180 : List (List Nat) := [[19, 19], [17, 53], [23, 47]]
theorem level8820 : Covers 8820 gs 8820 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=2) (words:=words180)
    level180 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 8820 165 = true := check_of_cover (by decide) level8820
end Q8820
namespace Q8844
def allowed : List Nat := [5, 7, 13, 19, 23]
abbrev gs := gensFor 8844 165 8844
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8844 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 8844 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 8844 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level132 : Covers 8844 gs 132 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words132 : List (List Nat) := [[7, 19, 23, 23]]
theorem level8844 : Covers 8844 gs 8844 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=67) (words:=words132)
    level132 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8844_N67
theorem fallback : checkGen 8844 165 = true := check_of_cover (by decide) level8844
end Q8844
namespace Q8850
def allowed : List Nat := [7, 11, 13, 151]
abbrev gs := gensFor 8850 165 8850
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8850 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8850 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 8850 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7], [13]]
theorem level150 : Covers 8850 gs 150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words150 : List (List Nat) := [[151]]
theorem level8850 : Covers 8850 gs 8850 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=59) (words:=words150)
    level150 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8850_N59
theorem fallback : checkGen 8850 165 = true := check_of_cover (by decide) level8850
end Q8850
namespace Q8862
def allowed : List Nat := [5, 13, 17, 19]
abbrev gs := gensFor 8862 165 8862
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8862 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8862 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 8862 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [19]]
theorem level42 : Covers 8862 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[5, 17]]
theorem level8862 : Covers 8862 gs 8862 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=211) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8862_N211
theorem fallback : checkGen 8862 165 = true := check_of_cover (by decide) level8862
end Q8862
namespace Q8874
def allowed : List Nat := [5, 7, 13, 19, 31, 37, 79]
abbrev gs := gensFor 8874 165 8874
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8874 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8874 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level18 : Covers 8874 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level306 : Covers 8874 gs 306 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=2) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words306 : List (List Nat) := [[5, 5, 7, 7], [31, 79], [7, 13, 37]]
theorem level8874 : Covers 8874 gs 8874 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=2) (words:=words306)
    level306 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 8874 165 = true := check_of_cover (by decide) level8874
end Q8874
namespace Q8880
def allowed : List Nat := [7, 11, 17, 97, 103]
abbrev gs := gensFor 8880 165 8880
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8880 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level16 : Covers 8880 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 8880 gs 48 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words48 : List (List Nat) := [[7, 7], [97]]
theorem level240 : Covers 8880 gs 240 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words48)
    level48 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words240 : List (List Nat) := [[7, 103]]
theorem level8880 : Covers 8880 gs 8880 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=37) (words:=words240)
    level240 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8880_N37
theorem fallback : checkGen 8880 165 = true := check_of_cover (by decide) level8880
end Q8880
namespace Q8892
def allowed : List Nat := [5, 7, 37, 67]
abbrev gs := gensFor 8892 165 8892
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8892 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 8892 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level36 : Covers 8892 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level468 : Covers 8892 gs 468 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words468 : List (List Nat) := [[7, 67]]
theorem level8892 : Covers 8892 gs 8892 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=8) (words:=words468)
    level468 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 8892 165 = true := check_of_cover (by decide) level8892
end Q8892
namespace Q8904
def allowed : List Nat := [5, 11, 13, 17, 19, 23, 73, 107]
abbrev gs := gensFor 8904 165 8904
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8904 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [11]]
theorem level8 : Covers 8904 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 8904 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[5, 5], [73]]
theorem level168 : Covers 8904 gs 168 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words168 : List (List Nat) := [[13, 13], [11, 107], [5, 19, 23]]
theorem level8904 : Covers 8904 gs 8904 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=53) (rounds:=2) (words:=words168)
    level168 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 8904 165 = true := check_of_cover (by decide) level8904
end Q8904
namespace Q8910
def allowed : List Nat := [7, 17, 53, 107, 163]
abbrev gs := gensFor 8910 165 8910
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8910 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8910 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7, 17]]
theorem level162 : Covers 8910 gs 162 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=81) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8910_N81
def words162 : List (List Nat) := [[163]]
theorem level810 : Covers 8910 gs 810 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words162)
    level162 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words810 : List (List Nat) := [[53, 107]]
theorem level8910 : Covers 8910 gs 8910 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words810)
    level810 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 8910 165 = true := check_of_cover (by decide) level8910
end Q8910
namespace Q8940
def allowed : List Nat := [7, 13, 17, 43]
abbrev gs := gensFor 8940 165 8940
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8940 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 8940 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 8940 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 8940 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[7, 43]]
theorem level8940 : Covers 8940 gs 8940 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=149) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8940_N149
theorem fallback : checkGen 8940 165 = true := check_of_cover (by decide) level8940
end Q8940
namespace Q8946
def allowed : List Nat := [5, 19, 127]
abbrev gs := gensFor 8946 165 8946
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8946 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8946 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level18 : Covers 8946 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19]]
theorem level126 : Covers 8946 gs 126 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words126 : List (List Nat) := [[127]]
theorem level8946 : Covers 8946 gs 8946 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=71) (words:=words126)
    level126 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8946_N71
theorem fallback : checkGen 8946 165 = true := check_of_cover (by decide) level8946
end Q8946
namespace Q8970
def allowed : List Nat := [7, 11, 31, 47, 61, 71, 83]
abbrev gs := gensFor 8970 165 8970
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8970 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8970 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 8970 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 8970 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level390 : Covers 8970 gs 390 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words390 : List (List Nat) := [[11, 71], [47, 83]]
theorem level8970 : Covers 8970 gs 8970 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=5) (words:=words390)
    level390 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 8970 165 = true := check_of_cover (by decide) level8970
end Q8970
namespace Q8976
def allowed : List Nat := [5, 7, 13, 23, 29, 151]
abbrev gs := gensFor 8976 165 8976
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8976 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [7]]
theorem level16 : Covers 8976 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[5, 13]]
theorem level48 : Covers 8976 gs 48 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words48 : List (List Nat) := [[7, 7], [5, 29]]
theorem level528 : Covers 8976 gs 528 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=1) (words:=words48)
    level48 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words528 : List (List Nat) := [[23, 23], [7, 151]]
theorem level8976 : Covers 8976 gs 8976 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=2) (words:=words528)
    level528 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 8976 165 = true := check_of_cover (by decide) level8976
end Q8976
namespace Q8988
def allowed : List Nat := [5, 11, 13, 101]
abbrev gs := gensFor 8988 165 8988
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8988 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 8988 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 8988 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13], [5, 5]]
theorem level84 : Covers 8988 gs 84 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words84 : List (List Nat) := [[5, 101]]
theorem level8988 : Covers 8988 gs 8988 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=107) (words:=words84)
    level84 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8988_N107
theorem fallback : checkGen 8988 165 = true := check_of_cover (by decide) level8988
end Q8988
namespace Q9000
def allowed : List Nat := [7, 11, 17, 41, 73]
abbrev gs := gensFor 9000 165 9000
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9000 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level8 : Covers 9000 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17], [41]]
theorem level72 : Covers 9000 gs 72 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level9000 : Covers 9000 gs 9000 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=125) (words:=words72)
    level72 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9000_N125
theorem fallback : checkGen 9000 165 = true := check_of_cover (by decide) level9000
end Q9000
namespace Q9006
def allowed : List Nat := [5, 7, 13, 23]
abbrev gs := gensFor 9006 165 9006
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9006 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 9006 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 9006 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7], [13]]
theorem level114 : Covers 9006 gs 114 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words114 : List (List Nat) := [[5, 23, 5, 23, 7, 7, 7]]
theorem level9006 : Covers 9006 gs 9006 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=79) (words:=words114)
    level114 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9006_N79
theorem fallback : checkGen 9006 165 = true := check_of_cover (by decide) level9006
end Q9006
namespace Q9030
def allowed : List Nat := [11, 13, 29, 31, 61]
abbrev gs := gensFor 9030 165 9030
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9030 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 9030 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 9030 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 9030 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 9030 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[29, 29, 31, 61]]
theorem level9030 : Covers 9030 gs 9030 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=43) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9030_N43
theorem fallback : checkGen 9030 165 = true := check_of_cover (by decide) level9030
end Q9030
namespace Q9042
def allowed : List Nat := [5, 7, 67]
abbrev gs := gensFor 9042 165 9042
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9042 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 9042 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 9042 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level66 : Covers 9042 gs 66 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words66 : List (List Nat) := [[67]]
theorem level9042 : Covers 9042 gs 9042 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=137) (words:=words66)
    level66 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9042_N137
theorem fallback : checkGen 9042 165 = true := check_of_cover (by decide) level9042
end Q9042
namespace Q9048
def allowed : List Nat := [5, 7, 17, 19, 23, 73]
abbrev gs := gensFor 9048 165 9048
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9048 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [7]]
theorem level8 : Covers 9048 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 9048 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[5, 5], [7, 7], [73]]
theorem level312 : Covers 9048 gs 312 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words312 : List (List Nat) := [[5, 5, 5, 5], [5, 19, 23]]
theorem level9048 : Covers 9048 gs 9048 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=3) (words:=words312)
    level312 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 9048 165 = true := check_of_cover (by decide) level9048
end Q9048
namespace Q9060
def allowed : List Nat := [7, 13, 17, 61]
abbrev gs := gensFor 9060 166 9060
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9060 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 9060 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 9060 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 9060 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level9060 : Covers 9060 gs 9060 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=151) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9060_N151
theorem fallback : checkGen 9060 166 = true := check_of_cover (by decide) level9060
end Q9060
namespace Q9072
def allowed : List Nat := [5, 11, 13, 17, 61]
abbrev gs := gensFor 9072 166 9072
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9072 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [11]]
theorem level16 : Covers 9072 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[5, 13]]
theorem level1296 : Covers 9072 gs 1296 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=81) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9072_N81
def words1296 : List (List Nat) := [[5, 17, 61]]
theorem level9072 : Covers 9072 gs 9072 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words1296)
    level1296 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 9072 166 = true := check_of_cover (by decide) level9072
end Q9072
namespace Q9078
def allowed : List Nat := [5, 7, 103]
abbrev gs := gensFor 9078 166 9078
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9078 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 9078 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 9078 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level102 : Covers 9078 gs 102 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words102 : List (List Nat) := [[103]]
theorem level9078 : Covers 9078 gs 9078 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=89) (words:=words102)
    level102 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9078_N89
theorem fallback : checkGen 9078 166 = true := check_of_cover (by decide) level9078
end Q9078
namespace Q9090
def allowed : List Nat := [7, 11, 13, 19, 37]
abbrev gs := gensFor 9090 166 9090
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9090 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 9090 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level18 : Covers 9090 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 9090 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[7, 13, 19, 19]]
theorem level9090 : Covers 9090 gs 9090 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=101) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9090_N101
theorem fallback : checkGen 9090 166 = true := check_of_cover (by decide) level9090
end Q9090
namespace Q9100
def allowed : List Nat := [3, 11, 17, 37, 43, 101, 151]
abbrev gs := gensFor 9100 166 9100
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9100 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[3]]
theorem level4 : Covers 9100 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[3, 3], [17]]
theorem level100 : Covers 9100 gs 100 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=4) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words100 : List (List Nat) := [[101]]
theorem level700 : Covers 9100 gs 700 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words100)
    level100 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words700 : List (List Nat) := [[3, 17, 151], [11, 37, 43]]
theorem level9100 : Covers 9100 gs 9100 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words700)
    level700 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 9100 166 = true := check_of_cover (by decide) level9100
end Q9100
namespace Q9102
def allowed : List Nat := [5, 7, 13, 89]
abbrev gs := gensFor 9102 166 9102
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9102 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 9102 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 9102 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7], [13]]
theorem level222 : Covers 9102 gs 222 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=37) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words222 : List (List Nat) := [[5, 89]]
theorem level9102 : Covers 9102 gs 9102 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=41) (words:=words222)
    level222 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9102_N41
theorem fallback : checkGen 9102 166 = true := check_of_cover (by decide) level9102
end Q9102
namespace Q9108
def allowed : List Nat := [5, 7, 13, 37, 61, 73]
abbrev gs := gensFor 9108 166 9108
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9108 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 9108 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level36 : Covers 9108 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37], [73]]
theorem level396 : Covers 9108 gs 396 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words396 : List (List Nat) := [[13, 61]]
theorem level9108 : Covers 9108 gs 9108 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=11) (words:=words396)
    level396 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 9108 166 = true := check_of_cover (by decide) level9108
end Q9108
namespace Q9114
def allowed : List Nat := [5, 11, 13, 19, 29, 59, 71, 107]
abbrev gs := gensFor 9114 166 9114
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9114 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 9114 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 9114 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [19]]
theorem level294 : Covers 9114 gs 294 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=4) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words294 : List (List Nat) := [[5, 59], [11, 107], [29, 71]]
theorem level9114 : Covers 9114 gs 9114 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=2) (words:=words294)
    level294 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 9114 166 = true := check_of_cover (by decide) level9114
end Q9114
namespace Q9120
def allowed : List Nat := [7, 11, 13, 17, 23, 37, 97, 113]
abbrev gs := gensFor 9120 166 9120
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9120 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level32 : Covers 9120 gs 32 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=32) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words32 : List (List Nat) := [[7, 23]]
theorem level96 : Covers 9120 gs 96 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words32)
    level32 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words96 : List (List Nat) := [[97]]
theorem level480 : Covers 9120 gs 480 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words96)
    level96 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words480 : List (List Nat) := [[13, 37], [17, 113]]
theorem level9120 : Covers 9120 gs 9120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=2) (words:=words480)
    level480 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 9120 166 = true := check_of_cover (by decide) level9120
end Q9120
namespace Q9150
def allowed : List Nat := [7, 11, 13, 43, 151]
abbrev gs := gensFor 9150 166 9150
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9150 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 9150 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 9150 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7], [13]]
theorem level150 : Covers 9150 gs 150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words150 : List (List Nat) := [[151, 7, 43]]
theorem level9150 : Covers 9150 gs 9150 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=61) (words:=words150)
    level150 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9150_N61
theorem fallback : checkGen 9150 166 = true := check_of_cover (by decide) level9150
end Q9150
namespace Q9156
def allowed : List Nat := [5, 11, 13, 17]
abbrev gs := gensFor 9156 166 9156
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9156 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 9156 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 9156 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13], [5, 5]]
theorem level84 : Covers 9156 gs 84 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words84 : List (List Nat) := [[5, 17]]
theorem level9156 : Covers 9156 gs 9156 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=109) (words:=words84)
    level84 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9156_N109
theorem fallback : checkGen 9156 166 = true := check_of_cover (by decide) level9156
end Q9156
namespace Q9174
def allowed : List Nat := [5, 7, 19, 67]
abbrev gs := gensFor 9174 166 9174
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9174 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 9174 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 9174 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level66 : Covers 9174 gs 66 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words66 : List (List Nat) := [[67, 7, 19]]
theorem level9174 : Covers 9174 gs 9174 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=139) (words:=words66)
    level66 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9174_N139
theorem fallback : checkGen 9174 166 = true := check_of_cover (by decide) level9174
end Q9174
namespace Q9180
def allowed : List Nat := [7, 13, 23, 29, 31, 47, 109]
abbrev gs := gensFor 9180 166 9180
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9180 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 9180 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13], [29]]
theorem level108 : Covers 9180 gs 108 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=2) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words108 : List (List Nat) := [[109], [7, 31]]
theorem level540 : Covers 9180 gs 540 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words108)
    level108 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words540 : List (List Nat) := [[23, 47]]
theorem level9180 : Covers 9180 gs 9180 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=8) (words:=words540)
    level540 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 9180 166 = true := check_of_cover (by decide) level9180
end Q9180
namespace Q9198
def allowed : List Nat := [5, 11, 19, 23]
abbrev gs := gensFor 9198 166 9198
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9198 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 9198 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level18 : Covers 9198 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19]]
theorem level126 : Covers 9198 gs 126 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words126 : List (List Nat) := [[11, 23]]
theorem level9198 : Covers 9198 gs 9198 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=73) (words:=words126)
    level126 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9198_N73
theorem fallback : checkGen 9198 166 = true := check_of_cover (by decide) level9198
end Q9198
namespace Q9204
def allowed : List Nat := [5, 7, 37, 157]
abbrev gs := gensFor 9204 166 9204
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9204 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 9204 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 9204 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[5, 5], [37]]
theorem level156 : Covers 9204 gs 156 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=3) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words156 : List (List Nat) := [[157]]
theorem level9204 : Covers 9204 gs 9204 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=59) (words:=words156)
    level156 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9204_N59
theorem fallback : checkGen 9204 166 = true := check_of_cover (by decide) level9204
end Q9204
namespace Q9210
def allowed : List Nat := [7, 11, 31]
abbrev gs := gensFor 9210 166 9210
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9210 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 9210 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 9210 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 9210 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level9210 : Covers 9210 gs 9210 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=307) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9210_N307
theorem fallback : checkGen 9210 166 = true := check_of_cover (by decide) level9210
end Q9210
namespace Q9222
def allowed : List Nat := [5, 7, 13, 17, 19, 41]
abbrev gs := gensFor 9222 166 9222
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9222 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 9222 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 9222 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7], [13], [19]]
theorem level174 : Covers 9222 gs 174 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words174 : List (List Nat) := [[17, 41]]
theorem level9222 : Covers 9222 gs 9222 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=53) (words:=words174)
    level174 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9222_N53
theorem fallback : checkGen 9222 166 = true := check_of_cover (by decide) level9222
end Q9222
namespace Q9240
def allowed : List Nat := [13, 17, 19, 23, 29, 37, 59, 73]
abbrev gs := gensFor 9240 166 9240
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9240 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level8 : Covers 9240 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 9240 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 9240 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[19, 19], [13, 37]]
theorem level840 : Covers 9240 gs 840 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words840 : List (List Nat) := [[29, 29], [13, 23, 59]]
theorem level9240 : Covers 9240 gs 9240 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words840)
    level840 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 9240 166 = true := check_of_cover (by decide) level9240
end Q9240
namespace Q9246
def allowed : List Nat := [5, 7, 83]
abbrev gs := gensFor 9246 166 9246
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9246 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 9246 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 9246 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level138 : Covers 9246 gs 138 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=11) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words138 : List (List Nat) := [[5, 83]]
theorem level9246 : Covers 9246 gs 9246 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=67) (words:=words138)
    level138 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9246_N67
theorem fallback : checkGen 9246 166 = true := check_of_cover (by decide) level9246
end Q9246
namespace Q9270
def allowed : List Nat := [7, 11, 13, 19, 37, 41]
abbrev gs := gensFor 9270 166 9270
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9270 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 9270 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level18 : Covers 9270 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 9270 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[7, 13, 7, 13, 11, 41]]
theorem level9270 : Covers 9270 gs 9270 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=103) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9270_N103
theorem fallback : checkGen 9270 166 = true := check_of_cover (by decide) level9270
end Q9270
namespace Q9282
def allowed : List Nat := [5, 11, 19, 23, 43, 149]
abbrev gs := gensFor 9282 166 9282
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9282 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 9282 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 9282 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[19]]
theorem level42 : Covers 9282 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[43], [11, 23]]
theorem level546 : Covers 9282 gs 546 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words546 : List (List Nat) := [[11, 149]]
theorem level9282 : Covers 9282 gs 9282 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words546)
    level546 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 9282 166 = true := check_of_cover (by decide) level9282
end Q9282
namespace Q9300
def allowed : List Nat := [7, 13, 17, 43]
abbrev gs := gensFor 9300 166 9300
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9300 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 9300 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 9300 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level300 : Covers 9300 gs 300 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=9) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words300 : List (List Nat) := [[7, 43]]
theorem level9300 : Covers 9300 gs 9300 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=15) (words:=words300)
    level300 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 9300 166 = true := check_of_cover (by decide) level9300
end Q9300
namespace Q9306
def allowed : List Nat := [5, 7, 17, 19]
abbrev gs := gensFor 9306 166 9306
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9306 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 9306 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level18 : Covers 9306 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19]]
theorem level198 : Covers 9306 gs 198 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words198 : List (List Nat) := [[5, 7, 17]]
theorem level9306 : Covers 9306 gs 9306 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=47) (words:=words198)
    level198 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9306_N47
theorem fallback : checkGen 9306 166 = true := check_of_cover (by decide) level9306
end Q9306
namespace Q9310
def allowed : List Nat := [3, 11, 31, 37, 53, 109]
abbrev gs := gensFor 9310 167 9310
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9310 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 9310 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[3]]
theorem level10 : Covers 9310 gs 10 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words10 : List (List Nat) := [[11], [31]]
theorem level490 : Covers 9310 gs 490 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=3) (words:=words10)
    level10 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words490 : List (List Nat) := [[3, 3, 109], [37, 53]]
theorem level9310 : Covers 9310 gs 9310 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=2) (words:=words490)
    level490 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 9310 167 = true := check_of_cover (by decide) level9310
end Q9310
namespace Q9324
def allowed : List Nat := [5, 11, 23, 73, 101]
abbrev gs := gensFor 9324 167 9324
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9324 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 9324 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level36 : Covers 9324 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[73]]
theorem level252 : Covers 9324 gs 252 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words252 : List (List Nat) := [[11, 23], [5, 101]]
theorem level9324 : Covers 9324 gs 9324 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=37) (rounds:=4) (words:=words252)
    level252 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 9324 167 = true := check_of_cover (by decide) level9324
end Q9324
namespace Q9330
def allowed : List Nat := [7, 11, 31]
abbrev gs := gensFor 9330 167 9330
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9330 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 9330 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 9330 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 9330 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level9330 : Covers 9330 gs 9330 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=311) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9330_N311
theorem fallback : checkGen 9330 167 = true := check_of_cover (by decide) level9330
end Q9330
namespace Q9348
def allowed : List Nat := [5, 7, 13, 137]
abbrev gs := gensFor 9348 167 9348
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9348 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 9348 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 9348 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level228 : Covers 9348 gs 228 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=8) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words228 : List (List Nat) := [[5, 137]]
theorem level9348 : Covers 9348 gs 9348 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=41) (words:=words228)
    level228 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9348_N41
theorem fallback : checkGen 9348 167 = true := check_of_cover (by decide) level9348
end Q9348
namespace Q9360
def allowed : List Nat := [7, 11, 17, 23, 103]
abbrev gs := gensFor 9360 167 9360
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9360 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level16 : Covers 9360 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17], [7, 7]]
theorem level144 : Covers 9360 gs 144 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words144 : List (List Nat) := [[17, 17], [7, 17, 23]]
theorem level720 : Covers 9360 gs 720 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words144)
    level144 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words720 : List (List Nat) := [[7, 103]]
theorem level9360 : Covers 9360 gs 9360 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=6) (words:=words720)
    level720 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 9360 167 = true := check_of_cover (by decide) level9360
end Q9360
namespace Q9366
def allowed : List Nat := [5, 13, 17, 19]
abbrev gs := gensFor 9366 167 9366
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9366 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 9366 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 9366 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [19]]
theorem level42 : Covers 9366 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[5, 17]]
theorem level9366 : Covers 9366 gs 9366 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=223) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9366_N223
theorem fallback : checkGen 9366 167 = true := check_of_cover (by decide) level9366
end Q9366
namespace Q9372
def allowed : List Nat := [5, 7, 13, 19]
abbrev gs := gensFor 9372 167 9372
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9372 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 9372 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 9372 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level132 : Covers 9372 gs 132 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words132 : List (List Nat) := [[7, 19]]
theorem level9372 : Covers 9372 gs 9372 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=71) (words:=words132)
    level132 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9372_N71
theorem fallback : checkGen 9372 167 = true := check_of_cover (by decide) level9372
end Q9372
namespace Q9384
def allowed : List Nat := [5, 7, 13, 19, 41, 43, 73, 157]
abbrev gs := gensFor 9384 167 9384
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9384 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [7]]
theorem level8 : Covers 9384 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level24 : Covers 9384 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[5, 5], [73]]
theorem level408 : Covers 9384 gs 408 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=4) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words408 : List (List Nat) := [[19, 43], [13, 157]]
theorem level9384 : Covers 9384 gs 9384 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=3) (words:=words408)
    level408 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 9384 167 = true := check_of_cover (by decide) level9384
end Q9384
namespace Q9390
def allowed : List Nat := [7, 11, 31]
abbrev gs := gensFor 9390 167 9390
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9390 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 9390 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 9390 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 9390 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level9390 : Covers 9390 gs 9390 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=313) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9390_N313
theorem fallback : checkGen 9390 167 = true := check_of_cover (by decide) level9390
end Q9390
namespace Q9408
def allowed : List Nat := [5, 11, 13, 17, 113]
abbrev gs := gensFor 9408 167 9408
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9408 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [11]]
theorem level64 : Covers 9408 gs 64 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=64) (rounds:=3) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words64 : List (List Nat) := [[5, 13]]
theorem level192 : Covers 9408 gs 192 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words64)
    level64 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words192 : List (List Nat) := [[17, 113]]
theorem level9408 : Covers 9408 gs 9408 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=49) (words:=words192)
    level192 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9408_N49
theorem fallback : checkGen 9408 167 = true := check_of_cover (by decide) level9408
end Q9408
namespace Q9420
def allowed : List Nat := [7, 13, 17, 61]
abbrev gs := gensFor 9420 167 9420
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9420 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 9420 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 9420 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 9420 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level9420 : Covers 9420 gs 9420 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=157) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9420_N157
theorem fallback : checkGen 9420 167 = true := check_of_cover (by decide) level9420
end Q9420
namespace Q9438
def allowed : List Nat := [5, 7, 83]
abbrev gs := gensFor 9438 167 9438
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9438 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 9438 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 9438 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level726 : Covers 9438 gs 726 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=121) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9438_N121
def words726 : List (List Nat) := [[5, 7, 83]]
theorem level9438 : Covers 9438 gs 9438 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=6) (words:=words726)
    level726 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 9438 167 = true := check_of_cover (by decide) level9438
end Q9438
namespace Q9450
def allowed : List Nat := [11, 37, 43, 73, 109, 157, 163]
abbrev gs := gensFor 9450 167 9450
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9450 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 9450 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level54 : Covers 9450 gs 54 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=8) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level1350 : Covers 9450 gs 1350 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=2) (words:=words54)
    level54 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1350 : List (List Nat) := [[37, 73], [43, 157]]
theorem level9450 : Covers 9450 gs 9450 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words1350)
    level1350 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 9450 167 = true := check_of_cover (by decide) level9450
end Q9450
namespace Q9462
def allowed : List Nat := [5, 7, 13, 23]
abbrev gs := gensFor 9462 167 9462
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9462 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 9462 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 9462 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7], [13]]
theorem level114 : Covers 9462 gs 114 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words114 : List (List Nat) := [[5, 23]]
theorem level9462 : Covers 9462 gs 9462 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=83) (words:=words114)
    level114 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9462_N83
theorem fallback : checkGen 9462 167 = true := check_of_cover (by decide) level9462
end Q9462
namespace Q9480
def allowed : List Nat := [7, 11, 13, 17, 37, 73]
abbrev gs := gensFor 9480 167 9480
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9480 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level8 : Covers 9480 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 9480 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[7, 7], [73]]
theorem level120 : Covers 9480 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[13, 37]]
theorem level9480 : Covers 9480 gs 9480 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=79) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9480_N79
theorem fallback : checkGen 9480 167 = true := check_of_cover (by decide) level9480
end Q9480
namespace Q9486
def allowed : List Nat := [5, 7, 13, 19, 29, 37]
abbrev gs := gensFor 9486 167 9486
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9486 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 9486 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level18 : Covers 9486 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level306 : Covers 9486 gs 306 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=2) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words306 : List (List Nat) := [[5, 5, 7, 7], [5, 19, 29], [7, 13, 37]]
theorem level9486 : Covers 9486 gs 9486 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=2) (words:=words306)
    level306 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 9486 167 = true := check_of_cover (by decide) level9486
end Q9486
namespace Q9492
def allowed : List Nat := [5, 11, 13, 23]
abbrev gs := gensFor 9492 167 9492
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9492 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 9492 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 9492 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13], [5, 5]]
theorem level84 : Covers 9492 gs 84 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words84 : List (List Nat) := [[11, 23]]
theorem level9492 : Covers 9492 gs 9492 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=113) (words:=words84)
    level84 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9492_N113
theorem fallback : checkGen 9492 167 = true := check_of_cover (by decide) level9492
end Q9492
namespace Q9510
def allowed : List Nat := [7, 11, 13]
abbrev gs := gensFor 9510 167 9510
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9510 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 9510 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 9510 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 9510 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[7, 13]]
theorem level9510 : Covers 9510 gs 9510 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=317) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9510_N317
theorem fallback : checkGen 9510 167 = true := check_of_cover (by decide) level9510
end Q9510
namespace Q9516
def allowed : List Nat := [5, 7, 37, 157]
abbrev gs := gensFor 9516 167 9516
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9516 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 9516 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 9516 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[5, 5], [37]]
theorem level156 : Covers 9516 gs 156 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=3) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words156 : List (List Nat) := [[157]]
theorem level9516 : Covers 9516 gs 9516 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=61) (words:=words156)
    level156 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9516_N61
theorem fallback : checkGen 9516 167 = true := check_of_cover (by decide) level9516
end Q9516
namespace Q9520
def allowed : List Nat := [3, 11, 13, 19, 41, 59, 83, 107]
abbrev gs := gensFor 9520 167 9520
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9520 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[3], [13]]
theorem level16 : Covers 9520 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[3, 11]]
theorem level80 : Covers 9520 gs 80 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words80 : List (List Nat) := [[3, 3, 3, 3], [3, 107]]
theorem level560 : Covers 9520 gs 560 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words80)
    level80 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words560 : List (List Nat) := [[19, 59], [41, 41], [3, 3, 3, 83]]
theorem level9520 : Covers 9520 gs 9520 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=2) (words:=words560)
    level560 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 9520 167 = true := check_of_cover (by decide) level9520
end Q9520
namespace Q9534
def allowed : List Nat := [5, 13, 19, 127]
abbrev gs := gensFor 9534 167 9534
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9534 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 9534 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 9534 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [19]]
theorem level42 : Covers 9534 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[127]]
theorem level9534 : Covers 9534 gs 9534 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=227) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9534_N227
theorem fallback : checkGen 9534 167 = true := check_of_cover (by decide) level9534
end Q9534
namespace Q9540
def allowed : List Nat := [7, 13, 17, 37, 103]
abbrev gs := gensFor 9540 167 9540
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9540 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 9540 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level36 : Covers 9540 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 9540 gs 180 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words180 : List (List Nat) := [[7, 103]]
theorem level9540 : Covers 9540 gs 9540 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=53) (words:=words180)
    level180 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q9540_N53
theorem fallback : checkGen 9540 167 = true := check_of_cover (by decide) level9540
end Q9540
namespace Q9546
def allowed : List Nat := [5, 7, 13, 23, 29, 89]
abbrev gs := gensFor 9546 167 9546
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 9546 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 9546 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 9546 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7], [13]]
theorem level222 : Covers 9546 gs 222 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=37) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words222 : List (List Nat) := [[5, 89], [23, 29]]
theorem level9546 : Covers 9546 gs 9546 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=43) (rounds:=4) (words:=words222)
    level222 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 9546 167 = true := check_of_cover (by decide) level9546
end Q9546
end FM06.Lower.C0.Chunk0After8195
