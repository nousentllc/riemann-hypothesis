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

private theorem card53 : Nat.card (ZMod 53)ˣ = 52 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (53 ^ (0 + 1)) = 52
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 53)]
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

private theorem card197 : Nat.card (ZMod 197)ˣ = 196 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (197 ^ (0 + 1)) = 196
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 197)]
  decide

private theorem card199 : Nat.card (ZMod 199)ˣ = 198 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (199 ^ (0 + 1)) = 198
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 199)]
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

private theorem card289 : Nat.card (ZMod 289)ˣ = 272 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (17 ^ (1 + 1)) = 272
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 17)]
  decide

private theorem card293 : Nat.card (ZMod 293)ˣ = 292 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (293 ^ (0 + 1)) = 292
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 293)]
  decide

private theorem card343 : Nat.card (ZMod 343)ˣ = 294 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (7 ^ (2 + 1)) = 294
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 7)]
  decide

theorem reaches_Q8220_N137 : reachesAll 137 [27] = true := by
  apply reaches_of_primitive_tests (a:=27) (by decide) (by decide) (by decide)
  rw [card137]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (17))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 17 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8220_N137

theorem reaches_Q8232_N343 : reachesAll 343 [73] = true := by
  apply reaches_of_primitive_tests (a:=73) (by decide) (by decide) (by decide)
  rw [card343]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7 * (7))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 7 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8232_N343

theorem reaches_Q8250_N125 : reachesAll 125 [13] = true := by
  apply reaches_of_primitive_tests (a:=13) (by decide) (by decide) (by decide)
  rw [card125]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8250_N125

theorem reaches_Q8268_N53 : reachesAll 53 [51] = true := by
  apply reaches_of_primitive_tests (a:=51) (by decide) (by decide) (by decide)
  rw [card53]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (13)) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8268_N53

theorem reaches_Q8274_N197 : reachesAll 197 [56] = true := by
  apply reaches_of_primitive_tests (a:=56) (by decide) (by decide) (by decide)
  rw [card197]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (7 * (7))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 7 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8274_N197

theorem reaches_Q8310_N277 : reachesAll 277 [31] = true := by
  apply reaches_of_primitive_tests (a:=31) (by decide) (by decide) (by decide)
  rw [card277]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (23))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 23 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8310_N277

theorem reaches_Q8322_N73 : reachesAll 73 [42] = true := by
  apply reaches_of_primitive_tests (a:=42) (by decide) (by decide) (by decide)
  rw [card73]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (3 * (3)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8322_N73

theorem reaches_Q8340_N139 : reachesAll 139 [61] = true := by
  apply reaches_of_primitive_tests (a:=61) (by decide) (by decide) (by decide)
  rw [card139]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (23)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 23 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8340_N139

theorem reaches_Q8346_N107 : reachesAll 107 [50] = true := by
  apply reaches_of_primitive_tests (a:=50) (by decide) (by decide) (by decide)
  rw [card107]
  intro p hp hd
  have expanded : p ∣ 2 * (53) := hd
  have possible : p = 2 ∨ p = 53 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 53))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q8346_N107

theorem reaches_Q8358_N199 : reachesAll 199 [73] = true := by
  apply reaches_of_primitive_tests (a:=73) (by decide) (by decide) (by decide)
  rw [card199]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (11))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8358_N199

theorem reaches_Q8382_N127 : reachesAll 127 [67] = true := by
  apply reaches_of_primitive_tests (a:=67) (by decide) (by decide) (by decide)
  rw [card127]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (7))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8382_N127

theorem reaches_Q8418_N61 : reachesAll 61 [17] = true := by
  apply reaches_of_primitive_tests (a:=17) (by decide) (by decide) (by decide)
  rw [card61]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8418_N61

theorem reaches_Q8430_N281 : reachesAll 281 [205] = true := by
  apply reaches_of_primitive_tests (a:=205) (by decide) (by decide) (by decide)
  rw [card281]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (5 * (7)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8430_N281

theorem reaches_Q8436_N37 : reachesAll 37 [19] = true := by
  apply reaches_of_primitive_tests (a:=19) (by decide) (by decide) (by decide)
  rw [card37]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (3))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8436_N37

theorem reaches_Q8442_N67 : reachesAll 67 [2] = true := by
  apply reaches_of_primitive_tests (a:=2) (by decide) (by decide) (by decide)
  rw [card67]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (11)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8442_N67

theorem reaches_Q8466_N83 : reachesAll 83 [20] = true := by
  apply reaches_of_primitive_tests (a:=20) (by decide) (by decide) (by decide)
  rw [card83]
  intro p hp hd
  have expanded : p ∣ 2 * (41) := hd
  have possible : p = 2 ∨ p = 41 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 41))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q8466_N83

theorem reaches_Q8470_N121 : reachesAll 121 [116] = true := by
  apply reaches_of_primitive_tests (a:=116) (by decide) (by decide) (by decide)
  rw [card121]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (11)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8470_N121

theorem reaches_Q8484_N101 : reachesAll 101 [51] = true := by
  apply reaches_of_primitive_tests (a:=51) (by decide) (by decide) (by decide)
  rw [card101]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8484_N101

theorem reaches_Q8490_N283 : reachesAll 283 [31] = true := by
  apply reaches_of_primitive_tests (a:=31) (by decide) (by decide) (by decide)
  rw [card283]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (47)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 47 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 47))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8490_N283

theorem reaches_Q8502_N109 : reachesAll 109 [79] = true := by
  apply reaches_of_primitive_tests (a:=79) (by decide) (by decide) (by decide)
  rw [card109]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (3 * (3)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8502_N109

theorem reaches_Q8514_N43 : reachesAll 43 [19] = true := by
  apply reaches_of_primitive_tests (a:=19) (by decide) (by decide) (by decide)
  rw [card43]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8514_N43

theorem reaches_Q8520_N71 : reachesAll 71 [55] = true := by
  apply reaches_of_primitive_tests (a:=55) (by decide) (by decide) (by decide)
  rw [card71]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (7)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8520_N71

theorem reaches_Q8646_N131 : reachesAll 131 [67] = true := by
  apply reaches_of_primitive_tests (a:=67) (by decide) (by decide) (by decide)
  rw [card131]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (13)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8646_N131

theorem reaches_Q8652_N103 : reachesAll 103 [85] = true := by
  apply reaches_of_primitive_tests (a:=85) (by decide) (by decide) (by decide)
  rw [card103]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (17)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 17 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8652_N103

theorem reaches_Q8658_N37 : reachesAll 37 [13] = true := by
  apply reaches_of_primitive_tests (a:=13) (by decide) (by decide) (by decide)
  rw [card37]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (3))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8658_N37

theorem reaches_Q8670_N289 : reachesAll 289 [31] = true := by
  apply reaches_of_primitive_tests (a:=31) (by decide) (by decide) (by decide)
  rw [card289]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (2 * (17)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 17 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8670_N289

theorem reaches_Q8712_N121 : reachesAll 121 [73] = true := by
  apply reaches_of_primitive_tests (a:=73) (by decide) (by decide) (by decide)
  rw [card121]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (11)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8712_N121

theorem reaches_Q8730_N97 : reachesAll 97 [10] = true := by
  apply reaches_of_primitive_tests (a:=10) (by decide) (by decide) (by decide)
  rw [card97]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (2 * (2 * (3))))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8730_N97

theorem reaches_Q8742_N47 : reachesAll 47 [5] = true := by
  apply reaches_of_primitive_tests (a:=5) (by decide) (by decide) (by decide)
  rw [card47]
  intro p hp hd
  have expanded : p ∣ 2 * (23) := hd
  have possible : p = 2 ∨ p = 23 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q8742_N47

theorem reaches_Q8760_N73 : reachesAll 73 [20] = true := by
  apply reaches_of_primitive_tests (a:=20) (by decide) (by decide) (by decide)
  rw [card73]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (3 * (3)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8760_N73

theorem reaches_Q8772_N43 : reachesAll 43 [33] = true := by
  apply reaches_of_primitive_tests (a:=33) (by decide) (by decide) (by decide)
  rw [card43]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8772_N43

theorem reaches_Q8790_N293 : reachesAll 293 [151] = true := by
  apply reaches_of_primitive_tests (a:=151) (by decide) (by decide) (by decide)
  rw [card293]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (73)) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 73 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 73))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8790_N293

end FM06.OrderWitness
namespace FM06.Lower.C0.Chunk0After8195
open LLS.Check Ankeny.Checker FM06.Search
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q8220
def allowed : List Nat := [7, 13, 17, 43]
abbrev gs := gensFor 8220 162 8220
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8220 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 8220 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 8220 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 8220 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[7, 43]]
theorem level8220 : Covers 8220 gs 8220 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=137) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8220_N137
theorem fallback : checkGen 8220 162 = true := check_of_cover (by decide) level8220
end Q8220
namespace Q8232
def allowed : List Nat := [5, 11, 17, 73]
abbrev gs := gensFor 8232 162 8232
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8232 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [11]]
theorem level8 : Covers 8232 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 8232 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level8232 : Covers 8232 gs 8232 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=343) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8232_N343
theorem fallback : checkGen 8232 162 = true := check_of_cover (by decide) level8232
end Q8232
namespace Q8250
def allowed : List Nat := [13, 17, 19, 43, 79, 157]
abbrev gs := gensFor 8250 162 8250
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8250 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8250 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 8250 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level750 : Covers 8250 gs 750 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=125) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8250_N125
def words750 : List (List Nat) := [[19, 79], [43, 157]]
theorem level8250 : Covers 8250 gs 8250 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words750)
    level750 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 8250 162 = true := check_of_cover (by decide) level8250
end Q8250
namespace Q8268
def allowed : List Nat := [5, 7, 37, 157]
abbrev gs := gensFor 8268 162 8268
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8268 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 8268 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 8268 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[5, 5], [37]]
theorem level156 : Covers 8268 gs 156 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=3) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words156 : List (List Nat) := [[157]]
theorem level8268 : Covers 8268 gs 8268 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=53) (words:=words156)
    level156 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8268_N53
theorem fallback : checkGen 8268 162 = true := check_of_cover (by decide) level8268
end Q8268
namespace Q8274
def allowed : List Nat := [5, 11, 13, 19, 23]
abbrev gs := gensFor 8274 162 8274
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8274 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8274 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 8274 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [19]]
theorem level42 : Covers 8274 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[11, 23]]
theorem level8274 : Covers 8274 gs 8274 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=197) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8274_N197
theorem fallback : checkGen 8274 162 = true := check_of_cover (by decide) level8274
end Q8274
namespace Q8280
def allowed : List Nat := [7, 11, 17, 19, 41, 73, 131]
abbrev gs := gensFor 8280 162 8280
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8280 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level8 : Covers 8280 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17], [41]]
theorem level72 : Covers 8280 gs 72 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level360 : Covers 8280 gs 360 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words72)
    level72 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words360 : List (List Nat) := [[19, 19], [11, 131]]
theorem level8280 : Covers 8280 gs 8280 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=3) (words:=words360)
    level360 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 8280 162 = true := check_of_cover (by decide) level8280
end Q8280
namespace Q8310
def allowed : List Nat := [7, 11, 31]
abbrev gs := gensFor 8310 162 8310
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8310 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8310 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 8310 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 8310 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level8310 : Covers 8310 gs 8310 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=277) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8310_N277
theorem fallback : checkGen 8310 162 = true := check_of_cover (by decide) level8310
end Q8310
namespace Q8316
def allowed : List Nat := [5, 13, 17, 19, 89, 109]
abbrev gs := gensFor 8316 162 8316
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8316 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 8316 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level108 : Covers 8316 gs 108 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=8) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words108 : List (List Nat) := [[109], [5, 5, 13]]
theorem level756 : Covers 8316 gs 756 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words108)
    level108 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words756 : List (List Nat) := [[17, 89]]
theorem level8316 : Covers 8316 gs 8316 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words756)
    level756 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 8316 162 = true := check_of_cover (by decide) level8316
end Q8316
namespace Q8322
def allowed : List Nat := [5, 7, 13, 23]
abbrev gs := gensFor 8322 162 8322
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8322 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8322 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 8322 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7], [13]]
theorem level114 : Covers 8322 gs 114 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words114 : List (List Nat) := [[5, 23]]
theorem level8322 : Covers 8322 gs 8322 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=73) (words:=words114)
    level114 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8322_N73
theorem fallback : checkGen 8322 162 = true := check_of_cover (by decide) level8322
end Q8322
namespace Q8330
def allowed : List Nat := [3, 11, 31, 109]
abbrev gs := gensFor 8330 162 8330
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8330 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8330 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[3]]
theorem level10 : Covers 8330 gs 10 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words10 : List (List Nat) := [[11], [31]]
theorem level490 : Covers 8330 gs 490 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=3) (words:=words10)
    level10 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words490 : List (List Nat) := [[3, 3, 109]]
theorem level8330 : Covers 8330 gs 8330 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words490)
    level490 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 8330 162 = true := check_of_cover (by decide) level8330
end Q8330
namespace Q8340
def allowed : List Nat := [7, 13, 17, 61]
abbrev gs := gensFor 8340 163 8340
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8340 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 8340 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 8340 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 8340 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level8340 : Covers 8340 gs 8340 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=139) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8340_N139
theorem fallback : checkGen 8340 163 = true := check_of_cover (by decide) level8340
end Q8340
namespace Q8346
def allowed : List Nat := [5, 7, 157]
abbrev gs := gensFor 8346 163 8346
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8346 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8346 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 8346 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level78 : Covers 8346 gs 78 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words78 : List (List Nat) := [[157]]
theorem level8346 : Covers 8346 gs 8346 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=107) (words:=words78)
    level78 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8346_N107
theorem fallback : checkGen 8346 163 = true := check_of_cover (by decide) level8346
end Q8346
namespace Q8358
def allowed : List Nat := [5, 13, 17, 19, 43]
abbrev gs := gensFor 8358 163 8358
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8358 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8358 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 8358 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [19]]
theorem level42 : Covers 8358 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[43, 5, 17]]
theorem level8358 : Covers 8358 gs 8358 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=199) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8358_N199
theorem fallback : checkGen 8358 163 = true := check_of_cover (by decide) level8358
end Q8358
namespace Q8364
def allowed : List Nat := [5, 7, 13, 19, 37, 43]
abbrev gs := gensFor 8364 163 8364
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8364 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 8364 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 8364 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13], [5, 5], [37]]
theorem level204 : Covers 8364 gs 204 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words204 : List (List Nat) := [[19, 43], [5, 5, 7, 7]]
theorem level8364 : Covers 8364 gs 8364 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=41) (rounds:=4) (words:=words204)
    level204 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 8364 163 = true := check_of_cover (by decide) level8364
end Q8364
namespace Q8370
def allowed : List Nat := [7, 11, 13, 17, 23, 47, 109, 163]
abbrev gs := gensFor 8370 163 8370
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8370 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8370 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level54 : Covers 8370 gs 54 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=3) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level270 : Covers 8370 gs 270 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words54)
    level54 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words270 : List (List Nat) := [[23, 47], [11, 13, 17]]
theorem level8370 : Covers 8370 gs 8370 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=4) (words:=words270)
    level270 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 8370 163 = true := check_of_cover (by decide) level8370
end Q8370
namespace Q8382
def allowed : List Nat := [5, 7, 67]
abbrev gs := gensFor 8382 163 8382
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8382 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8382 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 8382 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level66 : Covers 8382 gs 66 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words66 : List (List Nat) := [[67]]
theorem level8382 : Covers 8382 gs 8382 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=127) (words:=words66)
    level66 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8382_N127
theorem fallback : checkGen 8382 163 = true := check_of_cover (by decide) level8382
end Q8382
namespace Q8400
def allowed : List Nat := [11, 13, 17, 37, 41, 53, 97, 151]
abbrev gs := gensFor 8400 163 8400
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8400 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level16 : Covers 8400 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 8400 gs 48 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words48 : List (List Nat) := [[97]]
theorem level1200 : Covers 8400 gs 1200 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=9) (words:=words48)
    level48 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1200 : List (List Nat) := [[151, 151], [37, 41, 53]]
theorem level8400 : Covers 8400 gs 8400 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words1200)
    level1200 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 8400 163 = true := check_of_cover (by decide) level8400
end Q8400
namespace Q8418
def allowed : List Nat := [5, 7, 139]
abbrev gs := gensFor 8418 163 8418
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8418 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8418 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 8418 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level138 : Covers 8418 gs 138 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=11) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words138 : List (List Nat) := [[139]]
theorem level8418 : Covers 8418 gs 8418 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=61) (words:=words138)
    level138 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8418_N61
theorem fallback : checkGen 8418 163 = true := check_of_cover (by decide) level8418
end Q8418
namespace Q8430
def allowed : List Nat := [7, 11, 31, 61]
abbrev gs := gensFor 8430 163 8430
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8430 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8430 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 8430 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 8430 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31, 61]]
theorem level8430 : Covers 8430 gs 8430 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=281) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8430_N281
theorem fallback : checkGen 8430 163 = true := check_of_cover (by decide) level8430
end Q8430
namespace Q8436
def allowed : List Nat := [5, 7, 13, 137]
abbrev gs := gensFor 8436 163 8436
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8436 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 8436 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 8436 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level228 : Covers 8436 gs 228 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=8) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words228 : List (List Nat) := [[5, 137]]
theorem level8436 : Covers 8436 gs 8436 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=37) (words:=words228)
    level228 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8436_N37
theorem fallback : checkGen 8436 163 = true := check_of_cover (by decide) level8436
end Q8436
namespace Q8442
def allowed : List Nat := [5, 11, 19, 23, 127]
abbrev gs := gensFor 8442 163 8442
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8442 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8442 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level18 : Covers 8442 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19]]
theorem level126 : Covers 8442 gs 126 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words126 : List (List Nat) := [[127, 127, 11, 23]]
theorem level8442 : Covers 8442 gs 8442 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=67) (words:=words126)
    level126 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8442_N67
theorem fallback : checkGen 8442 163 = true := check_of_cover (by decide) level8442
end Q8442
namespace Q8448
def allowed : List Nat := [5, 7, 29, 41, 53]
abbrev gs := gensFor 8448 163 8448
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8448 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [7]]
def gens1 : List Nat := words1.map fun w => w.prod % 256
theorem sweep1_1 : FM06.Chunk0.sweep 256 gens1 2 = 56760824674302159285239707787742584063082764779481415984380383384427298978 := by decide +kernel
theorem mask1_1 : FM06.Chunk0.closeN 256 gens1 1 2 = 56760824674302159285239707787742584063082764779481415984380383384427298978 := by
  exact sweep1_1
theorem sweep1_2 : FM06.Chunk0.sweep 256 gens1 56760824674302159285239707787742584063082764779481415984380383384427298978 = 282917248982441833628993571139342856266441173877283553812541749600360333474 := by decide +kernel
theorem mask1_2 : FM06.Chunk0.closeN 256 gens1 2 2 = 282917248982441833628993571139342856266441173877283553812541749600360333474 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_1, sweep1_2]
theorem sweep1_3 : FM06.Chunk0.sweep 256 gens1 282917248982441833628993571139342856266441173877283553812541749600360333474 = 283800686206251895901178476659669417785671188502371103918362480076075860650 := by decide +kernel
theorem mask1_3 : FM06.Chunk0.closeN 256 gens1 3 2 = 283800686206251895901178476659669417785671188502371103918362480076075860650 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_2, sweep1_3]
theorem sweep1_4 : FM06.Chunk0.sweep 256 gens1 283800686206251895901178476659669417785671188502371103918362480076075860650 = 301469426453503217510218835230613082357457239669878854912035392778643088042 := by decide +kernel
theorem mask1_4 : FM06.Chunk0.closeN 256 gens1 4 2 = 301469426453503217510218835230613082357457239669878854912035392778643088042 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_3, sweep1_4]
theorem sweep1_5 : FM06.Chunk0.sweep 256 gens1 301469426453503217510218835230613082357457239669878854912035392778643088042 = 1206108930482941503353935133112555024282883582783129417382715077918514653866 := by decide +kernel
theorem mask1_5 : FM06.Chunk0.closeN 256 gens1 5 2 = 1206108930482941503353935133112555024282883582783129417382715077918514653866 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_4, sweep1_5]
theorem sweep1_6 : FM06.Chunk0.sweep 256 gens1 1206108930482941503353935133112555024282883582783129417382715077918514653866 = 15680178750886568130275237553259820855130309774435052387378361302353571392170 := by decide +kernel
theorem mask1_6 : FM06.Chunk0.closeN 256 gens1 6 2 = 15680178750886568130275237553259820855130309774435052387378361302353571392170 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_5, sweep1_6]
theorem sweep1_7 : FM06.Chunk0.sweep 256 gens1 15680178750886568130275237553259820855130309774435052387378361302353571392170 = 77194726158210796949047323339125271902179989777093709359638389338608753093290 := by decide +kernel
theorem mask1_7 : FM06.Chunk0.closeN 256 gens1 7 2 = 77194726158210796949047323339125271902179989777093709359638389338608753093290 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_6, sweep1_7]
theorem level256 : Covers 8448 gs 256 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=256) (rounds:=7) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by change FM06.Chunk0.coversUnits 256 (FM06.Chunk0.closeN 256 gens1 7 2) = true; rw [mask1_7]; decide +kernel)
def words256 : List (List Nat) := [[5, 5, 41]]
theorem level768 : Covers 8448 gs 768 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words256)
    level256 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words768 : List (List Nat) := [[29, 53]]
theorem level8448 : Covers 8448 gs 8448 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words768)
    level768 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 8448 163 = true := check_of_cover (by decide) level8448
end Q8448
namespace Q8460
def allowed : List Nat := [7, 13, 17, 19, 37, 97]
abbrev gs := gensFor 8460 163 8460
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8460 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 8460 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level36 : Covers 8460 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 8460 gs 180 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words180 : List (List Nat) := [[19, 19], [13, 97]]
theorem level8460 : Covers 8460 gs 8460 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=47) (rounds:=5) (words:=words180)
    level180 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 8460 163 = true := check_of_cover (by decide) level8460
end Q8460
namespace Q8466
def allowed : List Nat := [5, 7, 103]
abbrev gs := gensFor 8466 163 8466
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8466 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8466 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 8466 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level102 : Covers 8466 gs 102 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words102 : List (List Nat) := [[103]]
theorem level8466 : Covers 8466 gs 8466 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=83) (words:=words102)
    level102 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8466_N83
theorem fallback : checkGen 8466 163 = true := check_of_cover (by decide) level8466
end Q8466
namespace Q8470
def allowed : List Nat := [3, 13, 31, 71]
abbrev gs := gensFor 8470 163 8470
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8470 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8470 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[3]]
theorem level10 : Covers 8470 gs 10 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words10 : List (List Nat) := [[31]]
theorem level70 : Covers 8470 gs 70 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words10)
    level10 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words70 : List (List Nat) := [[71, 3, 3, 3, 13]]
theorem level8470 : Covers 8470 gs 8470 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=121) (words:=words70)
    level70 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8470_N121
theorem fallback : checkGen 8470 163 = true := check_of_cover (by decide) level8470
end Q8470
namespace Q8484
def allowed : List Nat := [5, 11, 13, 23]
abbrev gs := gensFor 8484 163 8484
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8484 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 8484 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 8484 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13], [5, 5]]
theorem level84 : Covers 8484 gs 84 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words84 : List (List Nat) := [[11, 23]]
theorem level8484 : Covers 8484 gs 8484 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=101) (words:=words84)
    level84 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8484_N101
theorem fallback : checkGen 8484 163 = true := check_of_cover (by decide) level8484
end Q8484
namespace Q8490
def allowed : List Nat := [7, 11, 31]
abbrev gs := gensFor 8490 163 8490
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8490 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8490 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 8490 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 8490 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level8490 : Covers 8490 gs 8490 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=283) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8490_N283
theorem fallback : checkGen 8490 163 = true := check_of_cover (by decide) level8490
end Q8490
namespace Q8502
def allowed : List Nat := [5, 7, 79]
abbrev gs := gensFor 8502 163 8502
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8502 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8502 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 8502 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level78 : Covers 8502 gs 78 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words78 : List (List Nat) := [[79]]
theorem level8502 : Covers 8502 gs 8502 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=109) (words:=words78)
    level78 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8502_N109
theorem fallback : checkGen 8502 163 = true := check_of_cover (by decide) level8502
end Q8502
namespace Q8514
def allowed : List Nat := [5, 13, 19, 61]
abbrev gs := gensFor 8514 163 8514
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8514 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8514 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level18 : Covers 8514 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19]]
theorem level198 : Covers 8514 gs 198 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words198 : List (List Nat) := [[13, 61]]
theorem level8514 : Covers 8514 gs 8514 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=43) (words:=words198)
    level198 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8514_N43
theorem fallback : checkGen 8514 163 = true := check_of_cover (by decide) level8514
end Q8514
namespace Q8520
def allowed : List Nat := [7, 11, 13, 17, 37, 73]
abbrev gs := gensFor 8520 163 8520
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8520 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level8 : Covers 8520 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 8520 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[7, 7], [73]]
theorem level120 : Covers 8520 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[13, 37]]
theorem level8520 : Covers 8520 gs 8520 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=71) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8520_N71
theorem fallback : checkGen 8520 163 = true := check_of_cover (by decide) level8520
end Q8520
namespace Q8526
def allowed : List Nat := [5, 11, 13, 19, 59, 107]
abbrev gs := gensFor 8526 163 8526
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8526 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8526 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 8526 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [19]]
theorem level294 : Covers 8526 gs 294 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=4) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words294 : List (List Nat) := [[5, 59], [11, 107]]
theorem level8526 : Covers 8526 gs 8526 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=4) (words:=words294)
    level294 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 8526 163 = true := check_of_cover (by decide) level8526
end Q8526
namespace Q8550
def allowed : List Nat := [7, 11, 37, 41]
abbrev gs := gensFor 8550 163 8550
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8550 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8550 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level18 : Covers 8550 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[37]]
theorem level450 : Covers 8550 gs 450 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=10) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words450 : List (List Nat) := [[11, 41]]
theorem level8550 : Covers 8550 gs 8550 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=8) (words:=words450)
    level450 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 8550 163 = true := check_of_cover (by decide) level8550
end Q8550
namespace Q8556
def allowed : List Nat := [5, 7, 13, 17, 37, 79]
abbrev gs := gensFor 8556 163 8556
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8556 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 8556 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 8556 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13], [37]]
theorem level276 : Covers 8556 gs 276 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=4) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words276 : List (List Nat) := [[7, 79], [5, 13, 17]]
theorem level8556 : Covers 8556 gs 8556 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=3) (words:=words276)
    level276 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 8556 163 = true := check_of_cover (by decide) level8556
end Q8556
namespace Q8568
def allowed : List Nat := [5, 11, 41, 73, 101]
abbrev gs := gensFor 8568 163 8568
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8568 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [11]]
theorem level8 : Covers 8568 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[5, 5], [41]]
theorem level72 : Covers 8568 gs 72 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level504 : Covers 8568 gs 504 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words72)
    level72 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words504 : List (List Nat) := [[5, 101]]
theorem level8568 : Covers 8568 gs 8568 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words504)
    level504 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 8568 163 = true := check_of_cover (by decide) level8568
end Q8568
namespace Q8580
def allowed : List Nat := [7, 17, 19, 37, 61, 139]
abbrev gs := gensFor 8580 164 8580
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8580 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 8580 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 8580 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 8580 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level660 : Covers 8580 gs 660 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words660 : List (List Nat) := [[19, 139]]
theorem level8580 : Covers 8580 gs 8580 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words660)
    level660 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 8580 164 = true := check_of_cover (by decide) level8580
end Q8580
namespace Q8610
def allowed : List Nat := [11, 13, 23, 29, 31, 137]
abbrev gs := gensFor 8610 164 8610
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8610 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8610 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 8610 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 8610 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 8610 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[29, 29], [23, 137]]
theorem level8610 : Covers 8610 gs 8610 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=41) (rounds:=6) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 8610 164 = true := check_of_cover (by decide) level8610
end Q8610
namespace Q8640
def allowed : List Nat := [7, 11, 13, 17, 19, 103, 151]
abbrev gs := gensFor 8640 164 8640
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8640 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level64 : Covers 8640 gs 64 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=64) (rounds:=3) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words64 : List (List Nat) := [[7, 7, 17]]
theorem level1728 : Covers 8640 gs 1728 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=8) (words:=words64)
    level64 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1728 : List (List Nat) := [[7, 13, 19], [103, 151]]
theorem level8640 : Covers 8640 gs 8640 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words1728)
    level1728 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 8640 164 = true := check_of_cover (by decide) level8640
end Q8640
namespace Q8646
def allowed : List Nat := [5, 7, 67]
abbrev gs := gensFor 8646 164 8646
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8646 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8646 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 8646 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level66 : Covers 8646 gs 66 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words66 : List (List Nat) := [[67]]
theorem level8646 : Covers 8646 gs 8646 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=131) (words:=words66)
    level66 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8646_N131
theorem fallback : checkGen 8646 164 = true := check_of_cover (by decide) level8646
end Q8646
namespace Q8652
def allowed : List Nat := [5, 11, 13, 17]
abbrev gs := gensFor 8652 164 8652
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8652 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 8652 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 8652 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13], [5, 5]]
theorem level84 : Covers 8652 gs 84 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words84 : List (List Nat) := [[5, 17]]
theorem level8652 : Covers 8652 gs 8652 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=103) (words:=words84)
    level84 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8652_N103
theorem fallback : checkGen 8652 164 = true := check_of_cover (by decide) level8652
end Q8652
namespace Q8658
def allowed : List Nat := [5, 19, 47]
abbrev gs := gensFor 8658 164 8658
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8658 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8658 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level18 : Covers 8658 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19]]
theorem level234 : Covers 8658 gs 234 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=6) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words234 : List (List Nat) := [[5, 47]]
theorem level8658 : Covers 8658 gs 8658 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=37) (words:=words234)
    level234 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8658_N37
theorem fallback : checkGen 8658 164 = true := check_of_cover (by decide) level8658
end Q8658
namespace Q8670
def allowed : List Nat := [7, 11, 31]
abbrev gs := gensFor 8670 164 8670
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8670 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8670 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 8670 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 8670 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level8670 : Covers 8670 gs 8670 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=289) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8670_N289
theorem fallback : checkGen 8670 164 = true := check_of_cover (by decide) level8670
end Q8670
namespace Q8680
def allowed : List Nat := [3, 11, 13, 17, 41]
abbrev gs := gensFor 8680 164 8680
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8680 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[3], [13]]
theorem level8 : Covers 8680 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[3, 3], [17]]
theorem level40 : Covers 8680 gs 40 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words40 : List (List Nat) := [[41], [3, 3, 3, 3]]
theorem level280 : Covers 8680 gs 280 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words40)
    level40 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words280 : List (List Nat) := [[3, 11, 17]]
theorem level8680 : Covers 8680 gs 8680 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=15) (words:=words280)
    level280 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 8680 164 = true := check_of_cover (by decide) level8680
end Q8680
namespace Q8694
def allowed : List Nat := [5, 11, 17, 31, 61, 89, 109]
abbrev gs := gensFor 8694 164 8694
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8694 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8694 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level54 : Covers 8694 gs 54 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=8) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words54 : List (List Nat) := [[5, 11], [109]]
theorem level378 : Covers 8694 gs 378 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words54)
    level54 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words378 : List (List Nat) := [[17, 89], [31, 61]]
theorem level8694 : Covers 8694 gs 8694 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=4) (words:=words378)
    level378 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 8694 164 = true := check_of_cover (by decide) level8694
end Q8694
namespace Q8700
def allowed : List Nat := [7, 13, 17, 43]
abbrev gs := gensFor 8700 164 8700
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8700 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 8700 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 8700 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level300 : Covers 8700 gs 300 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=9) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words300 : List (List Nat) := [[7, 43]]
theorem level8700 : Covers 8700 gs 8700 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=14) (words:=words300)
    level300 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 8700 164 = true := check_of_cover (by decide) level8700
end Q8700
namespace Q8712
def allowed : List Nat := [5, 7, 17, 73]
abbrev gs := gensFor 8712 164 8712
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8712 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [7]]
theorem level8 : Covers 8712 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17], [5, 5]]
theorem level72 : Covers 8712 gs 72 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level8712 : Covers 8712 gs 8712 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=121) (words:=words72)
    level72 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8712_N121
theorem fallback : checkGen 8712 164 = true := check_of_cover (by decide) level8712
end Q8712
namespace Q8730
def allowed : List Nat := [7, 11, 13, 19, 37, 41]
abbrev gs := gensFor 8730 164 8730
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8730 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8730 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level18 : Covers 8730 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 8730 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[7, 13, 11, 41]]
theorem level8730 : Covers 8730 gs 8730 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=97) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8730_N97
theorem fallback : checkGen 8730 164 = true := check_of_cover (by decide) level8730
end Q8730
namespace Q8736
def allowed : List Nat := [5, 11, 17, 37, 71, 97, 109]
abbrev gs := gensFor 8736 164 8736
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8736 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [11]]
theorem level32 : Covers 8736 gs 32 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=32) (rounds:=3) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words32 : List (List Nat) := [[5, 109]]
theorem level96 : Covers 8736 gs 96 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words32)
    level32 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words96 : List (List Nat) := [[97], [17, 17]]
theorem level672 : Covers 8736 gs 672 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words96)
    level96 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words672 : List (List Nat) := [[37, 109], [97, 97], [11, 37, 71]]
theorem level8736 : Covers 8736 gs 8736 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=1) (words:=words672)
    level672 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 8736 164 = true := check_of_cover (by decide) level8736
end Q8736
namespace Q8742
def allowed : List Nat := [5, 7, 11, 13, 17, 43]
abbrev gs := gensFor 8742 164 8742
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8742 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8742 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 8742 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7], [13]]
theorem level186 : Covers 8742 gs 186 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words186 : List (List Nat) := [[11, 17, 13, 43]]
theorem level8742 : Covers 8742 gs 8742 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=47) (words:=words186)
    level186 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8742_N47
theorem fallback : checkGen 8742 164 = true := check_of_cover (by decide) level8742
end Q8742
namespace Q8760
def allowed : List Nat := [7, 11, 13, 17, 37, 97]
abbrev gs := gensFor 8760 164 8760
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8760 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level8 : Covers 8760 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 8760 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[7, 7], [97]]
theorem level120 : Covers 8760 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[11, 11, 13, 37]]
theorem level8760 : Covers 8760 gs 8760 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=73) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8760_N73
theorem fallback : checkGen 8760 164 = true := check_of_cover (by decide) level8760
end Q8760
namespace Q8772
def allowed : List Nat := [5, 7, 13, 37, 41]
abbrev gs := gensFor 8772 164 8772
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8772 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 8772 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 8772 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13], [5, 5], [37]]
theorem level204 : Covers 8772 gs 204 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words204 : List (List Nat) := [[5, 41]]
theorem level8772 : Covers 8772 gs 8772 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=43) (words:=words204)
    level204 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8772_N43
theorem fallback : checkGen 8772 164 = true := check_of_cover (by decide) level8772
end Q8772
namespace Q8778
def allowed : List Nat := [5, 13, 17, 37, 43]
abbrev gs := gensFor 8778 164 8778
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8778 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8778 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 8778 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [5, 5]]
theorem level42 : Covers 8778 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[43], [5, 17]]
theorem level462 : Covers 8778 gs 462 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words462 : List (List Nat) := [[5, 5, 37]]
theorem level8778 : Covers 8778 gs 8778 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=8) (words:=words462)
    level462 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 8778 164 = true := check_of_cover (by decide) level8778
end Q8778
namespace Q8790
def allowed : List Nat := [7, 11, 151]
abbrev gs := gensFor 8790 164 8790
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8790 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8790 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 8790 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 8790 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[151]]
theorem level8790 : Covers 8790 gs 8790 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=293) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8790_N293
theorem fallback : checkGen 8790 164 = true := check_of_cover (by decide) level8790
end Q8790
end FM06.Lower.C0.Chunk0After8195
