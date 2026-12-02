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

private theorem card83 : Nat.card (ZMod 83)ˣ = 82 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (83 ^ (0 + 1)) = 82
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 83)]
  decide

private theorem card107 : Nat.card (ZMod 107)ˣ = 106 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (107 ^ (0 + 1)) = 106
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 107)]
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

private theorem card169 : Nat.card (ZMod 169)ˣ = 156 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (13 ^ (1 + 1)) = 156
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 13)]
  decide

private theorem card251 : Nat.card (ZMod 251)ˣ = 250 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (251 ^ (0 + 1)) = 250
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 251)]
  decide

private theorem card289 : Nat.card (ZMod 289)ˣ = 272 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (17 ^ (1 + 1)) = 272
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 17)]
  decide

theorem reaches_Q154770_N67 : reachesAll 67 [28] = true := by
  apply reaches_of_primitive_tests (a:=28) (by decide) (by decide) (by decide)
  rw [card67]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (11)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q154770_N67

theorem reaches_Q153510_N43 : reachesAll 43 [3] = true := by
  apply reaches_of_primitive_tests (a:=3) (by decide) (by decide) (by decide)
  rw [card43]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q153510_N43

theorem reaches_Q155400_N37 : reachesAll 37 [2] = true := by
  apply reaches_of_primitive_tests (a:=2) (by decide) (by decide) (by decide)
  rw [card37]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (3))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q155400_N37

theorem reaches_Q155820_N49 : reachesAll 49 [12] = true := by
  apply reaches_of_primitive_tests (a:=12) (by decide) (by decide) (by decide)
  rw [card49]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q155820_N49

theorem reaches_Q155820_N53 : reachesAll 53 [26] = true := by
  apply reaches_of_primitive_tests (a:=26) (by decide) (by decide) (by decide)
  rw [card53]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (13)) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q155820_N53

theorem reaches_Q153720_N61 : reachesAll 61 [7] = true := by
  apply reaches_of_primitive_tests (a:=7) (by decide) (by decide) (by decide)
  rw [card61]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q153720_N61

theorem reaches_Q153300_N73 : reachesAll 73 [28] = true := by
  apply reaches_of_primitive_tests (a:=28) (by decide) (by decide) (by decide)
  rw [card73]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (3 * (3)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q153300_N73

theorem reaches_Q156090_N121 : reachesAll 121 [61] = true := by
  apply reaches_of_primitive_tests (a:=61) (by decide) (by decide) (by decide)
  rw [card121]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (11)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q156090_N121

theorem reaches_Q155760_N59 : reachesAll 59 [13] = true := by
  apply reaches_of_primitive_tests (a:=13) (by decide) (by decide) (by decide)
  rw [card59]
  intro p hp hd
  have expanded : p ∣ 2 * (29) := hd
  have possible : p = 2 ∨ p = 29 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 29))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q155760_N59

theorem reaches_Q156156_N169 : reachesAll 169 [45] = true := by
  apply reaches_of_primitive_tests (a:=45) (by decide) (by decide) (by decide)
  rw [card169]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (13))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q156156_N169

theorem reaches_Q153846_N37 : reachesAll 37 [5] = true := by
  apply reaches_of_primitive_tests (a:=5) (by decide) (by decide) (by decide)
  rw [card37]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (3))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q153846_N37

theorem reaches_Q157920_N47 : reachesAll 47 [38] = true := by
  apply reaches_of_primitive_tests (a:=38) (by decide) (by decide) (by decide)
  rw [card47]
  intro p hp hd
  have expanded : p ∣ 2 * (23) := hd
  have possible : p = 2 ∨ p = 23 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q157920_N47

theorem reaches_Q156870_N83 : reachesAll 83 [46] = true := by
  apply reaches_of_primitive_tests (a:=46) (by decide) (by decide) (by decide)
  rw [card83]
  intro p hp hd
  have expanded : p ∣ 2 * (41) := hd
  have possible : p = 2 ∨ p = 41 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 41))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q156870_N83

theorem reaches_Q157290_N107 : reachesAll 107 [70] = true := by
  apply reaches_of_primitive_tests (a:=70) (by decide) (by decide) (by decide)
  rw [card107]
  intro p hp hd
  have expanded : p ∣ 2 * (53) := hd
  have possible : p = 2 ∨ p = 53 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 53))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q157290_N107

theorem reaches_Q156450_N149 : reachesAll 149 [15] = true := by
  apply reaches_of_primitive_tests (a:=15) (by decide) (by decide) (by decide)
  rw [card149]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (37)) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 37 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 37))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q156450_N149

theorem reaches_Q158550_N151 : reachesAll 151 [109] = true := by
  apply reaches_of_primitive_tests (a:=109) (by decide) (by decide) (by decide)
  rw [card151]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q158550_N151

theorem reaches_Q158130_N251 : reachesAll 251 [6] = true := by
  apply reaches_of_primitive_tests (a:=6) (by decide) (by decide) (by decide)
  rw [card251]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q158130_N251

theorem reaches_Q158730_N37 : reachesAll 37 [32] = true := by
  apply reaches_of_primitive_tests (a:=32) (by decide) (by decide) (by decide)
  rw [card37]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (3))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q158730_N37

theorem reaches_Q156750_N125 : reachesAll 125 [13] = true := by
  apply reaches_of_primitive_tests (a:=13) (by decide) (by decide) (by decide)
  rw [card125]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q156750_N125

theorem reaches_Q157410_N53 : reachesAll 53 [31] = true := by
  apply reaches_of_primitive_tests (a:=31) (by decide) (by decide) (by decide)
  rw [card53]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (13)) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q157410_N53

theorem reaches_Q156420_N79 : reachesAll 79 [6] = true := by
  apply reaches_of_primitive_tests (a:=6) (by decide) (by decide) (by decide)
  rw [card79]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (13)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q156420_N79

theorem reaches_Q157170_N169 : reachesAll 169 [85] = true := by
  apply reaches_of_primitive_tests (a:=85) (by decide) (by decide) (by decide)
  rw [card169]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (13))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q157170_N169

theorem reaches_Q156780_N67 : reachesAll 67 [48] = true := by
  apply reaches_of_primitive_tests (a:=48) (by decide) (by decide) (by decide)
  rw [card67]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (11)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q156780_N67

theorem reaches_Q157542_N121 : reachesAll 121 [85] = true := by
  apply reaches_of_primitive_tests (a:=85) (by decide) (by decide) (by decide)
  rw [card121]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (11)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q157542_N121

theorem reaches_Q157794_N289 : reachesAll 289 [194] = true := by
  apply reaches_of_primitive_tests (a:=194) (by decide) (by decide) (by decide)
  rw [card289]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (2 * (17)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 17 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q157794_N289

end FM06.OrderWitness
namespace FM06.Lower.C1
open LLS.Check Ankeny.Checker FM06.Search
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q154770
def allowed : List Nat := [13, 17, 29, 31, 83, 167, 211, 239]
abbrev gs := gensFor 154770 285 154770
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 154770 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 154770 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 154770 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 154770 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 154770 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 154770 gs 2310 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239, 83, 167]]
theorem level154770 : Covers 154770 gs 154770 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=67) (words:=words2310)
    level2310 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q154770_N67
theorem fallback : checkGen 154770 285 = true := check_of_cover (by decide) level154770
end Q154770
namespace Q155610
def allowed : List Nat := [11, 31, 37, 53, 61, 71, 181, 271]
abbrev gs := gensFor 155610 285 155610
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 155610 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 155610 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 155610 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[37]]
theorem level90 : Covers 155610 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 155610 gs 630 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words630 : List (List Nat) := [[31, 61]]
theorem level8190 : Covers 155610 gs 8190 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=6) (words:=words630)
    level630 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8190 : List (List Nat) := [[181, 181], [37, 53, 71]]
theorem level155610 : Covers 155610 gs 155610 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words8190)
    level8190 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 155610 285 = true := check_of_cover (by decide) level155610
end Q155610
namespace Q153510
def allowed : List Nat := [11, 13, 31, 37, 193, 211]
abbrev gs := gensFor 153510 285 153510
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 153510 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 153510 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 153510 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 153510 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 153510 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level3570 : Covers 153510 gs 3570 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words3570 : List (List Nat) := [[37, 193]]
theorem level153510 : Covers 153510 gs 153510 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=43) (words:=words3570)
    level3570 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q153510_N43
theorem fallback : checkGen 153510 285 = true := check_of_cover (by decide) level153510
end Q153510
namespace Q154560
def allowed : List Nat := [11, 13, 17, 31, 47, 113, 193, 257]
abbrev gs := gensFor 154560 285 154560
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 154560 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level64 : Covers 154560 gs 64 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=64) (rounds:=3) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words64 : List (List Nat) := [[257]]
theorem level192 : Covers 154560 gs 192 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words64)
    level64 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words192 : List (List Nat) := [[193]]
theorem level960 : Covers 154560 gs 960 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words192)
    level192 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words960 : List (List Nat) := [[31, 31], [17, 113]]
theorem level6720 : Covers 154560 gs 6720 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words960)
    level960 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6720 : List (List Nat) := [[11, 13, 47]]
theorem level154560 : Covers 154560 gs 154560 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=11) (words:=words6720)
    level6720 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 154560 285 = true := check_of_cover (by decide) level154560
end Q154560
namespace Q156240
def allowed : List Nat := [11, 13, 17, 29, 37, 43, 67, 71, 79, 97, 109, 131]
abbrev gs := gensFor 156240 285 156240
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 156240 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level16 : Covers 156240 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17], [97]]
theorem level144 : Covers 156240 gs 144 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words144 : List (List Nat) := [[17, 17], [37, 109]]
theorem level720 : Covers 156240 gs 720 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words144)
    level144 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words720 : List (List Nat) := [[11, 131], [43, 67]]
theorem level5040 : Covers 156240 gs 5040 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words720)
    level720 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words5040 : List (List Nat) := [[71, 71], [11, 29, 79]]
theorem level156240 : Covers 156240 gs 156240 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=4) (words:=words5040)
    level5040 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 156240 285 = true := check_of_cover (by decide) level156240
end Q156240
namespace Q155400
def allowed : List Nat := [11, 13, 17, 31, 73, 271, 277]
abbrev gs := gensFor 155400 285 155400
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 155400 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level8 : Covers 155400 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 155400 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level600 : Covers 155400 gs 600 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=9) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words600 : List (List Nat) := [[13, 277]]
theorem level4200 : Covers 155400 gs 4200 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words600)
    level600 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4200 : List (List Nat) := [[31, 271]]
theorem level155400 : Covers 155400 gs 155400 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=37) (words:=words4200)
    level4200 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q155400_N37
theorem fallback : checkGen 155400 285 = true := check_of_cover (by decide) level155400
end Q155400
namespace Q154980
def allowed : List Nat := [11, 13, 17, 19, 23, 47, 89, 109, 173, 199, 283]
abbrev gs := gensFor 154980 285 154980
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 154980 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 154980 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level108 : Covers 154980 gs 108 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=2) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words108 : List (List Nat) := [[109], [17, 89]]
theorem level540 : Covers 154980 gs 540 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words108)
    level108 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words540 : List (List Nat) := [[23, 47]]
theorem level3780 : Covers 154980 gs 3780 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words540)
    level540 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words3780 : List (List Nat) := [[19, 199], [11, 17, 283], [19, 23, 173]]
theorem level154980 : Covers 154980 gs 154980 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=41) (rounds:=2) (words:=words3780)
    level3780 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 154980 285 = true := check_of_cover (by decide) level154980
end Q154980
namespace Q155820
def allowed : List Nat := [11, 13, 17, 61, 173]
abbrev gs := gensFor 155820 285 155820
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 155820 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 155820 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 155820 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 155820 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level2940 : Covers 155820 gs 2940 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=49) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q155820_N49
def words2940 : List (List Nat) := [[17, 173]]
theorem level155820 : Covers 155820 gs 155820 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=53) (words:=words2940)
    level2940 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q155820_N53
theorem fallback : checkGen 155820 285 = true := check_of_cover (by decide) level155820
end Q155820
namespace Q153720
def allowed : List Nat := [11, 13, 17, 19, 23, 29, 41, 47, 71, 73, 79]
abbrev gs := gensFor 153720 285 153720
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 153720 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level8 : Covers 153720 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17], [41]]
theorem level72 : Covers 153720 gs 72 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level360 : Covers 153720 gs 360 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words72)
    level72 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words360 : List (List Nat) := [[19, 19], [23, 47]]
theorem level2520 : Covers 153720 gs 2520 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words360)
    level360 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2520 : List (List Nat) := [[71, 71, 11, 29, 79]]
theorem level153720 : Covers 153720 gs 153720 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=61) (words:=words2520)
    level2520 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q153720_N61
theorem fallback : checkGen 153720 285 = true := check_of_cover (by decide) level153720
end Q153720
namespace Q153300
def allowed : List Nat := [11, 13, 17, 53, 61, 241]
abbrev gs := gensFor 153300 285 153300
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 153300 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 153300 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 153300 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level300 : Covers 153300 gs 300 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=9) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words300 : List (List Nat) := [[17, 53]]
theorem level2100 : Covers 153300 gs 2100 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words300)
    level300 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2100 : List (List Nat) := [[61, 241]]
theorem level153300 : Covers 153300 gs 153300 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=73) (words:=words2100)
    level2100 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q153300_N73
theorem fallback : checkGen 153300 285 = true := check_of_cover (by decide) level153300
end Q153300
namespace Q154440
def allowed : List Nat := [7, 17, 19, 23, 31, 41, 43, 47, 61, 71, 83, 109, 113, 151]
abbrev gs := gensFor 154440 285 154440
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 154440 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [19]]
theorem level8 : Covers 154440 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17], [41]]
theorem level216 : Covers 154440 gs 216 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=3) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words216 : List (List Nat) := [[7, 31]]
theorem level1080 : Covers 154440 gs 1080 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words216)
    level216 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1080 : List (List Nat) := [[23, 47], [7, 43, 61]]
theorem level11880 : Covers 154440 gs 11880 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=1) (words:=words1080)
    level1080 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words11880 : List (List Nat) := [[109, 109], [19, 83, 113], [41, 71, 151]]
theorem level154440 : Covers 154440 gs 154440 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words11880)
    level11880 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 154440 285 = true := check_of_cover (by decide) level154440
end Q154440
namespace Q153120
def allowed : List Nat := [7, 13, 23, 37, 59, 71, 97, 179]
abbrev gs := gensFor 153120 285 153120
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 153120 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [13]]
theorem level32 : Covers 153120 gs 32 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=32) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words32 : List (List Nat) := [[7, 23]]
theorem level96 : Covers 153120 gs 96 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words32)
    level32 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words96 : List (List Nat) := [[97]]
theorem level480 : Covers 153120 gs 480 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words96)
    level96 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words480 : List (List Nat) := [[13, 37]]
theorem level5280 : Covers 153120 gs 5280 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words480)
    level480 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words5280 : List (List Nat) := [[59, 179], [23, 71, 97]]
theorem level153120 : Covers 153120 gs 153120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=4) (words:=words5280)
    level5280 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 153120 285 = true := check_of_cover (by decide) level153120
end Q153120
namespace Q153450
def allowed : List Nat := [7, 17, 19, 37, 43, 53, 103, 193, 199]
abbrev gs := gensFor 153450 285 153450
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 153450 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 153450 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [17]]
theorem level18 : Covers 153450 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level450 : Covers 153450 gs 450 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=3) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words450 : List (List Nat) := [[17, 53], [7, 193]]
theorem level4950 : Covers 153450 gs 4950 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=3) (words:=words450)
    level450 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4950 : List (List Nat) := [[199, 199], [19, 43, 103]]
theorem level153450 : Covers 153450 gs 153450 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=5) (words:=words4950)
    level4950 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 153450 285 = true := check_of_cover (by decide) level153450
end Q153450
namespace Q156090
def allowed : List Nat := [7, 17, 53, 61, 113, 137, 257]
abbrev gs := gensFor 156090 285 156090
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 156090 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 156090 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 156090 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 156090 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level3630 : Covers 156090 gs 3630 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=121) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q156090_N121
def words3630 : List (List Nat) := [[53, 137], [113, 257]]
theorem level156090 : Covers 156090 gs 156090 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=43) (rounds:=5) (words:=words3630)
    level3630 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 156090 285 = true := check_of_cover (by decide) level156090
end Q156090
namespace Q155100
def allowed : List Nat := [7, 13, 17, 23, 31, 41, 43, 53, 263]
abbrev gs := gensFor 155100 285 155100
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 155100 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 155100 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 155100 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level300 : Covers 155100 gs 300 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=9) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words300 : List (List Nat) := [[7, 43], [17, 53]]
theorem level3300 : Covers 155100 gs 3300 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words300)
    level300 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words3300 : List (List Nat) := [[7, 23, 41], [17, 31, 263]]
theorem level155100 : Covers 155100 gs 155100 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=47) (rounds:=5) (words:=words3300)
    level3300 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 155100 285 = true := check_of_cover (by decide) level155100
end Q155100
namespace Q155760
def allowed : List Nat := [7, 13, 17, 37, 97, 113, 241, 257]
abbrev gs := gensFor 155760 285 155760
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 155760 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [13]]
theorem level16 : Covers 155760 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 155760 gs 48 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words48 : List (List Nat) := [[7, 7], [97]]
theorem level240 : Covers 155760 gs 240 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words48)
    level48 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words240 : List (List Nat) := [[241], [13, 37]]
theorem level2640 : Covers 155760 gs 2640 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words240)
    level240 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2640 : List (List Nat) := [[113, 257]]
theorem level155760 : Covers 155760 gs 155760 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=59) (words:=words2640)
    level2640 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q155760_N59
theorem fallback : checkGen 155760 285 = true := check_of_cover (by decide) level155760
end Q155760
namespace Q155040
def allowed : List Nat := [7, 11, 13, 23, 37, 67, 79, 97, 239, 271]
abbrev gs := gensFor 155040 285 155040
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 155040 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level32 : Covers 155040 gs 32 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=32) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words32 : List (List Nat) := [[7, 23]]
theorem level96 : Covers 155040 gs 96 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words32)
    level32 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words96 : List (List Nat) := [[97]]
theorem level480 : Covers 155040 gs 480 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words96)
    level96 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words480 : List (List Nat) := [[13, 37]]
theorem level8160 : Covers 155040 gs 8160 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words480)
    level480 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8160 : List (List Nat) := [[239, 239], [271, 271], [37, 67, 79]]
theorem level155040 : Covers 155040 gs 155040 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=2) (words:=words8160)
    level8160 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 155040 285 = true := check_of_cover (by decide) level155040
end Q155040
namespace Q156156
def allowed : List Nat := [5, 17, 19, 37, 43, 61]
abbrev gs := gensFor 156156 285 156156
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 156156 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 156156 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 156156 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[5, 5], [61]]
theorem level84 : Covers 156156 gs 84 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words84 : List (List Nat) := [[5, 17]]
theorem level924 : Covers 156156 gs 924 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words84)
    level84 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words924 : List (List Nat) := [[5, 5, 37, 43, 43]]
theorem level156156 : Covers 156156 gs 156156 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=169) (words:=words924)
    level924 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q156156_N169
theorem fallback : checkGen 156156 285 = true := check_of_cover (by decide) level156156
end Q156156
namespace Q153846
def allowed : List Nat := [5, 19, 47, 109, 149, 227, 271]
abbrev gs := gensFor 153846 285 153846
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 153846 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 153846 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level54 : Covers 153846 gs 54 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=8) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words54 : List (List Nat) := [[109], [271]]
theorem level378 : Covers 153846 gs 378 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words54)
    level54 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words378 : List (List Nat) := [[5, 227]]
theorem level4158 : Covers 153846 gs 4158 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words378)
    level378 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4158 : List (List Nat) := [[19, 47, 149]]
theorem level153846 : Covers 153846 gs 153846 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=37) (words:=words4158)
    level4158 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q153846_N37
theorem fallback : checkGen 153846 285 = true := check_of_cover (by decide) level153846
end Q153846
namespace Q157080
def allowed : List Nat := [13, 19, 29, 31, 37, 41, 43, 73, 151, 241, 271]
abbrev gs := gensFor 157080 286 157080
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 157080 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level8 : Covers 157080 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level24 : Covers 157080 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 157080 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[241]]
theorem level840 : Covers 157080 gs 840 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words840 : List (List Nat) := [[29, 29], [31, 271]]
theorem level9240 : Covers 157080 gs 9240 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words840)
    level840 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words9240 : List (List Nat) := [[37, 43, 151]]
theorem level157080 : Covers 157080 gs 157080 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=8) (words:=words9240)
    level9240 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 157080 286 = true := check_of_cover (by decide) level157080
end Q157080
namespace Q159390
def allowed : List Nat := [13, 17, 19, 29, 37, 83, 97, 167, 181, 239, 271]
abbrev gs := gensFor 159390 286 159390
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 159390 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 159390 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[13], [17]]
theorem level18 : Covers 159390 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 159390 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 159390 gs 630 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level6930 : Covers 159390 gs 6930 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words630)
    level630 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6930 : List (List Nat) := [[29, 239], [83, 167]]
theorem level159390 : Covers 159390 gs 159390 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=4) (words:=words6930)
    level6930 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 159390 286 = true := check_of_cover (by decide) level159390
end Q159390
namespace Q158340
def allowed : List Nat := [11, 17, 37, 41, 43, 61, 67, 127, 163, 191]
abbrev gs := gensFor 158340 286 158340
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 158340 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 158340 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 158340 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 158340 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 158340 gs 420 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words420 : List (List Nat) := [[41, 41], [11, 191]]
theorem level5460 : Covers 158340 gs 5460 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=1) (words:=words420)
    level420 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words5460 : List (List Nat) := [[43, 127], [67, 163]]
theorem level158340 : Covers 158340 gs 158340 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=4) (words:=words5460)
    level5460 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 158340 286 = true := check_of_cover (by decide) level158340
end Q158340
namespace Q157920
def allowed : List Nat := [11, 13, 17, 37, 59, 67, 97, 257]
abbrev gs := gensFor 157920 286 157920
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 157920 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level32 : Covers 157920 gs 32 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=32) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words32 : List (List Nat) := [[257]]
theorem level96 : Covers 157920 gs 96 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words32)
    level32 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words96 : List (List Nat) := [[97]]
theorem level480 : Covers 157920 gs 480 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words96)
    level96 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words480 : List (List Nat) := [[13, 37]]
theorem level3360 : Covers 157920 gs 3360 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words480)
    level480 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words3360 : List (List Nat) := [[17, 59, 67]]
theorem level157920 : Covers 157920 gs 157920 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=47) (words:=words3360)
    level3360 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q157920_N47
theorem fallback : checkGen 157920 286 = true := check_of_cover (by decide) level157920
end Q157920
namespace Q156870
def allowed : List Nat := [11, 19, 109, 163, 199, 271]
abbrev gs := gensFor 156870 286 156870
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 156870 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 156870 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level54 : Covers 156870 gs 54 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=8) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level270 : Covers 156870 gs 270 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words54)
    level54 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words270 : List (List Nat) := [[271]]
theorem level1890 : Covers 156870 gs 1890 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words270)
    level270 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1890 : List (List Nat) := [[19, 199]]
theorem level156870 : Covers 156870 gs 156870 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=83) (words:=words1890)
    level1890 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q156870_N83
theorem fallback : checkGen 156870 286 = true := check_of_cover (by decide) level156870
end Q156870
namespace Q157290
def allowed : List Nat := [11, 13, 31, 61, 101, 131]
abbrev gs := gensFor 157290 286 157290
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 157290 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 157290 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 157290 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 157290 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level1470 : Covers 157290 gs 1470 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=4) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1470 : List (List Nat) := [[101, 131]]
theorem level157290 : Covers 157290 gs 157290 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=107) (words:=words1470)
    level1470 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q157290_N107
theorem fallback : checkGen 157290 286 = true := check_of_cover (by decide) level157290
end Q157290
namespace Q156450
def allowed : List Nat := [11, 13, 41, 151, 191]
abbrev gs := gensFor 156450 286 156450
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 156450 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 156450 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 156450 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level150 : Covers 156450 gs 150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=9) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words150 : List (List Nat) := [[151], [11, 41]]
theorem level1050 : Covers 156450 gs 1050 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words150)
    level150 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1050 : List (List Nat) := [[11, 191]]
theorem level156450 : Covers 156450 gs 156450 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=149) (words:=words1050)
    level1050 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q156450_N149
theorem fallback : checkGen 156450 286 = true := check_of_cover (by decide) level156450
end Q156450
namespace Q158550
def allowed : List Nat := [11, 13, 23, 41, 137, 191]
abbrev gs := gensFor 158550 286 158550
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 158550 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 158550 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 158550 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level150 : Covers 158550 gs 150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=9) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words150 : List (List Nat) := [[11, 41]]
theorem level1050 : Covers 158550 gs 1050 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words150)
    level150 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1050 : List (List Nat) := [[11, 191, 23, 137]]
theorem level158550 : Covers 158550 gs 158550 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=151) (words:=words1050)
    level1050 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q158550_N151
theorem fallback : checkGen 158550 286 = true := check_of_cover (by decide) level158550
end Q158550
namespace Q158130
def allowed : List Nat := [11, 13, 19, 37, 97, 181, 271]
abbrev gs := gensFor 158130 286 158130
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 158130 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 158130 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 158130 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 158130 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 158130 gs 630 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level158130 : Covers 158130 gs 158130 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=251) (words:=words630)
    level630 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q158130_N251
theorem fallback : checkGen 158130 286 = true := check_of_cover (by decide) level158130
end Q158130
namespace Q158730
def allowed : List Nat := [7, 17, 19, 31, 61, 139, 211, 283]
abbrev gs := gensFor 158730 286 158730
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 158730 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 158730 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 158730 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 158730 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level330 : Covers 158730 gs 330 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words330 : List (List Nat) := [[7, 283], [19, 139]]
theorem level4290 : Covers 158730 gs 4290 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=1) (words:=words330)
    level330 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4290 : List (List Nat) := [[61, 211]]
theorem level158730 : Covers 158730 gs 158730 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=37) (words:=words4290)
    level4290 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q158730_N37
theorem fallback : checkGen 158730 286 = true := check_of_cover (by decide) level158730
end Q158730
namespace Q156750
def allowed : List Nat := [7, 13, 17, 37, 43, 59, 71, 83, 89, 157, 223]
abbrev gs := gensFor 156750 286 156750
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 156750 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 156750 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 156750 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level750 : Covers 156750 gs 750 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=125) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q156750_N125
def words750 : List (List Nat) := [[59, 89], [43, 157]]
theorem level8250 : Covers 156750 gs 8250 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words750)
    level750 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8250 : List (List Nat) := [[37, 223], [7, 71, 83]]
theorem level156750 : Covers 156750 gs 156750 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=2) (words:=words8250)
    level8250 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 156750 286 = true := check_of_cover (by decide) level156750
end Q156750
namespace Q157410
def allowed : List Nat := [7, 13, 17, 23, 109, 149, 163, 271]
abbrev gs := gensFor 157410 286 157410
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 157410 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 157410 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [17]]
theorem level54 : Covers 157410 gs 54 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=3) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level270 : Covers 157410 gs 270 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words54)
    level54 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words270 : List (List Nat) := [[271]]
theorem level2970 : Covers 157410 gs 2970 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words270)
    level270 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2970 : List (List Nat) := [[13, 23, 149]]
theorem level157410 : Covers 157410 gs 157410 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=53) (words:=words2970)
    level2970 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q157410_N53
theorem fallback : checkGen 157410 286 = true := check_of_cover (by decide) level157410
end Q157410
namespace Q156420
def allowed : List Nat := [7, 13, 17, 37, 103, 181, 283]
abbrev gs := gensFor 156420 286 156420
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 156420 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 156420 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level36 : Covers 156420 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 156420 gs 180 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words180 : List (List Nat) := [[181], [7, 103]]
theorem level1980 : Covers 156420 gs 1980 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words180)
    level180 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1980 : List (List Nat) := [[7, 283]]
theorem level156420 : Covers 156420 gs 156420 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=79) (words:=words1980)
    level1980 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q156420_N79
theorem fallback : checkGen 156420 286 = true := check_of_cover (by decide) level156420
end Q156420
namespace Q159120
def allowed : List Nat := [7, 11, 23, 31, 37, 79, 103, 109, 113]
abbrev gs := gensFor 159120 286 159120
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 159120 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level16 : Covers 159120 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[7, 7], [113]]
theorem level144 : Covers 159120 gs 144 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words144 : List (List Nat) := [[31, 79], [37, 109]]
theorem level720 : Covers 159120 gs 720 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words144)
    level144 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words720 : List (List Nat) := [[7, 103]]
theorem level9360 : Covers 159120 gs 9360 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=6) (words:=words720)
    level720 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words9360 : List (List Nat) := [[11, 23, 37]]
theorem level159120 : Covers 159120 gs 159120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=8) (words:=words9360)
    level9360 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 159120 286 = true := check_of_cover (by decide) level159120
end Q159120
namespace Q157170
def allowed : List Nat := [7, 11, 41, 53, 61, 151]
abbrev gs := gensFor 157170 286 157170
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 157170 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 157170 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 157170 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 157170 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[61, 151]]
theorem level5070 : Covers 157170 gs 5070 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=169) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q157170_N169
def words5070 : List (List Nat) := [[7, 41, 53]]
theorem level157170 : Covers 157170 gs 157170 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=14) (words:=words5070)
    level5070 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 157170 286 = true := check_of_cover (by decide) level157170
end Q157170
namespace Q156780
def allowed : List Nat := [7, 11, 17, 19, 23, 29, 37, 103, 181]
abbrev gs := gensFor 156780 286 156780
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 156780 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 156780 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17], [29]]
theorem level36 : Covers 156780 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 156780 gs 180 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words180 : List (List Nat) := [[181], [19, 19], [7, 103]]
theorem level2340 : Covers 156780 gs 2340 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words180)
    level180 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2340 : List (List Nat) := [[11, 23, 37]]
theorem level156780 : Covers 156780 gs 156780 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=67) (words:=words2340)
    level2340 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q156780_N67
theorem fallback : checkGen 156780 286 = true := check_of_cover (by decide) level156780
end Q156780
namespace Q158100
def allowed : List Nat := [7, 11, 13, 29, 43, 101, 107, 197, 233]
abbrev gs := gensFor 158100 286 158100
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 158100 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 158100 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 158100 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level300 : Covers 158100 gs 300 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=9) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words300 : List (List Nat) := [[7, 43]]
theorem level5100 : Covers 158100 gs 5100 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words300)
    level300 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words5100 : List (List Nat) := [[101, 101], [11, 13, 107], [197, 233]]
theorem level158100 : Covers 158100 gs 158100 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=1) (words:=words5100)
    level5100 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 158100 286 = true := check_of_cover (by decide) level158100
end Q158100
namespace Q157320
def allowed : List Nat := [7, 11, 13, 17, 37, 41, 47, 59, 73, 103, 131]
abbrev gs := gensFor 157320 286 157320
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 157320 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level8 : Covers 157320 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17], [41]]
theorem level72 : Covers 157320 gs 72 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level360 : Covers 157320 gs 360 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words72)
    level72 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words360 : List (List Nat) := [[7, 103], [11, 131]]
theorem level6840 : Covers 157320 gs 6840 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=5) (words:=words360)
    level360 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6840 : List (List Nat) := [[7, 11, 13, 41], [37, 47, 59]]
theorem level157320 : Covers 157320 gs 157320 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=3) (words:=words6840)
    level6840 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 157320 286 = true := check_of_cover (by decide) level157320
end Q157320
namespace Q159030
def allowed : List Nat := [7, 11, 29, 61, 109, 113, 163, 193, 227, 271]
abbrev gs := gensFor 159030 286 159030
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 159030 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 159030 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level54 : Covers 159030 gs 54 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=3) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level270 : Covers 159030 gs 270 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words54)
    level54 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words270 : List (List Nat) := [[271], [7, 193]]
theorem level5130 : Covers 159030 gs 5130 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=2) (words:=words270)
    level270 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words5130 : List (List Nat) := [[113, 227], [29, 29, 61]]
theorem level159030 : Covers 159030 gs 159030 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=5) (words:=words5130)
    level5130 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 159030 286 = true := check_of_cover (by decide) level159030
end Q159030
namespace Q158004
def allowed : List Nat := [5, 13, 17, 23, 29, 67, 89, 107, 109, 179, 223]
abbrev gs := gensFor 158004 286 158004
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 158004 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[23]]
theorem level4 : Covers 158004 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level108 : Covers 158004 gs 108 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=8) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words108 : List (List Nat) := [[109], [5, 5, 13]]
theorem level756 : Covers 158004 gs 756 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words108)
    level108 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words756 : List (List Nat) := [[17, 89]]
theorem level8316 : Covers 158004 gs 8316 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words756)
    level756 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8316 : List (List Nat) := [[5, 179, 223], [29, 67, 107]]
theorem level158004 : Covers 158004 gs 158004 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=4) (words:=words8316)
    level8316 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 158004 286 = true := check_of_cover (by decide) level158004
end Q158004
namespace Q157542
def allowed : List Nat := [5, 13, 17, 19, 23, 107]
abbrev gs := gensFor 157542 286 157542
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 157542 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 157542 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 157542 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [19]]
theorem level42 : Covers 157542 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[5, 17]]
theorem level5082 : Covers 157542 gs 5082 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=121) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q157542_N121
def words5082 : List (List Nat) := [[13, 17, 23], [5, 19, 107]]
theorem level157542 : Covers 157542 gs 157542 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=7) (words:=words5082)
    level5082 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 157542 286 = true := check_of_cover (by decide) level157542
end Q157542
namespace Q157794
def allowed : List Nat := [5, 11, 19, 23, 43, 149]
abbrev gs := gensFor 157794 286 157794
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 157794 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 157794 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 157794 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[19]]
theorem level42 : Covers 157794 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[43], [11, 23]]
theorem level546 : Covers 157794 gs 546 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words546 : List (List Nat) := [[11, 149]]
theorem level157794 : Covers 157794 gs 157794 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=289) (words:=words546)
    level546 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q157794_N289
theorem fallback : checkGen 157794 286 = true := check_of_cover (by decide) level157794
end Q157794
end FM06.Lower.C1
