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

private theorem card243 : Nat.card (ZMod 243)ˣ = 162 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (3 ^ (4 + 1)) = 162
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 3)]
  decide

private theorem card343 : Nat.card (ZMod 343)ˣ = 294 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (7 ^ (2 + 1)) = 294
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 7)]
  decide

private theorem card625 : Nat.card (ZMod 625)ˣ = 500 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (5 ^ (3 + 1)) = 500
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 5)]
  decide

theorem reaches_Q26250_N625 : reachesAll 625 [13] = true := by
  apply reaches_of_primitive_tests (a:=13) (by decide) (by decide) (by decide)
  rw [card625]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5 * (5)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q26250_N625

theorem reaches_Q26280_N73 : reachesAll 73 [59] = true := by
  apply reaches_of_primitive_tests (a:=59) (by decide) (by decide) (by decide)
  rw [card73]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (3 * (3)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q26280_N73

theorem reaches_Q26460_N49 : reachesAll 49 [3] = true := by
  apply reaches_of_primitive_tests (a:=3) (by decide) (by decide) (by decide)
  rw [card49]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q26460_N49

theorem reaches_Q26550_N59 : reachesAll 59 [38] = true := by
  apply reaches_of_primitive_tests (a:=38) (by decide) (by decide) (by decide)
  rw [card59]
  intro p hp hd
  have expanded : p ∣ 2 * (29) := hd
  have possible : p = 2 ∨ p = 29 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 29))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q26550_N59

theorem reaches_Q26640_N37 : reachesAll 37 [18] = true := by
  apply reaches_of_primitive_tests (a:=18) (by decide) (by decide) (by decide)
  rw [card37]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (3))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q26640_N37

theorem reaches_Q26670_N127 : reachesAll 127 [118] = true := by
  apply reaches_of_primitive_tests (a:=118) (by decide) (by decide) (by decide)
  rw [card127]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (7))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q26670_N127

theorem reaches_Q26700_N89 : reachesAll 89 [46] = true := by
  apply reaches_of_primitive_tests (a:=46) (by decide) (by decide) (by decide)
  rw [card89]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (11))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q26700_N89

theorem reaches_Q26730_N243 : reachesAll 243 [119] = true := by
  apply reaches_of_primitive_tests (a:=119) (by decide) (by decide) (by decide)
  rw [card243]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (3 * (3)))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q26730_N243

theorem reaches_Q26754_N343 : reachesAll 343 [213] = true := by
  apply reaches_of_primitive_tests (a:=213) (by decide) (by decide) (by decide)
  rw [card343]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7 * (7))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 7 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q26754_N343

theorem reaches_Q26790_N47 : reachesAll 47 [13] = true := by
  apply reaches_of_primitive_tests (a:=13) (by decide) (by decide) (by decide)
  rw [card47]
  intro p hp hd
  have expanded : p ∣ 2 * (23) := hd
  have possible : p = 2 ∨ p = 23 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q26790_N47

theorem reaches_Q26820_N149 : reachesAll 149 [32] = true := by
  apply reaches_of_primitive_tests (a:=32) (by decide) (by decide) (by decide)
  rw [card149]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (37)) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 37 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 37))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q26820_N149

theorem reaches_Q26850_N179 : reachesAll 179 [122] = true := by
  apply reaches_of_primitive_tests (a:=122) (by decide) (by decide) (by decide)
  rw [card179]
  intro p hp hd
  have expanded : p ∣ 2 * (89) := hd
  have possible : p = 2 ∨ p = 89 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 89))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q26850_N179

theorem reaches_Q27030_N53 : reachesAll 53 [34] = true := by
  apply reaches_of_primitive_tests (a:=34) (by decide) (by decide) (by decide)
  rw [card53]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (13)) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q27030_N53

theorem reaches_Q27048_N49 : reachesAll 49 [24] = true := by
  apply reaches_of_primitive_tests (a:=24) (by decide) (by decide) (by decide)
  rw [card49]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q27048_N49

theorem reaches_Q27060_N41 : reachesAll 41 [17] = true := by
  apply reaches_of_primitive_tests (a:=17) (by decide) (by decide) (by decide)
  rw [card41]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q27060_N41

theorem reaches_Q27090_N43 : reachesAll 43 [29] = true := by
  apply reaches_of_primitive_tests (a:=29) (by decide) (by decide) (by decide)
  rw [card43]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q27090_N43

theorem reaches_Q27120_N113 : reachesAll 113 [29] = true := by
  apply reaches_of_primitive_tests (a:=29) (by decide) (by decide) (by decide)
  rw [card113]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (2 * (7)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q27120_N113

theorem reaches_Q27150_N181 : reachesAll 181 [124] = true := by
  apply reaches_of_primitive_tests (a:=124) (by decide) (by decide) (by decide)
  rw [card181]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (3 * (5)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q27150_N181

theorem reaches_Q27180_N151 : reachesAll 151 [30] = true := by
  apply reaches_of_primitive_tests (a:=30) (by decide) (by decide) (by decide)
  rw [card151]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q27180_N151

theorem reaches_Q27258_N59 : reachesAll 59 [40] = true := by
  apply reaches_of_primitive_tests (a:=40) (by decide) (by decide) (by decide)
  rw [card59]
  intro p hp hd
  have expanded : p ∣ 2 * (29) := hd
  have possible : p = 2 ∨ p = 29 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 29))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q27258_N59

theorem reaches_Q27270_N101 : reachesAll 101 [38] = true := by
  apply reaches_of_primitive_tests (a:=38) (by decide) (by decide) (by decide)
  rw [card101]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q27270_N101

theorem reaches_Q27390_N83 : reachesAll 83 [74] = true := by
  apply reaches_of_primitive_tests (a:=74) (by decide) (by decide) (by decide)
  rw [card83]
  intro p hp hd
  have expanded : p ∣ 2 * (41) := hd
  have possible : p = 2 ∨ p = 41 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 41))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q27390_N83

theorem reaches_Q27450_N61 : reachesAll 61 [30] = true := by
  apply reaches_of_primitive_tests (a:=30) (by decide) (by decide) (by decide)
  rw [card61]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q27450_N61

theorem reaches_Q27510_N131 : reachesAll 131 [82] = true := by
  apply reaches_of_primitive_tests (a:=82) (by decide) (by decide) (by decide)
  rw [card131]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (13)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q27510_N131

theorem reaches_Q27540_N81 : reachesAll 81 [29] = true := by
  apply reaches_of_primitive_tests (a:=29) (by decide) (by decide) (by decide)
  rw [card81]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (3))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q27540_N81

theorem reaches_Q27552_N41 : reachesAll 41 [15] = true := by
  apply reaches_of_primitive_tests (a:=15) (by decide) (by decide) (by decide)
  rw [card41]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q27552_N41

theorem reaches_Q27588_N121 : reachesAll 121 [13] = true := by
  apply reaches_of_primitive_tests (a:=13) (by decide) (by decide) (by decide)
  rw [card121]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (11)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q27588_N121

theorem reaches_Q27690_N71 : reachesAll 71 [67] = true := by
  apply reaches_of_primitive_tests (a:=67) (by decide) (by decide) (by decide)
  rw [card71]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (7)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q27690_N71

theorem reaches_Q27750_N125 : reachesAll 125 [13] = true := by
  apply reaches_of_primitive_tests (a:=13) (by decide) (by decide) (by decide)
  rw [card125]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q27750_N125

theorem reaches_Q27810_N103 : reachesAll 103 [51] = true := by
  apply reaches_of_primitive_tests (a:=51) (by decide) (by decide) (by decide)
  rw [card103]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (17)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 17 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q27810_N103

theorem reaches_Q28140_N67 : reachesAll 67 [34] = true := by
  apply reaches_of_primitive_tests (a:=34) (by decide) (by decide) (by decide)
  rw [card67]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (11)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q28140_N67

theorem reaches_Q28182_N61 : reachesAll 61 [10] = true := by
  apply reaches_of_primitive_tests (a:=10) (by decide) (by decide) (by decide)
  rw [card61]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q28182_N61

theorem reaches_Q28200_N47 : reachesAll 47 [23] = true := by
  apply reaches_of_primitive_tests (a:=23) (by decide) (by decide) (by decide)
  rw [card47]
  intro p hp hd
  have expanded : p ∣ 2 * (23) := hd
  have possible : p = 2 ∨ p = 23 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q28200_N47

end FM06.OrderWitness
namespace FM06.Lower.C0.Chunk0After24580
open LLS.Check Ankeny.Checker FM06.Search
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q26220
def allowed : List Nat := [7, 13, 17, 61, 163, 181]
abbrev gs := gensFor 26220 207 26220
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 26220 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 26220 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 26220 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 26220 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61], [181]]
theorem level1140 : Covers 26220 gs 1140 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1140 : List (List Nat) := [[7, 163]]
theorem level26220 : Covers 26220 gs 26220 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=11) (words:=words1140)
    level1140 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 26220 207 = true := check_of_cover (by decide) level26220
end Q26220
namespace Q26250
def allowed : List Nat := [11, 13, 19, 31, 73]
abbrev gs := gensFor 26250 207 26250
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 26250 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 26250 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 26250 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level3750 : Covers 26250 gs 3750 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=625) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q26250_N625
def words3750 : List (List Nat) := [[11, 11, 31], [19, 73, 73]]
theorem level26250 : Covers 26250 gs 26250 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words3750)
    level3750 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 26250 207 = true := check_of_cover (by decide) level26250
end Q26250
namespace Q26280
def allowed : List Nat := [7, 11, 17, 23, 31, 41, 47]
abbrev gs := gensFor 26280 207 26280
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 26280 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level8 : Covers 26280 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17], [41]]
theorem level72 : Covers 26280 gs 72 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words72 : List (List Nat) := [[7, 31]]
theorem level360 : Covers 26280 gs 360 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words72)
    level72 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words360 : List (List Nat) := [[23, 47]]
theorem level26280 : Covers 26280 gs 26280 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=73) (words:=words360)
    level360 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q26280_N73
theorem fallback : checkGen 26280 207 = true := check_of_cover (by decide) level26280
end Q26280
namespace Q26334
def allowed : List Nat := [5, 37, 47, 59, 73, 83, 127, 167]
abbrev gs := gensFor 26334 207 26334
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 26334 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 26334 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level18 : Covers 26334 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[37], [73]]
theorem level126 : Covers 26334 gs 126 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words126 : List (List Nat) := [[127]]
theorem level1386 : Covers 26334 gs 1386 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words126)
    level126 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1386 : List (List Nat) := [[47, 59], [83, 167]]
theorem level26334 : Covers 26334 gs 26334 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=4) (words:=words1386)
    level1386 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 26334 207 = true := check_of_cover (by decide) level26334
end Q26334
namespace Q26390
def allowed : List Nat := [3, 11, 31, 37, 41, 71]
abbrev gs := gensFor 26390 207 26390
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 26390 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 26390 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[3]]
theorem level10 : Covers 26390 gs 10 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words10 : List (List Nat) := [[11], [31]]
theorem level70 : Covers 26390 gs 70 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words10)
    level10 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words70 : List (List Nat) := [[71]]
theorem level910 : Covers 26390 gs 910 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=6) (words:=words70)
    level70 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words910 : List (List Nat) := [[3, 37, 41]]
theorem level26390 : Covers 26390 gs 26390 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=13) (words:=words910)
    level910 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 26390 207 = true := check_of_cover (by decide) level26390
end Q26390
namespace Q26400
def allowed : List Nat := [7, 13, 17, 23, 59, 67, 97]
abbrev gs := gensFor 26400 207 26400
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 26400 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [13]]
theorem level32 : Covers 26400 gs 32 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=32) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words32 : List (List Nat) := [[7, 23]]
theorem level96 : Covers 26400 gs 96 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words32)
    level32 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words96 : List (List Nat) := [[97]]
theorem level2400 : Covers 26400 gs 2400 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=9) (words:=words96)
    level96 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2400 : List (List Nat) := [[7, 7, 7, 7], [17, 59, 67]]
theorem level26400 : Covers 26400 gs 26400 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=1) (words:=words2400)
    level2400 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 26400 207 = true := check_of_cover (by decide) level26400
end Q26400
namespace Q26418
def allowed : List Nat := [5, 11, 13, 19, 29, 43, 59, 197]
abbrev gs := gensFor 26418 207 26418
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 26418 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 26418 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 26418 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [19]]
theorem level42 : Covers 26418 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[43], [5, 59]]
theorem level714 : Covers 26418 gs 714 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=2) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words714 : List (List Nat) := [[5, 11, 13], [29, 197]]
theorem level26418 : Covers 26418 gs 26418 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=37) (rounds:=3) (words:=words714)
    level714 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 26418 207 = true := check_of_cover (by decide) level26418
end Q26418
namespace Q26460
def allowed : List Nat := [11, 13, 17, 23, 47, 89, 109]
abbrev gs := gensFor 26460 207 26460
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 26460 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 26460 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level108 : Covers 26460 gs 108 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=2) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words108 : List (List Nat) := [[109], [17, 89]]
theorem level540 : Covers 26460 gs 540 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words108)
    level108 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words540 : List (List Nat) := [[23, 47]]
theorem level26460 : Covers 26460 gs 26460 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=49) (words:=words540)
    level540 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q26460_N49
theorem fallback : checkGen 26460 207 = true := check_of_cover (by decide) level26460
end Q26460
namespace Q26520
def allowed : List Nat := [7, 11, 31, 41, 73, 103, 151]
abbrev gs := gensFor 26520 207 26520
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 26520 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level8 : Covers 26520 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level24 : Covers 26520 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[7, 7], [73]]
theorem level120 : Covers 26520 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[11, 11], [7, 103]]
theorem level1560 : Covers 26520 gs 1560 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1560 : List (List Nat) := [[31, 151]]
theorem level26520 : Covers 26520 gs 26520 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words1560)
    level1560 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 26520 207 = true := check_of_cover (by decide) level26520
end Q26520
namespace Q26550
def allowed : List Nat := [7, 11, 19, 37, 41]
abbrev gs := gensFor 26550 207 26550
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 26550 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 26550 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level18 : Covers 26550 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level450 : Covers 26550 gs 450 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=3) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words450 : List (List Nat) := [[11, 41]]
theorem level26550 : Covers 26550 gs 26550 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=59) (words:=words450)
    level450 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q26550_N59
theorem fallback : checkGen 26550 207 = true := check_of_cover (by decide) level26550
end Q26550
namespace Q26598
def allowed : List Nat := [5, 7, 17, 67, 101]
abbrev gs := gensFor 26598 207 26598
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 26598 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 26598 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 26598 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level66 : Covers 26598 gs 66 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words66 : List (List Nat) := [[67]]
theorem level858 : Covers 26598 gs 858 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words66)
    level66 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words858 : List (List Nat) := [[17, 101]]
theorem level26598 : Covers 26598 gs 26598 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=14) (words:=words858)
    level858 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 26598 207 = true := check_of_cover (by decide) level26598
end Q26598
namespace Q26640
def allowed : List Nat := [7, 11, 17, 23, 103]
abbrev gs := gensFor 26640 207 26640
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 26640 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level16 : Covers 26640 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17], [7, 7]]
theorem level144 : Covers 26640 gs 144 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words144 : List (List Nat) := [[17, 17], [7, 17, 23]]
theorem level720 : Covers 26640 gs 720 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words144)
    level144 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words720 : List (List Nat) := [[7, 103]]
theorem level26640 : Covers 26640 gs 26640 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=37) (words:=words720)
    level720 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q26640_N37
theorem fallback : checkGen 26640 207 = true := check_of_cover (by decide) level26640
end Q26640
namespace Q26670
def allowed : List Nat := [11, 13, 31, 97]
abbrev gs := gensFor 26670 207 26670
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 26670 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 26670 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 26670 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 26670 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 26670 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[13, 97]]
theorem level26670 : Covers 26670 gs 26670 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=127) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q26670_N127
theorem fallback : checkGen 26670 207 = true := check_of_cover (by decide) level26670
end Q26670
namespace Q26700
def allowed : List Nat := [7, 13, 17, 19, 53, 79]
abbrev gs := gensFor 26700 207 26700
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 26700 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 26700 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 26700 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level300 : Covers 26700 gs 300 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=9) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words300 : List (List Nat) := [[17, 53, 19, 79]]
theorem level26700 : Covers 26700 gs 26700 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=89) (words:=words300)
    level300 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q26700_N89
theorem fallback : checkGen 26700 207 = true := check_of_cover (by decide) level26700
end Q26700
namespace Q26712
def allowed : List Nat := [5, 11, 17, 37, 73, 89, 101, 109]
abbrev gs := gensFor 26712 207 26712
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 26712 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [11]]
theorem level8 : Covers 26712 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17], [5, 5]]
theorem level72 : Covers 26712 gs 72 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level504 : Covers 26712 gs 504 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words72)
    level72 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words504 : List (List Nat) := [[5, 101], [17, 89], [37, 109]]
theorem level26712 : Covers 26712 gs 26712 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=53) (rounds:=3) (words:=words504)
    level504 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 26712 207 = true := check_of_cover (by decide) level26712
end Q26712
namespace Q26730
def allowed : List Nat := [7, 17, 23, 31, 41, 67, 83, 139]
abbrev gs := gensFor 26730 207 26730
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 26730 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 26730 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7, 17]]
theorem level486 : Covers 26730 gs 486 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=243) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q26730_N243
def words486 : List (List Nat) := [[7, 139]]
theorem level2430 : Covers 26730 gs 2430 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words486)
    level486 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2430 : List (List Nat) := [[17, 31, 83], [23, 41, 67]]
theorem level26730 : Covers 26730 gs 26730 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words2430)
    level2430 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 26730 207 = true := check_of_cover (by decide) level26730
end Q26730
namespace Q26754
def allowed : List Nat := [5, 19, 23, 29, 71, 179]
abbrev gs := gensFor 26754 207 26754
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 26754 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 26754 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 26754 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[19, 5, 5, 5, 5]]
theorem level2058 : Covers 26754 gs 2058 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=343) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q26754_N343
def words2058 : List (List Nat) := [[29, 71], [23, 179]]
theorem level26754 : Covers 26754 gs 26754 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words2058)
    level2058 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 26754 207 = true := check_of_cover (by decide) level26754
end Q26754
namespace Q26790
def allowed : List Nat := [7, 11, 31, 61, 163]
abbrev gs := gensFor 26790 207 26790
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 26790 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 26790 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 26790 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 26790 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level570 : Covers 26790 gs 570 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=2) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words570 : List (List Nat) := [[7, 163]]
theorem level26790 : Covers 26790 gs 26790 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=47) (words:=words570)
    level570 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q26790_N47
theorem fallback : checkGen 26790 207 = true := check_of_cover (by decide) level26790
end Q26790
namespace Q26796
def allowed : List Nat := [5, 13, 17, 19, 37]
abbrev gs := gensFor 26796 207 26796
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 26796 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 26796 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 26796 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13], [5, 5]]
theorem level84 : Covers 26796 gs 84 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words84 : List (List Nat) := [[5, 17]]
theorem level924 : Covers 26796 gs 924 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words84)
    level84 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words924 : List (List Nat) := [[5, 5, 37]]
theorem level26796 : Covers 26796 gs 26796 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=14) (words:=words924)
    level924 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 26796 207 = true := check_of_cover (by decide) level26796
end Q26796
namespace Q26820
def allowed : List Nat := [7, 13, 17, 37, 181]
abbrev gs := gensFor 26820 207 26820
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 26820 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 26820 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level36 : Covers 26820 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 26820 gs 180 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words180 : List (List Nat) := [[181]]
theorem level26820 : Covers 26820 gs 26820 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=149) (words:=words180)
    level180 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q26820_N149
theorem fallback : checkGen 26820 207 = true := check_of_cover (by decide) level26820
end Q26820
namespace Q26850
def allowed : List Nat := [7, 11, 13, 43]
abbrev gs := gensFor 26850 207 26850
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 26850 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 26850 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 26850 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7], [13]]
theorem level150 : Covers 26850 gs 150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words150 : List (List Nat) := [[7, 43]]
theorem level26850 : Covers 26850 gs 26850 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=179) (words:=words150)
    level150 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q26850_N179
theorem fallback : checkGen 26850 207 = true := check_of_cover (by decide) level26850
end Q26850
namespace Q26880
def allowed : List Nat := [11, 13, 23, 29, 53, 163, 167]
abbrev gs := gensFor 26880 208 26880
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 26880 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
def gens1 : List Nat := words1.map fun w => w.prod % 256
theorem sweep1_1 : FM06.Chunk0.sweep 256 gens1 2 = 748289563087643904821530304093474150954233896118274 := by decide +kernel
theorem mask1_1 : FM06.Chunk0.closeN 256 gens1 1 2 = 748289563087643904821530304093474150954233896118274 := by
  exact sweep1_1
theorem sweep1_2 : FM06.Chunk0.sweep 256 gens1 748289563087643904821530304093474150954233896118274 = 56539375672374982607318569400753516322375960025049364904958253777865943042 := by decide +kernel
theorem mask1_2 : FM06.Chunk0.closeN 256 gens1 2 2 = 56539375672374982607318569400753516322375960025049364904958253777865943042 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_1, sweep1_2]
theorem sweep1_3 : FM06.Chunk0.sweep 256 gens1 56539375672374982607318569400753516322375960025049364904958253777865943042 = 57966719637835689050425138479073893814642905645366888760291976459186656651266 := by decide +kernel
theorem mask1_3 : FM06.Chunk0.closeN 256 gens1 3 2 = 57966719637835689050425138479073893814642905645366888760291976459186656651266 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_2, sweep1_3]
theorem sweep1_4 : FM06.Chunk0.sweep 256 gens1 57966719637835689050425138479073893814642905645366888760291976459186656651266 = 57971416276224680280411756719516334085560878985264890125410149517928467409410 := by decide +kernel
theorem mask1_4 : FM06.Chunk0.closeN 256 gens1 4 2 = 57971416276224680280411756719516334085560878985264890125410149517928467409410 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_3, sweep1_4]
theorem sweep1_5 : FM06.Chunk0.sweep 256 gens1 57971416276224680280411756719516334085560878985264890125410149517928467409410 = 59102212201189527424682725668582653722659988914242731417874569403824702401194 := by decide +kernel
theorem mask1_5 : FM06.Chunk0.closeN 256 gens1 5 2 = 59102212201189527424682725668582653722659988914242731417874569403824702401194 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_4, sweep1_5]
theorem sweep1_6 : FM06.Chunk0.sweep 256 gens1 59102212201189527424682725668582653722659988914242731417874569403824702401194 = 62720715003546272521100950213039283420521241693888638854706191337619611888298 := by decide +kernel
theorem mask1_6 : FM06.Chunk0.closeN 256 gens1 6 2 = 62720715003546272521100950213039283420521241693888638854706191337619611888298 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_5, sweep1_6]
theorem sweep1_7 : FM06.Chunk0.sweep 256 gens1 62720715003546272521100950213039283420521241693888638854706191337619611888298 = 77194726158210796949047323339125271902179989777093709359638389338608753093290 := by decide +kernel
theorem mask1_7 : FM06.Chunk0.closeN 256 gens1 7 2 = 77194726158210796949047323339125271902179989777093709359638389338608753093290 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_6, sweep1_7]
theorem level256 : Covers 26880 gs 256 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=256) (rounds:=7) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by change FM06.Chunk0.coversUnits 256 (FM06.Chunk0.closeN 256 gens1 7 2) = true; rw [mask1_7]; decide +kernel)
def words256 : List (List Nat) := [[11, 163]]
theorem level768 : Covers 26880 gs 768 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words256)
    level256 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words768 : List (List Nat) := [[29, 53]]
theorem level3840 : Covers 26880 gs 3840 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words768)
    level768 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words3840 : List (List Nat) := [[23, 167]]
theorem level26880 : Covers 26880 gs 26880 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words3840)
    level3840 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 26880 208 = true := check_of_cover (by decide) level26880
end Q26880
namespace Q26910
def allowed : List Nat := [7, 11, 19, 31, 37, 97, 103, 151, 181, 193]
abbrev gs := gensFor 26910 208 26910
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 26910 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 26910 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level18 : Covers 26910 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 26910 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[181], [19, 19], [7, 103]]
theorem level1170 : Covers 26910 gs 1170 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1170 : List (List Nat) := [[31, 151], [97, 193]]
theorem level26910 : Covers 26910 gs 26910 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=5) (words:=words1170)
    level1170 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 26910 208 = true := check_of_cover (by decide) level26910
end Q26910
namespace Q26928
def allowed : List Nat := [5, 7, 13, 29, 97]
abbrev gs := gensFor 26928 208 26928
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 26928 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [7]]
theorem level16 : Covers 26928 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[7, 7], [5, 13]]
theorem level144 : Covers 26928 gs 144 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words144 : List (List Nat) := [[5, 29]]
theorem level1584 : Covers 26928 gs 1584 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words144)
    level144 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1584 : List (List Nat) := [[7, 7, 97]]
theorem level26928 : Covers 26928 gs 26928 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=8) (words:=words1584)
    level1584 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 26928 208 = true := check_of_cover (by decide) level26928
end Q26928
namespace Q26970
def allowed : List Nat := [7, 11, 13, 61, 67]
abbrev gs := gensFor 26970 208 26970
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 26970 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 26970 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 26970 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 26970 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level870 : Covers 26970 gs 870 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=13) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words870 : List (List Nat) := [[13, 67]]
theorem level26970 : Covers 26970 gs 26970 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=15) (words:=words870)
    level870 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 26970 208 = true := check_of_cover (by decide) level26970
end Q26970
namespace Q27030
def allowed : List Nat := [7, 11, 31, 73]
abbrev gs := gensFor 27030 208 27030
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 27030 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 27030 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 27030 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 27030 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level510 : Covers 27030 gs 510 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=8) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words510 : List (List Nat) := [[7, 73]]
theorem level27030 : Covers 27030 gs 27030 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=53) (words:=words510)
    level510 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q27030_N53
theorem fallback : checkGen 27030 208 = true := check_of_cover (by decide) level27030
end Q27030
namespace Q27048
def allowed : List Nat := [5, 11, 13, 17, 73, 107, 181]
abbrev gs := gensFor 27048 208 27048
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 27048 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [11]]
theorem level8 : Covers 27048 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 27048 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level1176 : Covers 27048 gs 1176 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=49) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q27048_N49
def words1176 : List (List Nat) := [[11, 107], [13, 181]]
theorem level27048 : Covers 27048 gs 27048 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=2) (words:=words1176)
    level1176 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 27048 208 = true := check_of_cover (by decide) level27048
end Q27048
namespace Q27060
def allowed : List Nat := [7, 13, 17, 19, 61, 139]
abbrev gs := gensFor 27060 208 27060
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 27060 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 27060 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 27060 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 27060 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level660 : Covers 27060 gs 660 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words660 : List (List Nat) := [[19, 139]]
theorem level27060 : Covers 27060 gs 27060 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=41) (words:=words660)
    level660 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q27060_N41
theorem fallback : checkGen 27060 208 = true := check_of_cover (by decide) level27060
end Q27060
namespace Q27090
def allowed : List Nat := [11, 13, 19, 31, 37, 61, 97, 181]
abbrev gs := gensFor 27090 208 27090
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 27090 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 27090 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 27090 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 27090 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[181], [19, 19]]
theorem level630 : Covers 27090 gs 630 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97, 31, 61]]
theorem level27090 : Covers 27090 gs 27090 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=43) (words:=words630)
    level630 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q27090_N43
theorem fallback : checkGen 27090 208 = true := check_of_cover (by decide) level27090
end Q27090
namespace Q27120
def allowed : List Nat := [7, 11, 13, 17, 37, 97]
abbrev gs := gensFor 27120 208 27120
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 27120 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level16 : Covers 27120 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 27120 gs 48 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words48 : List (List Nat) := [[7, 7], [97]]
theorem level240 : Covers 27120 gs 240 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words48)
    level48 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words240 : List (List Nat) := [[13, 37]]
theorem level27120 : Covers 27120 gs 27120 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=113) (words:=words240)
    level240 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q27120_N113
theorem fallback : checkGen 27120 208 = true := check_of_cover (by decide) level27120
end Q27120
namespace Q27132
def allowed : List Nat := [5, 11, 13, 23, 29, 101, 197]
abbrev gs := gensFor 27132 208 27132
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 27132 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 27132 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 27132 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13], [5, 5]]
theorem level84 : Covers 27132 gs 84 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words84 : List (List Nat) := [[13, 13], [11, 23], [5, 101]]
theorem level1428 : Covers 27132 gs 1428 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=2) (words:=words84)
    level84 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1428 : List (List Nat) := [[29, 197]]
theorem level27132 : Covers 27132 gs 27132 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=8) (words:=words1428)
    level1428 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 27132 208 = true := check_of_cover (by decide) level27132
end Q27132
namespace Q27150
def allowed : List Nat := [7, 11, 13, 43, 151]
abbrev gs := gensFor 27150 208 27150
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 27150 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 27150 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 27150 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7], [13]]
theorem level150 : Covers 27150 gs 150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words150 : List (List Nat) := [[151, 151, 7, 43]]
theorem level27150 : Covers 27150 gs 27150 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=181) (words:=words150)
    level150 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q27150_N181
theorem fallback : checkGen 27150 208 = true := check_of_cover (by decide) level27150
end Q27150
namespace Q27170
def allowed : List Nat := [3, 7, 23, 31, 37, 53, 151]
abbrev gs := gensFor 27170 208 27170
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 27170 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 27170 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[3]]
theorem level10 : Covers 27170 gs 10 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words10 : List (List Nat) := [[3, 7], [31]]
theorem level110 : Covers 27170 gs 110 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=3) (words:=words10)
    level10 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words110 : List (List Nat) := [[3, 37]]
theorem level1430 : Covers 27170 gs 1430 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words110)
    level110 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1430 : List (List Nat) := [[3, 3, 3, 53], [7, 23, 151]]
theorem level27170 : Covers 27170 gs 27170 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=2) (words:=words1430)
    level1430 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 27170 208 = true := check_of_cover (by decide) level27170
end Q27170
namespace Q27180
def allowed : List Nat := [7, 13, 17, 37, 181]
abbrev gs := gensFor 27180 208 27180
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 27180 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 27180 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level36 : Covers 27180 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 27180 gs 180 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words180 : List (List Nat) := [[181]]
theorem level27180 : Covers 27180 gs 27180 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=151) (words:=words180)
    level180 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q27180_N151
theorem fallback : checkGen 27180 208 = true := check_of_cover (by decide) level27180
end Q27180
namespace Q27258
def allowed : List Nat := [5, 13, 17, 19, 37, 43]
abbrev gs := gensFor 27258 208 27258
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 27258 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 27258 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 27258 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [19]]
theorem level42 : Covers 27258 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[43], [5, 17]]
theorem level462 : Covers 27258 gs 462 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words462 : List (List Nat) := [[5, 5, 37]]
theorem level27258 : Covers 27258 gs 27258 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=59) (words:=words462)
    level462 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q27258_N59
theorem fallback : checkGen 27258 208 = true := check_of_cover (by decide) level27258
end Q27258
namespace Q27270
def allowed : List Nat := [7, 11, 109, 163, 193]
abbrev gs := gensFor 27270 208 27270
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 27270 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 27270 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level54 : Covers 27270 gs 54 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=3) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level270 : Covers 27270 gs 270 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words54)
    level54 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words270 : List (List Nat) := [[7, 193]]
theorem level27270 : Covers 27270 gs 27270 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=101) (words:=words270)
    level270 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q27270_N101
theorem fallback : checkGen 27270 208 = true := check_of_cover (by decide) level27270
end Q27270
namespace Q27300
def allowed : List Nat := [11, 17, 29, 37, 53, 79, 191]
abbrev gs := gensFor 27300 208 27300
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 27300 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 27300 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 27300 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level300 : Covers 27300 gs 300 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=10) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words300 : List (List Nat) := [[17, 53]]
theorem level2100 : Covers 27300 gs 2100 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words300)
    level300 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2100 : List (List Nat) := [[11, 191], [11, 29, 79]]
theorem level27300 : Covers 27300 gs 27300 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words2100)
    level2100 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 27300 208 = true := check_of_cover (by decide) level27300
end Q27300
namespace Q27342
def allowed : List Nat := [5, 13, 19, 37, 67, 79]
abbrev gs := gensFor 27342 208 27342
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 27342 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 27342 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level18 : Covers 27342 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level882 : Covers 27342 gs 882 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=5) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words882 : List (List Nat) := [[67, 79], [5, 5, 13, 19]]
theorem level27342 : Covers 27342 gs 27342 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=3) (words:=words882)
    level882 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 27342 208 = true := check_of_cover (by decide) level27342
end Q27342
namespace Q27360
def allowed : List Nat := [7, 11, 17, 23, 37, 43, 67, 97, 109, 131]
abbrev gs := gensFor 27360 208 27360
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 27360 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level32 : Covers 27360 gs 32 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=32) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words32 : List (List Nat) := [[97], [7, 23]]
theorem level288 : Covers 27360 gs 288 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words32)
    level32 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words288 : List (List Nat) := [[17, 17], [37, 109]]
theorem level1440 : Covers 27360 gs 1440 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words288)
    level288 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1440 : List (List Nat) := [[11, 131], [43, 67]]
theorem level27360 : Covers 27360 gs 27360 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words1440)
    level1440 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 27360 208 = true := check_of_cover (by decide) level27360
end Q27360
namespace Q27370
def allowed : List Nat := [3, 11, 31, 37, 71, 193]
abbrev gs := gensFor 27370 208 27370
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 27370 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 27370 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[3]]
theorem level10 : Covers 27370 gs 10 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words10 : List (List Nat) := [[11], [31]]
theorem level70 : Covers 27370 gs 70 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words10)
    level10 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words70 : List (List Nat) := [[71]]
theorem level1190 : Covers 27370 gs 1190 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=8) (words:=words70)
    level70 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1190 : List (List Nat) := [[37, 193]]
theorem level27370 : Covers 27370 gs 27370 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=11) (words:=words1190)
    level1190 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 27370 208 = true := check_of_cover (by decide) level27370
end Q27370
namespace Q27390
def allowed : List Nat := [7, 13, 17, 31, 61, 127]
abbrev gs := gensFor 27390 208 27390
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 27390 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 27390 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 27390 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 27390 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level330 : Covers 27390 gs 330 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words330 : List (List Nat) := [[13, 127]]
theorem level27390 : Covers 27390 gs 27390 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=83) (words:=words330)
    level330 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q27390_N83
theorem fallback : checkGen 27390 208 = true := check_of_cover (by decide) level27390
end Q27390
namespace Q27450
def allowed : List Nat := [7, 11, 17, 19, 37, 41, 53]
abbrev gs := gensFor 27450 208 27450
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 27450 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 27450 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level18 : Covers 27450 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level450 : Covers 27450 gs 450 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=3) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words450 : List (List Nat) := [[11, 41, 17, 53]]
theorem level27450 : Covers 27450 gs 27450 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=61) (words:=words450)
    level450 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q27450_N61
theorem fallback : checkGen 27450 208 = true := check_of_cover (by decide) level27450
end Q27450
namespace Q27456
def allowed : List Nat := [5, 7, 17, 19, 23, 29, 59, 71, 179, 193]
abbrev gs := gensFor 27456 208 27456
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 27456 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [7]]
def gens1 : List Nat := words1.map fun w => w.prod % 64
theorem sweep1_1 : FM06.Chunk0.sweep 64 gens1 2 = 2317814526218601122 := by decide +kernel
theorem mask1_1 : FM06.Chunk0.closeN 64 gens1 1 2 = 2317814526218601122 := by
  exact sweep1_1
theorem sweep1_2 : FM06.Chunk0.sweep 64 gens1 2317814526218601122 = 12261798384146481834 := by decide +kernel
theorem mask1_2 : FM06.Chunk0.closeN 64 gens1 2 2 = 12261798384146481834 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_1, sweep1_2]
theorem sweep1_3 : FM06.Chunk0.sweep 64 gens1 12261798384146481834 = 12297829382338816682 := by decide +kernel
theorem mask1_3 : FM06.Chunk0.closeN 64 gens1 3 2 = 12297829382338816682 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_2, sweep1_3]
theorem sweep1_4 : FM06.Chunk0.sweep 64 gens1 12297829382338816682 = 12297829382473034410 := by decide +kernel
theorem mask1_4 : FM06.Chunk0.closeN 64 gens1 4 2 = 12297829382473034410 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_3, sweep1_4]
theorem level64 : Covers 27456 gs 64 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=64) (rounds:=4) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by change FM06.Chunk0.coversUnits 64 (FM06.Chunk0.closeN 64 gens1 4 2) = true; rw [mask1_4]; decide +kernel)
def words64 : List (List Nat) := [[7, 7, 17]]
theorem level192 : Covers 27456 gs 192 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words64)
    level64 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words192 : List (List Nat) := [[193]]
theorem level2112 : Covers 27456 gs 2112 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words192)
    level192 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2112 : List (List Nat) := [[7, 17, 71], [59, 179], [19, 23, 29]]
theorem level27456 : Covers 27456 gs 27456 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words2112)
    level2112 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 27456 208 = true := check_of_cover (by decide) level27456
end Q27456
namespace Q27510
def allowed : List Nat := [11, 13, 31, 97]
abbrev gs := gensFor 27510 208 27510
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 27510 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 27510 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 27510 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 27510 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 27510 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[13, 97]]
theorem level27510 : Covers 27510 gs 27510 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=131) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q27510_N131
theorem fallback : checkGen 27510 208 = true := check_of_cover (by decide) level27510
end Q27510
namespace Q27540
def allowed : List Nat := [7, 11, 23, 29, 43, 53, 59, 131, 137, 139]
abbrev gs := gensFor 27540 209 27540
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 27540 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 27540 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level324 : Covers 27540 gs 324 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=81) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q27540_N81
def words324 : List (List Nat) := [[11, 59], [7, 139]]
theorem level1620 : Covers 27540 gs 1620 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words324)
    level324 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1620 : List (List Nat) := [[7, 7, 23, 23], [7, 53, 131], [11, 43, 137]]
theorem level27540 : Covers 27540 gs 27540 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=2) (words:=words1620)
    level1620 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 27540 209 = true := check_of_cover (by decide) level27540
end Q27540
namespace Q27552
def allowed : List Nat := [5, 11, 13, 37, 97, 109, 193]
abbrev gs := gensFor 27552 209 27552
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 27552 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [11]]
theorem level32 : Covers 27552 gs 32 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=32) (rounds:=3) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words32 : List (List Nat) := [[5, 13]]
theorem level96 : Covers 27552 gs 96 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words32)
    level32 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words96 : List (List Nat) := [[97], [193]]
theorem level672 : Covers 27552 gs 672 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words96)
    level96 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words672 : List (List Nat) := [[37, 109]]
theorem level27552 : Covers 27552 gs 27552 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=41) (words:=words672)
    level672 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q27552_N41
theorem fallback : checkGen 27552 209 = true := check_of_cover (by decide) level27552
end Q27552
namespace Q27588
def allowed : List Nat := [5, 7, 13, 37, 83, 157]
abbrev gs := gensFor 27588 209 27588
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 27588 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 27588 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 27588 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level1452 : Covers 27588 gs 1452 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=121) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q27588_N121
def words1452 : List (List Nat) := [[5, 7, 83], [37, 157]]
theorem level27588 : Covers 27588 gs 27588 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words1452)
    level1452 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 27588 209 = true := check_of_cover (by decide) level27588
end Q27588
namespace Q27600
def allowed : List Nat := [7, 11, 17, 43, 97, 137]
abbrev gs := gensFor 27600 209 27600
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 27600 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level16 : Covers 27600 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 27600 gs 48 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words48 : List (List Nat) := [[7, 7], [97]]
theorem level1200 : Covers 27600 gs 1200 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=5) (words:=words48)
    level48 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1200 : List (List Nat) := [[7, 7, 7, 7], [11, 43, 137]]
theorem level27600 : Covers 27600 gs 27600 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=2) (words:=words1200)
    level1200 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 27600 209 = true := check_of_cover (by decide) level27600
end Q27600
namespace Q27636
def allowed : List Nat := [5, 11, 13, 19, 31, 67, 79]
abbrev gs := gensFor 27636 209 27636
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 27636 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 27636 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 27636 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13], [5, 5]]
theorem level588 : Covers 27636 gs 588 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=5) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words588 : List (List Nat) := [[19, 31], [67, 79]]
theorem level27636 : Covers 27636 gs 27636 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=47) (rounds:=5) (words:=words588)
    level588 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 27636 209 = true := check_of_cover (by decide) level27636
end Q27636
namespace Q27690
def allowed : List Nat := [7, 11, 31, 47, 61, 83]
abbrev gs := gensFor 27690 209 27690
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 27690 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 27690 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 27690 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 27690 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level390 : Covers 27690 gs 390 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words390 : List (List Nat) := [[47, 83]]
theorem level27690 : Covers 27690 gs 27690 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=71) (words:=words390)
    level390 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q27690_N71
theorem fallback : checkGen 27690 209 = true := check_of_cover (by decide) level27690
end Q27690
namespace Q27720
def allowed : List Nat := [13, 17, 19, 23, 41, 47, 59, 71, 73]
abbrev gs := gensFor 27720 209 27720
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 27720 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level8 : Covers 27720 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17], [41]]
theorem level72 : Covers 27720 gs 72 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level360 : Covers 27720 gs 360 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words72)
    level72 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words360 : List (List Nat) := [[19, 19], [23, 47]]
theorem level2520 : Covers 27720 gs 2520 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words360)
    level360 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2520 : List (List Nat) := [[71, 71], [13, 23, 59]]
theorem level27720 : Covers 27720 gs 27720 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words2520)
    level2520 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 27720 209 = true := check_of_cover (by decide) level27720
end Q27720
namespace Q27750
def allowed : List Nat := [11, 13, 19, 31, 79]
abbrev gs := gensFor 27750 209 27750
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 27750 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 27750 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 27750 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level750 : Covers 27750 gs 750 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=125) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q27750_N125
def words750 : List (List Nat) := [[19, 79], [11, 11, 31]]
theorem level27750 : Covers 27750 gs 27750 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=37) (rounds:=5) (words:=words750)
    level750 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 27750 209 = true := check_of_cover (by decide) level27750
end Q27750
namespace Q27810
def allowed : List Nat := [7, 11, 23, 47, 109, 163]
abbrev gs := gensFor 27810 209 27810
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 27810 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 27810 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level54 : Covers 27810 gs 54 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=3) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level270 : Covers 27810 gs 270 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words54)
    level54 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words270 : List (List Nat) := [[23, 47]]
theorem level27810 : Covers 27810 gs 27810 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=103) (words:=words270)
    level270 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q27810_N103
theorem fallback : checkGen 27810 209 = true := check_of_cover (by decide) level27810
end Q27810
namespace Q27840
def allowed : List Nat := [7, 11, 17, 31, 43, 67, 193]
abbrev gs := gensFor 27840 209 27840
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 27840 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level64 : Covers 27840 gs 64 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=64) (rounds:=3) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words64 : List (List Nat) := [[7, 7, 17]]
theorem level192 : Covers 27840 gs 192 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words64)
    level64 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words192 : List (List Nat) := [[193]]
theorem level960 : Covers 27840 gs 960 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words192)
    level192 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words960 : List (List Nat) := [[31, 31], [43, 67]]
theorem level27840 : Covers 27840 gs 27840 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=3) (words:=words960)
    level960 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 27840 209 = true := check_of_cover (by decide) level27840
end Q27840
namespace Q27846
def allowed : List Nat := [5, 11, 19, 23, 127, 149]
abbrev gs := gensFor 27846 209 27846
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 27846 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 27846 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level18 : Covers 27846 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19]]
theorem level126 : Covers 27846 gs 126 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words126 : List (List Nat) := [[127], [11, 23]]
theorem level1638 : Covers 27846 gs 1638 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words126)
    level126 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1638 : List (List Nat) := [[11, 149]]
theorem level27846 : Covers 27846 gs 27846 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words1638)
    level1638 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 27846 209 = true := check_of_cover (by decide) level27846
end Q27846
namespace Q27900
def allowed : List Nat := [7, 11, 13, 17, 37, 53, 107, 127, 163]
abbrev gs := gensFor 27900 209 27900
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 27900 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 27900 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level36 : Covers 27900 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level900 : Covers 27900 gs 900 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=10) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words900 : List (List Nat) := [[17, 53], [11, 13, 107], [127, 163]]
theorem level27900 : Covers 27900 gs 27900 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=2) (words:=words900)
    level900 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 27900 209 = true := check_of_cover (by decide) level27900
end Q27900
namespace Q27930
def allowed : List Nat := [11, 13, 17, 31, 61, 173]
abbrev gs := gensFor 27930 209 27930
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 27930 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 27930 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 27930 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 27930 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level1470 : Covers 27930 gs 1470 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=4) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1470 : List (List Nat) := [[17, 173]]
theorem level27930 : Covers 27930 gs 27930 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=9) (words:=words1470)
    level1470 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 27930 209 = true := check_of_cover (by decide) level27930
end Q27930
namespace Q27972
def allowed : List Nat := [5, 11, 13, 17, 67, 79, 89, 109]
abbrev gs := gensFor 27972 209 27972
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 27972 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 27972 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level108 : Covers 27972 gs 108 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=8) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words108 : List (List Nat) := [[109], [5, 5, 13]]
theorem level756 : Covers 27972 gs 756 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words108)
    level108 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words756 : List (List Nat) := [[17, 89], [5, 5, 11, 11], [67, 79]]
theorem level27972 : Covers 27972 gs 27972 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=37) (rounds:=2) (words:=words756)
    level756 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 27972 209 = true := check_of_cover (by decide) level27972
end Q27972
namespace Q28014
def allowed : List Nat := [5, 11, 13, 17, 19, 31, 43]
abbrev gs := gensFor 28014 209 28014
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 28014 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 28014 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 28014 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [19]]
theorem level42 : Covers 28014 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[43]]
theorem level966 : Covers 28014 gs 966 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=10) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words966 : List (List Nat) := [[11, 17, 31]]
theorem level28014 : Covers 28014 gs 28014 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=14) (words:=words966)
    level966 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 28014 209 = true := check_of_cover (by decide) level28014
end Q28014
namespace Q28050
def allowed : List Nat := [7, 13, 23, 41, 127, 151]
abbrev gs := gensFor 28050 209 28050
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 28050 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 28050 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 28050 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7], [13]]
theorem level150 : Covers 28050 gs 150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words150 : List (List Nat) := [[151]]
theorem level1650 : Covers 28050 gs 1650 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words150)
    level150 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1650 : List (List Nat) := [[13, 127], [7, 23, 41]]
theorem level28050 : Covers 28050 gs 28050 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=2) (words:=words1650)
    level1650 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 28050 209 = true := check_of_cover (by decide) level28050
end Q28050
namespace Q28080
def allowed : List Nat := [7, 11, 17, 19, 29, 97, 107, 149]
abbrev gs := gensFor 28080 209 28080
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 28080 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level16 : Covers 28080 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17], [7, 7]]
theorem level432 : Covers 28080 gs 432 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=3) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words432 : List (List Nat) := [[7, 7, 97]]
theorem level2160 : Covers 28080 gs 2160 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words432)
    level432 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2160 : List (List Nat) := [[29, 149], [17, 19, 107]]
theorem level28080 : Covers 28080 gs 28080 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words2160)
    level2160 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 28080 209 = true := check_of_cover (by decide) level28080
end Q28080
namespace Q28140
def allowed : List Nat := [11, 13, 17, 43, 61, 127]
abbrev gs := gensFor 28140 209 28140
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 28140 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 28140 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 28140 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 28140 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 28140 gs 420 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words420 : List (List Nat) := [[43, 127]]
theorem level28140 : Covers 28140 gs 28140 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=67) (words:=words420)
    level420 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q28140_N67
theorem fallback : checkGen 28140 209 = true := check_of_cover (by decide) level28140
end Q28140
namespace Q28182
def allowed : List Nat := [5, 13, 17, 19, 37, 43]
abbrev gs := gensFor 28182 209 28182
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 28182 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 28182 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 28182 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [19]]
theorem level42 : Covers 28182 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[43], [5, 17]]
theorem level462 : Covers 28182 gs 462 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words462 : List (List Nat) := [[5, 5, 37]]
theorem level28182 : Covers 28182 gs 28182 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=61) (words:=words462)
    level462 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q28182_N61
theorem fallback : checkGen 28182 209 = true := check_of_cover (by decide) level28182
end Q28182
namespace Q28200
def allowed : List Nat := [7, 11, 13, 17, 31, 67, 73]
abbrev gs := gensFor 28200 209 28200
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 28200 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level8 : Covers 28200 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 28200 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[7, 7], [73]]
theorem level600 : Covers 28200 gs 600 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=5) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words600 : List (List Nat) := [[13, 31, 67]]
theorem level28200 : Covers 28200 gs 28200 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=47) (words:=words600)
    level600 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q28200_N47
theorem fallback : checkGen 28200 209 = true := check_of_cover (by decide) level28200
end Q28200
namespace Q28210
def allowed : List Nat := [3, 11, 37, 41, 47, 71]
abbrev gs := gensFor 28210 209 28210
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 28210 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 28210 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[3]]
theorem level10 : Covers 28210 gs 10 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words10 : List (List Nat) := [[11], [41]]
theorem level70 : Covers 28210 gs 70 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words10)
    level10 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words70 : List (List Nat) := [[71]]
theorem level910 : Covers 28210 gs 910 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=6) (words:=words70)
    level70 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words910 : List (List Nat) := [[3, 37, 41], [3, 47, 71]]
theorem level28210 : Covers 28210 gs 28210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=5) (words:=words910)
    level910 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 28210 209 = true := check_of_cover (by decide) level28210
end Q28210
end FM06.Lower.C0.Chunk0After24580
