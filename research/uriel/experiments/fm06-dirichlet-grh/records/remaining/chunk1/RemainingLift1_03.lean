import Chunk0Stage

namespace FM06.OrderWitness
open Ankeny.Checker
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096

private theorem card43 : Nat.card (ZMod 43)ˣ = 42 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (43 ^ (0 + 1)) = 42
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 43)]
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

private theorem card71 : Nat.card (ZMod 71)ˣ = 70 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (71 ^ (0 + 1)) = 70
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 71)]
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

private theorem card169 : Nat.card (ZMod 169)ˣ = 156 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (13 ^ (1 + 1)) = 156
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 13)]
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

private theorem card361 : Nat.card (ZMod 361)ˣ = 342 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (19 ^ (1 + 1)) = 342
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 19)]
  decide

theorem reaches_Q147420_N81 : reachesAll 81 [29] = true := by
  apply reaches_of_primitive_tests (a:=29) (by decide) (by decide) (by decide)
  rw [card81]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (3))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q147420_N81

theorem reaches_Q148680_N59 : reachesAll 59 [8] = true := by
  apply reaches_of_primitive_tests (a:=8) (by decide) (by decide) (by decide)
  rw [card59]
  intro p hp hd
  have expanded : p ∣ 2 * (29) := hd
  have possible : p = 2 ∨ p = 29 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 29))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q148680_N59

theorem reaches_Q149100_N71 : reachesAll 71 [42] = true := by
  apply reaches_of_primitive_tests (a:=42) (by decide) (by decide) (by decide)
  rw [card71]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (7)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q149100_N71

theorem reaches_Q149310_N79 : reachesAll 79 [74] = true := by
  apply reaches_of_primitive_tests (a:=74) (by decide) (by decide) (by decide)
  rw [card79]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (13)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q149310_N79

theorem reaches_Q149520_N89 : reachesAll 89 [46] = true := by
  apply reaches_of_primitive_tests (a:=46) (by decide) (by decide) (by decide)
  rw [card89]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (11))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q149520_N89

theorem reaches_Q148470_N101 : reachesAll 101 [12] = true := by
  apply reaches_of_primitive_tests (a:=12) (by decide) (by decide) (by decide)
  rw [card101]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q148470_N101

theorem reaches_Q146790_N233 : reachesAll 233 [96] = true := by
  apply reaches_of_primitive_tests (a:=96) (by decide) (by decide) (by decide)
  rw [card233]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (29))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 29 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 29))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q146790_N233

theorem reaches_Q148830_N121 : reachesAll 121 [61] = true := by
  apply reaches_of_primitive_tests (a:=61) (by decide) (by decide) (by decide)
  rw [card121]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (11)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q148830_N121

theorem reaches_Q146850_N89 : reachesAll 89 [15] = true := by
  apply reaches_of_primitive_tests (a:=15) (by decide) (by decide) (by decide)
  rw [card89]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (11))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q146850_N89

theorem reaches_Q149160_N113 : reachesAll 113 [6] = true := by
  apply reaches_of_primitive_tests (a:=6) (by decide) (by decide) (by decide)
  rw [card113]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (2 * (7)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q149160_N113

theorem reaches_Q147030_N169 : reachesAll 169 [32] = true := by
  apply reaches_of_primitive_tests (a:=32) (by decide) (by decide) (by decide)
  rw [card169]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (13))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q147030_N169

theorem reaches_Q147378_N121 : reachesAll 121 [85] = true := by
  apply reaches_of_primitive_tests (a:=85) (by decide) (by decide) (by decide)
  rw [card121]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (11)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q147378_N121

theorem reaches_Q152460_N121 : reachesAll 121 [51] = true := by
  apply reaches_of_primitive_tests (a:=51) (by decide) (by decide) (by decide)
  rw [card121]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (11)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q152460_N121

theorem reaches_Q152880_N49 : reachesAll 49 [45] = true := by
  apply reaches_of_primitive_tests (a:=45) (by decide) (by decide) (by decide)
  rw [card49]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q152880_N49

theorem reaches_Q149940_N49 : reachesAll 49 [24] = true := by
  apply reaches_of_primitive_tests (a:=24) (by decide) (by decide) (by decide)
  rw [card49]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q149940_N49

theorem reaches_Q151620_N361 : reachesAll 361 [53] = true := by
  apply reaches_of_primitive_tests (a:=53) (by decide) (by decide) (by decide)
  rw [card361]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (19))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 19 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 19))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q151620_N361

theorem reaches_Q152250_N125 : reachesAll 125 [13] = true := by
  apply reaches_of_primitive_tests (a:=13) (by decide) (by decide) (by decide)
  rw [card125]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q152250_N125

theorem reaches_Q151410_N103 : reachesAll 103 [11] = true := by
  apply reaches_of_primitive_tests (a:=11) (by decide) (by decide) (by decide)
  rw [card103]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (17)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 17 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q151410_N103

theorem reaches_Q150360_N179 : reachesAll 179 [98] = true := by
  apply reaches_of_primitive_tests (a:=98) (by decide) (by decide) (by decide)
  rw [card179]
  intro p hp hd
  have expanded : p ∣ 2 * (89) := hd
  have possible : p = 2 ∨ p = 89 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 89))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q150360_N179

theorem reaches_Q152040_N181 : reachesAll 181 [24] = true := by
  apply reaches_of_primitive_tests (a:=24) (by decide) (by decide) (by decide)
  rw [card181]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (3 * (5)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q152040_N181

theorem reaches_Q150570_N239 : reachesAll 239 [86] = true := by
  apply reaches_of_primitive_tests (a:=86) (by decide) (by decide) (by decide)
  rw [card239]
  intro p hp hd
  have expanded : p ∣ 2 * (7 * (17)) := hd
  have possible : p = 2 ∨ p = 7 ∨ p = 17 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q150570_N239

theorem reaches_Q151830_N241 : reachesAll 241 [56] = true := by
  apply reaches_of_primitive_tests (a:=56) (by decide) (by decide) (by decide)
  rw [card241]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (2 * (3 * (5))))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q151830_N241

theorem reaches_Q151470_N81 : reachesAll 81 [23] = true := by
  apply reaches_of_primitive_tests (a:=23) (by decide) (by decide) (by decide)
  rw [card81]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (3))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q151470_N81

theorem reaches_Q150930_N43 : reachesAll 43 [12] = true := by
  apply reaches_of_primitive_tests (a:=12) (by decide) (by decide) (by decide)
  rw [card43]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q150930_N43

end FM06.OrderWitness
namespace FM06.Lower.C1
open LLS.Check Ankeny.Checker FM06.Search
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q147840
def allowed : List Nat := [13, 17, 19, 29, 53, 59, 67, 113, 257]
abbrev gs := gensFor 147840 283 147840
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 147840 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
def gens1 : List Nat := words1.map fun w => w.prod % 128
theorem sweep1_1 : FM06.Chunk0.sweep 128 gens1 2 = 664654562750388644952284714420938754 := by decide +kernel
theorem mask1_1 : FM06.Chunk0.closeN 128 gens1 1 2 = 664654562750388644952284714420938754 := by
  exact sweep1_1
theorem sweep1_2 : FM06.Chunk0.sweep 128 gens1 664654562750388644952284714420938754 = 184140318079456919648803464318177421322 := by decide +kernel
theorem mask1_2 : FM06.Chunk0.closeN 128 gens1 2 2 = 184140318079456919648803464318177421322 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_1, sweep1_2]
theorem sweep1_3 : FM06.Chunk0.sweep 128 gens1 184140318079456919648803464318177421322 = 184319615372789577509955450193148815882 := by decide +kernel
theorem mask1_3 : FM06.Chunk0.closeN 128 gens1 3 2 = 184319615372789577509955450193148815882 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_2, sweep1_3]
theorem sweep1_4 : FM06.Chunk0.sweep 128 gens1 184319615372789577509955450193148815882 = 226854911238525858413999589799311878794 := by decide +kernel
theorem mask1_4 : FM06.Chunk0.closeN 128 gens1 4 2 = 226854911238525858413999589799311878794 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_3, sweep1_4]
theorem sweep1_5 : FM06.Chunk0.sweep 128 gens1 226854911238525858413999589799311878794 = 226854911280625491193152924328846338730 := by decide +kernel
theorem mask1_5 : FM06.Chunk0.closeN 128 gens1 5 2 = 226854911280625491193152924328846338730 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_4, sweep1_5]
theorem sweep1_6 : FM06.Chunk0.sweep 128 gens1 226854911280625491193152924328846338730 = 226854911280625642308916404954512140970 := by decide +kernel
theorem mask1_6 : FM06.Chunk0.closeN 128 gens1 6 2 = 226854911280625642308916404954512140970 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_5, sweep1_6]
theorem level128 : Covers 147840 gs 128 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=128) (rounds:=6) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by change FM06.Chunk0.coversUnits 128 (FM06.Chunk0.closeN 128 gens1 6 2) = true; rw [mask1_6]; decide +kernel)
def words128 : List (List Nat) := [[257]]
theorem level384 : Covers 147840 gs 384 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words128)
    level128 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words384 : List (List Nat) := [[29, 53]]
theorem level1920 : Covers 147840 gs 1920 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words384)
    level384 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1920 : List (List Nat) := [[17, 113]]
theorem level13440 : Covers 147840 gs 13440 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words1920)
    level1920 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words13440 : List (List Nat) := [[17, 59, 67]]
theorem level147840 : Covers 147840 gs 147840 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words13440)
    level13440 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 147840 283 = true := check_of_cover (by decide) level147840
end Q147840
namespace Q147420
def allowed : List Nat := [11, 17, 29, 31, 43, 47, 59, 71, 83, 89, 101, 131, 139, 251]
abbrev gs := gensFor 147420 283 147420
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 147420 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 147420 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level324 : Covers 147420 gs 324 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=81) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q147420_N81
def words324 : List (List Nat) := [[11, 59], [47, 131]]
theorem level1620 : Covers 147420 gs 1620 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words324)
    level324 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1620 : List (List Nat) := [[71, 251], [17, 31, 83]]
theorem level11340 : Covers 147420 gs 11340 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words1620)
    level1620 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words11340 : List (List Nat) := [[11, 89, 139], [43, 47, 101]]
theorem level147420 : Covers 147420 gs 147420 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words11340)
    level11340 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 147420 283 = true := check_of_cover (by decide) level147420
end Q147420
namespace Q147630
def allowed : List Nat := [11, 13, 31, 71, 89, 211, 269, 281]
abbrev gs := gensFor 147630 283 147630
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 147630 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 147630 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 147630 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 147630 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 147630 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level3990 : Covers 147630 gs 3990 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=9) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words3990 : List (List Nat) := [[71, 281], [89, 269]]
theorem level147630 : Covers 147630 gs 147630 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=37) (rounds:=5) (words:=words3990)
    level3990 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 147630 283 = true := check_of_cover (by decide) level147630
end Q147630
namespace Q149730
def allowed : List Nat := [11, 13, 37, 61, 67, 97, 139, 211, 241]
abbrev gs := gensFor 149730 283 149730
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 149730 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 149730 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 149730 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 149730 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level210 : Covers 149730 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[211], [13, 97]]
theorem level4830 : Covers 149730 gs 4830 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=3) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4830 : List (List Nat) := [[139, 139], [13, 61, 67], [13, 37, 241]]
theorem level149730 : Covers 149730 gs 149730 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=2) (words:=words4830)
    level4830 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 149730 283 = true := check_of_cover (by decide) level149730
end Q149730
namespace Q148050
def allowed : List Nat := [11, 17, 19, 23, 37, 41, 109, 137]
abbrev gs := gensFor 148050 283 148050
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 148050 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 148050 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 148050 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level450 : Covers 148050 gs 450 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=3) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words450 : List (List Nat) := [[11, 41]]
theorem level3150 : Covers 148050 gs 3150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words450)
    level450 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words3150 : List (List Nat) := [[23, 137], [17, 17, 109]]
theorem level148050 : Covers 148050 gs 148050 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=47) (rounds:=4) (words:=words3150)
    level3150 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 148050 283 = true := check_of_cover (by decide) level148050
end Q148050
namespace Q148680
def allowed : List Nat := [11, 13, 17, 19, 23, 29, 41, 47, 73, 79]
abbrev gs := gensFor 148680 283 148680
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 148680 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level8 : Covers 148680 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17], [41]]
theorem level72 : Covers 148680 gs 72 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level360 : Covers 148680 gs 360 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words72)
    level72 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words360 : List (List Nat) := [[19, 19], [23, 47]]
theorem level2520 : Covers 148680 gs 2520 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words360)
    level360 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2520 : List (List Nat) := [[11, 29, 79]]
theorem level148680 : Covers 148680 gs 148680 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=59) (words:=words2520)
    level2520 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q148680_N59
theorem fallback : checkGen 148680 283 = true := check_of_cover (by decide) level148680
end Q148680
namespace Q149100
def allowed : List Nat := [11, 13, 17, 53, 191]
abbrev gs := gensFor 149100 283 149100
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 149100 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 149100 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 149100 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level300 : Covers 149100 gs 300 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=9) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words300 : List (List Nat) := [[17, 53]]
theorem level2100 : Covers 149100 gs 2100 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words300)
    level300 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2100 : List (List Nat) := [[11, 191]]
theorem level149100 : Covers 149100 gs 149100 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=71) (words:=words2100)
    level2100 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q149100_N71
theorem fallback : checkGen 149100 283 = true := check_of_cover (by decide) level149100
end Q149100
namespace Q149310
def allowed : List Nat := [11, 31, 61, 109, 163, 271]
abbrev gs := gensFor 149310 283 149310
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 149310 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 149310 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level54 : Covers 149310 gs 54 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=8) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level270 : Covers 149310 gs 270 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words54)
    level54 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words270 : List (List Nat) := [[271]]
theorem level1890 : Covers 149310 gs 1890 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words270)
    level270 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1890 : List (List Nat) := [[31, 61]]
theorem level149310 : Covers 149310 gs 149310 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=79) (words:=words1890)
    level1890 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q149310_N79
theorem fallback : checkGen 149310 283 = true := check_of_cover (by decide) level149310
end Q149310
namespace Q149520
def allowed : List Nat := [11, 13, 17, 47, 97, 241]
abbrev gs := gensFor 149520 283 149520
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 149520 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level16 : Covers 149520 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 149520 gs 48 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words48 : List (List Nat) := [[97]]
theorem level240 : Covers 149520 gs 240 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words48)
    level48 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words240 : List (List Nat) := [[241]]
theorem level1680 : Covers 149520 gs 1680 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words240)
    level240 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1680 : List (List Nat) := [[11, 13, 47]]
theorem level149520 : Covers 149520 gs 149520 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=89) (words:=words1680)
    level1680 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q149520_N89
theorem fallback : checkGen 149520 283 = true := check_of_cover (by decide) level149520
end Q149520
namespace Q148470
def allowed : List Nat := [11, 13, 17, 31, 61, 173]
abbrev gs := gensFor 148470 283 148470
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 148470 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 148470 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 148470 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 148470 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level1470 : Covers 148470 gs 1470 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=4) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1470 : List (List Nat) := [[17, 173]]
theorem level148470 : Covers 148470 gs 148470 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=101) (words:=words1470)
    level1470 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q148470_N101
theorem fallback : checkGen 148470 283 = true := check_of_cover (by decide) level148470
end Q148470
namespace Q146790
def allowed : List Nat := [11, 13, 19, 37, 97, 181, 271]
abbrev gs := gensFor 146790 283 146790
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 146790 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 146790 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 146790 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 146790 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 146790 gs 630 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level146790 : Covers 146790 gs 146790 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=233) (words:=words630)
    level630 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q146790_N233
theorem fallback : checkGen 146790 283 = true := check_of_cover (by decide) level146790
end Q146790
namespace Q148830
def allowed : List Nat := [7, 17, 53, 61, 113, 137, 257]
abbrev gs := gensFor 148830 283 148830
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 148830 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 148830 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 148830 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 148830 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level3630 : Covers 148830 gs 3630 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=121) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q148830_N121
def words3630 : List (List Nat) := [[53, 137], [113, 257]]
theorem level148830 : Covers 148830 gs 148830 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=41) (rounds:=3) (words:=words3630)
    level3630 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 148830 283 = true := check_of_cover (by decide) level148830
end Q148830
namespace Q146850
def allowed : List Nat := [7, 13, 17, 23, 41, 151]
abbrev gs := gensFor 146850 283 146850
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 146850 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 146850 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 146850 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7], [13]]
theorem level150 : Covers 146850 gs 150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words150 : List (List Nat) := [[151]]
theorem level1650 : Covers 146850 gs 1650 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words150)
    level150 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1650 : List (List Nat) := [[7, 23, 41]]
theorem level146850 : Covers 146850 gs 146850 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=89) (words:=words1650)
    level1650 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q146850_N89
theorem fallback : checkGen 146850 283 = true := check_of_cover (by decide) level146850
end Q146850
namespace Q149160
def allowed : List Nat := [7, 13, 17, 19, 73, 233, 241]
abbrev gs := gensFor 149160 283 149160
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 149160 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [13]]
theorem level8 : Covers 149160 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 149160 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[7, 7], [73]]
theorem level120 : Covers 149160 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[241], [19, 19]]
theorem level1320 : Covers 149160 gs 1320 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=3) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1320 : List (List Nat) := [[17, 233]]
theorem level149160 : Covers 149160 gs 149160 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=113) (words:=words1320)
    level1320 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q149160_N113
theorem fallback : checkGen 149160 283 = true := check_of_cover (by decide) level149160
end Q149160
namespace Q148200
def allowed : List Nat := [7, 11, 17, 23, 29, 41, 61, 73, 79, 173, 269]
abbrev gs := gensFor 148200 283 148200
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 148200 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level8 : Covers 148200 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 148200 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[7, 7], [73]]
theorem level600 : Covers 148200 gs 600 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=5) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words600 : List (List Nat) := [[7, 7, 7, 7], [7, 23, 41], [11, 29, 79]]
theorem level7800 : Covers 148200 gs 7800 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words600)
    level600 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words7800 : List (List Nat) := [[29, 269], [17, 61, 173]]
theorem level148200 : Covers 148200 gs 148200 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words7800)
    level7800 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 148200 283 = true := check_of_cover (by decide) level148200
end Q148200
namespace Q147030
def allowed : List Nat := [7, 11, 31, 41, 53, 61]
abbrev gs := gensFor 147030 283 147030
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 147030 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 147030 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 147030 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 147030 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31, 61]]
theorem level5070 : Covers 147030 gs 5070 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=169) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q147030_N169
def words5070 : List (List Nat) := [[7, 41, 53]]
theorem level147030 : Covers 147030 gs 147030 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=13) (words:=words5070)
    level5070 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 147030 283 = true := check_of_cover (by decide) level147030
end Q147030
namespace Q147900
def allowed : List Nat := [7, 11, 13, 41, 43, 101, 107]
abbrev gs := gensFor 147900 283 147900
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 147900 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 147900 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[41]]
theorem level12 : Covers 147900 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level300 : Covers 147900 gs 300 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=9) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words300 : List (List Nat) := [[7, 43]]
theorem level5100 : Covers 147900 gs 5100 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words300)
    level300 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words5100 : List (List Nat) := [[101, 101], [11, 13, 107]]
theorem level147900 : Covers 147900 gs 147900 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=4) (words:=words5100)
    level5100 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 147900 283 = true := check_of_cover (by decide) level147900
end Q147900
namespace Q148770
def allowed : List Nat := [7, 11, 109, 113, 163, 193, 227, 271]
abbrev gs := gensFor 148770 283 148770
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 148770 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 148770 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level54 : Covers 148770 gs 54 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=3) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level270 : Covers 148770 gs 270 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words54)
    level54 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words270 : List (List Nat) := [[271], [7, 193]]
theorem level5130 : Covers 148770 gs 5130 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=2) (words:=words270)
    level270 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words5130 : List (List Nat) := [[113, 227]]
theorem level148770 : Covers 148770 gs 148770 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=13) (words:=words5130)
    level5130 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 148770 283 = true := check_of_cover (by decide) level148770
end Q148770
namespace Q149226
def allowed : List Nat := [5, 13, 37, 43, 73, 127, 173, 227, 241]
abbrev gs := gensFor 149226 283 149226
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 149226 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 149226 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 149226 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [5, 5]]
theorem level42 : Covers 149226 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[43], [127]]
theorem level462 : Covers 149226 gs 462 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words462 : List (List Nat) := [[5, 5, 37]]
theorem level7854 : Covers 149226 gs 7854 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words462)
    level462 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words7854 : List (List Nat) := [[173, 227], [5, 5, 73, 241]]
theorem level149226 : Covers 149226 gs 149226 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=4) (words:=words7854)
    level7854 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 149226 283 = true := check_of_cover (by decide) level149226
end Q149226
namespace Q148764
def allowed : List Nat := [5, 13, 19, 31, 67, 197, 251]
abbrev gs := gensFor 148764 283 148764
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 148764 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 148764 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 148764 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13], [5, 5]]
theorem level588 : Covers 148764 gs 588 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=5) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words588 : List (List Nat) := [[19, 31]]
theorem level6468 : Covers 148764 gs 6468 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words588)
    level588 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6468 : List (List Nat) := [[197, 197], [5, 67, 251]]
theorem level148764 : Covers 148764 gs 148764 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=3) (words:=words6468)
    level6468 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 148764 283 = true := check_of_cover (by decide) level148764
end Q148764
namespace Q147378
def allowed : List Nat := [5, 13, 17, 19, 23]
abbrev gs := gensFor 147378 283 147378
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 147378 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 147378 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 147378 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [19]]
theorem level42 : Covers 147378 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[5, 17]]
theorem level5082 : Covers 147378 gs 5082 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=121) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q147378_N121
def words5082 : List (List Nat) := [[13, 17, 23]]
theorem level147378 : Covers 147378 gs 147378 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=14) (words:=words5082)
    level5082 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 147378 283 = true := check_of_cover (by decide) level147378
end Q147378
namespace Q148512
def allowed : List Nat := [5, 11, 97, 101, 173, 193, 257, 269]
abbrev gs := gensFor 148512 283 148512
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 148512 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [11]]
theorem level32 : Covers 148512 gs 32 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=32) (rounds:=3) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words32 : List (List Nat) := [[257]]
theorem level96 : Covers 148512 gs 96 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words32)
    level32 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words96 : List (List Nat) := [[97], [193]]
theorem level672 : Covers 148512 gs 672 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words96)
    level96 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words672 : List (List Nat) := [[5, 269]]
theorem level8736 : Covers 148512 gs 8736 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=6) (words:=words672)
    level672 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8736 : List (List Nat) := [[101, 173]]
theorem level148512 : Covers 148512 gs 148512 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=8) (words:=words8736)
    level8736 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 148512 283 = true := check_of_cover (by decide) level148512
end Q148512
namespace Q150150
def allowed : List Nat := [17, 19, 23, 31, 37, 53, 61, 137, 151, 263, 271]
abbrev gs := gensFor 150150 284 150150
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 150150 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 150150 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 150150 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level150 : Covers 150150 gs 150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words150 : List (List Nat) := [[151], [17, 53]]
theorem level1050 : Covers 150150 gs 1050 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words150)
    level150 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1050 : List (List Nat) := [[23, 137], [31, 271]]
theorem level11550 : Covers 150150 gs 11550 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words1050)
    level1050 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words11550 : List (List Nat) := [[17, 31, 263], [17, 17, 19, 61]]
theorem level150150 : Covers 150150 gs 150150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words11550)
    level11550 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 150150 284 = true := check_of_cover (by decide) level150150
end Q150150
namespace Q152460
def allowed : List Nat := [13, 17, 19, 37, 97, 181]
abbrev gs := gensFor 152460 284 152460
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 152460 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 152460 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level36 : Covers 152460 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 152460 gs 180 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words180 : List (List Nat) := [[181], [19, 19]]
theorem level1260 : Covers 152460 gs 1260 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words180)
    level180 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1260 : List (List Nat) := [[13, 97]]
theorem level152460 : Covers 152460 gs 152460 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=121) (words:=words1260)
    level1260 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q152460_N121
theorem fallback : checkGen 152460 284 = true := check_of_cover (by decide) level152460
end Q152460
namespace Q152880
def allowed : List Nat := [11, 17, 23, 31, 37, 47, 59, 97, 113, 167, 241]
abbrev gs := gensFor 152880 284 152880
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 152880 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [23]]
theorem level16 : Covers 152880 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 152880 gs 48 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words48 : List (List Nat) := [[97]]
theorem level240 : Covers 152880 gs 240 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words48)
    level48 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words240 : List (List Nat) := [[241]]
theorem level11760 : Covers 152880 gs 11760 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=49) (words:=words240)
    level240 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q152880_N49
def words11760 : List (List Nat) := [[31, 47, 113], [37, 59, 167]]
theorem level152880 : Covers 152880 gs 152880 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=1) (words:=words11760)
    level11760 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 152880 284 = true := check_of_cover (by decide) level152880
end Q152880
namespace Q149940
def allowed : List Nat := [11, 13, 19, 23, 29, 37, 59, 181]
abbrev gs := gensFor 149940 284 149940
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 149940 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 149940 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13], [29]]
theorem level36 : Covers 149940 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 149940 gs 180 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words180 : List (List Nat) := [[181, 19, 19]]
theorem level8820 : Covers 149940 gs 8820 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=49) (words:=words180)
    level180 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q149940_N49
def words8820 : List (List Nat) := [[13, 23, 59]]
theorem level149940 : Covers 149940 gs 149940 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words8820)
    level8820 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 149940 284 = true := check_of_cover (by decide) level149940
end Q149940
namespace Q151620
def allowed : List Nat := [11, 13, 17, 61, 173]
abbrev gs := gensFor 151620 284 151620
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 151620 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 151620 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 151620 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 151620 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 151620 gs 420 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words420 : List (List Nat) := [[17, 173]]
theorem level151620 : Covers 151620 gs 151620 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=361) (words:=words420)
    level420 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q151620_N361
theorem fallback : checkGen 151620 284 = true := check_of_cover (by decide) level151620
end Q151620
namespace Q152250
def allowed : List Nat := [11, 13, 19, 59, 79, 89]
abbrev gs := gensFor 152250 284 152250
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 152250 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 152250 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 152250 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level750 : Covers 152250 gs 750 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=125) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q152250_N125
def words750 : List (List Nat) := [[19, 79]]
theorem level5250 : Covers 152250 gs 5250 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words750)
    level750 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words5250 : List (List Nat) := [[59, 89]]
theorem level152250 : Covers 152250 gs 152250 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=13) (words:=words5250)
    level5250 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 152250 284 = true := check_of_cover (by decide) level152250
end Q152250
namespace Q151410
def allowed : List Nat := [11, 13, 17, 31, 41, 61, 173, 251]
abbrev gs := gensFor 151410 284 151410
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 151410 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 151410 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 151410 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 151410 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level1470 : Covers 151410 gs 1470 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=4) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1470 : List (List Nat) := [[17, 173, 17, 173, 41, 251]]
theorem level151410 : Covers 151410 gs 151410 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=103) (words:=words1470)
    level1470 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q151410_N103
theorem fallback : checkGen 151410 284 = true := check_of_cover (by decide) level151410
end Q151410
namespace Q150360
def allowed : List Nat := [11, 13, 17, 47, 73, 241]
abbrev gs := gensFor 150360 284 150360
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 150360 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level8 : Covers 150360 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 150360 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 150360 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[11, 11], [241]]
theorem level840 : Covers 150360 gs 840 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words840 : List (List Nat) := [[11, 13, 47]]
theorem level150360 : Covers 150360 gs 150360 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=179) (words:=words840)
    level840 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q150360_N179
theorem fallback : checkGen 150360 284 = true := check_of_cover (by decide) level150360
end Q150360
namespace Q152040
def allowed : List Nat := [11, 13, 17, 47, 73, 241]
abbrev gs := gensFor 152040 284 152040
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 152040 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level8 : Covers 152040 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 152040 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 152040 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[11, 11], [241]]
theorem level840 : Covers 152040 gs 840 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words840 : List (List Nat) := [[11, 13, 47]]
theorem level152040 : Covers 152040 gs 152040 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=181) (words:=words840)
    level840 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q152040_N181
theorem fallback : checkGen 152040 284 = true := check_of_cover (by decide) level152040
end Q152040
namespace Q150570
def allowed : List Nat := [11, 19, 37, 101, 131, 181, 271]
abbrev gs := gensFor 150570 284 150570
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 150570 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 150570 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 150570 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 150570 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 150570 gs 630 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words630 : List (List Nat) := [[101, 131]]
theorem level150570 : Covers 150570 gs 150570 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=239) (words:=words630)
    level630 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q150570_N239
theorem fallback : checkGen 150570 284 = true := check_of_cover (by decide) level150570
end Q150570
namespace Q151830
def allowed : List Nat := [11, 13, 19, 37, 97, 181, 271]
abbrev gs := gensFor 151830 284 151830
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 151830 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 151830 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 151830 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 151830 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 151830 gs 630 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level151830 : Covers 151830 gs 151830 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=241) (words:=words630)
    level630 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q151830_N241
theorem fallback : checkGen 151830 284 = true := check_of_cover (by decide) level151830
end Q151830
namespace Q151470
def allowed : List Nat := [7, 19, 23, 53, 67, 107, 163]
abbrev gs := gensFor 151470 284 151470
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 151470 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 151470 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level162 : Covers 151470 gs 162 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=81) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q151470_N81
def words162 : List (List Nat) := [[163]]
theorem level810 : Covers 151470 gs 810 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words162)
    level162 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words810 : List (List Nat) := [[53, 107]]
theorem level8910 : Covers 151470 gs 8910 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words810)
    level810 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8910 : List (List Nat) := [[7, 19, 67]]
theorem level151470 : Covers 151470 gs 151470 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=8) (words:=words8910)
    level8910 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 151470 284 = true := check_of_cover (by decide) level151470
end Q151470
namespace Q150480
def allowed : List Nat := [7, 13, 17, 23, 31, 73, 89, 103]
abbrev gs := gensFor 150480 284 150480
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 150480 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [13]]
theorem level16 : Covers 150480 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17], [7, 7]]
theorem level144 : Covers 150480 gs 144 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words144 : List (List Nat) := [[17, 17], [7, 17, 23]]
theorem level720 : Covers 150480 gs 720 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words144)
    level144 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words720 : List (List Nat) := [[7, 103]]
theorem level7920 : Covers 150480 gs 7920 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words720)
    level720 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words7920 : List (List Nat) := [[89, 89], [7, 31, 73]]
theorem level150480 : Covers 150480 gs 150480 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words7920)
    level7920 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 150480 284 = true := check_of_cover (by decide) level150480
end Q150480
namespace Q151800
def allowed : List Nat := [7, 13, 17, 29, 53, 73, 199, 269]
abbrev gs := gensFor 151800 284 151800
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 151800 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [13]]
theorem level8 : Covers 151800 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 151800 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[7, 7], [73]]
theorem level600 : Covers 151800 gs 600 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=5) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words600 : List (List Nat) := [[7, 7, 7, 7], [29, 269]]
theorem level6600 : Covers 151800 gs 6600 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=1) (words:=words600)
    level600 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6600 : List (List Nat) := [[199, 199], [29, 53, 73]]
theorem level151800 : Covers 151800 gs 151800 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=2) (words:=words6600)
    level6600 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 151800 284 = true := check_of_cover (by decide) level151800
end Q151800
namespace Q152490
def allowed : List Nat := [7, 11, 31, 47, 61, 71, 89, 149, 223, 229]
abbrev gs := gensFor 152490 284 152490
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 152490 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 152490 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 152490 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 152490 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level390 : Covers 152490 gs 390 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words390 : List (List Nat) := [[11, 71], [7, 223]]
theorem level6630 : Covers 152490 gs 6630 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=4) (words:=words390)
    level390 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6630 : List (List Nat) := [[89, 149], [7, 11, 47, 229]]
theorem level152490 : Covers 152490 gs 152490 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=3) (words:=words6630)
    level6630 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 152490 284 = true := check_of_cover (by decide) level152490
end Q152490
namespace Q150930
def allowed : List Nat := [7, 11, 17, 59, 109, 163, 271]
abbrev gs := gensFor 150930 284 150930
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 150930 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 150930 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level54 : Covers 150930 gs 54 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=3) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level270 : Covers 150930 gs 270 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words54)
    level54 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words270 : List (List Nat) := [[271]]
theorem level3510 : Covers 150930 gs 3510 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words270)
    level270 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words3510 : List (List Nat) := [[7, 17, 59]]
theorem level150930 : Covers 150930 gs 150930 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=43) (words:=words3510)
    level3510 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q150930_N43
theorem fallback : checkGen 150930 284 = true := check_of_cover (by decide) level150930
end Q150930
namespace Q150960
def allowed : List Nat := [7, 11, 13, 29, 31, 53, 59, 97, 113, 241]
abbrev gs := gensFor 150960 284 150960
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 150960 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level16 : Covers 150960 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[113]]
theorem level48 : Covers 150960 gs 48 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words48 : List (List Nat) := [[7, 7], [97]]
theorem level240 : Covers 150960 gs 240 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words48)
    level48 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words240 : List (List Nat) := [[241]]
theorem level4080 : Covers 150960 gs 4080 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=8) (words:=words240)
    level240 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4080 : List (List Nat) := [[7, 11, 53], [13, 13, 13, 13], [29, 31, 59]]
theorem level150960 : Covers 150960 gs 150960 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=37) (rounds:=2) (words:=words4080)
    level4080 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 150960 284 = true := check_of_cover (by decide) level150960
end Q150960
namespace Q151536
def allowed : List Nat := [5, 13, 17, 19, 29, 53, 79, 97, 131, 181, 269]
abbrev gs := gensFor 151536 284 151536
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 151536 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [19]]
theorem level16 : Covers 151536 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 151536 gs 48 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words48 : List (List Nat) := [[97], [5, 29]]
theorem level336 : Covers 151536 gs 336 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words48)
    level48 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words336 : List (List Nat) := [[5, 269], [13, 181]]
theorem level3696 : Covers 151536 gs 3696 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words336)
    level336 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words3696 : List (List Nat) := [[5, 79, 131], [5, 5, 53, 53]]
theorem level151536 : Covers 151536 gs 151536 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=41) (rounds:=3) (words:=words3696)
    level3696 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 151536 284 = true := check_of_cover (by decide) level151536
end Q151536
namespace Q150696
def allowed : List Nat := [5, 11, 17, 37, 73, 101, 181]
abbrev gs := gensFor 150696 284 150696
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 150696 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [11]]
theorem level8 : Covers 150696 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17], [5, 5]]
theorem level72 : Covers 150696 gs 72 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level504 : Covers 150696 gs 504 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words72)
    level72 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words504 : List (List Nat) := [[5, 101]]
theorem level6552 : Covers 150696 gs 6552 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words504)
    level504 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6552 : List (List Nat) := [[181, 181], [5, 5, 5, 17, 37]]
theorem level150696 : Covers 150696 gs 150696 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=3) (words:=words6552)
    level6552 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 150696 284 = true := check_of_cover (by decide) level150696
end Q150696
namespace Q152334
def allowed : List Nat := [5, 11, 17, 37, 89, 97, 109, 149, 227]
abbrev gs := gensFor 152334 284 152334
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 152334 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 152334 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level54 : Covers 152334 gs 54 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=8) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words54 : List (List Nat) := [[5, 11], [109]]
theorem level378 : Covers 152334 gs 378 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words54)
    level54 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words378 : List (List Nat) := [[5, 227], [17, 89]]
theorem level4914 : Covers 152334 gs 4914 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=1) (words:=words378)
    level378 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4914 : List (List Nat) := [[5, 5, 5, 17, 37], [17, 97, 149]]
theorem level152334 : Covers 152334 gs 152334 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=3) (words:=words4914)
    level4914 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 152334 284 = true := check_of_cover (by decide) level152334
end Q152334
end FM06.Lower.C1
