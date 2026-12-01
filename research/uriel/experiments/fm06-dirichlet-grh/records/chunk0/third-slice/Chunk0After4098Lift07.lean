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

private theorem card191 : Nat.card (ZMod 191)ˣ = 190 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (191 ^ (0 + 1)) = 190
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 191)]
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

private theorem card269 : Nat.card (ZMod 269)ˣ = 268 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (269 ^ (0 + 1)) = 268
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 269)]
  decide

private theorem card625 : Nat.card (ZMod 625)ˣ = 500 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (5 ^ (3 + 1)) = 500
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 5)]
  decide

private theorem card1331 : Nat.card (ZMod 1331)ˣ = 1210 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (11 ^ (2 + 1)) = 1210
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 11)]
  decide

theorem reaches_Q7470_N83 : reachesAll 83 [8] = true := by
  apply reaches_of_primitive_tests (a:=8) (by decide) (by decide) (by decide)
  rw [card83]
  intro p hp hd
  have expanded : p ∣ 2 * (41) := hd
  have possible : p = 2 ∨ p = 41 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 41))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q7470_N83

theorem reaches_Q7476_N89 : reachesAll 89 [75] = true := by
  apply reaches_of_primitive_tests (a:=75) (by decide) (by decide) (by decide)
  rw [card89]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (11))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q7476_N89

theorem reaches_Q7482_N43 : reachesAll 43 [3] = true := by
  apply reaches_of_primitive_tests (a:=3) (by decide) (by decide) (by decide)
  rw [card43]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q7482_N43

theorem reaches_Q7500_N625 : reachesAll 625 [13] = true := by
  apply reaches_of_primitive_tests (a:=13) (by decide) (by decide) (by decide)
  rw [card625]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5 * (5)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q7500_N625

theorem reaches_Q7518_N179 : reachesAll 179 [127] = true := by
  apply reaches_of_primitive_tests (a:=127) (by decide) (by decide) (by decide)
  rw [card179]
  intro p hp hd
  have expanded : p ∣ 2 * (89) := hd
  have possible : p = 2 ∨ p = 89 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 89))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q7518_N179

theorem reaches_Q7530_N251 : reachesAll 251 [61] = true := by
  apply reaches_of_primitive_tests (a:=61) (by decide) (by decide) (by decide)
  rw [card251]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q7530_N251

theorem reaches_Q7548_N37 : reachesAll 37 [20] = true := by
  apply reaches_of_primitive_tests (a:=20) (by decide) (by decide) (by decide)
  rw [card37]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (3))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q7548_N37

theorem reaches_Q7566_N97 : reachesAll 97 [60] = true := by
  apply reaches_of_primitive_tests (a:=60) (by decide) (by decide) (by decide)
  rw [card97]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (2 * (2 * (3))))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q7566_N97

theorem reaches_Q7602_N181 : reachesAll 181 [85] = true := by
  apply reaches_of_primitive_tests (a:=85) (by decide) (by decide) (by decide)
  rw [card181]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (3 * (5)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q7602_N181

theorem reaches_Q7620_N127 : reachesAll 127 [86] = true := by
  apply reaches_of_primitive_tests (a:=86) (by decide) (by decide) (by decide)
  rw [card127]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (7))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q7620_N127

theorem reaches_Q7638_N67 : reachesAll 67 [48] = true := by
  apply reaches_of_primitive_tests (a:=48) (by decide) (by decide) (by decide)
  rw [card67]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (11)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q7638_N67

theorem reaches_Q7686_N61 : reachesAll 61 [17] = true := by
  apply reaches_of_primitive_tests (a:=17) (by decide) (by decide) (by decide)
  rw [card61]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q7686_N61

theorem reaches_Q7710_N257 : reachesAll 257 [91] = true := by
  apply reaches_of_primitive_tests (a:=91) (by decide) (by decide) (by decide)
  rw [card257]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (2 * (2 * (2 * (2 * (2))))))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q7710_N257

theorem reaches_Q7788_N59 : reachesAll 59 [40] = true := by
  apply reaches_of_primitive_tests (a:=40) (by decide) (by decide) (by decide)
  rw [card59]
  intro p hp hd
  have expanded : p ∣ 2 * (29) := hd
  have possible : p = 2 ∨ p = 29 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 29))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q7788_N59

theorem reaches_Q7860_N131 : reachesAll 131 [88] = true := by
  apply reaches_of_primitive_tests (a:=88) (by decide) (by decide) (by decide)
  rw [card131]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (13)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q7860_N131

theorem reaches_Q7878_N101 : reachesAll 101 [74] = true := by
  apply reaches_of_primitive_tests (a:=74) (by decide) (by decide) (by decide)
  rw [card101]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q7878_N101

theorem reaches_Q7890_N263 : reachesAll 263 [91] = true := by
  apply reaches_of_primitive_tests (a:=91) (by decide) (by decide) (by decide)
  rw [card263]
  intro p hp hd
  have expanded : p ∣ 2 * (131) := hd
  have possible : p = 2 ∨ p = 131 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 131))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q7890_N263

theorem reaches_Q7938_N81 : reachesAll 81 [5] = true := by
  apply reaches_of_primitive_tests (a:=5) (by decide) (by decide) (by decide)
  rw [card81]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (3))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q7938_N81

theorem reaches_Q7950_N53 : reachesAll 53 [45] = true := by
  apply reaches_of_primitive_tests (a:=45) (by decide) (by decide) (by decide)
  rw [card53]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (13)) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q7950_N53

theorem reaches_Q7986_N1331 : reachesAll 1331 [7] = true := by
  apply reaches_of_primitive_tests (a:=7) (by decide) (by decide) (by decide)
  rw [card1331]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (11 * (11))) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 11 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q7986_N1331

theorem reaches_Q7998_N43 : reachesAll 43 [28] = true := by
  apply reaches_of_primitive_tests (a:=28) (by decide) (by decide) (by decide)
  rw [card43]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q7998_N43

theorem reaches_Q8010_N89 : reachesAll 89 [6] = true := by
  apply reaches_of_primitive_tests (a:=6) (by decide) (by decide) (by decide)
  rw [card89]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (11))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8010_N89

theorem reaches_Q8022_N191 : reachesAll 191 [127] = true := by
  apply reaches_of_primitive_tests (a:=127) (by decide) (by decide) (by decide)
  rw [card191]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (19)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 19 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 19))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8022_N191

theorem reaches_Q8034_N103 : reachesAll 103 [54] = true := by
  apply reaches_of_primitive_tests (a:=54) (by decide) (by decide) (by decide)
  rw [card103]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (17)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 17 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8034_N103

theorem reaches_Q8040_N67 : reachesAll 67 [12] = true := by
  apply reaches_of_primitive_tests (a:=12) (by decide) (by decide) (by decide)
  rw [card67]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (11)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8040_N67

theorem reaches_Q8052_N61 : reachesAll 61 [7] = true := by
  apply reaches_of_primitive_tests (a:=7) (by decide) (by decide) (by decide)
  rw [card61]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8052_N61

theorem reaches_Q8058_N79 : reachesAll 79 [47] = true := by
  apply reaches_of_primitive_tests (a:=47) (by decide) (by decide) (by decide)
  rw [card79]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (13)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8058_N79

theorem reaches_Q8070_N269 : reachesAll 269 [31] = true := by
  apply reaches_of_primitive_tests (a:=31) (by decide) (by decide) (by decide)
  rw [card269]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (67)) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 67 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 67))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8070_N269

theorem reaches_Q8094_N71 : reachesAll 71 [44] = true := by
  apply reaches_of_primitive_tests (a:=44) (by decide) (by decide) (by decide)
  rw [card71]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (7)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8094_N71

theorem reaches_Q8100_N81 : reachesAll 81 [59] = true := by
  apply reaches_of_primitive_tests (a:=59) (by decide) (by decide) (by decide)
  rw [card81]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (3))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q8100_N81

end FM06.OrderWitness
namespace FM06.Lower.C0.Chunk0After4098
open LLS.Check Ankeny.Checker FM06.Search
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q7470
def allowed : List Nat := [7, 11, 13, 19, 37]
abbrev gs := gensFor 7470 159 7470
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7470 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 7470 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level18 : Covers 7470 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 7470 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[7, 13]]
theorem level7470 : Covers 7470 gs 7470 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=83) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q7470_N83
theorem fallback : checkGen 7470 159 = true := check_of_cover (by decide) level7470
end Q7470
namespace Q7476
def allowed : List Nat := [5, 11, 13, 23]
abbrev gs := gensFor 7476 159 7476
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7476 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 7476 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 7476 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13], [5, 5]]
theorem level84 : Covers 7476 gs 84 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words84 : List (List Nat) := [[11, 23]]
theorem level7476 : Covers 7476 gs 7476 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=89) (words:=words84)
    level84 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q7476_N89
theorem fallback : checkGen 7476 159 = true := check_of_cover (by decide) level7476
end Q7476
namespace Q7480
def allowed : List Nat := [3, 7, 19, 31, 41, 71, 139]
abbrev gs := gensFor 7480 159 7480
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7480 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[3], [7]]
theorem level8 : Covers 7480 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[3, 3], [3, 19]]
theorem level40 : Covers 7480 gs 40 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words40 : List (List Nat) := [[41]]
theorem level440 : Covers 7480 gs 440 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words40)
    level40 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words440 : List (List Nat) := [[3, 3, 7, 7], [31, 71], [19, 139]]
theorem level7480 : Covers 7480 gs 7480 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=2) (words:=words440)
    level440 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 7480 159 = true := check_of_cover (by decide) level7480
end Q7480
namespace Q7482
def allowed : List Nat := [5, 7, 13, 19]
abbrev gs := gensFor 7482 159 7482
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7482 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 7482 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 7482 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7], [13], [19]]
theorem level174 : Covers 7482 gs 174 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words174 : List (List Nat) := [[5, 5, 7]]
theorem level7482 : Covers 7482 gs 7482 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=43) (words:=words174)
    level174 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q7482_N43
theorem fallback : checkGen 7482 159 = true := check_of_cover (by decide) level7482
end Q7482
namespace Q7488
def allowed : List Nat := [5, 7, 11, 17, 37, 43, 67, 109]
abbrev gs := gensFor 7488 159 7488
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7488 gs 1 := initial_cover _ _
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
theorem level64 : Covers 7488 gs 64 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=64) (rounds:=4) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by change FM06.Chunk0.coversUnits 64 (FM06.Chunk0.closeN 64 gens1 4 2) = true; rw [mask1_4]; decide +kernel)
def words64 : List (List Nat) := [[5, 7, 11], [7, 7, 17]]
theorem level576 : Covers 7488 gs 576 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words64)
    level64 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words576 : List (List Nat) := [[43, 67], [37, 109]]
theorem level7488 : Covers 7488 gs 7488 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=3) (words:=words576)
    level576 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 7488 159 = true := check_of_cover (by decide) level7488
end Q7488
namespace Q7500
def allowed : List Nat := [7, 13, 17]
abbrev gs := gensFor 7500 159 7500
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7500 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 7500 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 7500 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level7500 : Covers 7500 gs 7500 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=625) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q7500_N625
theorem fallback : checkGen 7500 159 = true := check_of_cover (by decide) level7500
end Q7500
namespace Q7518
def allowed : List Nat := [5, 13, 19, 127]
abbrev gs := gensFor 7518 159 7518
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7518 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 7518 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 7518 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [19]]
theorem level42 : Covers 7518 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[127]]
theorem level7518 : Covers 7518 gs 7518 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=179) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q7518_N179
theorem fallback : checkGen 7518 159 = true := check_of_cover (by decide) level7518
end Q7518
namespace Q7524
def allowed : List Nat := [5, 7, 13, 37, 61, 73]
abbrev gs := gensFor 7524 159 7524
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7524 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 7524 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level36 : Covers 7524 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37], [73]]
theorem level396 : Covers 7524 gs 396 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words396 : List (List Nat) := [[13, 61]]
theorem level7524 : Covers 7524 gs 7524 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=8) (words:=words396)
    level396 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 7524 159 = true := check_of_cover (by decide) level7524
end Q7524
namespace Q7530
def allowed : List Nat := [7, 11, 61]
abbrev gs := gensFor 7530 159 7530
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7530 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 7530 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 7530 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 7530 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level7530 : Covers 7530 gs 7530 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=251) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q7530_N251
theorem fallback : checkGen 7530 159 = true := check_of_cover (by decide) level7530
end Q7530
namespace Q7548
def allowed : List Nat := [5, 7, 13, 41, 61]
abbrev gs := gensFor 7548 159 7548
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7548 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 7548 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 7548 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13], [5, 5], [61]]
theorem level204 : Covers 7548 gs 204 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=2) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words204 : List (List Nat) := [[5, 41]]
theorem level7548 : Covers 7548 gs 7548 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=37) (words:=words204)
    level204 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q7548_N37
theorem fallback : checkGen 7548 159 = true := check_of_cover (by decide) level7548
end Q7548
namespace Q7560
def allowed : List Nat := [11, 13, 17, 23, 41, 47, 59, 89]
abbrev gs := gensFor 7560 159 7560
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7560 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level8 : Covers 7560 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17], [41]]
theorem level216 : Covers 7560 gs 216 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=3) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words216 : List (List Nat) := [[11, 59], [17, 89]]
theorem level1080 : Covers 7560 gs 1080 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words216)
    level216 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1080 : List (List Nat) := [[23, 47]]
theorem level7560 : Covers 7560 gs 7560 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words1080)
    level1080 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 7560 159 = true := check_of_cover (by decide) level7560
end Q7560
namespace Q7566
def allowed : List Nat := [5, 7, 157]
abbrev gs := gensFor 7566 159 7566
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7566 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 7566 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 7566 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level78 : Covers 7566 gs 78 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words78 : List (List Nat) := [[157]]
theorem level7566 : Covers 7566 gs 7566 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=97) (words:=words78)
    level78 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q7566_N97
theorem fallback : checkGen 7566 159 = true := check_of_cover (by decide) level7566
end Q7566
namespace Q7590
def allowed : List Nat := [7, 13, 17, 19, 31, 61, 127, 139]
abbrev gs := gensFor 7590 159 7590
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7590 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 7590 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 7590 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 7590 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level330 : Covers 7590 gs 330 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words330 : List (List Nat) := [[13, 127], [19, 139]]
theorem level7590 : Covers 7590 gs 7590 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=3) (words:=words330)
    level330 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 7590 159 = true := check_of_cover (by decide) level7590
end Q7590
namespace Q7602
def allowed : List Nat := [5, 13, 17, 19]
abbrev gs := gensFor 7602 159 7602
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7602 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 7602 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 7602 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [19]]
theorem level42 : Covers 7602 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[5, 17]]
theorem level7602 : Covers 7602 gs 7602 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=181) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q7602_N181
theorem fallback : checkGen 7602 159 = true := check_of_cover (by decide) level7602
end Q7602
namespace Q7620
def allowed : List Nat := [7, 13, 17, 103]
abbrev gs := gensFor 7620 159 7620
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7620 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 7620 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 7620 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 7620 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[7, 103]]
theorem level7620 : Covers 7620 gs 7620 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=127) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q7620_N127
theorem fallback : checkGen 7620 159 = true := check_of_cover (by decide) level7620
end Q7620
namespace Q7626
def allowed : List Nat := [5, 7, 11, 13, 17, 43]
abbrev gs := gensFor 7626 159 7626
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7626 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 7626 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 7626 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7], [13]]
theorem level186 : Covers 7626 gs 186 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words186 : List (List Nat) := [[11, 17], [13, 43]]
theorem level7626 : Covers 7626 gs 7626 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=41) (rounds:=4) (words:=words186)
    level186 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 7626 159 = true := check_of_cover (by decide) level7626
end Q7626
namespace Q7638
def allowed : List Nat := [5, 7, 13, 23]
abbrev gs := gensFor 7638 159 7638
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7638 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 7638 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 7638 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7], [13]]
theorem level114 : Covers 7638 gs 114 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words114 : List (List Nat) := [[5, 23]]
theorem level7638 : Covers 7638 gs 7638 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=67) (words:=words114)
    level114 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q7638_N67
theorem fallback : checkGen 7638 159 = true := check_of_cover (by decide) level7638
end Q7638
namespace Q7644
def allowed : List Nat := [5, 11, 19, 31, 61, 107]
abbrev gs := gensFor 7644 159 7644
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7644 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 7644 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 7644 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[5, 5], [61]]
theorem level588 : Covers 7644 gs 588 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=5) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words588 : List (List Nat) := [[19, 31], [11, 107]]
theorem level7644 : Covers 7644 gs 7644 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words588)
    level588 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 7644 159 = true := check_of_cover (by decide) level7644
end Q7644
namespace Q7650
def allowed : List Nat := [7, 11, 19, 23, 37, 41, 137]
abbrev gs := gensFor 7650 159 7650
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7650 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 7650 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level18 : Covers 7650 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level450 : Covers 7650 gs 450 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=3) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words450 : List (List Nat) := [[11, 41], [23, 137]]
theorem level7650 : Covers 7650 gs 7650 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=2) (words:=words450)
    level450 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 7650 159 = true := check_of_cover (by decide) level7650
end Q7650
namespace Q7656
def allowed : List Nat := [5, 7, 13, 17, 53, 61, 73]
abbrev gs := gensFor 7656 159 7656
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7656 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [7]]
theorem level8 : Covers 7656 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 7656 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[5, 5], [73]]
theorem level264 : Covers 7656 gs 264 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words264 : List (List Nat) := [[5, 53], [13, 61]]
theorem level7656 : Covers 7656 gs 7656 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=3) (words:=words264)
    level264 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 7656 159 = true := check_of_cover (by decide) level7656
end Q7656
namespace Q7680
def allowed : List Nat := [7, 11, 29, 43, 53, 131]
abbrev gs := gensFor 7680 160 7680
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7680 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
def gens1 : List Nat := words1.map fun w => w.prod % 512
theorem sweep1_1 : FM06.Chunk0.sweep 512 gens1 2 = 21661487149818622264291906102334066953902769616132712769679967270005555866825499745860857546003666413670666051314414259282118786 := by decide +kernel
theorem mask1_1 : FM06.Chunk0.closeN 512 gens1 1 2 = 21661487149818622264291906102334066953902769616132712769679967270005555866825499745860857546003666413670666051314414259282118786 := by
  exact sweep1_1
theorem sweep1_2 : FM06.Chunk0.sweep 512 gens1 21661487149818622264291906102334066953902769616132712769679967270005555866825499745860857546003666413670666051314414259282118786 = 102293456496754433437933839513032465956206909823904225880617286436474548231914363762373996500912570796050075236544847078020623656366838062719076141186 := by decide +kernel
theorem mask1_2 : FM06.Chunk0.closeN 512 gens1 2 2 = 102293456496754433437933839513032465956206909823904225880617286436474548231914363762373996500912570796050075236544847078020623656366838062719076141186 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_1, sweep1_2]
theorem sweep1_3 : FM06.Chunk0.sweep 512 gens1 102293456496754433437933839513032465956206909823904225880617286436474548231914363762373996500912570796050075236544847078020623656366838062719076141186 = 26698592145652908671827389275886236980717404577366901164952927541467764254870766356973032111047549736972325856162388359925452072601279612037372152121474 := by decide +kernel
theorem mask1_3 : FM06.Chunk0.closeN 512 gens1 3 2 = 26698592145652908671827389275886236980717404577366901164952927541467764254870766356973032111047549736972325856162388359925452072601279612037372152121474 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_2, sweep1_3]
theorem sweep1_4 : FM06.Chunk0.sweep 512 gens1 26698592145652908671827389275886236980717404577366901164952927541467764254870766356973032111047549736972325856162388359925452072601279612037372152121474 = 26700615063102180162266170371240390108383997982811475749757541672871600959444396309105798277501498589205507256788170528829610251682090567604073090001026 := by decide +kernel
theorem mask1_4 : FM06.Chunk0.closeN 512 gens1 4 2 = 26700615063102180162266170371240390108383997982811475749757541672871600959444396309105798277501498589205507256788170528829610251682090567604073090001026 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_3, sweep1_4]
theorem sweep1_5 : FM06.Chunk0.sweep 512 gens1 26700615063102180162266170371240390108383997982811475749757541672871600959444396309105798277501498589205507256788170528829610251682090567604073090001026 = 33272969643018652510740753240936117784277795880190230960207495626175197235871293316748250255735370756848198028307226431771862562305513213972292028082314 := by decide +kernel
theorem mask1_5 : FM06.Chunk0.closeN 512 gens1 5 2 = 33272969643018652510740753240936117784277795880190230960207495626175197235871293316748250255735370756848198028307226431771862562305513213972292028082314 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_4, sweep1_5]
theorem sweep1_6 : FM06.Chunk0.sweep 512 gens1 33272969643018652510740753240936117784277795880190230960207495626175197235871293316748250255735370756848198028307226431771862562305513213972292028082314 = 33273069545069427759828166514796206285977529059149764461479695761904695167656181091741509934505743084640140386126711711791213542925736647489109949950122 := by decide +kernel
theorem mask1_6 : FM06.Chunk0.closeN 512 gens1 6 2 = 33273069545069427759828166514796206285977529059149764461479695761904695167656181091741509934505743084640140386126711711791213542925736647489109949950122 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_5, sweep1_6]
theorem sweep1_7 : FM06.Chunk0.sweep 512 gens1 33273069545069427759828166514796206285977529059149764461479695761904695167656181091741509934505743084640140386126711711791213542925736647489109949950122 = 6841925540214476753461549446875144929625680864809882952727163160513806596331054589683151053973101703698053376601473983449594571637673150139121286724593834 := by decide +kernel
theorem mask1_7 : FM06.Chunk0.closeN 512 gens1 7 2 = 6841925540214476753461549446875144929625680864809882952727163160513806596331054589683151053973101703698053376601473983449594571637673150139121286724593834 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_6, sweep1_7]
theorem sweep1_8 : FM06.Chunk0.sweep 512 gens1 6841925540214476753461549446875144929625680864809882952727163160513806596331054589683151053973101703698053376601473983449594571637673150139121286724593834 = 6843562235518426336227135911255668784040781965808692465166469169275401546056050065436175028154095474902256927738833277495710923656138159683681909964155562 := by decide +kernel
theorem mask1_8 : FM06.Chunk0.closeN 512 gens1 8 2 = 6843562235518426336227135911255668784040781965808692465166469169275401546056050065436175028154095474902256927738833277495710923656138159683681909964155562 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_7, sweep1_8]
theorem sweep1_9 : FM06.Chunk0.sweep 512 gens1 6843562235518426336227135911255668784040781965808692465166469169275401546056050065436175028154095474902256927738833277495710923656138159683681909964155562 = 8519544621760711031216706488301681685336579930373501975045590177744828202765399680305390378851246602190910313861067857975889862217467245739659774723795626 := by decide +kernel
theorem mask1_9 : FM06.Chunk0.closeN 512 gens1 9 2 = 8519544621760711031216706488301681685336579930373501975045590177744828202765399680305390378851246602190910313861067857975889862217467245739659774723795626 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_8, sweep1_9]
theorem sweep1_10 : FM06.Chunk0.sweep 512 gens1 8519544621760711031216706488301681685336579930373501975045590177744828202765399680305390378851246602190910313861067857975889862217467245739659774723795626 = 8519544621760711403358138874684183800319223996579597968404351587274640785191764842956457835387678966341587052468738218287793457293635152187886773415357098 := by decide +kernel
theorem mask1_10 : FM06.Chunk0.closeN 512 gens1 10 2 = 8519544621760711403358138874684183800319223996579597968404351587274640785191764842956457835387678966341587052468738218287793457293635152187886773415357098 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_9, sweep1_10]
theorem sweep1_11 : FM06.Chunk0.sweep 512 gens1 8519544621760711403358138874684183800319223996579597968404351587274640785191764842956457835387678966341587052468738218287793457293635152187886773415357098 = 8938538619961731399716016665470564084986243880101361078137639344064228883551484535479443617039835915460321445972211027881787391035389334742186132251519658 := by decide +kernel
theorem mask1_11 : FM06.Chunk0.closeN 512 gens1 11 2 = 8938538619961731399716016665470564084986243880101361078137639344064228883551484535479443617039835915460321445972211027881787391035389334742186132251519658 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_10, sweep1_11]
theorem sweep1_12 : FM06.Chunk0.sweep 512 gens1 8938538619961731399716016665470564084986243880101361078137639344064228883551484535479443617039835915460321445972211027881787391035389334742186132251519658 = 8938538619961731399716016665470564084986243880394928918482374295814509353382364651201249532111268951793354572124324033902502588541297713297622432670722730 := by decide +kernel
theorem mask1_12 : FM06.Chunk0.closeN 512 gens1 12 2 = 8938538619961731399716016665470564084986243880394928918482374295814509353382364651201249532111268951793354572124324033902502588541297713297622432670722730 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_11, sweep1_12]
theorem level512 : Covers 7680 gs 512 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=512) (rounds:=12) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by change FM06.Chunk0.coversUnits 512 (FM06.Chunk0.closeN 512 gens1 12 2) = true; rw [mask1_12]; decide +kernel)
def words512 : List (List Nat) := [[43, 131]]
theorem level1536 : Covers 7680 gs 1536 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words512)
    level512 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1536 : List (List Nat) := [[29, 53]]
theorem level7680 : Covers 7680 gs 7680 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words1536)
    level1536 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 7680 160 = true := check_of_cover (by decide) level7680
end Q7680
namespace Q7686
def allowed : List Nat := [5, 19, 101]
abbrev gs := gensFor 7686 160 7686
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7686 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 7686 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level18 : Covers 7686 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19]]
theorem level126 : Covers 7686 gs 126 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words126 : List (List Nat) := [[5, 101]]
theorem level7686 : Covers 7686 gs 7686 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=61) (words:=words126)
    level126 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q7686_N61
theorem fallback : checkGen 7686 160 = true := check_of_cover (by decide) level7686
end Q7686
namespace Q7700
def allowed : List Nat := [3, 13, 29, 101]
abbrev gs := gensFor 7700 160 7700
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7700 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[3]]
theorem level4 : Covers 7700 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[3, 3], [13]]
theorem level100 : Covers 7700 gs 100 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=2) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words100 : List (List Nat) := [[101]]
theorem level700 : Covers 7700 gs 700 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words100)
    level100 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words700 : List (List Nat) := [[13, 13, 29]]
theorem level7700 : Covers 7700 gs 7700 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words700)
    level700 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 7700 160 = true := check_of_cover (by decide) level7700
end Q7700
namespace Q7710
def allowed : List Nat := [7, 11, 13]
abbrev gs := gensFor 7710 160 7710
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7710 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 7710 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 7710 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 7710 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[7, 13]]
theorem level7710 : Covers 7710 gs 7710 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=257) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q7710_N257
theorem fallback : checkGen 7710 160 = true := check_of_cover (by decide) level7710
end Q7710
namespace Q7722
def allowed : List Nat := [5, 7, 17, 29, 31, 41, 109]
abbrev gs := gensFor 7722 160 7722
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7722 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 7722 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level54 : Covers 7722 gs 54 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=8) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words54 : List (List Nat) := [[109], [7, 31]]
theorem level594 : Covers 7722 gs 594 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words54)
    level54 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words594 : List (List Nat) := [[5, 7, 17], [29, 41]]
theorem level7722 : Covers 7722 gs 7722 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words594)
    level594 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 7722 160 = true := check_of_cover (by decide) level7722
end Q7722
namespace Q7728
def allowed : List Nat := [5, 11, 13, 17, 29, 41, 47, 97]
abbrev gs := gensFor 7728 160 7728
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7728 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [11]]
theorem level16 : Covers 7728 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 7728 gs 48 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words48 : List (List Nat) := [[97], [5, 29]]
theorem level336 : Covers 7728 gs 336 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words48)
    level48 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words336 : List (List Nat) := [[41, 41], [11, 13, 47]]
theorem level7728 : Covers 7728 gs 7728 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=4) (words:=words336)
    level336 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 7728 160 = true := check_of_cover (by decide) level7728
end Q7728
namespace Q7740
def allowed : List Nat := [7, 13, 17, 19, 37, 103]
abbrev gs := gensFor 7740 160 7740
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7740 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 7740 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level36 : Covers 7740 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 7740 gs 180 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words180 : List (List Nat) := [[19, 19], [7, 103]]
theorem level7740 : Covers 7740 gs 7740 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=43) (rounds:=4) (words:=words180)
    level180 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 7740 160 = true := check_of_cover (by decide) level7740
end Q7740
namespace Q7752
def allowed : List Nat := [5, 7, 23, 41, 71, 73]
abbrev gs := gensFor 7752 160 7752
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7752 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [7]]
theorem level8 : Covers 7752 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level24 : Covers 7752 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[5, 5], [73]]
theorem level408 : Covers 7752 gs 408 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=4) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words408 : List (List Nat) := [[5, 5, 7, 7], [23, 71]]
theorem level7752 : Covers 7752 gs 7752 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=4) (words:=words408)
    level408 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 7752 160 = true := check_of_cover (by decide) level7752
end Q7752
namespace Q7770
def allowed : List Nat := [11, 13, 23, 29, 31, 97, 137]
abbrev gs := gensFor 7770 160 7770
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7770 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 7770 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 7770 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 7770 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 7770 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[29, 29], [13, 97], [23, 137]]
theorem level7770 : Covers 7770 gs 7770 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=37) (rounds:=2) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 7770 160 = true := check_of_cover (by decide) level7770
end Q7770
namespace Q7788
def allowed : List Nat := [5, 7, 13, 37]
abbrev gs := gensFor 7788 160 7788
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7788 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 7788 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 7788 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level132 : Covers 7788 gs 132 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words132 : List (List Nat) := [[5, 5, 37]]
theorem level7788 : Covers 7788 gs 7788 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=59) (words:=words132)
    level132 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q7788_N59
theorem fallback : checkGen 7788 160 = true := check_of_cover (by decide) level7788
end Q7788
namespace Q7800
def allowed : List Nat := [7, 11, 17, 19, 23, 41, 73, 89]
abbrev gs := gensFor 7800 160 7800
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7800 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level8 : Covers 7800 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 7800 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[7, 7], [73]]
theorem level600 : Covers 7800 gs 600 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=5) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words600 : List (List Nat) := [[7, 7, 7, 7], [7, 23, 41], [11, 19, 89]]
theorem level7800 : Covers 7800 gs 7800 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words600)
    level600 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 7800 160 = true := check_of_cover (by decide) level7800
end Q7800
namespace Q7812
def allowed : List Nat := [5, 11, 13, 23, 37, 73, 97, 101]
abbrev gs := gensFor 7812 160 7812
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7812 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 7812 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level36 : Covers 7812 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37], [73]]
theorem level252 : Covers 7812 gs 252 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words252 : List (List Nat) := [[11, 23], [5, 101], [13, 97]]
theorem level7812 : Covers 7812 gs 7812 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=2) (words:=words252)
    level252 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 7812 160 = true := check_of_cover (by decide) level7812
end Q7812
namespace Q7830
def allowed : List Nat := [7, 11, 23, 31, 47, 109]
abbrev gs := gensFor 7830 160 7830
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7830 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 7830 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level54 : Covers 7830 gs 54 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=3) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words54 : List (List Nat) := [[109], [7, 31]]
theorem level270 : Covers 7830 gs 270 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words54)
    level54 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words270 : List (List Nat) := [[23, 47]]
theorem level7830 : Covers 7830 gs 7830 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=14) (words:=words270)
    level270 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 7830 160 = true := check_of_cover (by decide) level7830
end Q7830
namespace Q7854
def allowed : List Nat := [5, 13, 19, 37, 43, 127]
abbrev gs := gensFor 7854 160 7854
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7854 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 7854 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 7854 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [19]]
theorem level42 : Covers 7854 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[43], [127]]
theorem level462 : Covers 7854 gs 462 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words462 : List (List Nat) := [[5, 5, 37]]
theorem level7854 : Covers 7854 gs 7854 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words462)
    level462 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 7854 160 = true := check_of_cover (by decide) level7854
end Q7854
namespace Q7860
def allowed : List Nat := [7, 13, 17, 37]
abbrev gs := gensFor 7860 160 7860
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7860 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 7860 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 7860 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 7860 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[13, 37]]
theorem level7860 : Covers 7860 gs 7860 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=131) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q7860_N131
theorem fallback : checkGen 7860 160 = true := check_of_cover (by decide) level7860
end Q7860
namespace Q7866
def allowed : List Nat := [5, 7, 11, 37]
abbrev gs := gensFor 7866 160 7866
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7866 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 7866 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level18 : Covers 7866 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[37], [5, 11]]
theorem level342 : Covers 7866 gs 342 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=4) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words342 : List (List Nat) := [[7, 7, 7]]
theorem level7866 : Covers 7866 gs 7866 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=11) (words:=words342)
    level342 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 7866 160 = true := check_of_cover (by decide) level7866
end Q7866
namespace Q7878
def allowed : List Nat := [5, 7, 11, 71]
abbrev gs := gensFor 7878 160 7878
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7878 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 7878 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 7878 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level78 : Covers 7878 gs 78 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words78 : List (List Nat) := [[11, 71]]
theorem level7878 : Covers 7878 gs 7878 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=101) (words:=words78)
    level78 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q7878_N101
theorem fallback : checkGen 7878 160 = true := check_of_cover (by decide) level7878
end Q7878
namespace Q7890
def allowed : List Nat := [7, 11, 13]
abbrev gs := gensFor 7890 161 7890
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7890 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 7890 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 7890 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 7890 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[7, 13]]
theorem level7890 : Covers 7890 gs 7890 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=263) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q7890_N263
theorem fallback : checkGen 7890 161 = true := check_of_cover (by decide) level7890
end Q7890
namespace Q7896
def allowed : List Nat := [5, 11, 13, 17, 73, 101]
abbrev gs := gensFor 7896 161 7896
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7896 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [11]]
theorem level8 : Covers 7896 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 7896 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[5, 5], [73]]
theorem level168 : Covers 7896 gs 168 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words168 : List (List Nat) := [[13, 13], [5, 101]]
theorem level7896 : Covers 7896 gs 7896 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=47) (rounds:=5) (words:=words168)
    level168 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 7896 161 = true := check_of_cover (by decide) level7896
end Q7896
namespace Q7920
def allowed : List Nat := [7, 13, 17, 23, 103]
abbrev gs := gensFor 7920 161 7920
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7920 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [13]]
theorem level16 : Covers 7920 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17], [7, 7]]
theorem level144 : Covers 7920 gs 144 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words144 : List (List Nat) := [[17, 17], [7, 17, 23]]
theorem level720 : Covers 7920 gs 720 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words144)
    level144 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words720 : List (List Nat) := [[7, 103]]
theorem level7920 : Covers 7920 gs 7920 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words720)
    level720 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 7920 161 = true := check_of_cover (by decide) level7920
end Q7920
namespace Q7938
def allowed : List Nat := [5, 11, 13, 59]
abbrev gs := gensFor 7938 161 7938
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7938 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 7938 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level162 : Covers 7938 gs 162 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=81) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q7938_N81
def words162 : List (List Nat) := [[5, 5, 13], [11, 59]]
theorem level7938 : Covers 7938 gs 7938 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=4) (words:=words162)
    level162 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 7938 161 = true := check_of_cover (by decide) level7938
end Q7938
namespace Q7950
def allowed : List Nat := [7, 11, 13, 151]
abbrev gs := gensFor 7950 161 7950
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7950 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 7950 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 7950 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7], [13]]
theorem level150 : Covers 7950 gs 150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words150 : List (List Nat) := [[151]]
theorem level7950 : Covers 7950 gs 7950 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=53) (words:=words150)
    level150 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q7950_N53
theorem fallback : checkGen 7950 161 = true := check_of_cover (by decide) level7950
end Q7950
namespace Q7956
def allowed : List Nat := [5, 7, 37, 67]
abbrev gs := gensFor 7956 161 7956
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7956 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 7956 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level36 : Covers 7956 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level468 : Covers 7956 gs 468 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words468 : List (List Nat) := [[7, 67]]
theorem level7956 : Covers 7956 gs 7956 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=8) (words:=words468)
    level468 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 7956 161 = true := check_of_cover (by decide) level7956
end Q7956
namespace Q7980
def allowed : List Nat := [11, 13, 17, 29, 43, 61, 127]
abbrev gs := gensFor 7980 161 7980
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7980 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 7980 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 7980 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 7980 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 7980 gs 420 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words420 : List (List Nat) := [[29, 29], [43, 127]]
theorem level7980 : Covers 7980 gs 7980 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=2) (words:=words420)
    level420 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 7980 161 = true := check_of_cover (by decide) level7980
end Q7980
namespace Q7986
def allowed : List Nat := [5, 7]
abbrev gs := gensFor 7986 161 7986
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7986 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 7986 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 7986 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level7986 : Covers 7986 gs 7986 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=1331) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q7986_N1331
theorem fallback : checkGen 7986 161 = true := check_of_cover (by decide) level7986
end Q7986
namespace Q7998
def allowed : List Nat := [5, 7, 13, 19]
abbrev gs := gensFor 7998 161 7998
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 7998 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 7998 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 7998 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7], [13]]
theorem level186 : Covers 7998 gs 186 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words186 : List (List Nat) := [[7, 7, 19]]
theorem level7998 : Covers 7998 gs 7998 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=43) (words:=words186)
    level186 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q7998_N43
theorem fallback : checkGen 7998 161 = true := check_of_cover (by decide) level7998
end Q7998
namespace Q8004
def allowed : List Nat := [5, 7, 13, 37, 79]
abbrev gs := gensFor 8004 161 8004
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8004 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 8004 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 8004 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13], [37]]
theorem level276 : Covers 8004 gs 276 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=4) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words276 : List (List Nat) := [[7, 79]]
theorem level8004 : Covers 8004 gs 8004 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=13) (words:=words276)
    level276 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 8004 161 = true := check_of_cover (by decide) level8004
end Q8004
namespace Q8010
def allowed : List Nat := [7, 11, 19, 37, 41]
abbrev gs := gensFor 8010 161 8010
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8010 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8010 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level18 : Covers 8010 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 8010 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[11, 41]]
theorem level8010 : Covers 8010 gs 8010 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=89) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8010_N89
theorem fallback : checkGen 8010 161 = true := check_of_cover (by decide) level8010
end Q8010
namespace Q8022
def allowed : List Nat := [5, 13, 19, 127]
abbrev gs := gensFor 8022 161 8022
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8022 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8022 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 8022 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [19]]
theorem level42 : Covers 8022 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[127]]
theorem level8022 : Covers 8022 gs 8022 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=191) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8022_N191
theorem fallback : checkGen 8022 161 = true := check_of_cover (by decide) level8022
end Q8022
namespace Q8034
def allowed : List Nat := [5, 7, 157]
abbrev gs := gensFor 8034 161 8034
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8034 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8034 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 8034 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level78 : Covers 8034 gs 78 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words78 : List (List Nat) := [[157]]
theorem level8034 : Covers 8034 gs 8034 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=103) (words:=words78)
    level78 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8034_N103
theorem fallback : checkGen 8034 161 = true := check_of_cover (by decide) level8034
end Q8034
namespace Q8040
def allowed : List Nat := [7, 11, 13, 17, 37, 73]
abbrev gs := gensFor 8040 161 8040
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8040 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level8 : Covers 8040 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 8040 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[7, 7], [73]]
theorem level120 : Covers 8040 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[13, 37]]
theorem level8040 : Covers 8040 gs 8040 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=67) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8040_N67
theorem fallback : checkGen 8040 161 = true := check_of_cover (by decide) level8040
end Q8040
namespace Q8050
def allowed : List Nat := [3, 13, 17, 37, 41, 101]
abbrev gs := gensFor 8050 161 8050
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8050 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8050 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[3]]
theorem level50 : Covers 8050 gs 50 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=10) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words50 : List (List Nat) := [[3, 17], [101]]
theorem level350 : Covers 8050 gs 350 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words50)
    level50 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words350 : List (List Nat) := [[3, 3, 3, 13], [3, 37, 41]]
theorem level8050 : Covers 8050 gs 8050 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=3) (words:=words350)
    level350 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 8050 161 = true := check_of_cover (by decide) level8050
end Q8050
namespace Q8052
def allowed : List Nat := [5, 7, 13, 23, 53]
abbrev gs := gensFor 8052 161 8052
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8052 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 8052 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 8052 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level132 : Covers 8052 gs 132 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words132 : List (List Nat) := [[5, 53, 23, 23]]
theorem level8052 : Covers 8052 gs 8052 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=61) (words:=words132)
    level132 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8052_N61
theorem fallback : checkGen 8052 161 = true := check_of_cover (by decide) level8052
end Q8052
namespace Q8058
def allowed : List Nat := [5, 7, 41]
abbrev gs := gensFor 8058 161 8058
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8058 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8058 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 8058 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level102 : Covers 8058 gs 102 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words102 : List (List Nat) := [[5, 41]]
theorem level8058 : Covers 8058 gs 8058 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=79) (words:=words102)
    level102 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8058_N79
theorem fallback : checkGen 8058 161 = true := check_of_cover (by decide) level8058
end Q8058
namespace Q8064
def allowed : List Nat := [5, 11, 19, 23, 29, 41, 53]
abbrev gs := gensFor 8064 161 8064
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8064 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [11]]
def gens1 : List Nat := words1.map fun w => w.prod % 128
theorem sweep1_1 : FM06.Chunk0.sweep 128 gens1 2 = 226145297426145901956109957974033172514 := by decide +kernel
theorem mask1_1 : FM06.Chunk0.closeN 128 gens1 1 2 = 226145297426145901956109957974033172514 := by
  exact sweep1_1
theorem sweep1_2 : FM06.Chunk0.sweep 128 gens1 226145297426145901956109957974033172514 = 226145307569826593305258466385957750946 := by decide +kernel
theorem mask1_2 : FM06.Chunk0.closeN 128 gens1 2 2 = 226145307569826593305258466385957750946 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_1, sweep1_2]
theorem sweep1_3 : FM06.Chunk0.sweep 128 gens1 226145307569826593305258466385957750946 = 226148758748741215731724662355651996330 := by decide +kernel
theorem mask1_3 : FM06.Chunk0.closeN 128 gens1 3 2 = 226148758748741215731724662355651996330 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_2, sweep1_3]
theorem sweep1_4 : FM06.Chunk0.sweep 128 gens1 226148758748741215731724662355651996330 = 226854911280586956682112275516714691242 := by decide +kernel
theorem mask1_4 : FM06.Chunk0.closeN 128 gens1 4 2 = 226854911280586956682112275516714691242 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_3, sweep1_4]
theorem sweep1_5 : FM06.Chunk0.sweep 128 gens1 226854911280586956682112275516714691242 = 226854911280586956682688736271165729450 := by decide +kernel
theorem mask1_5 : FM06.Chunk0.closeN 128 gens1 5 2 = 226854911280586956682688736271165729450 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_4, sweep1_5]
theorem sweep1_6 : FM06.Chunk0.sweep 128 gens1 226854911280586956682688736271165729450 = 226854911280625642308916404954512140970 := by decide +kernel
theorem mask1_6 : FM06.Chunk0.closeN 128 gens1 6 2 = 226854911280625642308916404954512140970 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_5, sweep1_6]
theorem level128 : Covers 8064 gs 128 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=128) (rounds:=6) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by change FM06.Chunk0.coversUnits 128 (FM06.Chunk0.closeN 128 gens1 6 2) = true; rw [mask1_6]; decide +kernel)
def words128 : List (List Nat) := [[5, 5, 41], [29, 53]]
theorem level1152 : Covers 8064 gs 1152 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words128)
    level128 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1152 : List (List Nat) := [[19, 23, 29]]
theorem level8064 : Covers 8064 gs 8064 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words1152)
    level1152 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 8064 161 = true := check_of_cover (by decide) level8064
end Q8064
namespace Q8070
def allowed : List Nat := [7, 11, 31]
abbrev gs := gensFor 8070 161 8070
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8070 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8070 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 8070 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 8070 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level8070 : Covers 8070 gs 8070 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=269) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8070_N269
theorem fallback : checkGen 8070 161 = true := check_of_cover (by decide) level8070
end Q8070
namespace Q8094
def allowed : List Nat := [5, 7, 13, 23]
abbrev gs := gensFor 8094 161 8094
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8094 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 8094 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 8094 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7], [13]]
theorem level114 : Covers 8094 gs 114 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words114 : List (List Nat) := [[5, 23]]
theorem level8094 : Covers 8094 gs 8094 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=71) (words:=words114)
    level114 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8094_N71
theorem fallback : checkGen 8094 161 = true := check_of_cover (by decide) level8094
end Q8094
namespace Q8100
def allowed : List Nat := [7, 11, 13, 17, 59, 139]
abbrev gs := gensFor 8100 161 8100
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 8100 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 8100 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13, 17]]
theorem level324 : Covers 8100 gs 324 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=81) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q8100_N81
def words324 : List (List Nat) := [[11, 59], [7, 139]]
theorem level8100 : Covers 8100 gs 8100 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=5) (words:=words324)
    level324 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 8100 161 = true := check_of_cover (by decide) level8100
end Q8100
end FM06.Lower.C0.Chunk0After4098
