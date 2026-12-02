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

private theorem card157 : Nat.card (ZMod 157)ˣ = 156 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (157 ^ (0 + 1)) = 156
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 157)]
  decide

private theorem card169 : Nat.card (ZMod 169)ˣ = 156 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (13 ^ (1 + 1)) = 156
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 13)]
  decide

private theorem card181 : Nat.card (ZMod 181)ˣ = 180 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (181 ^ (0 + 1)) = 180
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 181)]
  decide

private theorem card289 : Nat.card (ZMod 289)ˣ = 272 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (17 ^ (1 + 1)) = 272
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 17)]
  decide

theorem reaches_Q420420_N49 : reachesAll 49 [12] = true := by
  apply reaches_of_primitive_tests (a:=12) (by decide) (by decide) (by decide)
  rw [card49]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q420420_N49

theorem reaches_Q422730_N61 : reachesAll 61 [44] = true := by
  apply reaches_of_primitive_tests (a:=44) (by decide) (by decide) (by decide)
  rw [card61]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q422730_N61

theorem reaches_Q418110_N181 : reachesAll 181 [53] = true := by
  apply reaches_of_primitive_tests (a:=53) (by decide) (by decide) (by decide)
  rw [card181]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (3 * (5)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q418110_N181

theorem reaches_Q425880_N169 : reachesAll 169 [20] = true := by
  apply reaches_of_primitive_tests (a:=20) (by decide) (by decide) (by decide)
  rw [card169]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (13))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q425880_N169

theorem reaches_Q421260_N59 : reachesAll 59 [2] = true := by
  apply reaches_of_primitive_tests (a:=2) (by decide) (by decide) (by decide)
  rw [card59]
  intro p hp hd
  have expanded : p ∣ 2 * (29) := hd
  have possible : p = 2 ∨ p = 29 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 29))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q421260_N59

theorem reaches_Q424830_N289 : reachesAll 289 [176] = true := by
  apply reaches_of_primitive_tests (a:=176) (by decide) (by decide) (by decide)
  rw [card289]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (2 * (17)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 17 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q424830_N289

theorem reaches_Q422940_N53 : reachesAll 53 [41] = true := by
  apply reaches_of_primitive_tests (a:=41) (by decide) (by decide) (by decide)
  rw [card53]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (13)) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q422940_N53

theorem reaches_Q418950_N49 : reachesAll 49 [10] = true := by
  apply reaches_of_primitive_tests (a:=10) (by decide) (by decide) (by decide)
  rw [card49]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q418950_N49

theorem reaches_Q424410_N47 : reachesAll 47 [31] = true := by
  apply reaches_of_primitive_tests (a:=31) (by decide) (by decide) (by decide)
  rw [card47]
  intro p hp hd
  have expanded : p ∣ 2 * (23) := hd
  have possible : p = 2 ∨ p = 23 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q424410_N47

theorem reaches_Q420090_N67 : reachesAll 67 [28] = true := by
  apply reaches_of_primitive_tests (a:=28) (by decide) (by decide) (by decide)
  rw [card67]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (11)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q420090_N67

theorem reaches_Q431970_N121 : reachesAll 121 [90] = true := by
  apply reaches_of_primitive_tests (a:=90) (by decide) (by decide) (by decide)
  rw [card121]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (11)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q431970_N121

theorem reaches_Q427350_N37 : reachesAll 37 [35] = true := by
  apply reaches_of_primitive_tests (a:=35) (by decide) (by decide) (by decide)
  rw [card37]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (3))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q427350_N37

theorem reaches_Q434280_N47 : reachesAll 47 [45] = true := by
  apply reaches_of_primitive_tests (a:=45) (by decide) (by decide) (by decide)
  rw [card47]
  intro p hp hd
  have expanded : p ∣ 2 * (23) := hd
  have possible : p = 2 ∨ p = 23 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q434280_N47

theorem reaches_Q428610_N157 : reachesAll 157 [123] = true := by
  apply reaches_of_primitive_tests (a:=123) (by decide) (by decide) (by decide)
  rw [card157]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (13))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q428610_N157

theorem reaches_Q426930_N107 : reachesAll 107 [32] = true := by
  apply reaches_of_primitive_tests (a:=32) (by decide) (by decide) (by decide)
  rw [card107]
  intro p hp hd
  have expanded : p ∣ 2 * (53) := hd
  have possible : p = 2 ∨ p = 53 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 53))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q426930_N107

theorem reaches_Q430920_N81 : reachesAll 81 [41] = true := by
  apply reaches_of_primitive_tests (a:=41) (by decide) (by decide) (by decide)
  rw [card81]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (3))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q430920_N81

theorem reaches_Q429870_N89 : reachesAll 89 [43] = true := by
  apply reaches_of_primitive_tests (a:=43) (by decide) (by decide) (by decide)
  rw [card89]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (11))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q429870_N89

theorem reaches_Q432390_N71 : reachesAll 71 [13] = true := by
  apply reaches_of_primitive_tests (a:=13) (by decide) (by decide) (by decide)
  rw [card71]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (7)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q432390_N71

theorem reaches_Q433290_N101 : reachesAll 101 [8] = true := by
  apply reaches_of_primitive_tests (a:=8) (by decide) (by decide) (by decide)
  rw [card101]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q433290_N101

theorem reaches_Q434010_N37 : reachesAll 37 [19] = true := by
  apply reaches_of_primitive_tests (a:=19) (by decide) (by decide) (by decide)
  rw [card37]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (3))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q434010_N37

theorem reaches_Q426426_N71 : reachesAll 71 [53] = true := by
  apply reaches_of_primitive_tests (a:=53) (by decide) (by decide) (by decide)
  rw [card71]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (7)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q426426_N71

end FM06.OrderWitness
namespace FM06.Lower.C2
open LLS.Check Ankeny.Checker FM06.Search
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q420420
def allowed : List Nat := [17, 19, 37, 53, 61, 73, 83, 107, 151, 167, 173, 191, 199, 211, 233, 331]
abbrev gs := gensFor 420420 335 420420
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 420420 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 420420 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 420420 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 420420 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level2940 : Covers 420420 gs 2940 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=49) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q420420_N49
def words2940 : List (List Nat) := [[17, 173], [151, 331]]
theorem level32340 : Covers 420420 gs 32340 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words2940)
    level2940 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words32340 : List (List Nat) := [[53, 107, 211], [73, 167, 191], [83, 199, 233]]
theorem level420420 : Covers 420420 gs 420420 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words32340)
    level32340 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 420420 335 = true := check_of_cover (by decide) level420420
end Q420420
namespace Q425040
def allowed : List Nat := [13, 17, 19, 31, 37, 41, 43, 97, 113, 151, 241, 271]
abbrev gs := gensFor 425040 335 425040
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 425040 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level16 : Covers 425040 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 425040 gs 48 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words48 : List (List Nat) := [[97]]
theorem level240 : Covers 425040 gs 240 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words48)
    level48 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words240 : List (List Nat) := [[241]]
theorem level1680 : Covers 425040 gs 1680 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words240)
    level240 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1680 : List (List Nat) := [[41, 41], [31, 271]]
theorem level18480 : Covers 425040 gs 18480 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=3) (words:=words1680)
    level1680 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18480 : List (List Nat) := [[37, 43, 151], [13, 17, 37, 113]]
theorem level425040 : Covers 425040 gs 425040 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=4) (words:=words18480)
    level18480 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 425040 335 = true := check_of_cover (by decide) level425040
end Q425040
namespace Q422730
def allowed : List Nat := [13, 17, 19, 29, 37, 83, 97, 167, 181, 239, 271]
abbrev gs := gensFor 422730 335 422730
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 422730 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 422730 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[13], [17]]
theorem level18 : Covers 422730 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 422730 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 422730 gs 630 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level6930 : Covers 422730 gs 6930 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words630)
    level630 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6930 : List (List Nat) := [[29, 239, 83, 167]]
theorem level422730 : Covers 422730 gs 422730 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=61) (words:=words6930)
    level6930 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q422730_N61
theorem fallback : checkGen 422730 335 = true := check_of_cover (by decide) level422730
end Q422730
namespace Q418110
def allowed : List Nat := [13, 17, 29, 31, 211, 239]
abbrev gs := gensFor 418110 335 418110
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 418110 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 418110 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 418110 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 418110 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 418110 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 418110 gs 2310 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level418110 : Covers 418110 gs 418110 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=181) (words:=words2310)
    level2310 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q418110_N181
theorem fallback : checkGen 418110 335 = true := check_of_cover (by decide) level418110
end Q418110
namespace Q423150
def allowed : List Nat := [11, 17, 19, 37, 41, 61, 73, 151, 191, 241]
abbrev gs := gensFor 423150 335 423150
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 423150 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 423150 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 423150 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level150 : Covers 423150 gs 150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words150 : List (List Nat) := [[151], [11, 41]]
theorem level1050 : Covers 423150 gs 1050 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words150)
    level150 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1050 : List (List Nat) := [[11, 191], [61, 241]]
theorem level13650 : Covers 423150 gs 13650 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words1050)
    level1050 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words13650 : List (List Nat) := [[11, 17, 73]]
theorem level423150 : Covers 423150 gs 423150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=15) (words:=words13650)
    level13650 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 423150 335 = true := check_of_cover (by decide) level423150
end Q423150
namespace Q425880
def allowed : List Nat := [11, 17, 19, 23, 29, 41, 47, 73, 79]
abbrev gs := gensFor 425880 335 425880
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 425880 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [23]]
theorem level8 : Covers 425880 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17], [41]]
theorem level72 : Covers 425880 gs 72 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level360 : Covers 425880 gs 360 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words72)
    level72 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words360 : List (List Nat) := [[19, 19], [23, 47]]
theorem level2520 : Covers 425880 gs 2520 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words360)
    level360 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2520 : List (List Nat) := [[11, 29, 79]]
theorem level425880 : Covers 425880 gs 425880 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=169) (words:=words2520)
    level2520 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q425880_N169
theorem fallback : checkGen 425880 335 = true := check_of_cover (by decide) level425880
end Q425880
namespace Q421260
def allowed : List Nat := [11, 13, 29, 37, 61, 97, 193]
abbrev gs := gensFor 421260 335 421260
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 421260 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 421260 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 421260 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 421260 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 421260 gs 420 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words420 : List (List Nat) := [[29, 29], [13, 97]]
theorem level7140 : Covers 421260 gs 7140 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=2) (words:=words420)
    level420 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words7140 : List (List Nat) := [[37, 193]]
theorem level421260 : Covers 421260 gs 421260 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=59) (words:=words7140)
    level7140 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q421260_N59
theorem fallback : checkGen 421260 335 = true := check_of_cover (by decide) level421260
end Q421260
namespace Q424830
def allowed : List Nat := [11, 13, 31, 41, 61, 251]
abbrev gs := gensFor 424830 335 424830
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 424830 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 424830 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 424830 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 424830 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level1470 : Covers 424830 gs 1470 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=4) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1470 : List (List Nat) := [[41, 251]]
theorem level424830 : Covers 424830 gs 424830 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=289) (words:=words1470)
    level1470 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q424830_N289
theorem fallback : checkGen 424830 335 = true := check_of_cover (by decide) level424830
end Q424830
namespace Q422940
def allowed : List Nat := [11, 13, 17, 29, 31, 61, 67, 73, 173]
abbrev gs := gensFor 422940 335 422940
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 422940 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 422940 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 422940 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 422940 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 422940 gs 420 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words420 : List (List Nat) := [[29, 29], [17, 173]]
theorem level7980 : Covers 422940 gs 7980 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words420)
    level420 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words7980 : List (List Nat) := [[31, 67, 73]]
theorem level422940 : Covers 422940 gs 422940 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=53) (words:=words7980)
    level7980 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q422940_N53
theorem fallback : checkGen 422940 335 = true := check_of_cover (by decide) level422940
end Q422940
namespace Q418950
def allowed : List Nat := [11, 17, 23, 31, 37, 41, 43, 47, 199]
abbrev gs := gensFor 418950 335 418950
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 418950 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 418950 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 418950 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[37]]
theorem level450 : Covers 418950 gs 450 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=10) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words450 : List (List Nat) := [[11, 41]]
theorem level22050 : Covers 418950 gs 22050 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=49) (words:=words450)
    level450 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q418950_N49
def words22050 : List (List Nat) := [[17, 43, 43, 47], [23, 23, 31, 199]]
theorem level418950 : Covers 418950 gs 418950 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=4) (words:=words22050)
    level22050 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 418950 335 = true := check_of_cover (by decide) level418950
end Q418950
namespace Q420210
def allowed : List Nat := [11, 13, 19, 37, 97, 181, 241, 271]
abbrev gs := gensFor 420210 335 420210
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 420210 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 420210 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 420210 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 420210 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 420210 gs 630 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level14490 : Covers 420210 gs 14490 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=11) (words:=words630)
    level630 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words14490 : List (List Nat) := [[13, 37, 241]]
theorem level420210 : Covers 420210 gs 420210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=14) (words:=words14490)
    level14490 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 420210 335 = true := check_of_cover (by decide) level420210
end Q420210
namespace Q424410
def allowed : List Nat := [11, 13, 29, 31, 163, 211, 277]
abbrev gs := gensFor 424410 335 424410
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 424410 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 424410 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 424410 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 424410 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 424410 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[211], [29, 29]]
theorem level9030 : Covers 424410 gs 9030 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=43) (rounds:=4) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words9030 : List (List Nat) := [[163, 277]]
theorem level424410 : Covers 424410 gs 424410 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=47) (words:=words9030)
    level9030 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q424410_N47
theorem fallback : checkGen 424410 335 = true := check_of_cover (by decide) level424410
end Q424410
namespace Q420090
def allowed : List Nat := [7, 13, 17, 31, 59, 61, 127, 167, 331]
abbrev gs := gensFor 420090 335 420090
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 420090 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 420090 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 420090 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 420090 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level330 : Covers 420090 gs 330 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words330 : List (List Nat) := [[331], [13, 127]]
theorem level6270 : Covers 420090 gs 6270 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=2) (words:=words330)
    level330 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6270 : List (List Nat) := [[7, 59, 167]]
theorem level420090 : Covers 420090 gs 420090 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=67) (words:=words6270)
    level6270 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q420090_N67
theorem fallback : checkGen 420090 335 = true := check_of_cover (by decide) level420090
end Q420090
namespace Q419430
def allowed : List Nat := [7, 17, 37, 61, 79, 151, 271, 331]
abbrev gs := gensFor 419430 335 419430
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 419430 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 419430 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 419430 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 419430 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level330 : Covers 419430 gs 330 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words330 : List (List Nat) := [[331]]
theorem level10230 : Covers 419430 gs 10230 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=14) (words:=words330)
    level330 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words10230 : List (List Nat) := [[7, 37, 79], [151, 271]]
theorem level419430 : Covers 419430 gs 419430 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=41) (rounds:=3) (words:=words10230)
    level10230 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 419430 335 = true := check_of_cover (by decide) level419430
end Q419430
namespace Q421590
def allowed : List Nat := [7, 11, 29, 31, 61, 71, 101, 223, 233]
abbrev gs := gensFor 421590 335 421590
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 421590 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 421590 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 421590 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 421590 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level390 : Covers 421590 gs 390 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words390 : List (List Nat) := [[11, 71], [7, 223]]
theorem level8970 : Covers 421590 gs 8970 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=6) (words:=words390)
    level390 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8970 : List (List Nat) := [[7, 11, 233], [7, 7, 29, 101]]
theorem level421590 : Covers 421590 gs 421590 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=47) (rounds:=5) (words:=words8970)
    level8970 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 421590 335 = true := check_of_cover (by decide) level421590
end Q421590
namespace Q418470
def allowed : List Nat := [7, 11, 17, 23, 31, 53, 61, 97, 281]
abbrev gs := gensFor 418470 335 418470
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 418470 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 418470 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 418470 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 418470 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level390 : Covers 418470 gs 390 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words390 : List (List Nat) := [[17, 23]]
theorem level11310 : Covers 418470 gs 11310 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=14) (words:=words390)
    level390 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words11310 : List (List Nat) := [[7, 23, 281], [11, 53, 97]]
theorem level418470 : Covers 418470 gs 418470 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=37) (rounds:=4) (words:=words11310)
    level11310 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 418470 335 = true := check_of_cover (by decide) level418470
end Q418470
namespace Q425334
def allowed : List Nat := [5, 11, 17, 31, 43, 59, 83, 149, 211, 257]
abbrev gs := gensFor 425334 335 425334
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 425334 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 425334 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 425334 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[5, 5], [31]]
theorem level42 : Covers 425334 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[43], [5, 17]]
theorem level546 : Covers 425334 gs 546 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words546 : List (List Nat) := [[11, 149], [17, 257]]
theorem level10374 : Covers 425334 gs 10374 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words546)
    level546 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words10374 : List (List Nat) := [[5, 5, 5, 83], [5, 59, 211]]
theorem level425334 : Covers 425334 gs 425334 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=41) (rounds:=6) (words:=words10374)
    level10374 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 425334 335 = true := check_of_cover (by decide) level425334
end Q425334
namespace Q420546
def allowed : List Nat := [5, 11, 13, 29, 41, 43, 59, 83, 89, 97, 197, 211]
abbrev gs := gensFor 420546 335 420546
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 420546 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 420546 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 420546 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [5, 5]]
theorem level42 : Covers 420546 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[43], [211]]
theorem level714 : Covers 420546 gs 714 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=2) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words714 : List (List Nat) := [[5, 11, 13], [29, 197]]
theorem level13566 : Covers 420546 gs 13566 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words714)
    level714 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words13566 : List (List Nat) := [[11, 89, 97], [5, 41, 59, 83]]
theorem level420546 : Covers 420546 gs 420546 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=4) (words:=words13566)
    level13566 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 420546 335 = true := check_of_cover (by decide) level420546
end Q420546
namespace Q431970
def allowed : List Nat := [13, 23, 31, 37, 131, 173, 211]
abbrev gs := gensFor 431970 336 431970
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 431970 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 431970 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 431970 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 431970 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 431970 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level25410 : Covers 431970 gs 25410 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=121) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q431970_N121
def words25410 : List (List Nat) := [[37, 131, 173]]
theorem level431970 : Covers 431970 gs 431970 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words25410)
    level25410 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 431970 336 = true := check_of_cover (by decide) level431970
end Q431970
namespace Q429660
def allowed : List Nat := [13, 17, 19, 29, 37, 67, 83, 97, 107, 139, 167, 181, 251]
abbrev gs := gensFor 429660 336 429660
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 429660 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 429660 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level36 : Covers 429660 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 429660 gs 180 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words180 : List (List Nat) := [[181], [19, 19]]
theorem level1260 : Covers 429660 gs 1260 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words180)
    level180 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1260 : List (List Nat) := [[13, 97]]
theorem level13860 : Covers 429660 gs 13860 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words1260)
    level1260 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words13860 : List (List Nat) := [[83, 167], [29, 67, 107], [29, 139, 251]]
theorem level429660 : Covers 429660 gs 429660 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=1) (words:=words13860)
    level13860 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 429660 336 = true := check_of_cover (by decide) level429660
end Q429660
namespace Q427350
def allowed : List Nat := [13, 17, 23, 29, 31, 53, 67, 107, 137, 151, 271]
abbrev gs := gensFor 427350 336 427350
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 427350 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 427350 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 427350 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level150 : Covers 427350 gs 150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=9) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words150 : List (List Nat) := [[151], [17, 53]]
theorem level1050 : Covers 427350 gs 1050 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words150)
    level150 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1050 : List (List Nat) := [[23, 137], [31, 271]]
theorem level11550 : Covers 427350 gs 11550 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words1050)
    level1050 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words11550 : List (List Nat) := [[29, 67, 107]]
theorem level427350 : Covers 427350 gs 427350 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=37) (words:=words11550)
    level11550 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q427350_N37
theorem fallback : checkGen 427350 336 = true := check_of_cover (by decide) level427350
end Q427350
namespace Q434280
def allowed : List Nat := [13, 17, 19, 29, 31, 73, 241, 263, 271]
abbrev gs := gensFor 434280 336 434280
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 434280 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level8 : Covers 434280 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 434280 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 434280 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[241]]
theorem level840 : Covers 434280 gs 840 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words840 : List (List Nat) := [[29, 29], [31, 271]]
theorem level9240 : Covers 434280 gs 9240 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words840)
    level840 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words9240 : List (List Nat) := [[17, 31, 263]]
theorem level434280 : Covers 434280 gs 434280 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=47) (words:=words9240)
    level9240 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q434280_N47
theorem fallback : checkGen 434280 336 = true := check_of_cover (by decide) level434280
end Q434280
namespace Q434070
def allowed : List Nat := [11, 19, 31, 37, 47, 59, 61, 127, 181, 271]
abbrev gs := gensFor 434070 336 434070
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 434070 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 434070 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 434070 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 434070 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 434070 gs 630 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words630 : List (List Nat) := [[31, 61]]
theorem level8190 : Covers 434070 gs 8190 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=6) (words:=words630)
    level630 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8190 : List (List Nat) := [[181, 181], [47, 59, 127]]
theorem level434070 : Covers 434070 gs 434070 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=53) (rounds:=4) (words:=words8190)
    level8190 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 434070 336 = true := check_of_cover (by decide) level434070
end Q434070
namespace Q431340
def allowed : List Nat := [11, 17, 29, 37, 41, 43, 61, 67, 127, 157, 163, 191, 313]
abbrev gs := gensFor 431340 336 431340
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 431340 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 431340 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 431340 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 431340 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 431340 gs 420 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words420 : List (List Nat) := [[29, 29], [41, 41], [11, 191]]
theorem level5460 : Covers 431340 gs 5460 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=1) (words:=words420)
    level420 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words5460 : List (List Nat) := [[43, 127], [67, 163], [157, 313]]
theorem level431340 : Covers 431340 gs 431340 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=79) (rounds:=2) (words:=words5460)
    level5460 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 431340 336 = true := check_of_cover (by decide) level431340
end Q431340
namespace Q428610
def allowed : List Nat := [11, 19, 31, 37, 41, 43, 61, 127, 211]
abbrev gs := gensFor 428610 336 428610
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 428610 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 428610 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 428610 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 428610 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 428610 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[211], [41, 41], [31, 61]]
theorem level2730 : Covers 428610 gs 2730 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=1) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127]]
theorem level428610 : Covers 428610 gs 428610 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=157) (words:=words2730)
    level2730 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q428610_N157
theorem fallback : checkGen 428610 336 = true := check_of_cover (by decide) level428610
end Q428610
namespace Q428400
def allowed : List Nat := [11, 13, 29, 31, 37, 79, 97, 109, 113, 131, 277]
abbrev gs := gensFor 428400 336 428400
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 428400 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level16 : Covers 428400 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[97], [113]]
theorem level144 : Covers 428400 gs 144 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words144 : List (List Nat) := [[11, 131], [31, 79], [37, 109]]
theorem level3600 : Covers 428400 gs 3600 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=2) (words:=words144)
    level144 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words3600 : List (List Nat) := [[13, 277]]
theorem level25200 : Covers 428400 gs 25200 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words3600)
    level3600 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words25200 : List (List Nat) := [[11, 29, 79]]
theorem level428400 : Covers 428400 gs 428400 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words25200)
    level25200 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 428400 336 = true := check_of_cover (by decide) level428400
end Q428400
namespace Q426930
def allowed : List Nat := [11, 13, 31, 211, 307]
abbrev gs := gensFor 426930 336 426930
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 426930 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 426930 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 426930 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 426930 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 426930 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level3990 : Covers 426930 gs 3990 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=9) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words3990 : List (List Nat) := [[13, 307]]
theorem level426930 : Covers 426930 gs 426930 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=107) (words:=words3990)
    level3990 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q426930_N107
theorem fallback : checkGen 426930 336 = true := check_of_cover (by decide) level426930
end Q426930
namespace Q430920
def allowed : List Nat := [11, 13, 41, 43, 59, 89, 137, 139, 211, 241]
abbrev gs := gensFor 430920 336 430920
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 430920 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level8 : Covers 430920 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level648 : Covers 430920 gs 648 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=81) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q430920_N81
def words648 : List (List Nat) := [[11, 59], [43, 211]]
theorem level3240 : Covers 430920 gs 3240 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words648)
    level648 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words3240 : List (List Nat) := [[11, 11, 241], [11, 43, 137]]
theorem level22680 : Covers 430920 gs 22680 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words3240)
    level3240 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words22680 : List (List Nat) := [[11, 89, 139]]
theorem level430920 : Covers 430920 gs 430920 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=8) (words:=words22680)
    level22680 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 430920 336 = true := check_of_cover (by decide) level430920
end Q430920
namespace Q429870
def allowed : List Nat := [11, 13, 31, 37, 97, 211, 241]
abbrev gs := gensFor 429870 336 429870
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 429870 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 429870 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 429870 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 429870 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 429870 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[211], [13, 97]]
theorem level4830 : Covers 429870 gs 4830 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=3) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4830 : List (List Nat) := [[13, 37, 241]]
theorem level429870 : Covers 429870 gs 429870 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=89) (words:=words4830)
    level4830 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q429870_N89
theorem fallback : checkGen 429870 336 = true := check_of_cover (by decide) level429870
end Q429870
namespace Q432390
def allowed : List Nat := [11, 13, 31, 37, 151, 211, 223]
abbrev gs := gensFor 432390 336 432390
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 432390 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 432390 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 432390 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 432390 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 432390 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level6090 : Covers 432390 gs 6090 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=14) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6090 : List (List Nat) := [[11, 11, 151, 31, 37, 223]]
theorem level432390 : Covers 432390 gs 432390 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=71) (words:=words6090)
    level6090 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q432390_N71
theorem fallback : checkGen 432390 336 = true := check_of_cover (by decide) level432390
end Q432390
namespace Q433290
def allowed : List Nat := [7, 17, 31, 61, 131, 211, 331]
abbrev gs := gensFor 433290 336 433290
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 433290 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 433290 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 433290 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 433290 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level330 : Covers 433290 gs 330 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words330 : List (List Nat) := [[331]]
theorem level4290 : Covers 433290 gs 4290 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=6) (words:=words330)
    level330 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4290 : List (List Nat) := [[61, 211, 131, 131]]
theorem level433290 : Covers 433290 gs 433290 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=101) (words:=words4290)
    level4290 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q433290_N101
theorem fallback : checkGen 433290 336 = true := check_of_cover (by decide) level433290
end Q433290
namespace Q426360
def allowed : List Nat := [7, 13, 23, 29, 37, 41, 53, 73, 179, 197, 241]
abbrev gs := gensFor 426360 336 426360
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 426360 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [13]]
theorem level8 : Covers 426360 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level24 : Covers 426360 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[7, 7], [73]]
theorem level120 : Covers 426360 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[241], [13, 37]]
theorem level1320 : Covers 426360 gs 1320 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1320 : List (List Nat) := [[7, 23, 41]]
theorem level22440 : Covers 426360 gs 22440 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words1320)
    level1320 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words22440 : List (List Nat) := [[29, 53, 73], [7, 179, 197]]
theorem level426360 : Covers 426360 gs 426360 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words22440)
    level22440 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 426360 336 = true := check_of_cover (by decide) level426360
end Q426360
namespace Q432630
def allowed : List Nat := [7, 13, 17, 29, 31, 37, 43, 127, 239, 271, 283]
abbrev gs := gensFor 432630 336 432630
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 432630 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 432630 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [17]]
theorem level18 : Covers 432630 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[37]]
theorem level90 : Covers 432630 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[7, 13], [271]]
theorem level990 : Covers 432630 gs 990 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words990 : List (List Nat) := [[7, 283], [29, 239]]
theorem level18810 : Covers 432630 gs 18810 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words990)
    level990 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18810 : List (List Nat) := [[31, 43, 127]]
theorem level432630 : Covers 432630 gs 432630 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=11) (words:=words18810)
    level18810 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 432630 336 = true := check_of_cover (by decide) level432630
end Q432630
namespace Q429780
def allowed : List Nat := [7, 11, 17, 23, 37, 61, 71, 173, 241, 257, 263]
abbrev gs := gensFor 429780 336 429780
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 429780 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 429780 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 429780 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 429780 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61], [11, 11], [241]]
theorem level780 : Covers 429780 gs 780 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=1) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words780 : List (List Nat) := [[11, 71]]
theorem level14820 : Covers 429780 gs 14820 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=9) (words:=words780)
    level780 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words14820 : List (List Nat) := [[173, 257], [7, 7, 23, 263]]
theorem level429780 : Covers 429780 gs 429780 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=3) (words:=words14820)
    level14820 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 429780 336 = true := check_of_cover (by decide) level429780
end Q429780
namespace Q434010
def allowed : List Nat := [7, 11, 31, 73, 139]
abbrev gs := gensFor 434010 336 434010
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 434010 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 434010 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 434010 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 434010 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level510 : Covers 434010 gs 510 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=8) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words510 : List (List Nat) := [[7, 73]]
theorem level11730 : Covers 434010 gs 11730 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=11) (words:=words510)
    level510 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words11730 : List (List Nat) := [[7, 7, 31, 139]]
theorem level434010 : Covers 434010 gs 434010 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=37) (words:=words11730)
    level11730 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q434010_N37
theorem fallback : checkGen 434010 336 = true := check_of_cover (by decide) level434010
end Q434010
namespace Q426426
def allowed : List Nat := [5, 17, 19, 31, 37, 41, 43, 293]
abbrev gs := gensFor 426426 336 426426
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 426426 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 426426 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 426426 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[19]]
theorem level42 : Covers 426426 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[43], [5, 17]]
theorem level462 : Covers 426426 gs 462 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words462 : List (List Nat) := [[5, 5, 37]]
theorem level6006 : Covers 426426 gs 6006 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words462)
    level462 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6006 : List (List Nat) := [[41, 293, 5, 5, 31, 31, 5, 5, 31, 31]]
theorem level426426 : Covers 426426 gs 426426 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=71) (words:=words6006)
    level6006 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q426426_N71
theorem fallback : checkGen 426426 336 = true := check_of_cover (by decide) level426426
end Q426426
namespace Q426972
def allowed : List Nat := [5, 11, 29, 47, 61, 79, 83, 101, 113, 139]
abbrev gs := gensFor 426972 336 426972
theorem ok : allowed ⊆ gs :=
  FM06.Search.permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 426972 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 426972 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 426972 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[5, 5], [61]]
theorem level84 : Covers 426972 gs 84 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words84 : List (List Nat) := [[5, 101]]
theorem level1092 : Covers 426972 gs 1092 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words84)
    level84 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1092 : List (List Nat) := [[29, 113], [5, 11, 139]]
theorem level18564 : Covers 426972 gs 18564 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=2) (words:=words1092)
    level1092 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18564 : List (List Nat) := [[5, 47, 79], [11, 61, 83]]
theorem level426972 : Covers 426972 gs 426972 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=3) (words:=words18564)
    level18564 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 426972 336 = true := check_of_cover (by decide) level426972
end Q426972
end FM06.Lower.C2
