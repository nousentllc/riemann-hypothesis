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

private theorem card53 : Nat.card (ZMod 53)ˣ = 52 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (53 ^ (0 + 1)) = 52
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 53)]
  decide

private theorem card67 : Nat.card (ZMod 67)ˣ = 66 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (67 ^ (0 + 1)) = 66
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 67)]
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

private theorem card243 : Nat.card (ZMod 243)ˣ = 162 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (3 ^ (4 + 1)) = 162
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 3)]
  decide

private theorem card317 : Nat.card (ZMod 317)ˣ = 316 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (317 ^ (0 + 1)) = 316
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 317)]
  decide

private theorem card331 : Nat.card (ZMod 331)ˣ = 330 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (331 ^ (0 + 1)) = 330
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 331)]
  decide

private theorem card337 : Nat.card (ZMod 337)ˣ = 336 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (337 ^ (0 + 1)) = 336
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 337)]
  decide

theorem reaches_Q1902_N317 : reachesAll 317 [13] = true := by
  apply reaches_of_primitive_tests (a:=13) (by decide) (by decide) (by decide)
  rw [card317]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (79)) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 79 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 79))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q1902_N317

theorem reaches_Q1908_N53 : reachesAll 53 [20] = true := by
  apply reaches_of_primitive_tests (a:=20) (by decide) (by decide) (by decide)
  rw [card53]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (13)) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q1908_N53

theorem reaches_Q1926_N107 : reachesAll 107 [55] = true := by
  apply reaches_of_primitive_tests (a:=55) (by decide) (by decide) (by decide)
  rw [card107]
  intro p hp hd
  have expanded : p ∣ 2 * (53) := hd
  have possible : p = 2 ∨ p = 53 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 53))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q1926_N107

theorem reaches_Q1944_N243 : reachesAll 243 [182] = true := by
  apply reaches_of_primitive_tests (a:=182) (by decide) (by decide) (by decide)
  rw [card243]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (3 * (3)))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q1944_N243

theorem reaches_Q1956_N163 : reachesAll 163 [148] = true := by
  apply reaches_of_primitive_tests (a:=148) (by decide) (by decide) (by decide)
  rw [card163]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (3 * (3)))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q1956_N163

theorem reaches_Q1962_N109 : reachesAll 109 [37] = true := by
  apply reaches_of_primitive_tests (a:=37) (by decide) (by decide) (by decide)
  rw [card109]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (3 * (3)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q1962_N109

theorem reaches_Q1974_N47 : reachesAll 47 [43] = true := by
  apply reaches_of_primitive_tests (a:=43) (by decide) (by decide) (by decide)
  rw [card47]
  intro p hp hd
  have expanded : p ∣ 2 * (23) := hd
  have possible : p = 2 ∨ p = 23 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q1974_N47

theorem reaches_Q1986_N331 : reachesAll 331 [306] = true := by
  apply reaches_of_primitive_tests (a:=306) (by decide) (by decide) (by decide)
  rw [card331]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (5 * (11))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q1986_N331

theorem reaches_Q1992_N83 : reachesAll 83 [73] = true := by
  apply reaches_of_primitive_tests (a:=73) (by decide) (by decide) (by decide)
  rw [card83]
  intro p hp hd
  have expanded : p ∣ 2 * (41) := hd
  have possible : p = 2 ∨ p = 41 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 41))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q1992_N83

theorem reaches_Q1998_N37 : reachesAll 37 [18] = true := by
  apply reaches_of_primitive_tests (a:=18) (by decide) (by decide) (by decide)
  rw [card37]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (3))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q1998_N37

theorem reaches_Q2004_N167 : reachesAll 167 [13] = true := by
  apply reaches_of_primitive_tests (a:=13) (by decide) (by decide) (by decide)
  rw [card167]
  intro p hp hd
  have expanded : p ∣ 2 * (83) := hd
  have possible : p = 2 ∨ p = 83 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 83))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q2004_N167

theorem reaches_Q2010_N67 : reachesAll 67 [31] = true := by
  apply reaches_of_primitive_tests (a:=31) (by decide) (by decide) (by decide)
  rw [card67]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (11)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q2010_N67

theorem reaches_Q2022_N337 : reachesAll 337 [19] = true := by
  apply reaches_of_primitive_tests (a:=19) (by decide) (by decide) (by decide)
  rw [card337]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (2 * (3 * (7))))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q2022_N337

theorem reaches_Q2028_N169 : reachesAll 169 [37] = true := by
  apply reaches_of_primitive_tests (a:=37) (by decide) (by decide) (by decide)
  rw [card169]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (13))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q2028_N169

theorem reaches_Q2034_N113 : reachesAll 113 [19] = true := by
  apply reaches_of_primitive_tests (a:=19) (by decide) (by decide) (by decide)
  rw [card113]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (2 * (7)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q2034_N113

end FM06.OrderWitness
namespace FM06.Lower.C0
open LLS.Check Ankeny.Checker FM06.Search
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q1902
def allowed : List Nat := [5, 13]
abbrev gs := gensFor 1902 114 1902
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 1902 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1902 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 1902 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level1902 : Covers 1902 gs 1902 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=317) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q1902_N317
theorem fallback : checkGen 1902 114 = true := check_of_cover (by decide) level1902
end Q1902
namespace Q1908
def allowed : List Nat := [5, 7, 73]
abbrev gs := gensFor 1908 114 1908
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 1908 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 1908 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level36 : Covers 1908 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[73]]
theorem level1908 : Covers 1908 gs 1908 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=53) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q1908_N53
theorem fallback : checkGen 1908 114 = true := check_of_cover (by decide) level1908
end Q1908
namespace Q1914
def allowed : List Nat := [5, 7, 19, 67]
abbrev gs := gensFor 1914 114 1914
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 1914 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1914 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 1914 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level66 : Covers 1914 gs 66 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words66 : List (List Nat) := [[67], [7, 19]]
theorem level1914 : Covers 1914 gs 1914 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=4) (words:=words66)
    level66 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 1914 114 = true := check_of_cover (by decide) level1914
end Q1914
namespace Q1920
def allowed : List Nat := [7, 11, 29, 47, 53, 79]
abbrev gs := gensFor 1920 114 1920
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 1920 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
def gens1 : List Nat := words1.map fun w => w.prod % 128
theorem sweep1_1 : FM06.Chunk0.sweep 128 gens1 2 = 2658458685482855464225645872315107458 := by decide +kernel
theorem mask1_1 : FM06.Chunk0.closeN 128 gens1 1 2 = 2658458685482855464225645872315107458 := by
  exact sweep1_1
theorem sweep1_2 : FM06.Chunk0.sweep 128 gens1 2658458685482855464225645872315107458 = 2661054834579450521339492722983176834 := by decide +kernel
theorem mask1_2 : FM06.Chunk0.closeN 128 gens1 2 2 = 2661054834579450521339492722983176834 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_1, sweep1_2]
theorem sweep1_3 : FM06.Chunk0.sweep 128 gens1 2661054834579450521339492722983176834 = 3325669466297246397107942530241145474 := by decide +kernel
theorem mask1_3 : FM06.Chunk0.closeN 128 gens1 3 2 = 3325669466297246397107942530241145474 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_2, sweep1_3]
theorem sweep1_4 : FM06.Chunk0.sweep 128 gens1 3325669466297246397107942530241145474 = 45913091166185902819905483813857438346 := by decide +kernel
theorem mask1_4 : FM06.Chunk0.closeN 128 gens1 4 2 = 45913091166185902819905483813857438346 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_3, sweep1_4]
theorem sweep1_5 : FM06.Chunk0.sweep 128 gens1 45913091166185902819905483813857438346 = 56547574320683296093080096524714289802 := by decide +kernel
theorem mask1_5 : FM06.Chunk0.closeN 128 gens1 5 2 = 56547574320683296093080096524714289802 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_4, sweep1_5]
theorem sweep1_6 : FM06.Chunk0.sweep 128 gens1 56547574320683296093080096524714289802 = 226854911280625642308916404954512140970 := by decide +kernel
theorem mask1_6 : FM06.Chunk0.closeN 128 gens1 6 2 = 226854911280625642308916404954512140970 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_5, sweep1_6]
theorem level128 : Covers 1920 gs 128 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=128) (rounds:=6) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by change FM06.Chunk0.coversUnits 128 (FM06.Chunk0.closeN 128 gens1 6 2) = true; rw [mask1_6]; decide +kernel)
def words128 : List (List Nat) := [[47, 79]]
theorem level384 : Covers 1920 gs 384 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words128)
    level128 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words384 : List (List Nat) := [[29, 53]]
theorem level1920 : Covers 1920 gs 1920 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words384)
    level384 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 1920 114 = true := check_of_cover (by decide) level1920
end Q1920
namespace Q1926
def allowed : List Nat := [5, 11]
abbrev gs := gensFor 1926 114 1926
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 1926 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1926 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level18 : Covers 1926 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[5, 11]]
theorem level1926 : Covers 1926 gs 1926 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=107) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q1926_N107
theorem fallback : checkGen 1926 114 = true := check_of_cover (by decide) level1926
end Q1926
namespace Q1932
def allowed : List Nat := [5, 11, 13, 17, 101]
abbrev gs := gensFor 1932 114 1932
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 1932 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 1932 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 1932 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13], [5, 5]]
theorem level84 : Covers 1932 gs 84 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words84 : List (List Nat) := [[5, 17], [5, 101]]
theorem level1932 : Covers 1932 gs 1932 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=5) (words:=words84)
    level84 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 1932 114 = true := check_of_cover (by decide) level1932
end Q1932
namespace Q1938
def allowed : List Nat := [5, 7, 41, 103]
abbrev gs := gensFor 1938 114 1938
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 1938 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1938 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 1938 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level102 : Covers 1938 gs 102 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words102 : List (List Nat) := [[103], [5, 41]]
theorem level1938 : Covers 1938 gs 1938 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words102)
    level102 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 1938 114 = true := check_of_cover (by decide) level1938
end Q1938
namespace Q1944
def allowed : List Nat := [5, 7, 17]
abbrev gs := gensFor 1944 114 1944
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 1944 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [7]]
theorem level8 : Covers 1944 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17, 5, 5]]
theorem level1944 : Covers 1944 gs 1944 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=243) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q1944_N243
theorem fallback : checkGen 1944 114 = true := check_of_cover (by decide) level1944
end Q1944
namespace Q1950
def allowed : List Nat := [7, 11, 19, 43]
abbrev gs := gensFor 1950 114 1950
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 1950 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1950 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1950 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7], [19]]
theorem level150 : Covers 1950 gs 150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words150 : List (List Nat) := [[7, 43]]
theorem level1950 : Covers 1950 gs 1950 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words150)
    level150 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 1950 114 = true := check_of_cover (by decide) level1950
end Q1950
namespace Q1956
def allowed : List Nat := [5, 7, 13]
abbrev gs := gensFor 1956 114 1956
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 1956 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 1956 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 1956 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13, 7, 7]]
theorem level1956 : Covers 1956 gs 1956 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=163) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q1956_N163
theorem fallback : checkGen 1956 114 = true := check_of_cover (by decide) level1956
end Q1956
namespace Q1960
def allowed : List Nat := [3, 13, 17, 41]
abbrev gs := gensFor 1960 114 1960
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 1960 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[3], [13]]
theorem level8 : Covers 1960 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[3, 3], [17]]
theorem level40 : Covers 1960 gs 40 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words40 : List (List Nat) := [[41], [3, 3, 3, 3]]
theorem level1960 : Covers 1960 gs 1960 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=5) (words:=words40)
    level40 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 1960 114 = true := check_of_cover (by decide) level1960
end Q1960
namespace Q1962
def allowed : List Nat := [5, 37]
abbrev gs := gensFor 1962 114 1962
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 1962 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1962 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level18 : Covers 1962 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[37]]
theorem level1962 : Covers 1962 gs 1962 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=109) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q1962_N109
theorem fallback : checkGen 1962 114 = true := check_of_cover (by decide) level1962
end Q1962
namespace Q1968
def allowed : List Nat := [5, 7, 17, 97]
abbrev gs := gensFor 1968 115 1968
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 1968 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [7]]
theorem level16 : Covers 1968 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 1968 gs 48 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words48 : List (List Nat) := [[7, 7], [97]]
theorem level1968 : Covers 1968 gs 1968 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=41) (rounds:=5) (words:=words48)
    level48 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 1968 115 = true := check_of_cover (by decide) level1968
end Q1968
namespace Q1974
def allowed : List Nat := [5, 13, 19, 43]
abbrev gs := gensFor 1974 115 1974
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 1974 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1974 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 1974 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [19]]
theorem level42 : Covers 1974 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[43]]
theorem level1974 : Covers 1974 gs 1974 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=47) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q1974_N47
theorem fallback : checkGen 1974 115 = true := check_of_cover (by decide) level1974
end Q1974
namespace Q1980
def allowed : List Nat := [7, 13, 17, 19, 37, 103]
abbrev gs := gensFor 1980 115 1980
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 1980 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 1980 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level36 : Covers 1980 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 1980 gs 180 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words180 : List (List Nat) := [[19, 19], [7, 103]]
theorem level1980 : Covers 1980 gs 1980 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words180)
    level180 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 1980 115 = true := check_of_cover (by decide) level1980
end Q1980
namespace Q1986
def allowed : List Nat := [5, 7, 13]
abbrev gs := gensFor 1986 115 1986
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 1986 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1986 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 1986 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7, 7, 13]]
theorem level1986 : Covers 1986 gs 1986 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=331) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q1986_N331
theorem fallback : checkGen 1986 115 = true := check_of_cover (by decide) level1986
end Q1986
namespace Q1992
def allowed : List Nat := [5, 7, 17, 73]
abbrev gs := gensFor 1992 115 1992
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 1992 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [7]]
theorem level8 : Covers 1992 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 1992 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level1992 : Covers 1992 gs 1992 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=83) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q1992_N83
theorem fallback : checkGen 1992 115 = true := check_of_cover (by decide) level1992
end Q1992
namespace Q1998
def allowed : List Nat := [5, 11]
abbrev gs := gensFor 1998 115 1998
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 1998 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1998 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level54 : Covers 1998 gs 54 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=8) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words54 : List (List Nat) := [[5, 11]]
theorem level1998 : Covers 1998 gs 1998 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=37) (words:=words54)
    level54 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q1998_N37
theorem fallback : checkGen 1998 115 = true := check_of_cover (by decide) level1998
end Q1998
namespace Q2002
def allowed : List Nat := [3, 5, 29, 31, 37, 103]
abbrev gs := gensFor 2002 115 2002
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 2002 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2002 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[3]]
theorem level14 : Covers 2002 gs 14 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words14 : List (List Nat) := [[3, 5], [29]]
theorem level154 : Covers 2002 gs 154 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words14)
    level14 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words154 : List (List Nat) := [[5, 31], [3, 103], [5, 5, 37]]
theorem level2002 : Covers 2002 gs 2002 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=1) (words:=words154)
    level154 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 2002 115 = true := check_of_cover (by decide) level2002
end Q2002
namespace Q2004
def allowed : List Nat := [5, 7, 13]
abbrev gs := gensFor 2004 115 2004
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 2004 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 2004 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 2004 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level2004 : Covers 2004 gs 2004 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=167) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q2004_N167
theorem fallback : checkGen 2004 115 = true := check_of_cover (by decide) level2004
end Q2004
namespace Q2010
def allowed : List Nat := [7, 11, 31]
abbrev gs := gensFor 2010 115 2010
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 2010 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2010 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 2010 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 2010 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level2010 : Covers 2010 gs 2010 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=67) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q2010_N67
theorem fallback : checkGen 2010 115 = true := check_of_cover (by decide) level2010
end Q2010
namespace Q2016
def allowed : List Nat := [5, 11, 13, 17, 61]
abbrev gs := gensFor 2016 115 2016
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 2016 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [11]]
theorem level32 : Covers 2016 gs 32 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=32) (rounds:=3) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words32 : List (List Nat) := [[5, 13]]
theorem level288 : Covers 2016 gs 288 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words32)
    level32 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words288 : List (List Nat) := [[17, 17], [5, 17, 61]]
theorem level2016 : Covers 2016 gs 2016 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words288)
    level288 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 2016 115 = true := check_of_cover (by decide) level2016
end Q2016
namespace Q2022
def allowed : List Nat := [5, 19]
abbrev gs := gensFor 2022 115 2022
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 2022 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2022 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 2022 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[19]]
theorem level2022 : Covers 2022 gs 2022 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=337) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q2022_N337
theorem fallback : checkGen 2022 115 = true := check_of_cover (by decide) level2022
end Q2022
namespace Q2028
def allowed : List Nat := [5, 7, 37]
abbrev gs := gensFor 2028 115 2028
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 2028 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 2028 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 2028 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level2028 : Covers 2028 gs 2028 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=169) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q2028_N169
theorem fallback : checkGen 2028 115 = true := check_of_cover (by decide) level2028
end Q2028
namespace Q2030
def allowed : List Nat := [3, 11, 13, 31, 71]
abbrev gs := gensFor 2030 115 2030
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 2030 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2030 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[3]]
theorem level10 : Covers 2030 gs 10 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words10 : List (List Nat) := [[11], [31]]
theorem level70 : Covers 2030 gs 70 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words10)
    level10 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words70 : List (List Nat) := [[71], [3, 3, 3, 13]]
theorem level2030 : Covers 2030 gs 2030 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=5) (words:=words70)
    level70 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 2030 115 = true := check_of_cover (by decide) level2030
end Q2030
namespace Q2034
def allowed : List Nat := [5, 19]
abbrev gs := gensFor 2034 116 2034
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 2034 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2034 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level18 : Covers 2034 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19]]
theorem level2034 : Covers 2034 gs 2034 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=113) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q2034_N113
theorem fallback : checkGen 2034 116 = true := check_of_cover (by decide) level2034
end Q2034
namespace Q2040
def allowed : List Nat := [7, 11, 13, 37, 41, 73]
abbrev gs := gensFor 2040 116 2040
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 2040 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level8 : Covers 2040 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level24 : Covers 2040 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[7, 7], [73]]
theorem level120 : Covers 2040 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[11, 11], [13, 37]]
theorem level2040 : Covers 2040 gs 2040 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=2) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 2040 116 = true := check_of_cover (by decide) level2040
end Q2040
namespace Q2046
def allowed : List Nat := [5, 7, 19, 53, 67]
abbrev gs := gensFor 2046 116 2046
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 2046 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2046 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 2046 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level66 : Covers 2046 gs 66 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words66 : List (List Nat) := [[67], [7, 19], [5, 53]]
theorem level2046 : Covers 2046 gs 2046 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=3) (words:=words66)
    level66 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 2046 116 = true := check_of_cover (by decide) level2046
end Q2046
end FM06.Lower.C0
