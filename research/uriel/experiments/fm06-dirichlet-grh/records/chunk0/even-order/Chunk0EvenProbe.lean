import Chunk0EvenOrder

namespace FM06.Chunk0.EvenProbe
open FM06.Search FM06.Chunk0.CRT Ankeny.Checker
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096

private theorem card1024 : Nat.card (ZMod 1024)ˣ = 2 * 2 ^ (7 + 1) := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (2 ^ (9 + 1)) = 2 * 2 ^ (7 + 1)
  rw [Nat.totient_prime_pow_succ Nat.prime_two]
  decide

theorem local15360 : reachesAll 1024 [77, 7] = true :=
  reaches_of_half_order_tests (a := 77) (b := 7) (k := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) card1024 (by decide +kernel) (by decide +kernel)

theorem local107520 : reachesAll 1024 [13, 11] = true :=
  reaches_of_half_order_tests (a := 13) (b := 11) (k := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) card1024 (by decide +kernel) (by decide +kernel)

namespace Q15360
def allowed : List Nat := [7, 11, 13, 37, 61, 67, 89, 107]
abbrev gs := gensFor 15360 185 15360
theorem admitted : allowed ⊆ gs := permitted (by decide) (by decide +kernel)
theorem level1024 : Covers 15360 gs 1024 :=
  lift_from_reaches (words := [[7, 11], [7]]) (m := 1) (n := 1024)
    (initial_cover _ _) admitted (by decide) (by decide) (by decide)
    (by decide +kernel) local15360
theorem level3072 : Covers 15360 gs 3072 :=
  enlarge_with_mask (n := 3) (rounds := 1) (words := [[67, 107]])
    level1024 admitted (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
theorem level15360 : Covers 15360 gs 15360 :=
  enlarge_with_mask (n := 5) (rounds := 1) (words := [[7, 11, 13, 89], [7, 7, 37, 61]])
    level3072 admitted (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 15360 185 = true := check_of_cover (by decide) level15360
end Q15360

namespace Q107520
def allowed : List Nat := [11, 13, 17, 19, 23, 107, 181, 199, 241]
abbrev gs := gensFor 107520 268 107520
theorem admitted : allowed ⊆ gs := permitted (by decide) (by decide +kernel)
theorem level1024 : Covers 107520 gs 1024 :=
  lift_from_reaches (words := [[13], [11]]) (m := 1) (n := 1024)
    (initial_cover _ _) admitted (by decide) (by decide) (by decide)
    (by decide +kernel) local107520
theorem level3072 : Covers 107520 gs 3072 :=
  enlarge_with_mask (n := 3) (rounds := 1) (words := [[17, 241]])
    level1024 admitted (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
theorem level15360 : Covers 107520 gs 15360 :=
  enlarge_with_mask (n := 5) (rounds := 1) (words := [[13, 19, 199]])
    level3072 admitted (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
theorem level107520 : Covers 107520 gs 107520 :=
  enlarge_with_mask (n := 7) (rounds := 3) (words := [[23, 107, 181]])
    level15360 admitted (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 107520 268 = true := check_of_cover (by decide) level107520
end Q107520

#check local15360
#check local107520
#check Q15360.fallback
#check Q107520.fallback
#print axioms local15360
#print axioms local107520
#print axioms Q15360.fallback
#print axioms Q107520.fallback
end FM06.Chunk0.EvenProbe
