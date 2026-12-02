import OrderPrimitive

namespace FM06.OrderWitness
open Ankeny.Checker

/-- A product of available residues can be used as a primitive generator for the same search. -/
theorem reaches_of_primitive_product {n : ℕ} [NeZero n] (large : 1 < n) {gs : List ℕ}
    (pieces : List ℕ) (contained : pieces ⊆ gs) (cop : (pieces.prod % n).Coprime n)
    (tests : ∀ p : ℕ, p.Prime → p ∣ Nat.card (ZMod n)ˣ →
      (pieces.prod % n) ^ (Nat.card (ZMod n)ˣ / p) % n ≠ 1 % n) :
    reachesAll n gs = true := by
  have withProduct : reachesAll n (pieces.prod % n :: gs) = true :=
    reaches_of_primitive_tests large (List.mem_cons_self ..) cop tests
  apply (FM06.Search.reaches_iff_closed (q:=n) large gs).2
  intro P one step i hi unit
  let Bound (j : ℕ) := P j ∧ j < n
  have nz : 0 < n := by omega
  have compose (ls : List ℕ) (sub : ls ⊆ gs) (x : ℕ) (hx : Bound x) :
      Bound (x * ls.prod % n) := by
    induction ls generalizing x with
    | nil =>
      change P x ∧ x < n at hx
      simpa [Nat.mod_eq_of_lt hx.2] using hx
    | cons a as ih =>
      have ha : a ∈ gs := sub (List.mem_cons_self ..)
      have rest : as ⊆ gs := fun _ h => sub (List.mem_cons_of_mem _ h)
      have start : Bound (x*a%n) := ⟨step x hx.1 a ha, Nat.mod_lt _ nz⟩
      have moved := ih rest _ start
      simpa only [List.prod_cons, Nat.mod_mul_mod, Nat.mul_assoc] using moved
  have boundStep : ∀ j, Bound j → ∀ g ∈ pieces.prod % n :: gs, Bound (j*g%n) := by
    intro j hj g hg
    rcases List.mem_cons.mp hg with rfl | ordinary
    · have h := compose pieces contained j hj
      simpa only [Nat.mul_mod_mod] using h
    · exact ⟨step j hj.1 g ordinary,Nat.mod_lt _ nz⟩
  exact ((FM06.Search.reaches_iff_closed (q:=n) large _).1 withProduct Bound
    ⟨one,large⟩ boundStep i hi unit).1

#print axioms reaches_of_primitive_product

set_option exponentiation.threshold 4096
set_option maxRecDepth 100000

private theorem card729 : Nat.card (ZMod 729)ˣ = 486 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (3 ^ (5 + 1)) = 486
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 3)]
  decide

private theorem card1369 : Nat.card (ZMod 1369)ˣ = 1332 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (37 ^ (1 + 1)) = 1332
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 37)]
  decide

theorem reaches_Q561330_N729 : reachesAll 729 [13, 17] = true := by
  apply reaches_of_primitive_product (by decide) [13,17] (fun _ h => h) (by decide)
  rw [card729]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (3 * (3 * 3)))) := hd
  simp only [hp.dvd_mul,
    (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)),
    (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] at expanded
  rcases expanded with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem reaches_Q287490_N1369 : reachesAll 1369 [211, 841, 1261, 732] = true := by
  have subset : [1261,732] ⊆ [211,841,1261,732] := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
    rcases ha with rfl | rfl <;> simp
  apply reaches_of_primitive_product (by decide) [1261,732] subset (by decide)
  rw [card1369]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (3 * 37))) := hd
  simp only [hp.dvd_mul,
    (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)),
    (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)),
    (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 37))] at expanded
  rcases expanded with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

#print axioms reaches_Q561330_N729
#print axioms reaches_Q287490_N1369
end FM06.OrderWitness
