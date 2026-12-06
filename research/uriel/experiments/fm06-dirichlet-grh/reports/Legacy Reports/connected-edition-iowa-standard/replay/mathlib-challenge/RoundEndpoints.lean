import BoundStatements
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic

namespace FM06.Reader

private theorem modEq_of_prime_factors (m n : ℕ) (hn : n ≠ 0)
    (h : ∀ p, p.Prime → p ∣ n → 1 ≡ p [MOD m]) : 1 ≡ n [MOD m] := by
  induction n using Nat.recOnMul with
  | zero => contradiction
  | one => rfl
  | prime p hp => exact h p hp (dvd_refl p)
  | mul x y ihx ihy =>
    have xeq := ihx (left_ne_zero_of_mul hn) (fun p hp hd => h p hp (dvd_mul_of_dvd_left hd y))
    have yeq := ihy (right_ne_zero_of_mul hn) (fun p hp hd => h p hp (dvd_mul_of_dvd_right hd x))
    simpa using xeq.mul yeq

/-- A putative terminal hit forces every prime factor into the same progression. -/
private theorem terminal_factor {n a p : ℕ} (hn : 1 < n) (ho : Odd n)
    (hp : p.Prime) (hd : p ∣ n) (hit : (a : ZMod n) ^ (n-1) = -1) :
    2 ^ ((n-1).factorization 2 + 1) ∣ p-1 := by
  let s := (n-1).factorization 2
  let t := (p-1).factorization 2
  let v := (p-1) / 2^t
  have pp : 1 < p := hp.one_lt
  have pne : p ≠ 2 := by
    rintro rfl
    obtain ⟨x,hx⟩ := ho
    obtain ⟨y,hy⟩ := hd
    omega
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (2 < p) := ⟨by omega⟩
  have projected : (a : ZMod p)^(n-1) = -1 := by
    simpa only [map_pow,map_natCast,map_neg,map_one] using congrArg (ZMod.castHom hd (ZMod p)) hit
  have nonzero : (a : ZMod p) ≠ 0 := by
    intro hz
    simp [hz,show n-1 ≠ 0 by omega] at projected
  have hodd : Odd v := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two (by omega : p-1≠0))
  have hprod : 2^t*v = p-1 := Nat.ordProj_mul_ordCompl_eq_self (p-1) 2
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p-1 ≠ 0)).mpr
  change s+1 ≤ t
  by_contra! bad
  have powdvd : 2^t ∣ n-1 := dvd_trans (pow_dvd_pow 2 (by omega : t ≤ s)) (Nat.ordProj_dvd _ _)
  obtain ⟨k,hk⟩ := powdvd
  have heq : (n-1)*v = (p-1)*k := by rw [hk,← hprod];ring
  have contradiction := congrArg (fun x : ZMod p => x ^ v) projected
  change ((a : ZMod p) ^ (n-1))^v = (-1 : ZMod p)^v at contradiction
  rw [← pow_mul,heq,pow_mul,ZMod.pow_card_sub_one_eq_one nonzero,one_pow,hodd.neg_one_pow] at contradiction
  exact ZMod.neg_one_ne_one contradiction.symm

/-- The additional final round cannot hit -1 at any base on Miller's odd input domain. -/
theorem terminal_ne_neg_one {n : ℕ} (ho : Odd n) (hn : 1 < n) (a : ℕ) :
    (a : ZMod n) ^ (n-1) ≠ -1 := by
  intro hit
  have congruence := modEq_of_prime_factors (2 ^ ((n-1).factorization 2+1)) n (by omega)
    (fun p hp hd => (Nat.modEq_iff_dvd' hp.one_le).mpr (terminal_factor hn ho hp hd hit))
  exact Nat.pow_succ_factorization_not_dvd (by omega : n-1≠0) Nat.prime_two
    ((Nat.modEq_iff_dvd' (show 1≤n by omega)).mp congruence)

def inclusiveRound (n a : ℕ) : Prop :=
  let s := (n-1).factorization 2
  let d := (n-1)/2^s
  (a : ZMod n)^d=1 ∨ ∃ r ≤ s, (a : ZMod n)^(2^r*d) = -1

theorem inclusive_iff {n : ℕ} (ho : Odd n) (hn : 1 < n) (a : ℕ) :
    inclusiveRound n a ↔ Miller.IsStrongProbablePrime n a := by
  constructor
  · rintro (first | ⟨r,hr,hit⟩)
    · exact Or.inl first
    · rcases lt_or_eq_of_le hr with before | last
      · exact Or.inr ⟨r,before,hit⟩
      · subst r
        rw [Nat.ordProj_mul_ordCompl_eq_self] at hit
        exact (terminal_ne_neg_one ho hn a hit).elim
  · rintro (first | ⟨r,hr,hit⟩)
    · exact Or.inl first
    · exact Or.inr ⟨r,hr.le,hit⟩

/-- At modulus 15, omitting the final *permitted* round loses the base 14. -/
theorem last_permitted_example :
    (15-1 : ℕ).factorization 2 = 1 ∧ (14 : ZMod 15)^7 ≠ 1 ∧ (14 : ZMod 15)^7 = -1 := by
  decide +kernel

/-- For the identity subgroup at modulus six, all positive residues up to four
    other than the identity are nonunits. Five is a unit outside this subgroup. -/
theorem unit_domain_example :
    (2:ZMod 6) ≠ 1 ∧ ¬ Nat.Coprime 2 6 ∧
    (∀ a : Fin 5, 0 < a.val → Nat.Coprime a.val 6 → (a.val : ZMod 6) = 1) ∧
    Nat.Coprime 5 6 ∧ (5:ZMod 6) ≠ 1 := by decide +kernel

#print axioms terminal_ne_neg_one
#print axioms inclusive_iff
#print axioms last_permitted_example
#print axioms unit_domain_example
end FM06.Reader
