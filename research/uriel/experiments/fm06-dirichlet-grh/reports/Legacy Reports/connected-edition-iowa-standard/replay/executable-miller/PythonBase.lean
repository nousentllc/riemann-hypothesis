import SquareLoop

namespace FM06.SquareLoop

/-- The pair returned by repeatedly halving the even part and counting halvings. -/
def splitTwo (m : ℕ) : ℕ × ℕ :=
  if m ≠ 0 ∧ m % 2 = 0 then
    let p := splitTwo (m / 2)
    (p.1 + 1, p.2)
  else (0, m)
termination_by m
decreasing_by omega

theorem splitTwo_spec (m : ℕ) :
    splitTwo m = (Miller.twoVal m, m / 2 ^ Miller.twoVal m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [splitTwo, Miller.twoVal]
    split_ifs with h
    · rw [ih (m / 2) (by omega)]
      simp [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm]
    · simp

theorem coprime_of_strong {n a : ℕ} (h1 : 1 < n) (hs : Miller.IsStrongProbablePrime n a) :
    a.Coprime n := by
  have hd : Miller.dPart n ≠ 0 := by
    intro h
    have hx := Miller.two_pow_sPart_mul_dPart n
    rw [h, Nat.mul_zero] at hx
    omega
  apply (ZMod.isUnit_iff_coprime a n).mp
  rcases (Miller.isStrongProbablePrime_iff n a).mp hs with h | ⟨r, _, h⟩
  · apply (isUnit_pow_iff hd).mp
    rw [h]
    exact isUnit_one
  · apply (isUnit_pow_iff (Nat.mul_ne_zero (by positivity : 2 ^ r ≠ 0) hd)).mp
    rw [h]
    exact isUnit_one.neg

/-- Arithmetic model of the Python body on inputs satisfying its external range guard. -/
def guardedBase (n a : ℕ) : Bool :=
  if a.gcd n != 1 then false else
    let p := splitTwo (n - 1)
    let x := Miller.powMod a p.2 n % n
    if x == 1 || x == n - 1 then true else scan n (p.1 - 1) (x * x % n)

theorem guardedBase_eq_pinned {n : ℕ} (hodd : Odd n) (h1 : 1 < n) (a : ℕ) :
    guardedBase n a = Miller.sppBool n a := by
  by_cases hcop : a.Coprime n
  · have hg : a.gcd n = 1 := hcop
    rw [← strongCore_eq_pinned (by omega : 0 < n) a]
    simp only [guardedBase, hg, bne_self_eq_false, Bool.false_eq_true, ite_false,
      splitTwo_spec, strongCore, Nat.mod_eq_of_lt h1]
    have hs : 0 < Miller.twoVal (n - 1) := by
      rw [Miller.twoVal_eq]
      exact Miller.sPart_pos hodd h1
    generalize Miller.twoVal (n - 1) = s at hs ⊢
    cases s with
    | zero => omega
    | succ k =>
      simp only [Nat.succ_sub_one, scan]
      have merge (b c d : Bool) : (if b || c then true else d) = (b || (c || d)) := by
        cases b <;> cases c <;> rfl
      exact merge _ _ _
  · have hg : a.gcd n ≠ 1 := hcop
    have hfalse : Miller.sppBool n a = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      exact hcop (coprime_of_strong h1 ((Miller.sppBool_iff (by omega) a).mp h))
    simp [guardedBase, hg, hfalse]

#print axioms splitTwo_spec
#print axioms guardedBase_eq_pinned

end FM06.SquareLoop
