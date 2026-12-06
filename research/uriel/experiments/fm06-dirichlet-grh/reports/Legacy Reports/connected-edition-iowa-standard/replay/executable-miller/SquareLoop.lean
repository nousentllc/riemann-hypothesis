import Miller.Test

namespace FM06.SquareLoop

/-- Search the next `steps` residues, squaring and reducing once per transition. -/
def scan (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | steps + 1, x => (x == n - 1) || scan n steps ((x * x) % n)

theorem scan_iff {n : ℕ} (hn : 0 < n) (steps x : ℕ) (hx : x < n) :
    scan n steps x = true ↔ ∃ r < steps, (x : ZMod n) ^ (2 ^ r) = -1 := by
  have hneg : ((n - 1 : ℕ) : ZMod n) = -1 := by
    rw [Nat.cast_sub hn, ZMod.natCast_self, Nat.cast_one, zero_sub]
  have eqneg (v : ℕ) (hv : v < n) : v = n - 1 ↔ (v : ZMod n) = -1 := by
    rw [← hneg, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (by omega)]
  induction steps generalizing x with
  | zero => simp [scan]
  | succ steps ih =>
    rw [scan, Bool.or_eq_true, beq_iff_eq, eqneg x hx]
    have shifted (r : ℕ) :
        (((x * x) % n : ℕ) : ZMod n) ^ (2 ^ r) = (x : ZMod n) ^ (2 ^ (r + 1)) := by
      rw [ZMod.natCast_mod, Nat.cast_mul, ← sq, ← pow_mul, pow_succ, Nat.mul_comm (2 ^ r) 2]
    constructor
    · rintro (h | tail)
      · exact ⟨0, by omega, by simpa using h⟩
      · obtain ⟨r, hr, h⟩ := (ih _ (Nat.mod_lt _ hn)).mp tail
        exact ⟨r + 1, by omega, (shifted r).symm.trans h⟩
    · rintro ⟨r, hr, h⟩
      cases r with
      | zero => exact Or.inl (by simpa using h)
      | succ r => exact Or.inr ((ih _ (Nat.mod_lt _ hn)).mpr ⟨r, by omega, (shifted r).trans h⟩)

/-- The optimized arithmetic core, before the Python caller's separate gcd guard. -/
def strongCore (n a : ℕ) : Bool :=
  let s := Miller.twoVal (n - 1)
  let d := (n - 1) / 2 ^ s
  let x := Miller.powMod a d n % n
  (x == 1 % n) || scan n s x

theorem strongCore_iff {n : ℕ} (hn : 0 < n) (a : ℕ) :
    strongCore n a = true ↔ Miller.IsStrongProbablePrime n a := by
  unfold strongCore
  simp only [Bool.or_eq_true, beq_iff_eq, scan_iff hn _ _ (Nat.mod_lt _ hn),
    ZMod.natCast_mod, Miller.powMod_cast, ← pow_mul, Miller.twoVal_eq]
  rw [Miller.isStrongProbablePrime_iff]
  constructor
  · rintro (h | ⟨r, hr, h⟩)
    · left
      rw [← Miller.powMod_cast]
      simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff' (Miller.powMod a (Miller.dPart n) n) 1 n).mpr h
    · exact Or.inr ⟨r, hr, by simpa [Nat.mul_comm] using h⟩
  · rintro (h | ⟨r, hr, h⟩)
    · left
      apply (ZMod.natCast_eq_natCast_iff' _ 1 n).mp
      simpa only [Miller.powMod_cast, Nat.cast_one] using h
    · exact Or.inr ⟨r, hr, by simpa [Nat.mul_comm] using h⟩

theorem strongCore_eq_pinned {n : ℕ} (hn : 0 < n) (a : ℕ) :
    strongCore n a = Miller.sppBool n a := by
  exact Bool.eq_iff_iff.mpr ((strongCore_iff hn a).trans (Miller.sppBool_iff hn a).symm)

#print axioms scan_iff
#print axioms strongCore_eq_pinned

end FM06.SquareLoop
