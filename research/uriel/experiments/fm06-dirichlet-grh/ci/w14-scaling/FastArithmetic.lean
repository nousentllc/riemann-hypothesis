import RawBridge
import ScalableArithmetic

/-! The arithmetic implementation is a refinement of the accepted raw
checker, not a new mathematical criterion. All equalities are for arbitrary
inputs, including rejected ones. -/
namespace FM06.Fast
open FM06.Raw FM06.Scaling FM06.Interpretation FM06.Obstruction FM06.Certificate

/-- Structurally recursive trial division: stop as soon as d² > p.
No sqrt computation, dependent recursion, or list of length p is used. -/
def trialFast (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, d =>
    if p < d*d then true
    else if d ∣ p then false
    else trialFast p fuel (d+1)

theorem trialFastSpec (p fuel d : ℕ) :
    trialFast p fuel d = true ↔
      ∀ k, d ≤ k → k < d+fuel → k*k ≤ p → ¬ k ∣ p := by
  induction fuel generalizing d with
  | zero =>
    constructor
    · intro _ k hk1 hk2
      omega
    · intro _
      rfl
  | succ fuel ih =>
    rw [trialFast]
    by_cases hstop : p < d*d
    · rw [if_pos hstop]
      constructor
      · intro _ k hk _ hsq
        have hle := Nat.mul_le_mul hk hk
        omega
      · intro _
        rfl
    · rw [if_neg hstop]
      by_cases hdiv : d ∣ p
      · rw [if_pos hdiv]
        constructor
        · intro h
          contradiction
        · intro h
          exact False.elim (h d le_rfl (by omega) (by omega) hdiv)
      · rw [if_neg hdiv,ih]
        constructor
        · intro h k hdk hk hsq
          by_cases he : k = d
          · simpa [he] using hdiv
          · exact h k (by omega) (by omega) hsq
        · intro h k hk1 hk2 hsq
          exact h k (by omega) (by omega) hsq

def primeFast (p : ℕ) : Bool :=
  decide (2 ≤ p) && trialFast p p 2

theorem primeFastSpec (p : ℕ) : primeFast p = true ↔ p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [primeFast,Bool.and_eq_true,decide_eq_true_eq,trialFastSpec]
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp,?_⟩
    intro d hd hle
    have hb := Nat.sqrt_le_self p
    exact h d hd (by omega) (Nat.le_sqrt.mp hle)
  · rintro ⟨hp,h⟩
    exact ⟨hp,fun d hd _ hs => h d hd (Nat.le_sqrt.mpr hs)⟩

theorem primeFastEq (p : ℕ) : primeFast p = primeBit p := by
  apply Bool.eq_iff_iff.mpr
  exact (primeFastSpec p).trans (primeBitSpec p).symm

theorem binaryPowEq (b e m : ℕ) :
    binaryModPow b e m = rawPow b e m := by
  by_cases hm : m = 0
  · subst m
    have h := congrArg ZMod.val (binaryModPowCast b e 0)
    simpa only [ZMod.val_natCast, Nat.mod_zero, ← Nat.cast_pow, rawPow] using h
  · letI : NeZero m := ⟨hm⟩
    rw [binaryModPowReference, ← rawPowReference]

/-- Structurally recursive binary exponentiation. Fuel starts at e but
only logarithmically many calls are needed because the exponent halves.
The zero-fuel fallback is the exact reference, so no unchecked fuel premise. -/
def powFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, b,e,m => rawPow b e m
  | fuel+1, b,e,m =>
    if e = 0 then 1 % m
    else
      let t := powFuel fuel b (e / 2) m
      let s := (t*t) % m
      if e % 2 = 0 then s else (s*(b % m)) % m

theorem powFuelEq (fuel b e m : ℕ) :
    powFuel fuel b e m = binaryModPow b e m := by
  induction fuel generalizing b e m with
  | zero => exact (binaryPowEq b e m).symm
  | succ fuel ih =>
    rw [powFuel,binaryModPow]
    by_cases he : e = 0
    · simp only [if_pos he]
    · simp only [if_neg he,ih]

def powFast (b e m : ℕ) : ℕ := powFuel e b e m

theorem powFastEq (b e m : ℕ) : powFast b e m = rawPow b e m := by
  exact (powFuelEq e b e m).trans (binaryPowEq b e m)

def factorFast (n : ℕ) (f : Factors) : Bool :=
  nodupBit f.keys &&
    (f.keys.all (fun p => primeFast p && decide (0 < f.exponent p)) &&
      ((f.keys.map (fun p => p ^ f.exponent p)).prod == n))

def rootFast (p l r : ℕ) : Bool :=
  decide (1 < r) && (decide (r < p) && (powFast r l p == 1))

def rootGuardFast (p l r : ℕ) : Bool :=
  if l ∣ p-1 then rootFast p l r else true

def rowFast (p l r b k : ℕ) : Bool :=
  if l ∣ p-1 then powFast r k p == powFast b ((p-1)/l) p
  else powFast b (p-1) (p^2) == 1+p*k

def rowsFast (n l y : ℕ) (ks : List ℕ) (c : RankData) : Bool :=
  ks.all (fun i =>
    primeFast (c.label i) && (decide (c.label i ≤ y) &&
      ((Nat.gcd (c.label i) n == 1) &&
        ks.all (fun p => decide (c.entry i p < l) &&
          rowFast p l (c.root p) (c.label i) (c.entry i p)))))

def fullFast (n l y : ℕ) (f : Factors) (c : RankData) : Bool :=
  let ks := rawActive f l
  decide (3 ≤ n) && (primeFast l && (decide (3 ≤ l) &&
    (factorFast n f &&
      (ks.all (fun p => rootGuardFast p l (c.root p)) &&
        (rowsFast n l y ks c && rawInverse l ks c)))))

theorem factorFastEq (n : ℕ) (f : Factors) :
    factorFast n f = rawFactorCheck n f := by
  simp only [factorFast, rawFactorCheck, primeFastEq]

theorem rootFastEq (p l r : ℕ) : rootFast p l r = rawRoot p l r := by
  simp only [rootFast,rawRoot,powFastEq]

theorem rootGuardFastEq (p l r : ℕ) :
    rootGuardFast p l r = rawRootGuard p l r := by
  simp only [rootGuardFast,rawRootGuard,rootFastEq]

theorem rowFastEq (p l r b k : ℕ) :
    rowFast p l r b k = rawRow p l r b k := by
  simp only [rowFast,rawRow,powFastEq]

theorem rowsFastEq (n l y : ℕ) (ks : List ℕ) (c : RankData) :
    rowsFast n l y ks c = rawRows n l y ks c := by
  simp only [rowsFast,rawRows,primeFastEq,rowFastEq]

theorem fullFastEq (n l y : ℕ) (f : Factors) (c : RankData) :
    fullFast n l y f c = rawFullCheck n l y f c := by
  simp only [fullFast,rawFullCheck,primeFastEq,factorFastEq,rootGuardFastEq,rowsFastEq]

theorem fullFastSound {n l y : ℕ} (f : Factors) (c : RankData)
    (h : fullFast n l y f c = true) :
    ¬ ∃ ψ : DirichletCharacter ℂ n, orderOf ψ = l ∧
      ∀ u ∈ smallPrimeUnits n y, ψ u = 1 := by
  rw [fullFastEq] at h
  exact rawFullSound f c h

-- Concrete kernel smoke controls. These do not depend on the producer.
theorem fastPrimeSmoke : primeFast 97 = true ∧ primeFast 91 = false := by decide
theorem fastPowerSmoke : powFast 3 65537 97 = rawPow 3 65537 97 := by
  exact powFastEq _ _ _
theorem fastPowerReduction : powFast 3 65537 97 = 86 := by decide
def fastSmokeFactors : Factors := ⟨[7],fun _ => 1⟩
def fastSmokeRank : RankData := ⟨fun _ => 2,fun _ => 3,fun _ _ => 1,fun _ _ => 1⟩
theorem fastFullSmoke : fullFast 7 3 13 fastSmokeFactors fastSmokeRank = true := by decide
theorem fastRejectSmoke :
    fullFast 7 3 13 fastSmokeFactors {fastSmokeRank with inverse := fun _ _ => 0} = false := by decide

#print axioms primeFast
#print axioms primeFastSpec
#print axioms primeFastEq
#print axioms binaryPowEq
#print axioms factorFast
#print axioms rootFast
#print axioms rootGuardFast
#print axioms rowFast
#print axioms rowsFast
#print axioms fullFast
#print axioms factorFastEq
#print axioms rootFastEq
#print axioms rootGuardFastEq
#print axioms rowFastEq
#print axioms rowsFastEq
#print axioms fullFastEq
#print axioms fullFastSound
#print axioms fastPrimeSmoke
#print axioms fastPowerSmoke
#print axioms fastPowerReduction
#print axioms fastFullSmoke
#print axioms fastRejectSmoke
#print axioms trialFast
#print axioms trialFastSpec
#print axioms powFuel
#print axioms powFuelEq
#print axioms powFast
#print axioms powFastEq
end FM06.Fast
