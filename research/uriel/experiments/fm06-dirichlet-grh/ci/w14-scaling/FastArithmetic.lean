import RawBridge
import ScalableArithmetic

/-! The arithmetic implementation is a refinement of the accepted raw
checker, not a new mathematical criterion. All equalities are for arbitrary
inputs, including rejected ones. -/
namespace FM06.Fast
open FM06.Raw FM06.Scaling FM06.Interpretation FM06.Obstruction FM06.Certificate

def primeFast (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (Nat.sqrt p + 1)).all
    (fun d => if d < 2 then true else decide (¬ d ∣ p))

theorem primeFastSpec (p : ℕ) : primeFast p = true ↔ p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [primeFast, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp,?_⟩
    intro d hd hle
    have hh := h d (by omega)
    simpa only [if_neg (not_lt.mpr hd), decide_eq_true_eq] using hh
  · rintro ⟨hp,h⟩
    refine ⟨hp,?_⟩
    intro d hlt
    by_cases hd : d < 2
    · simp [hd]
    · simp [hd,h d (Nat.le_of_not_gt hd) (by omega)]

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

def factorFast (n : ℕ) (f : Factors) : Bool :=
  nodupBit f.keys &&
    (f.keys.all (fun p => primeFast p && decide (0 < f.exponent p)) &&
      ((f.keys.map (fun p => p ^ f.exponent p)).prod == n))

def rootFast (p l r : ℕ) : Bool :=
  decide (1 < r) && (decide (r < p) && (binaryModPow r l p == 1))

def rootGuardFast (p l r : ℕ) : Bool :=
  if l ∣ p-1 then rootFast p l r else true

def rowFast (p l r b k : ℕ) : Bool :=
  if l ∣ p-1 then binaryModPow r k p == binaryModPow b ((p-1)/l) p
  else binaryModPow b (p-1) (p^2) == 1+p*k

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
  simp only [rootFast,rawRoot,binaryPowEq]

theorem rootGuardFastEq (p l r : ℕ) :
    rootGuardFast p l r = rawRootGuard p l r := by
  simp only [rootGuardFast,rawRootGuard,rootFastEq]

theorem rowFastEq (p l r b k : ℕ) :
    rowFast p l r b k = rawRow p l r b k := by
  simp only [rowFast,rawRow,binaryPowEq]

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
theorem fastPowerSmoke : binaryModPow 3 65537 97 = rawPow 3 65537 97 := by
  exact binaryPowEq _ _ _
theorem fastPowerReduction : binaryModPow 3 65537 97 = 86 := by decide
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
end FM06.Fast
