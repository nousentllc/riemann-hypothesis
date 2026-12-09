import Interpretation

/-! W14D.3: reference-equivalent bounded-residue power and supplied-factor routing.
These are source candidates. They do not claim actual full-domain coverage. -/
namespace FM06.Scaling
open FM06.Interpretation

/-- Square-and-multiply using only bounded natural residues. -/
def binaryModPow (b e m : ℕ) : ℕ :=
  if e = 0 then 1 % m
  else
    let t := binaryModPow b (e / 2) m
    let s := (t * t) % m
    if e % 2 = 0 then s else (s * (b % m)) % m
termination_by e
decreasing_by omega

theorem binaryModPowCast (b e m : ℕ) :
    (binaryModPow b e m : ZMod m) = (b : ZMod m) ^ e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [binaryModPow]
    by_cases he : e = 0
    · simp [he, ZMod.natCast_mod]
    · simp only [if_neg he]
      have ht := ih (e / 2) (by omega)
      have hdiv := Nat.mod_add_div e 2
      by_cases hr : e % 2 = 0
      · simp only [if_pos hr, ZMod.natCast_mod, Nat.cast_mul, ht]
        rw [← pow_add]
        congr 1
        omega
      · simp only [if_neg hr, ZMod.natCast_mod, Nat.cast_mul, ht]
        rw [← pow_add, ← pow_succ]
        congr 1
        omega

theorem binaryModPowLt (b e m : ℕ) (hm : 0 < m) :
    binaryModPow b e m < m := by
  rw [binaryModPow]
  split
  · exact Nat.mod_lt _ hm
  · split <;> exact Nat.mod_lt _ hm

theorem binaryModPowReference {m : ℕ} [NeZero m] (b e : ℕ) :
    binaryModPow b e m = certificateModPow b e m := by
  have h := congrArg ZMod.val (binaryModPowCast b e m)
  rw [ZMod.val_natCast_of_lt (binaryModPowLt b e m (NeZero.pos m))] at h
  exact h

/-- A supplied finite factorization is validated by the product and prime support. -/
abbrev FactorValid (n : ℕ) (f : ℕ →₀ ℕ) : Prop :=
  (∀ p ∈ f.support, Nat.Prime p) ∧ f.prod (· ^ ·) = n

def factorCheck (n : ℕ) (f : ℕ →₀ ℕ) : Bool := decide (FactorValid n f)

theorem factorCheckSound {n : ℕ} {f : ℕ →₀ ℕ} (h : factorCheck n f = true) :
    f = n.factorization := by
  have hv : FactorValid n f := of_decide_eq_true h
  exact factorizationCertificate f hv.1 hv.2

def suppliedSquarePrimes (m : ℕ) (f : ℕ →₀ ℕ) : Finset ℕ :=
  f.support.filter (fun p => p ^ 2 ∣ m)

def suppliedLargeGcd (m y : ℕ) (f : ℕ →₀ ℕ) : ℕ :=
  (f.support.filter (fun p => y < p ∧ ¬ p ^ 2 ∣ m)).gcd (fun p => p - 1)

def suppliedShape (m : ℕ) (f : ℕ →₀ ℕ) : Prop :=
  ¬ 4 ∣ m ∧ (∀ p ∈ f.support, ¬ p ^ 3 ∣ m) ∧
    (suppliedSquarePrimes m f).card ≤ 1

def suppliedOrderList (m y : ℕ) (f : ℕ →₀ ℕ)
    (pm : ℕ → (ℕ →₀ ℕ)) (gfac : ℕ →₀ ℕ) : Finset ℕ :=
  if (suppliedSquarePrimes m f).Nonempty then
    (suppliedSquarePrimes m f).filter (fun l => 3 ≤ l ∧
      (suppliedLargeGcd m y f = 0 ∨ l ∣ suppliedLargeGcd m y f))
  else if suppliedLargeGcd m y f = 0 then
    (f.support.biUnion (fun p => (pm p).support)).filter (fun l => 3 ≤ l)
  else gfac.support.filter (fun l => 3 ≤ l)

/-- All table entries that could affect the chosen route are certified.
The squared route requires neither p-1 factorization nor gcd factorization. -/
abbrev RouteValid (m y : ℕ) (f : ℕ →₀ ℕ)
    (pm : ℕ → (ℕ →₀ ℕ)) (gfac : ℕ →₀ ℕ) : Prop :=
  FactorValid m f ∧
    (if (suppliedSquarePrimes m f).Nonempty then True
     else if suppliedLargeGcd m y f = 0 then
       ∀ p ∈ f.support, FactorValid (p-1) (pm p)
     else FactorValid (suppliedLargeGcd m y f) gfac)

instance routeValidDecidable (m y : ℕ) (f : ℕ →₀ ℕ)
    (pm : ℕ → (ℕ →₀ ℕ)) (gfac : ℕ →₀ ℕ) :
    Decidable (RouteValid m y f pm gfac) := by
  unfold RouteValid
  apply instDecidableAnd
  · infer_instance
  · split
    · infer_instance
    · split <;> infer_instance

def routeCheck (m y : ℕ) (f : ℕ →₀ ℕ)
    (pm : ℕ → (ℕ →₀ ℕ)) (gfac : ℕ →₀ ℕ) : Bool :=
  decide (RouteValid m y f pm gfac)

theorem suppliedShapeCorrect {m : ℕ} {f : ℕ →₀ ℕ}
    (h : factorCheck m f = true) : suppliedShape m f ↔ shapeFilter m := by
  rw [factorCheckSound h]
  rfl

theorem suppliedOrderListCorrect {m y : ℕ} {f : ℕ →₀ ℕ}
    {pm : ℕ → (ℕ →₀ ℕ)} {gfac : ℕ →₀ ℕ}
    (h : routeCheck m y f pm gfac = true) :
    suppliedOrderList m y f pm gfac = oddOrderCandidates m y := by
  have hv : RouteValid m y f pm gfac := of_decide_eq_true h
  obtain ⟨hfac, hr⟩ := hv
  have hf := factorizationCertificate f hfac.1 hfac.2
  subst f
  have hs : suppliedSquarePrimes m m.factorization = squarePrimes m := rfl
  have hg : suppliedLargeGcd m y m.factorization = largeSimpleGcd m y := rfl
  unfold suppliedOrderList oddOrderCandidates
  rw [hs,hg]
  rw [hs,hg] at hr
  split_ifs with hsq hzero
  · rfl
  · have hpm : ∀ p ∈ m.primeFactors, (pm p).support = (p-1).primeFactors := by
      intro p hp
      have hv' : ∀ p ∈ m.factorization.support, FactorValid (p-1) (pm p) := by
        simpa only [if_neg hsq, if_pos hzero] using hr
      have hp' := hv' p hp
      rw [factorizationCertificate (pm p) hp'.1 hp'.2]
      rfl
    have he : m.factorization.support.biUnion (fun p => (pm p).support) =
        m.primeFactors.biUnion (fun p => (p-1).primeFactors) :=
      Finset.biUnion_congr rfl hpm
    rw [he]
  · have hg' : FactorValid (largeSimpleGcd m y) gfac := by
      simpa only [if_neg hsq, if_neg hzero] using hr
    rw [factorizationCertificate gfac hg'.1 hg'.2]
    rfl

/-- A true obstruction order cannot be omitted by a validated table route. -/
theorem suppliedOrderComplete {m y l : ℕ} {f : ℕ →₀ ℕ}
    {pm : ℕ → (ℕ →₀ ℕ)} {gfac : ℕ →₀ ℕ}
    (hm : m ≠ 0) (hc : FM06.Certificate.OddMinimalCandidate m y l)
    (h : routeCheck m y f pm gfac = true) :
    l ∈ suppliedOrderList m y f pm gfac := by
  rw [suppliedOrderListCorrect h]
  exact oddCandidateOrderListed hm hc

#print axioms binaryModPow
#print axioms binaryModPowCast
#print axioms binaryModPowLt
#print axioms binaryModPowReference
#print axioms factorCheck
#print axioms factorCheckSound
#print axioms suppliedOrderList
#print axioms routeCheck
#print axioms suppliedShapeCorrect
#print axioms suppliedOrderListCorrect
#print axioms suppliedOrderComplete
end FM06.Scaling
