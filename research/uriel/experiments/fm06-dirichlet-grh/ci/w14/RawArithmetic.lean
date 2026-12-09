import Mathlib

/-! Computable reference checker. Lists, naturals, booleans and lookup
functions are the only certificate data on the execution path. -/
namespace FM06.Raw
structure Factors where
  keys : List ℕ
  exponent : ℕ → ℕ
structure RankData where
  root : ℕ → ℕ
  label : ℕ → ℕ
  entry : ℕ → ℕ → ℕ
  inverse : ℕ → ℕ → ℕ

/-- Explicit finite trial division. Unlike the library's prime decision,
    the computation does not carry a transitive Classical.choice dependency.
    This is a bounded reference, not the large-modulus primality refinement. -/
def primeBit (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range p).all
    (fun d => if d < 2 then true else decide (¬ d ∣ p))
def rawPow (b e m : ℕ) : ℕ := b ^ e % m
def nodupBit : List ℕ → Bool
  | [] => true
  | x :: xs => (!xs.contains x) && nodupBit xs

def rawFactorCheck (n : ℕ) (f : Factors) : Bool :=
  nodupBit f.keys &&
    (f.keys.all (fun p => primeBit p && decide (0 < f.exponent p)) &&
      ((f.keys.map (fun p => p ^ f.exponent p)).prod == n))

def rawActive (f : Factors) (l : ℕ) : List ℕ :=
  f.keys.filter (fun p => decide (l ∣ p-1 ∨ (p = l ∧ 2 ≤ f.exponent p)))

def rawRoot (p l r : ℕ) : Bool :=
  decide (1 < r) && (decide (r < p) && (rawPow r l p == 1))

def rawRootGuard (p l r : ℕ) : Bool :=
  if l ∣ p-1 then rawRoot p l r else true

def rawRow (p l r b k : ℕ) : Bool :=
  if l ∣ p-1 then rawPow r k p == rawPow b ((p-1)/l) p
  else rawPow b (p-1) (p^2) == 1+p*k

def rawDot (ks : List ℕ) (c : RankData) (i j : ℕ) : ℕ :=
  (ks.map (fun k => c.entry i k * c.inverse k j)).sum

def rawRows (n l y : ℕ) (ks : List ℕ) (c : RankData) : Bool :=
  ks.all (fun i =>
    primeBit (c.label i) && (decide (c.label i ≤ y) &&
      ((Nat.gcd (c.label i) n == 1) &&
        ks.all (fun p => decide (c.entry i p < l) &&
          rawRow p l (c.root p) (c.label i) (c.entry i p)))))

def rawInverse (l : ℕ) (ks : List ℕ) (c : RankData) : Bool :=
  ks.all (fun i => ks.all (fun j => decide (c.inverse i j < l) &&
    (rawDot ks c i j % l == (if i = j then 1 else 0))))

def rawFullCheck (n l y : ℕ) (f : Factors) (c : RankData) : Bool :=
  let ks := rawActive f l
  decide (3 ≤ n) && (primeBit l && (decide (3 ≤ l) &&
    (rawFactorCheck n f &&
      (ks.all (fun p => rawRootGuard p l (c.root p)) &&
        (rawRows n l y ks c && rawInverse l ks c)))))

/-- Conservative route: every odd prime order with an active local coordinate.
No minimal-cost shape pruning. Stronger small-pilot coverage. -/
def rawRelevant (f : Factors) (l : ℕ) : Bool :=
  decide (3 ≤ l) && (primeBit l && (rawActive f l).any (fun _ => true))

def rawIntervalCheck (B y : ℕ) (fs : ℕ → Factors)
    (cs : ℕ → ℕ → RankData) : Bool :=
  (List.range (B+1)).all (fun m =>
    if m < 3 then true else
      rawFactorCheck m (fs m) &&
      (List.range (m+1)).all (fun l =>
        if rawRelevant (fs m) l then rawFullCheck m l y (fs m) (cs m l)
        else true))

#print axioms primeBit
#print axioms rawPow
#print axioms nodupBit
#print axioms rawFactorCheck
#print axioms rawActive
#print axioms rawFullCheck
#print axioms rawRelevant
#print axioms rawIntervalCheck
end FM06.Raw
