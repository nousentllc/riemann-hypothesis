import ExactFloor
import SuppliedBound

namespace FM06.LogInterval

/-- The accumulator after j odd terms. The second component is the next odd power. -/
def seriesState (t : ℚ) : ℕ → ℚ × ℚ
  | 0 => (0, t)
  | j+1 =>
    let p := seriesState t j
    (p.1 + 2*p.2/(2*j+1), p.2*(t*t))

theorem seriesState_spec (t : ℚ) (j : ℕ) :
    seriesState t j = (lower t j, t ^ (2*j+1)) := by
  induction j with
  | zero => simp [seriesState, lower]
  | succ j ih =>
    rw [seriesState, ih]
    simp only [lower, Finset.sum_range_succ, term]
    congr 1
    rw [show 2*(j+1)+1 = (2*j+1)+2 by omega, pow_add t (2*j+1) 2, sq]

/-- One invocation of the executable finite-rational series. -/
def series (t : ℚ) (m : ℕ) : ℚ × ℚ :=
  let p := seriesState t m
  (p.1, p.1 + 2*p.2 / ((2*m+1)*(1-t*t)))

theorem series_spec (t : ℚ) (m : ℕ) : series t m = (lower t m, upper t m) := by
  simp only [series, seriesState_spec, upper, remainder]

def runCandidate (n k m : ℕ) : Option ℕ :=
  let a := series (1/3) m
  let b := series (parameter n (2^k)) m
  let L := k*a.1+b.1
  let U := k*a.2+b.2
  if Nat.floor (2*L^2) = Nat.floor (2*U^2) then some (Nat.floor (2*L^2)) else none

theorem runCandidate_eq (n k m : ℕ) : runCandidate n k m = candidate n k m := by
  simp only [runCandidate, series_spec, candidate, endpoints]
  split_ifs <;> simp_all

/-- Starting with eight terms, the Python default tries these eight precisions in order. -/
def search (n k : ℕ) : List ℕ → Option ℕ
  | [] => none
  | m :: ms => match runCandidate n k m with
    | some b => some b
    | none => search n k ms

theorem search_sound {n k B : ℕ} (hk : 2^k ≤ n) (ms : List ℕ) (h : search n k ms = some B) :
    B = Nat.floor (2*Real.log n^2) := by
  induction ms with
  | nil => simp [search] at h
  | cons m ms ih =>
    cases e : runCandidate n k m with
    | none => exact ih (by simpa [search, e] using h)
    | some b =>
      have hb : b = B := by simpa [search, e] using h
      subst b
      exact candidate_sound hk (by rwa [← runCandidate_eq])

def defaultTerms : List ℕ := [8,16,32,64,128,256,512,1024]

/-- Option.none records the explicit precision failure in the exact-mode adapter. -/
def exactMode (n : ℕ) : Option Bool :=
  if n < 2 then some false
  else if n = 2 then some true
  else if n % 2 = 0 then some false
  else (search n (Nat.log 2 n) defaultTerms).map (FM06.SquareLoop.withBound n)

theorem exactMode_sound (hBach : Miller.BachSubgroupBound 2) (n : ℕ) (v : Bool)
    (hv : exactMode n = some v) : v = true ↔ n.Prime := by
  unfold exactMode at hv
  split_ifs at hv with hs ht he
  · simp only [Option.some.injEq] at hv
    subst v
    simp only [Bool.false_eq_true, false_iff]
    intro hp
    have := hp.two_le
    omega
  · subst n
    simp only [Option.some.injEq] at hv
    subst v
    simp [Nat.prime_two]
  · simp only [Option.some.injEq] at hv
    subst v
    simp only [Bool.false_eq_true, false_iff]
    intro hp
    rcases hp.eq_two_or_odd' with h | h
    · exact ht h
    · rw [Nat.odd_iff] at h
      omega
  · cases e : search n (Nat.log 2 n) defaultTerms with
    | none => simp [e] at hv
    | some B =>
      have eqB := search_sound (Nat.pow_log_le_self 2 (by omega : n ≠ 0)) _ e
      have eqv : FM06.SquareLoop.withBound n B = v := by simpa [e] using hv
      rw [← eqv]
      exact FM06.SquareLoop.withBound_iff_prime hBach n B eqB.ge

#print axioms seriesState_spec
#print axioms search_sound
#print axioms exactMode_sound

end FM06.LogInterval
