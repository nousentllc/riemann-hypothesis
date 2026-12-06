import LogGap

namespace FM06.LogGap

/-- Try eight rational terms and double after every unsuccessful attempt. -/
def trial (n j : ℕ) := FM06.LogInterval.runCandidate n (Nat.log 2 n) (8*2^j)

theorem resolves_on_doubling {n : ℕ} (hn : 2 ≤ n) :
    ∃ j, (trial n j).isSome = true := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (eventually_resolves_all hn)
  have large (j : ℕ) : j+1 ≤ 2^j := by
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ]; omega
  refine ⟨N,?_⟩
  simp [trial,hN _ (show N ≤ 8*2^N by have := large N; omega)]

/-- The search index is computed from rational predicates. Termination evidence is erased. -/
def firstPrecision (n : ℕ) (hn : 2 ≤ n) : ℕ := Nat.find (resolves_on_doubling hn)

theorem minimal_precision {n : ℕ} (hn : 2 ≤ n) :
    (trial n (firstPrecision n hn)).isSome = true ∧
      ∀ j < firstPrecision n hn, trial n j = none := by
  refine ⟨Nat.find_spec (resolves_on_doubling hn),?_⟩
  intro j hj
  have h := Nat.find_min (resolves_on_doubling hn) hj
  cases e : trial n j <;> simp_all

/-- The returned cutoff for n >= 2 is exact; zero on the trivial inputs gives a total interface. -/
def unlimitedCutoff (n : ℕ) : ℕ :=
  if hn : 2 ≤ n then (trial n (firstPrecision n hn)).getD 0 else 0

theorem unlimitedCutoff_spec {n : ℕ} (hn : 2 ≤ n) :
    unlimitedCutoff n = Nat.floor (2*Real.log n^2) := by
  rw [unlimitedCutoff, dite_eq_left hn]
  have found := (minimal_precision hn).1
  cases e : trial n (firstPrecision n hn) with
  | none => simp [e] at found
  | some b =>
    change b = _
    apply FM06.LogInterval.candidate_sound (Nat.pow_log_le_self 2 (by omega : n ≠ 0))
    simpa only [trial, FM06.LogInterval.runCandidate_eq] using e

def unlimitedMiller (n : ℕ) : Bool :=
  if n < 2 then false else if n = 2 then true else if n % 2 = 0 then false
  else FM06.SquareLoop.withBound n (unlimitedCutoff n)

theorem unlimitedMiller_iff_prime (h : Miller.BachSubgroupBound 2) (n : ℕ) :
    unlimitedMiller n = true ↔ n.Prime := by
  unfold unlimitedMiller
  split_ifs with small two even
  · simp only [false_iff]
    intro hp
    have := hp.two_le
    omega
  · subst n
    simp [Nat.prime_two]
  · simp only [false_iff]
    intro hp
    rcases hp.eq_two_or_odd' with ht | ho
    · contradiction
    · rw [Nat.odd_iff] at ho
      omega
  · exact FM06.SquareLoop.withBound_iff_prime h _ _ (unlimitedCutoff_spec (by omega)).ge

#print axioms resolves_on_doubling
#print axioms unlimitedCutoff_spec
#print axioms unlimitedMiller_iff_prime
end FM06.LogGap
