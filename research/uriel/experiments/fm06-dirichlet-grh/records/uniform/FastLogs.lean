import UniformTools
namespace W03Uniform
open LLS.Check

theorem certified_log (p k : Nat) (r : Rat)
    (hn : p^MP ≠ 0) (lo : 2^k ≤ p^MP) (hi : p^MP < 2^(k+1))
    (hr : (k : Rat) / (MP : Rat) * lg2lo = r) : logLo p MP = r := by
  unfold logLo
  rw [(Nat.log2_eq_iff hn).2 ⟨lo,hi⟩]
  exact hr

theorem certified_entry {p : Nat} {r : Rat} {ps : List Nat} {es : List (Nat × Rat)}
    (hp : logLo p MP = r) (ht : logEntries ps = es) :
    logEntries (p::ps) = (p,r)::es := by
  change (p, logLo p MP)::logEntries ps = _
  rw [hp,ht]
end W03Uniform

namespace W03Uniform
open LLS.Check W03Analytic

theorem ces_terms_cap (x cap : Nat) (hx : x ≤ cap) : cesLo x =
    terms x (logEntries (primesL.filter (· ≤ cap))) 0 (x+1) := by
  unfold cesLo terms
  rw [List.range_eq_range']
  apply congrArg List.sum
  apply List.map_congr_left
  intro n hn
  have hn' : n ≤ x := by
    rw [← List.range_eq_range'] at hn
    exact Nat.le_of_lt_succ (List.mem_range.mp hn)
  rw [lam_cut cap n (Nat.le_trans hn' hx), lam_cached]

theorem certified_bits (n m k : Nat) (hn : n^m ≠ 0)
    (lo : 2^k ≤ n^m) (hi : n^m < 2^(k+1)) : (n^m).log2 = k :=
  (Nat.log2_eq_iff hn).2 ⟨lo,hi⟩
end W03Uniform
