import BoundStatements
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic

/- The following three lemmas are the FM-06 W05 LogGap proof, replayed with Mathlib imports alone. -/
open Polynomial Complex Filter Topology
namespace FM06.LogGap

private theorem trace_int (x : ℂ) (d : ℤ) (hx : x^2 = (d:ℂ)) (g : ℤ[X]) :
    ∃ s : ℤ, aeval x g + aeval (-x) g = s := by
  induction g using Polynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    exact ⟨i+j, by push_cast; rw [map_add, map_add]; linear_combination hi + hj⟩
  | monomial n a =>
    rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
    · refine ⟨2*a*d^j,?_⟩
      rw [show n=2*j by omega, aeval_monomial, aeval_monomial, pow_mul, pow_mul]
      push_cast
      simp only [neg_sq, hx, show (algebraMap ℤ ℂ) a = (a:ℂ) from rfl]
      ring
    · refine ⟨0,?_⟩
      rw [show n=2*j+1 by omega, aeval_monomial, aeval_monomial, pow_succ, pow_succ, pow_mul, pow_mul]
      push_cast
      simp only [neg_sq]
      ring

private theorem no_quadratic_log (x : ℂ) (d q : ℕ) (hd : 0 < d) (hq : 0 < q)
    (hx : x^2=(d:ℂ)) (he : exp x=(q:ℂ)) : False := by
  let f : ℤ[X] := X^2-C (d:ℤ)
  have hf : f.eval 0 ≠ 0 := by simp [f, hd.ne']
  obtain ⟨c,hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf
  have small := (FloorSemiring.tendsto_mul_pow_div_factorial_sub_atTop (2*(q:ℝ)) c 1).eventually_lt_const (by norm_num : (0:ℝ)<1)
  obtain ⟨N,hN⟩ := eventually_atTop.mp small
  obtain ⟨p, hpbound, hp⟩ := Nat.exists_infinite_primes (max N (max ((f.eval 0).natAbs+1) (q^2+2)))
  have hpN : N ≤ p := by omega
  have hpF : (f.eval 0).natAbs < p := by omega
  have hpQ : q^2+1 < p := by omega
  obtain ⟨z,hz,g,_,hg⟩ := hc p hpF hp
  have root {r : ℂ} (h : r^2 = d) : r ∈ f.aroots ℂ := by
    rw [Polynomial.mem_aroots]
    constructor
    · intro heq
      exact hf (by simp [heq])
    · simp [f,h]
  have a := hg (root hx)
  have b := hg (root (by simpa using hx : (-x)^2 = d))
  simp only [zsmul_eq_mul, nsmul_eq_mul, he, exp_neg] at a b
  obtain ⟨s,hs⟩ := trace_int x (d:ℤ) (by exact_mod_cast hx) g
  let t : ℤ := z*((q:ℤ)^2+1)-(p:ℤ)*q*s
  have ht : t ≠ 0 := by
    intro h
    have div : (p:ℤ) ∣ z*((q:ℤ)^2+1) := ⟨(q:ℤ)*s,by dsimp [t] at h; linarith⟩
    have hdvd := ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp div).resolve_left hz
    have hdvd' : p ∣ q^2+1 := by exact_mod_cast hdvd
    exact (Nat.not_le.mpr hpQ) (Nat.le_of_dvd (by positivity) hdvd')
  have hq0 : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have identity : (t:ℂ) = (q:ℂ)*((z*q-p*aeval x g)+(z*(q:ℂ)⁻¹-p*aeval (-x) g)) := by
    dsimp [t]
    push_cast
    rw [← hs]
    field_simp
    ring
  have norm_lower : (1:ℝ) ≤ ‖(t:ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast (Int.one_le_abs ht)
  have upper := norm_add_le ((z:ℂ)*q-p*aeval x g) ((z:ℂ)*(q:ℂ)⁻¹-p*aeval (-x) g)
  rw [identity, norm_mul, Complex.norm_natCast] at norm_lower
  have sum := upper.trans (add_le_add a b)
  have bound := mul_le_mul_of_nonneg_left sum (Nat.cast_nonneg (α:=ℝ) q)
  have small' := hN p hpN
  exact (not_lt_of_ge (norm_lower.trans bound)) (by convert small' using 1; ring)

theorem floor_lt {n : ℕ} (hn : 2 ≤ n) :
    (Nat.floor (2*Real.log n^2):ℝ) < 2*Real.log n^2 := by
  let m := Nat.floor (2*Real.log n^2)
  apply lt_of_le_of_ne (Nat.floor_le (by positivity))
  intro eq
  change (m:ℝ) = 2*Real.log n^2 at eq
  have lnpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hm : 0 < m := by exact_mod_cast (show (0:ℝ) < (m:ℝ) by nlinarith [sq_pos_of_pos lnpos])
  let x : ℝ := 2*Real.log n
  have hx : x^2=(2*m:ℕ) := by dsimp [x]; push_cast; nlinarith [eq]
  have he : Real.exp x = (n:ℝ)^2 := by
    rw [show x=Real.log n+Real.log n by dsimp [x]; ring,Real.exp_add,Real.exp_log (by positivity : (0:ℝ)<n)]
    ring
  apply no_quadratic_log (x:ℂ) (2*m) (n^2) (by positivity) (by positivity)
  · exact_mod_cast hx
  · rw [← Complex.ofReal_exp, he]
    push_cast
    rfl

end FM06.LogGap


namespace FM06.Reader

theorem strict_cutoff_iff (q a : ℕ) (hq : 2 ≤ q) :
    (a : ℝ) < 2*Real.log q^2 ↔ (a : ℝ) ≤ 2*Real.log q^2 := by
  refine ⟨le_of_lt,fun h => ?_⟩
  have hi : a ≤ Nat.floor (2*Real.log q^2) := Nat.le_floor h
  exact lt_of_le_of_lt (by exact_mod_cast hi) (FM06.LogGap.floor_lt hq)

def StrictBach : Prop :=
  ∀ (q : ℕ) [NeZero q], ∀ H : Subgroup (ZMod q)ˣ, H ≠ ⊤ →
    ∃ a : (ZMod q)ˣ, a ∉ H ∧ ((a : ZMod q).val : ℝ) < 2 * Real.log q ^ 2

theorem strict_bach_iff : StrictBach ↔ Ankeny.BachSubgroupBound 2 := by
  constructor
  · intro h q _ H proper
    obtain ⟨u,hu,hb⟩ := h q H proper
    exact ⟨u,hu,hb.le⟩
  · intro h q _ H proper
    obtain ⟨u,hu,hb⟩ := h q H proper
    have hq : 2 ≤ q := by
      have hn : q ≠ 0 := NeZero.ne q
      by_contra! small
      have eq : q=1 := by omega
      subst q
      exact hu (Subsingleton.elim u 1 ▸ H.one_mem)
    exact ⟨u,hu,(strict_cutoff_iff q _ hq).mpr hb⟩

#print axioms strict_cutoff_iff
#print axioms strict_bach_iff
end FM06.Reader
