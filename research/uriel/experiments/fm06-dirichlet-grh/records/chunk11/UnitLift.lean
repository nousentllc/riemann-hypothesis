import BFSComplete
import WeightData
namespace FM06.Search
open Ankeny.Checker

def Covers (q : Nat) (gs : List Nat) (m : Nat) := ∀ a, a.Coprime q →
  ∃ w : List Nat, w ⊆ gs ∧ w.prod.Coprime q ∧ w.prod ≡ a [MOD m]

theorem initial_cover (q : Nat) (gs : List Nat) : Covers q gs 1 := by
  intro a _
  exact ⟨[],by simp,by simp,by simp [Nat.ModEq,Nat.mod_one]⟩

def liftOK (q m n : Nat) (allowed : List Nat) (ws : List (List Nat)) : Bool :=
  ws.all (fun w => w.all (fun p => decide (p ∈ allowed)) &&
    decide (w.prod.Coprime q) && decide (w.prod % m = 1 % m)) &&
  decide (∀ u v : Fin n, u.val.Coprime n → v.val.Coprime n →
    ws.any (fun w => decide ((u.val*w.prod)%n = v.val)) = true)

theorem enlarge {q m n : Nat} {gs allowed : List Nat} {ws : List (List Nat)}
    (old : Covers q gs m) (sub : allowed ⊆ gs) (dn : n ∣ q) (hn : 0<n)
    (cop : m.Coprime n) (ok : liftOK q m n allowed ws = true) : Covers q gs (m*n) := by
  intro a ha
  obtain ⟨w,hw,wcop,wm⟩ := old a ha
  simp only [liftOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  have modcop (b : Nat) (h : b.Coprime q) : (b%n).Coprime n := by
    change Nat.gcd (b%n) n = 1
    rw [← Nat.gcd_rec,Nat.gcd_comm]
    exact (h.of_dvd_right dn).gcd_eq_one
  have next := ok.2 ⟨w.prod%n,Nat.mod_lt _ hn⟩ ⟨a%n,Nat.mod_lt _ hn⟩ (modcop _ wcop) (modcop _ ha)
  obtain ⟨v,hv,hit⟩ := List.any_eq_true.mp next
  have facts := ok.1 v hv
  have vn : (w.prod*v.prod) ≡ a [MOD n] := by
    change (w.prod*v.prod)%n=a%n
    simpa only [decide_eq_true_eq,Nat.mod_mul_mod] using hit
  have vm : v.prod ≡ 1 [MOD m] := facts.2
  exact ⟨w++v,by
    intro p hp
    rcases List.mem_append.mp hp with l|r
    · exact hw l
    · exact sub ((facts.1.1 p r)), by simpa using wcop.mul_left facts.1.2, by
    rw [List.prod_append]
    exact (Nat.modEq_and_modEq_iff_modEq_mul cop).1 ⟨by simpa using wm.mul vm,vn⟩⟩

theorem reaches_cover {q : Nat} {gs : List Nat} (hq : 1<q) (cover : Covers q gs q) :
    reachesAll q gs = true := by
  apply reaches_of_closed hq
  intro P init step i hi co
  obtain ⟨w,sub,_,hit⟩ := cover i co
  have applyWord (xs : List Nat) (hxs : xs ⊆ gs) : P (xs.prod%q) := by
    induction xs with
    | nil => simpa [Nat.mod_eq_of_lt hq] using init
    | cons h t ih =>
      have ht := ih (fun _ hh => hxs (List.mem_cons_of_mem _ hh))
      simpa [Nat.mod_mul_mod,Nat.mul_comm] using step _ ht h (hxs List.mem_cons_self)
  have e : w.prod%q=i := Eq.trans hit (Nat.mod_eq_of_lt hi)
  exact e ▸ applyWord w sub

theorem permitted {q x : Nat} {ps : List Nat} (big : 2000 ≤ q) (small : x ≤ 700)
    (ok : ps.all (fun p => decide (p ∈ W03Uniform.Tables.primes) &&
      decide (p≤x) && decide (p.Coprime q)) = true) : ps ⊆ gensFor q x q := by
  intro p hp
  have facts := List.all_eq_true.mp ok p hp
  simp only [Bool.and_eq_true,decide_eq_true_eq] at facts
  unfold gensFor
  have count : (smallPrimes.filter fun g => g ≤ x && g < q && Nat.gcd g q == 1).length ≤ q := by
    apply le_trans (List.length_filter_le ..)
    exact (show smallPrimes.length ≤ 2000 from by
      unfold smallPrimes
      simpa using (List.length_filter_le (l:=List.range 2000) _)).trans big
  rw [List.take_of_length_le count,List.mem_filter]
  refine ⟨?_,by simp [facts.1.2,show p<q by omega,facts.2.gcd_eq_one]⟩
  change p ∈ LLS.Check.primesL
  have h := facts.1.1
  rw [← W03Uniform.Tables.primes_eq] at h
  exact (List.mem_filter.mp h).1

theorem check_of_cover {q x : Nat} (hq : 1<q) (cover : Covers q (gensFor q x q) q) :
    checkGen q x = true := by simp [checkGen,reaches_cover hq cover]
end FM06.Search
