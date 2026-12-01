import Ankeny.Checker
namespace FM06.Search
open Ankeny.Checker

private abbrev State := Array Bool × List Nat
private structure Track (q : Nat) (done : Finset Nat) (st : State) : Prop where
  size : st.1.size = q
  cover : ∀ i, marked st.1 i = true ↔ i ∈ done ∨ i ∈ st.2
  disjoint : ∀ i ∈ st.2, i ∉ done
  nodup : st.2.Nodup

private def add (t : Nat) (s : State) : State :=
  if marked s.1 t then s else (s.1.setIfInBounds t true, t :: s.2)

private theorem set_mark {ar : Array Bool} {t : Nat} (ht : t < ar.size) (i : Nat) :
    marked (ar.setIfInBounds t true) i = true ↔ i = t ∨ marked ar i = true := by
  by_cases eq : i=t
  · subst i
    simp [marked, ht]
  · simp [marked,eq, Ne.symm eq]

private theorem one {q t : Nat} {s : State} {done : Finset Nat} (hs : Track q done s) (ht : t<q) :
    Track q done (add t s) ∧ (∀ i, marked s.1 i = true → marked (add t s).1 i = true) ∧
    marked (add t s).1 t = true := by
  unfold add
  split
  · rename_i h
    exact ⟨hs, fun _ h => h, h⟩
  · rename_i h
    have bound : t<s.1.size := hs.size ▸ ht
    have fresh : ¬ (t ∈ done ∨ t ∈ s.2) := fun k => h ((hs.cover t).2 k)
    refine ⟨⟨by simp [hs.size], ?_, ?_, List.nodup_cons.mpr ⟨fun e => fresh (.inr e), hs.nodup⟩⟩, ?_, ?_⟩
    · intro i
      simp only [set_mark bound,hs.cover,List.mem_cons]
      tauto
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hm
      · exact fun z => fresh (.inl z)
      · exact hs.disjoint _ hm
    · exact fun i h => (set_mark bound i).2 (.inr h)
    · exact (set_mark bound t).2 (.inl rfl)

private theorem expand {q r : Nat} (hq : 0<q) {done : Finset Nat} (gs : List Nat) (s : State)
    (hs : Track q done s) :
    let out := bfsStep q gs r s
    Track q done out ∧ (∀ i, marked s.1 i = true → marked out.1 i = true) ∧
      ∀ g ∈ gs, marked out.1 (r*g%q) = true := by
  induction gs generalizing s with
  | nil => exact ⟨hs,fun _ h => h,by simp⟩
  | cons g gs ih =>
    obtain ⟨h1,keep,hit⟩ := one hs (Nat.mod_lt (r*g) hq)
    obtain ⟨h2,rest,all⟩ := ih (add (r*g%q) s) h1
    exact ⟨h2,fun i h => rest i (keep i h),fun k hk => (List.mem_cons.mp hk).elim
      (fun e => e ▸ rest _ hit) (fun e => all k e)⟩

private theorem mark_lt {ar : Array Bool} {i : Nat} (h : marked ar i = true) : i < ar.size := by
  by_contra! bad
  simp [marked,Array.getElem?_eq_none bad] at h

private theorem finish {q : Nat} (gs : List Nat) (hq : 0<q) (n : Nat) (ar : Array Bool) (todo : List Nat)
    (done : Finset Nat) (hs : Track q done (ar,todo)) (fuel : q < done.card+n)
    (hd : ∀ i ∈ done, ∀ g ∈ gs, marked ar (i*g%q) = true) :
    let out := bfs q gs n ar todo
    (∀ i, marked ar i = true → marked out i = true) ∧
    ∀ i, marked out i = true → ∀ g ∈ gs, marked out (i*g%q) = true := by
  induction n generalizing ar todo done with
  | zero =>
    have sub : done ⊆ Finset.range q := by
      intro i hi
      exact Finset.mem_range.mpr (hs.size ▸ mark_lt ((hs.cover i).2 (.inl hi)))
    have := Finset.card_le_card sub
    simp at this
    omega
  | succ n ih =>
    cases todo with
    | nil =>
      exact ⟨fun _ h => h,fun i h => hd i (by simpa using (hs.cover i).1 h)⟩
    | cons r rs =>
      have fresh := hs.disjoint r List.mem_cons_self
      have nd := List.nodup_cons.mp hs.nodup
      have popped : Track q (insert r done) (ar,rs) := by
        refine ⟨hs.size,?_,?_,nd.2⟩
        · intro i
          have h := hs.cover i
          simp only [List.mem_cons, Finset.mem_insert] at *
          tauto
        · intro i hi mem
          rcases Finset.mem_insert.mp mem with rfl | hm
          · exact nd.1 hi
          · exact hs.disjoint i (List.mem_cons_of_mem _ hi) hm
      obtain ⟨next,keep,hit⟩ := expand (r:=r) hq gs _ popped
      have hf : q < (insert r done).card+n := by rw [Finset.card_insert_of_notMem fresh]; omega
      obtain ⟨later,cl⟩ := ih _ _ _ next hf (by
        intro i hm g hg
        rcases Finset.mem_insert.mp hm with rfl | hi
        · exact hit g hg
        · exact keep _ (hd i hi g hg))
      exact ⟨fun i h => later i (keep i h), cl⟩

theorem reaches_of_closed {q : Nat} {gs : List Nat} (hq : 1<q)
    (cert : ∀ P : Nat → Prop, P 1 → (∀ i, P i → ∀ g ∈ gs, P (i*g%q)) →
      ∀ i, i<q → Nat.Coprime i q → P i) : reachesAll q gs = true := by
  let ar := (Array.replicate q false).setIfInBounds 1 true
  have initial : Track q ∅ (ar,[1]) := by
    refine ⟨by simp [ar],?_,by simp,by simp⟩
    intro i
    have ht : 1 < (Array.replicate q false).size := by simpa using hq
    change marked ((Array.replicate q false).setIfInBounds 1 true) i = true ↔ _
    rw [set_mark ht]
    by_cases h : i < q <;> simp [marked,Array.getElem?_replicate,h]
  obtain ⟨keep,closed⟩ := finish gs (by omega) (q+1) ar [1] ∅ initial (by simp) (by simp)
  unfold reachesAll
  apply List.all_eq_true.mpr
  intro i hi
  by_cases h : Nat.Coprime i q
  · have yes := cert _ (keep 1 ((initial.cover 1).2 (.inr (by simp)))) closed i (List.mem_range.mp hi) h
    simp [h.gcd_eq_one,ar] at yes ⊢
    exact yes
  · have hn : Nat.gcd i q ≠ 1 := h
    simp [hn]
end FM06.Search
