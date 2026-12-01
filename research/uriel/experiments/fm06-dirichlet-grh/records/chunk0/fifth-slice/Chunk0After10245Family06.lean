import FamilyRows
import Chunk0After10245Lift06
namespace FM06.Chunk0After10245Sum_188
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_23 : terms 188 entries 0 23 = (335574522695704226177/141462630400000000000 : Rat) := by
  decide +kernel
theorem s_23_24 : terms 188 entries 23 24 = (123781884023260499305386383/194742451780608000000000000 : Rat) := by
  decide +kernel
theorem s_0_47 : terms 188 entries 0 47 = (17216821021996943609826494980489/5724064885187410944000000000000 : Rat) := by
  rw [terms_split 188 entries 0 23 24, s_0_23, s_23_24]
  decide +kernel
theorem s_47_23 : terms 188 entries 47 23 = (343633620786630020155053/1205553268613120000000000 : Rat) := by
  decide +kernel
theorem s_70_24 : terms 188 entries 70 24 = (554812001612315180115383/3275342585233920000000000 : Rat) := by
  decide +kernel
theorem s_47_47 : terms 188 entries 47 47 = (14913341538315221485125608079294071/32817486365163720464670720000000000 : Rat) := by
  rw [terms_split 188 entries 47 23 24, s_47_23, s_70_24]
  decide +kernel
theorem s_0_94 : terms 188 entries 0 94 = (8043749947574397003636680532187617207742133581777/2323286480631885108054859820816404992000000000000 : Rat) := by
  rw [terms_split 188 entries 0 47 47, s_0_47, s_47_47]
  decide +kernel
theorem s_94_23 : terms 188 entries 94 23 = (150926964324749559827645259/1280108738080010240000000000 : Rat) := by
  decide +kernel
theorem s_117_24 : terms 188 entries 117 24 = (23378997802960862950023789/419315476856320000000000000 : Rat) := by
  decide +kernel
theorem s_94_47 : terms 188 entries 94 47 = (24209834034094685139110646029947293039/139411934304345062765736320000000000000 : Rat) := by
  rw [terms_split 188 entries 94 23 24, s_94_23, s_117_24]
  decide +kernel
theorem s_141_24 : terms 188 entries 141 24 = (270871331367890821389/11791808696320000000000 : Rat) := by
  decide +kernel
theorem s_165_24 : terms 188 entries 165 24 = (430832866229912126883/44008097709056000000000 : Rat) := by
  decide +kernel
theorem s_141_48 : terms 188 entries 141 48 = (16602373785244700935328484022431/506772528588033994158080000000000 : Rat) := by
  rw [terms_split 188 entries 141 24 24, s_141_24, s_165_24]
  decide +kernel
theorem s_94_95 : terms 188 entries 94 95 = (60602758700130992755403594085396767641611358393711549383/293592663159748277112694248898622183022231040000000000000 : Rat) := by
  rw [terms_split 188 entries 94 47 48, s_94_47, s_141_48]
  decide +kernel
theorem s_0_189 : terms 188 entries 0 189 = (3999564524851139737933635812156437226554571736656121110428781248542707711633816460459869/1090201554079752205822977807689186975158911471566773811007960539513380773120000000000000 : Rat) := by
  rw [terms_split 188 entries 0 94 95, s_0_94, s_94_95]
  decide +kernel
theorem cesaro : cesLo 188 = (3999564524851139737933635812156437226554571736656121110428781248542707711633816460459869/1090201554079752205822977807689186975158911471566773811007960539513380773120000000000000 : Rat) := by
  rw [ces_terms_cap 188 700 (by decide), primes_eq, entries_eq]
  exact s_0_189
end FM06.Chunk0After10245Sum_188
namespace FM06.Lower.C0.Chunk0After10245.N188
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨188, (14377349/1048576 : Rat), (7188675/524288 : Rat), (10722986879241/2048000000000 : Rat), (104730206849/20000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (3999564524851139737933635812156437226554571736656121110428781248542707711633816460459869/1090201554079752205822977807689186975158911471566773811007960539513380773120000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1552757989239/160000000000 : Rat)
theorem core_eq : coreData 188 = base := by
  unfold coreData; simp only [show 188<NP by decide,ite_true,FM06.Chunk0After10245Sum_188.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((561677229887+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,275542826005), (3,177773723705), (5,111882359247), (7,95219364758), (11,76549340222), (13,70604735478), (17,62011712533), (19,58767693911), (23,53595364367), (29,47941532183), (31,46430769240), (37,42657313088), (41,40612928101), (43,39699792559), (47,38049930730), (53,35929401475), (59,34139961400), (61,33599942441), (67,32132659796), (71,31256114900), (73,30845208749), (79,29704657001), (83,29013133057), (89,28063261491), (97,26933616156), (101,26417437036), (103,26173841759), (107,25698801122), (109,25473053450), (113,25037774213), (127,23671270378), (131,23320167411), (137,22823009674), (139,22665381296), (149,21916443845), (151,21774582935), (157,21369344572), (163,20982224604), (167,20739158031), (173,20383385678), (179,20048665755), (181,19941591305)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 16254 16389 561677229887 weights = [16254, 16260, 16290, 16296, 16302, 16320, 16350, 16368, 16380] := by decide +kernel
theorem family (q : Nat) (lo : 16254≤q) (hi : q<16389) :
    sumDiv q (wList anchor) 0 ≤ 561677229887 ∨ Ankeny.Checker.checkGen q 188=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=561677229887) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q16254.fallback
    · exact Q16260.fallback
    · exact Q16290.fallback
    · exact Q16296.fallback
    · exact Q16302.fallback
    · exact Q16320.fallback
    · exact Q16350.fallback
    · exact Q16368.fallback
    · exact Q16380.fallback
def rowData : List FM06.LowerRows.Row := [⟨16254,16269,14324,14325⟩, ⟨16269,16284,14325,14326⟩, ⟨16284,16299,14326,14328⟩, ⟨16299,16314,14328,14329⟩, ⟨16314,16329,14329,14331⟩, ⟨16329,16344,14331,14332⟩, ⟨16344,16359,14332,14333⟩, ⟨16359,16374,14333,14335⟩, ⟨16374,16389,14335,14336⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 16254 16389) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After10245.N188
