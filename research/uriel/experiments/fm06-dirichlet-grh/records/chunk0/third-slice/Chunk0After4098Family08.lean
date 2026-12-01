import FamilyRows
import Chunk0After4098Lift08
namespace FM06.Chunk0After4098Sum_162
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_20 : terms 162 entries 0 20 = (3545193495360613723/1504921600000000000 : Rat) := by
  decide +kernel
theorem s_20_20 : terms 162 entries 20 20 = (5106881401422482733101/10576037376000000000000 : Rat) := by
  decide +kernel
theorem s_0_40 : terms 162 entries 0 40 = (882413184408689420379242983/310861466592768000000000000 : Rat) := by
  rw [terms_split 162 entries 0 20 20, s_0_20, s_20_20]
  decide +kernel
theorem s_40_20 : terms 162 entries 40 20 = (5179359130906016860583/16596919234560000000000 : Rat) := by
  decide +kernel
theorem s_60_21 : terms 162 entries 60 21 = (83148385772709121362559/462675665848320000000000 : Rat) := by
  decide +kernel
theorem s_40_41 : terms 162 entries 40 41 = (24585745297612033893644901682211/49993428762245035855872000000000 : Rat) := by
  rw [terms_split 162 entries 40 20 21, s_40_20, s_60_21]
  decide +kernel
theorem s_0_81 : terms 162 entries 0 81 = (5571489446633263398603501372686198682119617/1672926331646369202404785160832000000000000 : Rat) := by
  rw [terms_split 162 entries 0 40 41, s_0_40, s_40_41]
  decide +kernel
theorem s_81_20 : terms 162 entries 81 20 = (2456275471648426733/33018117120000000000 : Rat) := by
  decide +kernel
theorem s_101_21 : terms 162 entries 101 21 = (1114202254772139025024369/13898965241272320000000000 : Rat) := by
  decide +kernel
theorem s_81_41 : terms 162 entries 81 41 = (1539248002319136768921847085873/9959150655016026900480000000000 : Rat) := by
  rw [terms_split 162 entries 81 20 21, s_81_20, s_101_21]
  decide +kernel
theorem s_122_20 : terms 162 entries 122 20 = (13695333047441727483283/456218483040000000000000 : Rat) := by
  decide +kernel
theorem s_142_21 : terms 162 entries 142 21 = (11611719637386782903/1953244385280000000000 : Rat) := by
  decide +kernel
theorem s_122_41 : terms 162 entries 122 41 = (2781928255026871791706497593437/77352967921774210560000000000000 : Rat) := by
  rw [terms_split 162 entries 122 20 21, s_122_20, s_142_21]
  decide +kernel
theorem s_81_82 : terms 162 entries 81 82 = (1592567751196893284320076089144428132445263430111/8359047972499689086148511550539015680000000000000 : Rat) := by
  rw [terms_split 162 entries 81 41 41, s_81_41, s_122_41]
  decide +kernel
theorem s_0_163 : terms 162 entries 0 163 = (42740100771346633157782569839106706382525815383629759227152030912977646115631/12138950920737782059356886204137994269192861689556799061041466880000000000000 : Rat) := by
  rw [terms_split 162 entries 0 81 82, s_0_81, s_81_82]
  decide +kernel
theorem cesaro : cesLo 162 = (42740100771346633157782569839106706382525815383629759227152030912977646115631/12138950920737782059356886204137994269192861689556799061041466880000000000000 : Rat) := by
  rw [ces_terms_cap 162 700 (by decide), primes_eq, entries_eq]
  exact s_0_163
end FM06.Chunk0After4098Sum_162
namespace FM06.Lower.C0.Chunk0After4098.N162
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨162, (13346193/1048576 : Rat), (6673097/524288 : Rat), (13024235517837/2560000000000 : Rat), (814123024699/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (42740100771346633157782569839106706382525815383629759227152030912977646115631/12138950920737782059356886204137994269192861689556799061041466880000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1441854440311/160000000000 : Rat)
theorem core_eq : coreData 162 = base := by
  unfold coreData; simp only [show 162<NP by decide,ite_true,FM06.Chunk0After4098Sum_162.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((497698825415+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,260737644104), (3,167585747298), (5,105657314647), (7,89770799438), (11,71969433151), (13,66301310244), (17,58108239793), (19,55015397207), (23,50084411123), (29,44695295543), (31,43255461576), (37,39659774918), (41,37712099826), (43,36842287169), (47,35270900645), (53,33251668534), (59,31548195072), (61,31034207436), (67,29637940190), (71,28804012206), (73,28413141215), (79,27328402280), (83,26670875474), (89,25767914033), (97,24694407889), (101,24204020963), (103,23972626288), (107,23521449448), (109,23307069359), (113,22893767041), (127,21596786593), (131,21263686121), (137,20792121409), (139,20642630883), (149,19932565581), (151,19798106195), (157,19414061896)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 8104 8195 497698825415 weights = [8106, 8118, 8120, 8130, 8142, 8148, 8160, 8178, 8184, 8190] := by decide +kernel
theorem family (q : Nat) (lo : 8104≤q) (hi : q<8195) :
    sumDiv q (wList anchor) 0 ≤ 497698825415 ∨ Ankeny.Checker.checkGen q 162=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=497698825415) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q8106.fallback
    · exact Q8118.fallback
    · exact Q8120.fallback
    · exact Q8130.fallback
    · exact Q8142.fallback
    · exact Q8148.fallback
    · exact Q8160.fallback
    · exact Q8178.fallback
    · exact Q8184.fallback
    · exact Q8190.fallback
def rowData : List FM06.LowerRows.Row := [⟨8104,8111,13296,13297⟩, ⟨8111,8118,13297,13298⟩, ⟨8118,8125,13298,13299⟩, ⟨8125,8132,13299,13301⟩, ⟨8132,8139,13301,13302⟩, ⟨8139,8146,13302,13303⟩, ⟨8146,8153,13303,13304⟩, ⟨8153,8160,13304,13306⟩, ⟨8160,8167,13306,13307⟩, ⟨8167,8174,13307,13308⟩, ⟨8174,8181,13308,13310⟩, ⟨8181,8188,13310,13311⟩, ⟨8188,8195,13311,13312⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 8104 8195) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After4098.N162
