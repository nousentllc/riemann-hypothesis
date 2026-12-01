import FamilyRows
import Chunk0MidLift02
namespace FM06.Chunk0MidSum_70
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_17 : terms 70 entries 0 17 = (2283474034402507/1164800000000000 : Rat) := by
  decide +kernel
theorem s_17_18 : terms 70 entries 17 18 = (38664014638279742966327/71809070592000000000000 : Rat) := by
  decide +kernel
theorem s_0_35 : terms 70 entries 0 35 = (2332700807835679757945891/933517917696000000000000 : Rat) := by
  rw [terms_split 70 entries 0 17 18, s_0_17, s_17_18]
  decide +kernel
theorem s_35_18 : terms 70 entries 35 18 = (51086899097501196603/327303065600000000000 : Rat) := by
  decide +kernel
theorem s_53_18 : terms 70 entries 53 18 = (94658780524148348187/2290184780800000000000 : Rat) := by
  decide +kernel
theorem s_35_36 : terms 70 entries 35 36 = (825784307270501255361387063/4182949216218214400000000000 : Rat) := by
  rw [terms_split 70 entries 35 18 18, s_35_18, s_53_18]
  decide +kernel
theorem s_0_71 : terms 70 entries 0 71 = (7344066310544813318079888876156387419/2723812808420858523043584000000000000 : Rat) := by
  rw [terms_split 70 entries 0 35 36, s_0_35, s_35_36]
  decide +kernel
theorem cesaro : cesLo 70 = (7344066310544813318079888876156387419/2723812808420858523043584000000000000 : Rat) := by
  rw [ces_terms_cap 70 700 (by decide), primes_eq, entries_eq]
  exact s_0_71
end FM06.Chunk0MidSum_70
namespace FM06.Lower.C0.Chunk0Mid.N70
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨70, (1096627/131072 : Rat), (8773017/1048576 : Rat), (10875479258907/2560000000000 : Rat), (679825758419/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (7344066310544813318079888876156387419/2723812808420858523043584000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (953835503329/160000000000 : Rat)
theorem core_eq : coreData 70 = base := by
  unfold coreData; simp only [show 70<NP by decide,ite_true,FM06.Chunk0MidSum_70.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((247129035488+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,192267678616), (3,119790619832), (5,76715576299), (7,64347724972), (11,50514387823), (13,46118950436), (17,39777853790), (19,37389075688), (23,33588072739), (29,29447302578), (31,28344034984), (37,25595524312), (41,24111557759), (43,23450010893), (47,22257065502), (53,20728847092), (59,19444037151), (61,19057433316), (67,18009129712)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 371 388 247129035488 weights = [372, 374, 378, 380, 384] := by decide +kernel
theorem family (q : Nat) (lo : 371≤q) (hi : q<388) :
    sumDiv q (wList anchor) 0 ≤ 247129035488 ∨ Ankeny.Checker.checkGen q 70=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=247129035488) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q372.fallback
    · exact Q374.fallback
    · exact Q378.fallback
    · exact Q380.fallback
    · exact Q384.fallback
def rowData : List FM06.LowerRows.Row := [⟨371,372,8740,8744⟩, ⟨372,373,8744,8748⟩, ⟨373,374,8748,8752⟩, ⟨374,375,8752,8755⟩, ⟨375,376,8755,8759⟩, ⟨376,377,8759,8763⟩, ⟨377,378,8763,8767⟩, ⟨378,379,8767,8771⟩, ⟨379,380,8771,8775⟩, ⟨380,381,8775,8779⟩, ⟨381,382,8779,8783⟩, ⟨382,383,8783,8787⟩, ⟨383,384,8787,8791⟩, ⟨384,385,8791,8794⟩, ⟨385,386,8794,8798⟩, ⟨386,387,8798,8802⟩, ⟨387,388,8802,8806⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 371 388) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Mid.N70
namespace FM06.Chunk0MidSum_71
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_18 : terms 71 entries 0 18 = (1469075585948189819/702956800000000000 : Rat) := by
  decide +kernel
theorem s_18_18 : terms 71 entries 18 18 = (4450809199883747883107/10711016832000000000000 : Rat) := by
  decide +kernel
theorem s_0_36 : terms 71 entries 0 36 = (41514128347561979786874349/16569943039104000000000000 : Rat) := by
  rw [terms_split 71 entries 0 18 18, s_0_18, s_18_18]
  decide +kernel
theorem s_36_18 : terms 71 entries 36 18 = (2198123345753425132011/12316414358528000000000 : Rat) := by
  decide +kernel
theorem s_54_18 : terms 71 entries 54 18 = (2259237521721345831/87656668160000000000 : Rat) := by
  decide +kernel
theorem s_36_36 : terms 71 entries 36 36 = (379115788239489797775179379/1856183714696832640000000000 : Rat) := by
  rw [terms_split 71 entries 36 18 18, s_36_18, s_54_18]
  decide +kernel
theorem s_0_72 : terms 71 entries 0 72 = (262008853071340663421960097125479399517/96695354698940477568047232000000000000 : Rat) := by
  rw [terms_split 71 entries 0 36 36, s_0_36, s_36_36]
  decide +kernel
theorem cesaro : cesLo 71 = (262008853071340663421960097125479399517/96695354698940477568047232000000000000 : Rat) := by
  rw [ces_terms_cap 71 700 (by decide), primes_eq, entries_eq]
  exact s_0_72
end FM06.Chunk0MidSum_71
namespace FM06.Lower.C0.Chunk0Mid.N71
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨71, (4417729/524288 : Rat), (8835459/1048576 : Rat), (43647477943491/10240000000000 : Rat), (341050073803/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (262008853071340663421960097125479399517/96695354698940477568047232000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (960333758149/160000000000 : Rat)
theorem core_eq : coreData 71 = base := by
  unfold coreData; simp only [show 71<NP by decide,ite_true,FM06.Chunk0MidSum_71.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((250186669107+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,193230885351), (3,120470693076), (5,77124780115), (7,64708154031), (11,50819325908), (13,46405942232), (17,40038564963), (19,37639734805), (23,33822509210), (29,29663684109), (31,28555517940), (37,25794623502), (41,24303837182), (43,23639219500), (47,22440676879), (53,20905159867), (59,19614098544), (61,19225583915), (67,18172054326), (71,17544679720)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 388 404 250186669107 weights = [390, 392, 396, 400, 402] := by decide +kernel
theorem family (q : Nat) (lo : 388≤q) (hi : q<404) :
    sumDiv q (wList anchor) 0 ≤ 250186669107 ∨ Ankeny.Checker.checkGen q 71=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=250186669107) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q390.fallback
    · exact Q392.fallback
    · exact Q396.fallback
    · exact Q400.fallback
    · exact Q402.fallback
def rowData : List FM06.LowerRows.Row := [⟨388,389,8806,8810⟩, ⟨389,390,8810,8813⟩, ⟨390,391,8813,8817⟩, ⟨391,392,8817,8821⟩, ⟨392,393,8821,8825⟩, ⟨393,394,8825,8828⟩, ⟨394,395,8828,8832⟩, ⟨395,396,8832,8836⟩, ⟨396,397,8836,8840⟩, ⟨397,398,8840,8843⟩, ⟨398,399,8843,8847⟩, ⟨399,400,8847,8851⟩, ⟨400,401,8851,8854⟩, ⟨401,402,8854,8858⟩, ⟨402,403,8858,8862⟩, ⟨403,404,8862,8866⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 388 404) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Mid.N71
namespace FM06.Chunk0MidSum_72
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_18 : terms 72 entries 0 18 = (3978779999809931653/1900953600000000000 : Rat) := by
  decide +kernel
theorem s_18_18 : terms 72 entries 18 18 = (252671658372105770393/603437568000000000000 : Rat) := by
  decide +kernel
theorem s_0_36 : terms 72 entries 0 36 = (3126369819111078800718193/1244690556928000000000000 : Rat) := by
  rw [terms_split 72 entries 0 18 18, s_0_18, s_18_18]
  decide +kernel
theorem s_36_18 : terms 72 entries 36 18 = (3800040605039616913637/20816474972160000000000 : Rat) := by
  decide +kernel
theorem s_54_19 : terms 72 entries 54 19 = (30680417601948757703/1051880017920000000000 : Rat) := by
  decide +kernel
theorem s_36_37 : terms 72 entries 36 37 = (25151068385808286248880892811/118795757740597288960000000000 : Rat) := by
  rw [terms_split 72 entries 36 18 19, s_36_18, s_54_19]
  decide +kernel
theorem s_0_73 : terms 72 entries 0 73 = (1404522771188269445174934572089788986449/515708558394349213696251904000000000000 : Rat) := by
  rw [terms_split 72 entries 0 36 37, s_0_36, s_36_37]
  decide +kernel
theorem cesaro : cesLo 72 = (1404522771188269445174934572089788986449/515708558394349213696251904000000000000 : Rat) := by
  rw [ces_terms_cap 72 700 (by decide), primes_eq, entries_eq]
  exact s_0_73
end FM06.Chunk0MidSum_72
namespace FM06.Lower.C0.Chunk0Mid.N72
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨72, (4448731/524288 : Rat), (8897463/1048576 : Rat), (21896519425677/5120000000000 : Rat), (684374536793/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1404522771188269445174934572089788986449/515708558394349213696251904000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (966832012969/160000000000 : Rat)
theorem core_eq : coreData 72 = base := by
  unfold coreData; simp only [show 72<NP by decide,ite_true,FM06.Chunk0MidSum_72.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((253291375373+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,194194338193), (3,121151896981), (5,77534209462), (7,65068933234), (11,51124749048), (13,46693460645), (17,40299861324), (19,37891000673), (23,34057586008), (29,29880741527), (31,28767686016), (37,25994430435), (41,24496836253), (43,23829153012), (47,22625022514), (53,21082218619), (59,19784915578), (61,19394492996), (67,18335745106), (71,17705212495)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 404 421 253291375373 weights = [406, 408, 410, 414, 418, 420] := by decide +kernel
theorem family (q : Nat) (lo : 404≤q) (hi : q<421) :
    sumDiv q (wList anchor) 0 ≤ 253291375373 ∨ Ankeny.Checker.checkGen q 72=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=253291375373) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q406.fallback
    · exact Q408.fallback
    · exact Q410.fallback
    · exact Q414.fallback
    · exact Q418.fallback
    · exact Q420.fallback
def rowData : List FM06.LowerRows.Row := [⟨404,405,8866,8869⟩, ⟨405,406,8869,8873⟩, ⟨406,407,8873,8876⟩, ⟨407,408,8876,8880⟩, ⟨408,409,8880,8884⟩, ⟨409,410,8884,8887⟩, ⟨410,411,8887,8891⟩, ⟨411,412,8891,8894⟩, ⟨412,413,8894,8898⟩, ⟨413,414,8898,8902⟩, ⟨414,415,8902,8905⟩, ⟨415,416,8905,8909⟩, ⟨416,417,8909,8912⟩, ⟨417,418,8912,8916⟩, ⟨418,419,8916,8919⟩, ⟨419,420,8919,8923⟩, ⟨420,421,8923,8926⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 404 421) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Mid.N72
