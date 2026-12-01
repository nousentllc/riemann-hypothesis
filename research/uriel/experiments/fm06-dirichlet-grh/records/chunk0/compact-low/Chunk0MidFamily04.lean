import FamilyRows
import Chunk0MidLift04
namespace FM06.Chunk0MidSum_76
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_19 : terms 76 entries 0 19 = (12671281246806900587/6019686400000000000 : Rat) := by
  decide +kernel
theorem s_19_19 : terms 76 entries 19 19 = (10732623291121147965691/22327190016000000000000 : Rat) := by
  decide +kernel
theorem s_0_38 : terms 76 entries 0 38 = (178619002161554419113604399/69080325909504000000000000 : Rat) := by
  rw [terms_split 76 entries 0 19 19, s_0_19, s_19_19]
  decide +kernel
theorem s_38_19 : terms 76 entries 38 19 = (131583842238644128419/890795100160000000000 : Rat) := by
  decide +kernel
theorem s_57_20 : terms 76 entries 57 20 = (21479796682155206107881/486319194951680000000000 : Rat) := by
  decide +kernel
theorem s_38_39 : terms 76 entries 38 39 = (427250441319095197762997109273/2226617783597411348480000000000 : Rat) := by
  rw [terms_split 76 entries 38 19 20, s_38_19, s_57_20]
  decide +kernel
theorem s_0_77 : terms 76 entries 0 77 = (156848730627586068864163234406156449687603/56470087144181238899739583488000000000000 : Rat) := by
  rw [terms_split 76 entries 0 38 39, s_0_38, s_38_39]
  decide +kernel
theorem cesaro : cesLo 76 = (156848730627586068864163234406156449687603/56470087144181238899739583488000000000000 : Rat) := by
  rw [ces_terms_cap 76 700 (by decide), primes_eq, entries_eq]
  exact s_0_77
end FM06.Chunk0MidSum_76
namespace FM06.Lower.C0.Chunk0Mid.N76
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨76, (9141273/1048576 : Rat), (4570637/524288 : Rat), (44340625123791/10240000000000 : Rat), (346465286153/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (156848730627586068864163234406156449687603/56470087144181238899739583488000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (99314994499/16000000000 : Rat)
theorem core_eq : coreData 76 = base := by
  unfold coreData; simp only [show 76<NP by decide,ite_true,FM06.Chunk0MidSum_76.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((265346315879+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,197920206040), (3,123775449535), (5,79115422044), (7,66460686811), (11,52301284124), (13,47800491338), (17,41305219415), (19,38857510260), (23,34961458161), (29,30714988211), (31,29583062178), (37,26762135641), (41,25238315457), (43,24558828119), (47,23333193016), (53,21762370854), (59,20441087419), (61,20043340474), (67,18964564595), (71,18321920089), (73,18021110606)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 476 496 265346315879 weights = [476, 480, 486, 490, 492, 494] := by decide +kernel
theorem family (q : Nat) (lo : 476≤q) (hi : q<496) :
    sumDiv q (wList anchor) 0 ≤ 265346315879 ∨ Ankeny.Checker.checkGen q 76=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=265346315879) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q476.fallback
    · exact Q480.fallback
    · exact Q486.fallback
    · exact Q490.fallback
    · exact Q492.fallback
    · exact Q494.fallback
def rowData : List FM06.LowerRows.Row := [⟨476,477,9108,9111⟩, ⟨477,478,9111,9114⟩, ⟨478,479,9114,9117⟩, ⟨479,480,9117,9120⟩, ⟨480,481,9120,9123⟩, ⟨481,482,9123,9126⟩, ⟨482,483,9126,9129⟩, ⟨483,484,9129,9132⟩, ⟨484,485,9132,9135⟩, ⟨485,486,9135,9139⟩, ⟨486,487,9139,9142⟩, ⟨487,488,9142,9145⟩, ⟨488,489,9145,9148⟩, ⟨489,490,9148,9151⟩, ⟨490,491,9151,9154⟩, ⟨491,492,9154,9157⟩, ⟨492,493,9157,9160⟩, ⟨493,494,9160,9163⟩, ⟨494,495,9163,9166⟩, ⟨495,496,9166,9169⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 476 496) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Mid.N76
namespace FM06.Chunk0MidSum_77
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_19 : terms 77 entries 0 19 = (918215468475084071/435635200000000000 : Rat) := by
  decide +kernel
theorem s_19_20 : terms 77 entries 19 20 = (29723416921540593443519/61399772544000000000000 : Rat) := by
  decide +kernel
theorem s_0_39 : terms 77 entries 0 39 = (30773609546365094648243801/11873181015696000000000000 : Rat) := by
  rw [terms_split 77 entries 0 19 20, s_0_19, s_19_20]
  decide +kernel
theorem s_39_19 : terms 77 entries 39 19 = (38849691043815280389/257861739520000000000 : Rat) := by
  decide +kernel
theorem s_58_20 : terms 77 entries 58 20 = (2144023302557437821993/44792557429760000000000 : Rat) := by
  decide +kernel
theorem s_39_39 : terms 77 entries 39 39 = (255919486113549648301191369/1289094506293238149120000000 : Rat) := by
  rw [terms_split 77 entries 39 19 20, s_39_19, s_58_20]
  decide +kernel
theorem s_0_78 : terms 77 entries 0 78 = (108331649221546433307486334505865017227013/38823184911624601743570963648000000000000 : Rat) := by
  rw [terms_split 77 entries 0 39 39, s_0_39, s_39_39]
  decide +kernel
theorem cesaro : cesLo 77 = (108331649221546433307486334505865017227013/38823184911624601743570963648000000000000 : Rat) := by
  rw [ces_terms_cap 77 700 (by decide), primes_eq, entries_eq]
  exact s_0_78
end FM06.Chunk0MidSum_77
namespace FM06.Lower.C0.Chunk0Mid.N77
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨77, (9201217/1048576 : Rat), (4600609/524288 : Rat), (44479254559851/10240000000000 : Rat), (347548328623/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (108331649221546433307486334505865017227013/38823184911624601743570963648000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (249857897829/40000000000 : Rat)
theorem core_eq : coreData 77 = base := by
  unfold coreData; simp only [show 77<NP by decide,ite_true,FM06.Chunk0MidSum_77.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((268374734606+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,198858296280), (3,124439219727), (5,79514001215), (7,66812014837), (11,52598898561), (13,48080747586), (17,41560070959), (19,39102650151), (23,35190932630), (29,30927039491), (31,29790388950), (37,26957523291), (41,25427131751), (43,24744686120), (47,23513660345), (53,21935812008), (59,20608512902), (61,20208927942), (67,19125125664), (71,18479440515), (73,18177197221)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 496 516 268374734606 weights = [498, 500, 504, 506, 510] := by decide +kernel
theorem family (q : Nat) (lo : 496≤q) (hi : q<516) :
    sumDiv q (wList anchor) 0 ≤ 268374734606 ∨ Ankeny.Checker.checkGen q 77=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=268374734606) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q498.fallback
    · exact Q500.fallback
    · exact Q504.fallback
    · exact Q506.fallback
    · exact Q510.fallback
def rowData : List FM06.LowerRows.Row := [⟨496,497,9169,9172⟩, ⟨497,498,9172,9175⟩, ⟨498,499,9175,9178⟩, ⟨499,500,9178,9180⟩, ⟨500,501,9180,9183⟩, ⟨501,502,9183,9186⟩, ⟨502,503,9186,9189⟩, ⟨503,504,9189,9192⟩, ⟨504,505,9192,9195⟩, ⟨505,506,9195,9198⟩, ⟨506,507,9198,9201⟩, ⟨507,508,9201,9204⟩, ⟨508,509,9204,9207⟩, ⟨509,510,9207,9210⟩, ⟨510,511,9210,9213⟩, ⟨511,512,9213,9216⟩, ⟨512,513,9216,9218⟩, ⟨513,514,9218,9221⟩, ⟨514,515,9221,9224⟩, ⟨515,516,9224,9227⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 496 516) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Mid.N77
namespace FM06.Chunk0MidSum_78
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_19 : terms 78 entries 0 19 = (334326971038344959/158412800000000000 : Rat) := by
  decide +kernel
theorem s_19_20 : terms 78 entries 19 20 = (70735998123422165620379/145126735104000000000000 : Rat) := by
  decide +kernel
theorem s_0_39 : terms 78 entries 0 39 = (89731474290160185590977637/34540162954752000000000000 : Rat) := by
  rw [terms_split 78 entries 0 19 20, s_0_19, s_19_20]
  decide +kernel
theorem s_39_20 : terms 78 entries 39 20 = (365531237156413631/2380825720000000000 : Rat) := by
  decide +kernel
theorem s_59_20 : terms 78 entries 59 20 = (1712581064940561731731/33274471233536000000000 : Rat) := by
  decide +kernel
theorem s_39_40 : terms 78 entries 39 40 = (12011993848162271058748017493/58595204831510824960000000000 : Rat) := by
  rw [terms_split 78 entries 39 20 20, s_39_20, s_59_20]
  decide +kernel
theorem s_0_79 : terms 78 entries 0 79 = (79139653191858075815388032784909446683289/28235043572090619449869791744000000000000 : Rat) := by
  rw [terms_split 78 entries 0 39 40, s_0_39, s_39_40]
  decide +kernel
theorem cesaro : cesLo 78 = (79139653191858075815388032784909446683289/28235043572090619449869791744000000000000 : Rat) := by
  rw [ces_terms_cap 78 700 (by decide), primes_eq, entries_eq]
  exact s_0_79
end FM06.Chunk0MidSum_78
namespace FM06.Lower.C0.Chunk0Mid.N78
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨78, (2315193/262144 : Rat), (9260773/1048576 : Rat), (11152738131027/2560000000000 : Rat), (697154437939/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (79139653191858075815388032784909446683289/28235043572090619449869791744000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1005821541889/160000000000 : Rat)
theorem core_eq : coreData 78 = base := by
  unfold coreData; simp only [show 78<NP by decide,ite_true,FM06.Chunk0MidSum_78.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((271313435936+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,199770267159), (3,125081301949), (5,79900912569), (7,67152576386), (11,52886850203), (13,48351721594), (17,41806223706), (19,39339323965), (23,35412330578), (29,31131468426), (31,29990221339), (37,27145748228), (41,25608974290), (43,24923656636), (47,23687400040), (53,22102739441), (59,20769612112), (61,20368247733), (67,19279580268), (71,18630953933), (73,18327324069)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 516 537 271313435936 weights = [516, 518, 520, 522, 525, 528, 530, 532, 534] := by decide +kernel
theorem family (q : Nat) (lo : 516≤q) (hi : q<537) :
    sumDiv q (wList anchor) 0 ≤ 271313435936 ∨ Ankeny.Checker.checkGen q 78=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=271313435936) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q516.fallback
    · exact Q518.fallback
    · exact Q520.fallback
    · exact Q522.fallback
    · exact Q525.fallback
    · exact Q528.fallback
    · exact Q530.fallback
    · exact Q532.fallback
    · exact Q534.fallback
def rowData : List FM06.LowerRows.Row := [⟨516,517,9227,9230⟩, ⟨517,518,9230,9233⟩, ⟨518,519,9233,9236⟩, ⟨519,520,9236,9238⟩, ⟨520,521,9238,9241⟩, ⟨521,522,9241,9244⟩, ⟨522,523,9244,9247⟩, ⟨523,524,9247,9250⟩, ⟨524,525,9250,9253⟩, ⟨525,526,9253,9255⟩, ⟨526,527,9255,9258⟩, ⟨527,528,9258,9261⟩, ⟨528,529,9261,9264⟩, ⟨529,530,9264,9267⟩, ⟨530,531,9267,9269⟩, ⟨531,532,9269,9272⟩, ⟨532,533,9272,9275⟩, ⟨533,534,9275,9278⟩, ⟨534,535,9278,9280⟩, ⟨535,536,9280,9283⟩, ⟨536,537,9283,9286⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 516 537) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Mid.N78
