import FamilyRows
import Chunk0After4098Lift02
namespace FM06.Chunk0After4098Sum_144
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_18 : terms 144 entries 0 18 = (8388427484072565421/3801907200000000000 : Rat) := by
  decide +kernel
theorem s_18_18 : terms 144 entries 18 18 = (213931420542909902087/402291712000000000000 : Rat) := by
  decide +kernel
theorem s_0_36 : terms 144 entries 0 36 = (20448936824334580767294683/7468143341568000000000000 : Rat) := by
  rw [terms_split 144 entries 0 18 18, s_0_18, s_18_18]
  decide +kernel
theorem s_36_18 : terms 144 entries 36 18 = (13628162677481018854181/41632949944320000000000 : Rat) := by
  decide +kernel
theorem s_54_18 : terms 144 entries 54 18 = (314800116435672664307/2103760035840000000000 : Rat) := by
  decide +kernel
theorem s_36_36 : terms 144 entries 36 36 = (113325850403763255077890077027/237591515481194577920000000000 : Rat) := by
  rw [terms_split 144 entries 36 18 18, s_36_18, s_54_18]
  decide +kernel
theorem s_0_72 : terms 144 entries 0 72 = (9948429801188014845964000953119190181019/3094251350366095282177511424000000000000 : Rat) := by
  rw [terms_split 144 entries 0 36 36, s_0_36, s_36_36]
  decide +kernel
theorem s_72_18 : terms 144 entries 72 18 = (6388008788391235863287/62817478410240000000000 : Rat) := by
  decide +kernel
theorem s_90_18 : terms 144 entries 90 18 = (2816349886784992902379/53070759690240000000000 : Rat) := by
  decide +kernel
theorem s_72_36 : terms 144 entries 72 36 = (262416828163986522543259905773/1695643768848005406720000000000 : Rat) := by
  rw [terms_split 144 entries 72 18 18, s_72_18, s_90_18]
  decide +kernel
theorem s_108_18 : terms 144 entries 108 18 = (25314762977997819107/1040540160000000000000 : Rat) := by
  decide +kernel
theorem s_126_19 : terms 144 entries 126 19 = (1781807777751380077523/155722575544320000000000 : Rat) := by
  decide +kernel
theorem s_108_37 : terms 144 entries 108 37 = (94337933599910253678330212321/2637298074096660480000000000000 : Rat) := by
  rw [terms_split 144 entries 108 18 19, s_108_18, s_126_19]
  decide +kernel
theorem s_72_73 : terms 144 entries 72 73 = (6933877968767257921518402805609765281058809499/36392562222793356107504068253061120000000000000 : Rat) := by
  rw [terms_split 144 entries 72 36 37, s_72_36, s_108_37]
  decide +kernel
theorem s_0_145 : terms 144 entries 0 145 = (15604818189573501506195859223902204871269561420506359715253736947167281/4582020459031595387483373388574474701991609795370683258880000000000000 : Rat) := by
  rw [terms_split 144 entries 0 72 73, s_0_72, s_72_73]
  decide +kernel
theorem cesaro : cesLo 144 = (15604818189573501506195859223902204871269561420506359715253736947167281/4582020459031595387483373388574474701991609795370683258880000000000000 : Rat) := by
  rw [ces_terms_cap 144 700 (by decide), primes_eq, entries_eq]
  exact s_0_145
end FM06.Chunk0After4098Sum_144
namespace FM06.Lower.C0.Chunk0After4098.N144
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨144, (12/1 : Rat), (12582913/1048576 : Rat), (25445432988813/5120000000000 : Rat), (795278085721/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (15604818189573501506195859223902204871269561420506359715253736947167281/4582020459031595387483373388574474701991609795370683258880000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (68123371363/8000000000 : Rat)
theorem core_eq : coreData 144 = base := by
  unfold coreData; simp only [show 144<NP by decide,ite_true,FM06.Chunk0After4098Sum_144.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((450929853425+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,249617104696), (3,159896889953), (5,100973975795), (7,85666500766), (11,68514280915), (13,63053191686), (17,55160083538), (19,52180796835), (23,47431354281), (29,42241749334), (31,40855462668), (37,37394138818), (41,35519681688), (43,34682691578), (47,33170811240), (53,31228499232), (59,29590389251), (61,29096220461), (67,27754039982), (71,26952608748), (73,26577022152), (79,25534895575), (83,24903346270), (89,24036256974), (97,23005726002), (101,22535103436), (103,22313053327), (107,21880181258), (109,21674518838), (113,21278080140), (127,20034512375), (131,19715257343), (137,19263383203), (139,19120153886)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 4846 4990 450929853425 weights = [4860, 4872, 4884, 4890, 4896, 4902, 4914, 4920, 4940, 4950, 4956, 4968, 4970, 4980] := by decide +kernel
theorem family (q : Nat) (lo : 4846≤q) (hi : q<4990) :
    sumDiv q (wList anchor) 0 ≤ 450929853425 ∨ Ankeny.Checker.checkGen q 144=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=450929853425) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q4860.fallback
    · exact Q4872.fallback
    · exact Q4884.fallback
    · exact Q4890.fallback
    · exact Q4896.fallback
    · exact Q4902.fallback
    · exact Q4914.fallback
    · exact Q4920.fallback
    · exact Q4940.fallback
    · exact Q4950.fallback
    · exact Q4956.fallback
    · exact Q4968.fallback
    · exact Q4970.fallback
    · exact Q4980.fallback
def rowData : List FM06.LowerRows.Row := [⟨4846,4850,12536,12537⟩, ⟨4850,4854,12537,12538⟩, ⟨4854,4858,12538,12540⟩, ⟨4858,4862,12540,12541⟩, ⟨4862,4866,12541,12542⟩, ⟨4866,4870,12542,12543⟩, ⟨4870,4874,12543,12544⟩, ⟨4874,4878,12544,12546⟩, ⟨4878,4882,12546,12547⟩, ⟨4882,4886,12547,12548⟩, ⟨4886,4890,12548,12549⟩, ⟨4890,4894,12549,12550⟩, ⟨4894,4898,12550,12552⟩, ⟨4898,4902,12552,12553⟩, ⟨4902,4906,12553,12554⟩, ⟨4906,4910,12554,12555⟩, ⟨4910,4914,12555,12556⟩, ⟨4914,4918,12556,12558⟩, ⟨4918,4922,12558,12559⟩, ⟨4922,4926,12559,12560⟩, ⟨4926,4930,12560,12561⟩, ⟨4930,4934,12561,12562⟩, ⟨4934,4938,12562,12564⟩, ⟨4938,4942,12564,12565⟩, ⟨4942,4946,12565,12566⟩, ⟨4946,4950,12566,12567⟩, ⟨4950,4954,12567,12568⟩, ⟨4954,4958,12568,12570⟩, ⟨4958,4962,12570,12571⟩, ⟨4962,4966,12571,12572⟩, ⟨4966,4970,12572,12573⟩, ⟨4970,4974,12573,12574⟩, ⟨4974,4978,12574,12576⟩, ⟨4978,4982,12576,12577⟩, ⟨4982,4986,12577,12578⟩, ⟨4986,4990,12578,12579⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 4846 4990) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After4098.N144
namespace FM06.Chunk0After4098Sum_145
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_18 : terms 145 entries 0 18 = (2534901776406197267/1148492800000000000 : Rat) := by
  decide +kernel
theorem s_18_18 : terms 145 entries 18 18 = (80341912828491659977/150859392000000000000 : Rat) := by
  decide +kernel
theorem s_0_36 : terms 145 entries 0 36 = (319696827310148956812577/116689739712000000000000 : Rat) := by
  rw [terms_split 145 entries 0 18 18, s_0_18, s_18_18]
  decide +kernel
theorem s_36_18 : terms 145 entries 36 18 = (41293993118794781643399/125766202956800000000000 : Rat) := by
  decide +kernel
theorem s_54_19 : terms 145 entries 54 19 = (1912477340183512978059/12710216883200000000000 : Rat) := by
  decide +kernel
theorem s_36_37 : terms 145 entries 36 37 = (103095450138611366680463684127/215317310904832586240000000000 : Rat) := by
  rw [terms_split 145 entries 36 18 19, s_36_18, s_54_19]
  decide +kernel
theorem s_0_73 : terms 145 entries 0 73 = (2682899105132135387261620339853714017/833580643956383427310752000000000000 : Rat) := by
  rw [terms_split 145 entries 0 36 37, s_0_36, s_36_37]
  decide +kernel
theorem s_73_18 : terms 145 entries 73 18 = (5840023737734668583879/56928339809280000000000 : Rat) := by
  decide +kernel
theorem s_91_18 : terms 145 entries 91 18 = (864973960770727033851/16031791989760000000000 : Rat) := by
  decide +kernel
theorem s_73_36 : terms 145 entries 73 36 = (481100408619200200981101334567/3073354331037009799680000000000 : Rat) := by
  rw [terms_split 145 entries 73 18 18, s_73_18, s_91_18]
  decide +kernel
theorem s_109_18 : terms 145 entries 109 18 = (31397036233729662747/1257319360000000000000 : Rat) := by
  decide +kernel
theorem s_127_19 : terms 145 entries 127 19 = (2919558883875427134879/235205973478400000000000 : Rat) := by
  decide +kernel
theorem s_109_37 : terms 145 entries 109 37 = (29783373865968613266538136979/796683793216699520000000000000 : Rat) := by
  rw [terms_split 145 entries 109 18 19, s_109_18, s_127_19]
  decide +kernel
theorem s_73_73 : terms 145 entries 73 73 = (6395740295268287502113736059859248839556862853/32980759514406478972425561854336640000000000000 : Rat) := by
  rw [terms_split 145 entries 73 36 37, s_73_36, s_109_37]
  decide +kernel
theorem s_0_146 : terms 145 entries 0 146 = (977243911475904494262909656282095161688260500589721463043539305010191/286376278689474711717710836785904668874475612210667703680000000000000 : Rat) := by
  rw [terms_split 145 entries 0 73 73, s_0_73, s_73_73]
  decide +kernel
theorem cesaro : cesLo 145 = (977243911475904494262909656282095161688260500589721463043539305010191/286376278689474711717710836785904668874475612210667703680000000000000 : Rat) := by
  rw [ces_terms_cap 145 700 (by decide), primes_eq, entries_eq]
  exact s_0_146
end FM06.Chunk0After4098Sum_145
namespace FM06.Lower.C0.Chunk0After4098.N145
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨145, (12626527/1048576 : Rat), (394579/32768 : Rat), (6370022586957/1280000000000 : Rat), (796361128191/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (977243911475904494262909656282095161688260500589721463043539305010191/286376278689474711717710836785904668874475612210667703680000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (85452050883/10000000000 : Rat)
theorem core_eq : coreData 145 = base := by
  unfold coreData; simp only [show 145<NP by decide,ite_true,FM06.Chunk0After4098Sum_145.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((453435901212+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,250249256895), (3,160333461306), (5,101240120188), (7,85899638454), (11,68710405241), (13,63237508066), (17,55327288298), (19,52341522372), (23,47581719426), (29,42380725819), (31,40991381835), (37,37522385269), (41,35643746147), (43,34804881136), (47,33289601279), (53,31342894101), (59,29701048654), (61,29205747037), (67,27860474863), (71,27057185768), (73,26680725300), (79,25636162148), (83,25003127290), (89,24133986400), (97,23100997259), (101,22629244027), (103,22406659375), (107,21972740004), (109,21766578819), (113,21369175228), (127,20122550846), (131,19802503380), (137,19349502209), (139,19205914518)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 4990 5142 453435901212 weights = [4992, 4998, 5010, 5016, 5040, 5060, 5070, 5082, 5100, 5106, 5110, 5124, 5130] := by decide +kernel
theorem family (q : Nat) (lo : 4990≤q) (hi : q<5142) :
    sumDiv q (wList anchor) 0 ≤ 453435901212 ∨ Ankeny.Checker.checkGen q 145=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=453435901212) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q4992.fallback
    · exact Q4998.fallback
    · exact Q5010.fallback
    · exact Q5016.fallback
    · exact Q5040.fallback
    · exact Q5060.fallback
    · exact Q5070.fallback
    · exact Q5082.fallback
    · exact Q5100.fallback
    · exact Q5106.fallback
    · exact Q5110.fallback
    · exact Q5124.fallback
    · exact Q5130.fallback
def rowData : List FM06.LowerRows.Row := [⟨4990,4994,12579,12580⟩, ⟨4994,4998,12580,12582⟩, ⟨4998,5002,12582,12583⟩, ⟨5002,5006,12583,12584⟩, ⟨5006,5010,12584,12585⟩, ⟨5010,5014,12585,12586⟩, ⟨5014,5018,12586,12587⟩, ⟨5018,5022,12587,12589⟩, ⟨5022,5026,12589,12590⟩, ⟨5026,5030,12590,12591⟩, ⟨5030,5034,12591,12592⟩, ⟨5034,5038,12592,12593⟩, ⟨5038,5042,12593,12594⟩, ⟨5042,5046,12594,12596⟩, ⟨5046,5050,12596,12597⟩, ⟨5050,5054,12597,12598⟩, ⟨5054,5058,12598,12599⟩, ⟨5058,5062,12599,12600⟩, ⟨5062,5066,12600,12601⟩, ⟨5066,5070,12601,12603⟩, ⟨5070,5074,12603,12604⟩, ⟨5074,5078,12604,12605⟩, ⟨5078,5082,12605,12606⟩, ⟨5082,5086,12606,12607⟩, ⟨5086,5090,12607,12608⟩, ⟨5090,5094,12608,12610⟩, ⟨5094,5098,12610,12611⟩, ⟨5098,5102,12611,12612⟩, ⟨5102,5106,12612,12613⟩, ⟨5106,5110,12613,12614⟩, ⟨5110,5114,12614,12615⟩, ⟨5114,5118,12615,12617⟩, ⟨5118,5122,12617,12618⟩, ⟨5122,5127,12618,12619⟩, ⟨5127,5132,12619,12621⟩, ⟨5132,5137,12621,12622⟩, ⟨5137,5142,12622,12623⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 4990 5142) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After4098.N145
namespace FM06.Chunk0After4098Sum_146
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_18 : terms 146 entries 0 18 = (25532753075906249077/11564134400000000000 : Rat) := by
  decide +kernel
theorem s_18_18 : terms 146 entries 18 18 = (1468357251368180835079/2753183904000000000000 : Rat) := by
  decide +kernel
theorem s_0_36 : terms 146 entries 0 36 = (186807888260761562996937173/68146807991808000000000000 : Rat) := by
  rw [terms_split 146 entries 0 18 18, s_0_18, s_18_18]
  decide +kernel
theorem s_36_18 : terms 146 entries 36 18 = (8340699641029301344851/25326711216128000000000 : Rat) := by
  decide +kernel
theorem s_54_19 : terms 146 entries 54 19 = (484038495438247492569/3199468387840000000000 : Rat) := by
  decide +kernel
theorem s_36_37 : terms 146 entries 36 37 = (1041976349138358037908262989297/2168022578765900523520000000000 : Rat) := by
  rw [terms_split 146 entries 36 18 19, s_36_18, s_54_19]
  decide +kernel
theorem s_0_73 : terms 146 entries 0 73 = (90969583582597935241285807887285167434589/28235043572090619449869791744000000000000 : Rat) := by
  rw [terms_split 146 entries 0 36 37, s_0_36, s_36_37]
  decide +kernel
theorem s_73_18 : terms 146 entries 73 18 = (812443776153044505589/7852184801280000000000 : Rat) := by
  decide +kernel
theorem s_91_19 : terms 146 entries 91 19 = (1156596624988223742605757/17595168118968320000000000 : Rat) := by
  decide +kernel
theorem s_73_37 : terms 146 entries 73 37 = (7818150440311482388889971360493/46206292701108147333120000000000 : Rat) := by
  rw [terms_split 146 entries 73 18 19, s_73_18, s_91_19]
  decide +kernel
theorem s_110_18 : terms 146 entries 110 18 = (290035162521421103043/14750531840000000000000 : Rat) := by
  decide +kernel
theorem s_128_19 : terms 146 entries 128 19 = (31352705881047083793/3729576120320000000000 : Rat) := by
  decide +kernel
theorem s_110_37 : terms 146 entries 110 37 = (2065733763058597292925783063/73594326991229440000000000000 : Rat) := by
  rw [terms_split 146 entries 110 18 19, s_110_18, s_128_19]
  decide +kernel
theorem s_73_74 : terms 146 entries 73 74 = (897395947759731900665878026667083414542574953/4549070277849169513438008531632640000000000000 : Rat) := by
  rw [terms_split 146 entries 73 37 37, s_73_37, s_110_37]
  decide +kernel
theorem s_0_147 : terms 146 entries 0 147 = (1958320145504805339458644757625859630796842361458383381443051588060957/572752557378949423435421673571809337748951224421335407360000000000000 : Rat) := by
  rw [terms_split 146 entries 0 73 74, s_0_73, s_73_74]
  decide +kernel
theorem cesaro : cesLo 146 = (1958320145504805339458644757625859630796842361458383381443051588060957/572752557378949423435421673571809337748951224421335407360000000000000 : Rat) := by
  rw [ces_terms_cap 146 700 (by decide), primes_eq, entries_eq]
  exact s_0_147
end FM06.Chunk0After4098Sum_146
namespace FM06.Lower.C0.Chunk0After4098.N146
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨146, (1583749/131072 : Rat), (12669993/1048576 : Rat), (25514747706843/5120000000000 : Rat), (797444170661/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1958320145504805339458644757625859630796842361458383381443051588060957/572752557378949423435421673571809337748951224421335407360000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1371889896749/160000000000 : Rat)
theorem core_eq : coreData 146 = base := by
  unfold coreData; simp only [show 146<NP by decide,ite_true,FM06.Chunk0After4098Sum_146.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((455980956569+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,250880870168), (3,160769956897), (5,101506092403), (7,86132675544), (11,68906506468), (13,63421825220), (17,55494527476), (19,52502294714), (23,47732150664), (29,42519788822), (31,41127392824), (37,37650736538), (41,35767922264), (43,34927185371), (47,33408511369), (53,31457415751), (59,29811840390), (61,29315407578), (67,27967048123), (71,27161903742), (73,26784570600), (79,25737574144), (83,25103055688), (89,24231865846), (97,23196421613), (101,22723539090), (103,22500420555), (107,22065455120), (109,21858795764), (113,21460428409), (127,20210750857), (131,19889911822), (137,19435784836), (139,19291839156)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 5142 5292 455980956569 weights = [5148, 5160, 5166, 5180, 5190, 5202, 5208, 5214, 5220, 5226, 5236, 5244, 5250, 5280] := by decide +kernel
theorem family (q : Nat) (lo : 5142≤q) (hi : q<5292) :
    sumDiv q (wList anchor) 0 ≤ 455980956569 ∨ Ankeny.Checker.checkGen q 146=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=455980956569) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q5148.fallback
    · exact Q5160.fallback
    · exact Q5166.fallback
    · exact Q5180.fallback
    · exact Q5190.fallback
    · exact Q5202.fallback
    · exact Q5208.fallback
    · exact Q5214.fallback
    · exact Q5220.fallback
    · exact Q5226.fallback
    · exact Q5236.fallback
    · exact Q5244.fallback
    · exact Q5250.fallback
    · exact Q5280.fallback
def rowData : List FM06.LowerRows.Row := [⟨5142,5147,12623,12625⟩, ⟨5147,5152,12625,12626⟩, ⟨5152,5157,12626,12628⟩, ⟨5157,5162,12628,12629⟩, ⟨5162,5167,12629,12631⟩, ⟨5167,5172,12631,12632⟩, ⟨5172,5177,12632,12634⟩, ⟨5177,5182,12634,12635⟩, ⟨5182,5187,12635,12636⟩, ⟨5187,5192,12636,12638⟩, ⟨5192,5197,12638,12639⟩, ⟨5197,5202,12639,12641⟩, ⟨5202,5207,12641,12642⟩, ⟨5207,5212,12642,12643⟩, ⟨5212,5217,12643,12645⟩, ⟨5217,5222,12645,12646⟩, ⟨5222,5227,12646,12648⟩, ⟨5227,5232,12648,12649⟩, ⟨5232,5237,12649,12651⟩, ⟨5237,5242,12651,12652⟩, ⟨5242,5247,12652,12653⟩, ⟨5247,5252,12653,12655⟩, ⟨5252,5257,12655,12656⟩, ⟨5257,5262,12656,12658⟩, ⟨5262,5267,12658,12659⟩, ⟨5267,5272,12659,12660⟩, ⟨5272,5277,12660,12662⟩, ⟨5277,5282,12662,12663⟩, ⟨5282,5287,12663,12665⟩, ⟨5287,5292,12665,12666⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 5142 5292) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After4098.N146
