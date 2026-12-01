import FamilyRows
import Chunk0After24580Lift00
namespace FM06.Chunk0After24580Sum_204
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_25 : terms 204 entries 0 25 = (173146752064616873993/69226393600000000000 : Rat) := by
  decide +kernel
theorem s_25_26 : terms 204 entries 25 26 = (362299140708147786173599/586192119324000000000000 : Rat) := by
  decide +kernel
theorem s_0_51 : terms 204 entries 0 51 = (1329600046874253774481835405917/426260151024594432000000000000 : Rat) := by
  rw [terms_split 204 entries 0 25 26, s_0_25, s_25_26]
  decide +kernel
theorem s_51_25 : terms 204 entries 51 25 = (12834053808307884426216899/46123536279101440000000000 : Rat) := by
  decide +kernel
theorem s_76_26 : terms 204 entries 76 26 = (5370222113242238716137503/35829411684065280000000000 : Rat) := by
  decide +kernel
theorem s_51_51 : terms 204 entries 51 51 = (254024813282783137290591082660460593/593326046095489847988541440000000000 : Rat) := by
  rw [terms_split 204 entries 51 25 26, s_51_25, s_76_26]
  decide +kernel
theorem s_0_102 : terms 204 entries 0 102 = (1717920867750828162097503750681804203523159219612427/484281652143629327736456631160389780992000000000000 : Rat) := by
  rw [terms_split 204 entries 0 51 51, s_0_51, s_51_51]
  decide +kernel
theorem s_102_25 : terms 204 entries 102 25 = (12319285995219167360812841/129968321838080000000000000 : Rat) := by
  decide +kernel
theorem s_127_26 : terms 204 entries 127 26 = (350025950895299788679120081/4963436488493178880000000000 : Rat) := by
  decide +kernel
theorem s_102_51 : terms 204 entries 102 51 = (38286376615095835879255185206884621761/231606700568471080560167680000000000000 : Rat) := by
  rw [terms_split 204 entries 102 25 26, s_102_25, s_127_26]
  decide +kernel
theorem s_153_26 : terms 204 entries 153 26 = (663549151461099131957/25146022873088000000000 : Rat) := by
  decide +kernel
theorem s_179_26 : terms 204 entries 179 26 = (188826046250561650120797253/16301233125744373760000000000 : Rat) := by
  decide +kernel
theorem s_153_52 : terms 204 entries 153 52 = (447061508685909803845598078250136899/11773643756879245640943431680000000000 : Rat) := by
  rw [terms_split 204 entries 153 26 26, s_153_26, s_179_26]
  decide +kernel
theorem s_102_103 : terms 204 entries 102 103 = (3184240578962299392656246261915103280547920837195940054626431/15664377207027690544530733028551194260530845217280000000000000 : Rat) := by
  rw [terms_split 204 entries 102 51 52, s_102_51, s_153_52]
  decide +kernel
theorem s_0_205 : terms 204 entries 0 205 = (15715713030191663266736465669273597498688467117717961517159915710861250566111269815758486832241/4190143829550284105840917684964780102493318162378392636596527591959864517275539680000000000000 : Rat) := by
  rw [terms_split 204 entries 0 102 103, s_0_102, s_102_103]
  decide +kernel
theorem cesaro : cesLo 204 = (15715713030191663266736465669273597498688467117717961517159915710861250566111269815758486832241/4190143829550284105840917684964780102493318162378392636596527591959864517275539680000000000000 : Rat) := by
  rw [ces_terms_cap 204 700 (by decide), primes_eq, entries_eq]
  exact s_0_205
end FM06.Chunk0After24580Sum_204
namespace FM06.Lower.C0.Chunk0After24580.N204
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨204, (3744165/262144 : Rat), (14976661/1048576 : Rat), (3403352655273/640000000000 : Rat), (850946468679/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (15715713030191663266736465669273597498688467117717961517159915710861250566111269815758486832241/4190143829550284105840917684964780102493318162378392636596527591959864517275539680000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1620123230873/160000000000 : Rat)
theorem core_eq : coreData 204 = base := by
  unfold coreData; simp only [show 204<NP by decide,ite_true,FM06.Chunk0After24580Sum_204.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((598487738105+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,284076780217), (3,183629578410), (5,115467129577), (7,98354774314), (11,79182777201), (13,73078626797), (17,64255062100), (19,60923995942), (23,55612838996), (29,49806941471), (31,48255481909), (37,44380112044), (41,42280349685), (43,41342419387), (47,39647671727), (53,37469261460), (59,35630745664), (61,35075880340), (67,33568106155), (71,32667282824), (73,32244966570), (79,31072647443), (83,30361784449), (89,29385243251), (97,28223705791), (101,27692885197), (103,27442361494), (107,26953783812), (109,26721586738), (113,26273844132), (127,24867947721), (131,24506652258), (137,23995008448), (139,23832774003), (149,23061852323), (151,22915808007), (157,22498588810), (163,22099970955), (167,21849663373), (173,21483247885), (179,21138477097), (181,21028179912), (191,20493420495), (193,20392875391), (197,20194682240), (199,20096982376)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 24580 24836 598487738105 weights = [24600, 24660, 24684, 24720, 24738, 24750, 24780] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 24580≤q) (hi : q<24836) : sumDiv q (wList anchor) 0 ≤ 598487738105 ∨ Ankeny.Checker.checkGen q 204=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=598487738105) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q24600.fallback
    · exact Q24660.fallback
    · exact Q24684.fallback
    · exact Q24720.fallback
    · exact Q24738.fallback
    · exact Q24750.fallback
    · exact Q24780.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 24836 24964 598487738105 weights = [24840, 24864, 24882, 24900, 24948, 24960] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 24836≤q) (hi : q<24964) : sumDiv q (wList anchor) 0 ≤ 598487738105 ∨ Ankeny.Checker.checkGen q 204=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=598487738105) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q24840.fallback
    · exact Q24864.fallback
    · exact Q24882.fallback
    · exact Q24900.fallback
    · exact Q24948.fallback
    · exact Q24960.fallback
theorem family (q : Nat) (lo : 24580≤q) (hi : q<24964) : sumDiv q (wList anchor) 0 ≤ 598487738105 ∨ Ankeny.Checker.checkGen q 204=true := by
  by_cases bound0 : q < 24836
  · exact familyPart0 q (by omega) bound0
  · exact familyPart1 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨24580,24604,14935,14936⟩, ⟨24604,24628,14936,14938⟩, ⟨24628,24652,14938,14939⟩, ⟨24652,24676,14939,14941⟩, ⟨24676,24700,14941,14942⟩, ⟨24700,24724,14942,14943⟩, ⟨24724,24748,14943,14945⟩, ⟨24748,24772,14945,14946⟩, ⟨24772,24796,14946,14948⟩, ⟨24796,24820,14948,14949⟩, ⟨24820,24844,14949,14951⟩, ⟨24844,24868,14951,14952⟩, ⟨24868,24892,14952,14953⟩, ⟨24892,24916,14953,14955⟩, ⟨24916,24940,14955,14956⟩, ⟨24940,24964,14956,14958⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 24580 24964) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After24580.N204
namespace FM06.Chunk0After24580Sum_205
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_25 : terms 205 entries 0 25 = (1733529543560162143/692939975000000000 : Rat) := by
  decide +kernel
theorem s_25_26 : terms 205 entries 25 26 = (682689397711346581883899/1103420459904000000000000 : Rat) := by
  decide +kernel
theorem s_0_51 : terms 205 entries 0 51 = (332526096222326253796353259963/106565037756148608000000000000 : Rat) := by
  rw [terms_split 205 entries 0 25 26, s_0_25, s_25_26]
  decide +kernel
theorem s_51_26 : terms 205 entries 51 26 = (19388021028996615303068427/69524448067763200000000000 : Rat) := by
  decide +kernel
theorem s_77_26 : terms 205 entries 77 26 = (8125252591911016305883097/54007569082598400000000000 : Rat) := by
  decide +kernel
theorem s_51_52 : terms 205 entries 51 52 = (767913294094026775976612073155108441/1788703521317285571141926400000000000 : Rat) := by
  rw [terms_split 205 entries 51 26 26, s_51_26, s_77_26]
  decide +kernel
theorem s_0_103 : terms 205 entries 0 103 = (429765820897703197783666157051870905602948029686873/121070413035907331934114157790097445248000000000000 : Rat) := by
  rw [terms_split 205 entries 0 51 52, s_0_51, s_51_52]
  decide +kernel
theorem s_103_25 : terms 205 entries 103 25 = (546583924707990169049700867/4976066557432960000000000000 : Rat) := by
  decide +kernel
theorem s_128_26 : terms 205 entries 128 26 = (3342172033762523763765969/58910634561203200000000000 : Rat) := by
  decide +kernel
theorem s_103_51 : terms 205 entries 103 51 = (23261469289202557890481913599900729107/139645216519225210337748160000000000000 : Rat) := by
  rw [terms_split 205 entries 103 25 26, s_103_25, s_128_26]
  decide +kernel
theorem s_154_26 : terms 205 entries 154 26 = (2077013937710524711584519/67848037450585600000000000 : Rat) := by
  decide +kernel
theorem s_180_26 : terms 205 entries 180 26 = (237779512077926037123141/27454426476976640000000000 : Rat) := by
  decide +kernel
theorem s_154_52 : terms 205 entries 154 52 = (348495139505404135504181038093639053/8873518272647960869093395200000000000 : Rat) := by
  rw [terms_split 205 entries 154 26 26, s_154_26, s_180_26]
  decide +kernel
theorem s_103_103 : terms 205 entries 103 103 = (972091280482119006815933791978482017546076513521697372000711/4722349010942171414160000398313227681483563631680000000000000 : Rat) := by
  rw [terms_split 205 entries 103 51 52, s_103_51, s_154_52]
  decide +kernel
theorem s_0_206 : terms 205 entries 0 206 = (62945464707129258621870220988358441668904649641392453368928528070875838946910558615184744624839/16760575318201136423363670739859120409973272649513570546386110367839458069102158720000000000000 : Rat) := by
  rw [terms_split 205 entries 0 103 103, s_0_103, s_103_103]
  decide +kernel
theorem cesaro : cesLo 205 = (62945464707129258621870220988358441668904649641392453368928528070875838946910558615184744624839/16760575318201136423363670739859120409973272649513570546386110367839458069102158720000000000000 : Rat) := by
  rw [ces_terms_cap 205 700 (by decide), primes_eq, entries_eq]
  exact s_0_206
end FM06.Chunk0After24580Sum_205
namespace FM06.Lower.C0.Chunk0After24580.N205
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨205, (15013323/1048576 : Rat), (3753331/262144 : Rat), (54502162786989/10240000000000 : Rat), (106463074801/20000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (62945464707129258621870220988358441668904649641392453368928528070875838946910558615184744624839/16760575318201136423363670739859120409973272649513570546386110367839458069102158720000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (324804436753/32000000000 : Rat)
theorem core_eq : coreData 205 = base := by
  unfold coreData; simp only [show 205<NP by decide,ite_true,FM06.Chunk0After24580Sum_205.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((600915926331+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,284588915914), (3,183978914438), (5,115681840561), (7,98542238704), (11,79339847972), (13,73226050574), (17,64388560990), (19,61052242624), (23,55732717398), (29,49917665849), (31,48363759284), (37,44482266552), (41,42379181063), (43,41439763603), (47,39742325373), (53,37560449036), (59,35718997154), (61,35163244447), (67,33653050662), (71,32750777800), (73,32327780533), (79,31153566457), (83,30441550550), (89,29463420309), (97,28299984099), (101,27768292448), (103,27517356406), (107,27027973955), (109,26795393407), (113,26346910059), (127,24938674503), (131,24576774277), (137,24064271187), (139,23901763527), (149,23129538877), (151,22983246770), (157,22565317819), (163,22166019315), (167,21915282981), (173,21548237888), (179,21202872512), (181,21092384663), (191,20556697341), (193,20455977179), (197,20257438305), (199,20159567686)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 24964 25220 600915926331 weights = [24990, 25020, 25050, 25080, 25110, 25116, 25194, 25200] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 24964≤q) (hi : q<25220) : sumDiv q (wList anchor) 0 ≤ 600915926331 ∨ Ankeny.Checker.checkGen q 205=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=600915926331) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q24990.fallback
    · exact Q25020.fallback
    · exact Q25050.fallback
    · exact Q25080.fallback
    · exact Q25110.fallback
    · exact Q25116.fallback
    · exact Q25194.fallback
    · exact Q25200.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 25220 25476 600915926331 weights = [25230, 25284, 25350, 25380, 25410, 25440] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 25220≤q) (hi : q<25476) : sumDiv q (wList anchor) 0 ≤ 600915926331 ∨ Ankeny.Checker.checkGen q 205=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=600915926331) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q25230.fallback
    · exact Q25284.fallback
    · exact Q25350.fallback
    · exact Q25380.fallback
    · exact Q25410.fallback
    · exact Q25440.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 25476 25588 600915926331 weights = [25500, 25530, 25536, 25560, 25578] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 25476≤q) (hi : q<25588) : sumDiv q (wList anchor) 0 ≤ 600915926331 ∨ Ankeny.Checker.checkGen q 205=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=600915926331) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q25500.fallback
    · exact Q25530.fallback
    · exact Q25536.fallback
    · exact Q25560.fallback
    · exact Q25578.fallback
theorem family (q : Nat) (lo : 24964≤q) (hi : q<25588) : sumDiv q (wList anchor) 0 ≤ 600915926331 ∨ Ankeny.Checker.checkGen q 205=true := by
  by_cases bound0 : q < 25220
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 25476
    · exact familyPart1 q (by omega) bound1
    · exact familyPart2 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨24964,24988,14958,14959⟩, ⟨24988,25012,14959,14960⟩, ⟨25012,25036,14960,14962⟩, ⟨25036,25060,14962,14963⟩, ⟨25060,25084,14963,14965⟩, ⟨25084,25108,14965,14966⟩, ⟨25108,25132,14966,14968⟩, ⟨25132,25156,14968,14969⟩, ⟨25156,25180,14969,14970⟩, ⟨25180,25204,14970,14972⟩, ⟨25204,25228,14972,14973⟩, ⟨25228,25252,14973,14975⟩, ⟨25252,25276,14975,14976⟩, ⟨25276,25300,14976,14977⟩, ⟨25300,25324,14977,14979⟩, ⟨25324,25348,14979,14980⟩, ⟨25348,25372,14980,14982⟩, ⟨25372,25396,14982,14983⟩, ⟨25396,25420,14983,14984⟩, ⟨25420,25444,14984,14986⟩, ⟨25444,25468,14986,14987⟩, ⟨25468,25492,14987,14989⟩, ⟨25492,25516,14989,14990⟩, ⟨25516,25540,14990,14991⟩, ⟨25540,25564,14991,14993⟩, ⟨25564,25588,14993,14994⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 24964 25588) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After24580.N205
namespace FM06.Chunk0After24580Sum_206
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_25 : terms 206 entries 0 25 = (8920858170760599770677/3565159270400000000000 : Rat) := by
  decide +kernel
theorem s_25_26 : terms 206 entries 25 26 = (70389891514861674340868287/113652307370112000000000000 : Rat) := by
  decide +kernel
theorem s_0_51 : terms 206 entries 0 51 = (68526097060566821557931230883063/21952397777766613248000000000000 : Rat) := by
  rw [terms_split 206 entries 0 25 26, s_0_25, s_25_26]
  decide +kernel
theorem s_51_26 : terms 206 entries 51 26 = (39049922691062807933623011/139727183433748480000000000 : Rat) := by
  decide +kernel
theorem s_77_26 : terms 206 entries 77 26 = (16390344027917349075119879/108542041278197760000000000 : Rat) := by
  decide +kernel
theorem s_51_52 : terms 206 entries 51 52 = (773752148339704140081450898328835103/1797428904348101598318228480000000000 : Rat) := by
  rw [terms_split 206 entries 51 26 26, s_51_26, s_77_26]
  decide +kernel
theorem s_0_103 : terms 206 entries 0 103 = (88590022312766074824330433106495056917527571971384153/24940505085396910378427516504760073721088000000000000 : Rat) := by
  rw [terms_split 206 entries 0 51 52, s_0_51, s_51_52]
  decide +kernel
theorem s_103_26 : terms 206 entries 103 26 = (54637675716366039907292373/485469908042240000000000000 : Rat) := by
  decide +kernel
theorem s_129_26 : terms 206 entries 129 26 = (6545520194858505957540099/118396007020564480000000000 : Rat) := by
  decide +kernel
theorem s_103_52 : terms 206 entries 103 52 = (1143257893657651177350034760954887629/6811961781425620016475520000000000000 : Rat) := by
  rw [terms_split 206 entries 103 26 26, s_103_26, s_129_26]
  decide +kernel
theorem s_155_26 : terms 206 entries 155 26 = (8530513851109072442146047/272716013947719680000000000 : Rat) := by
  decide +kernel
theorem s_181_26 : terms 206 entries 181 26 = (5122254013925949679284573/551767010171432960000000000 : Rat) := by
  decide +kernel
theorem s_155_52 : terms 206 entries 155 52 = (1446776589985503672496654069998701727/35667214910545950029916866560000000000 : Rat) := by
  rw [terms_split 206 entries 155 26 26, s_155_26, s_181_26]
  decide +kernel
theorem s_103_104 : terms 206 entries 103 104 = (96010717211218271440290651008003208827939492804331332778009/460716976677285016015609794957388066486201329920000000000000 : Rat) := by
  rw [terms_split 206 entries 103 52 52, s_103_52, s_155_52]
  decide +kernel
theorem s_0_207 : terms 206 entries 0 207 = (63027275229546596161698226306309250122918044586956549918729151888331618962555984769741844859589/16760575318201136423363670739859120409973272649513570546386110367839458069102158720000000000000 : Rat) := by
  rw [terms_split 206 entries 0 103 104, s_0_103, s_103_104]
  decide +kernel
theorem cesaro : cesLo 206 = (63027275229546596161698226306309250122918044586956549918729151888331618962555984769741844859589/16760575318201136423363670739859120409973272649513570546386110367839458069102158720000000000000 : Rat) := by
  rw [ces_terms_cap 206 700 (by decide), primes_eq, entries_eq]
  exact s_0_207
end FM06.Chunk0After24580Sum_206
namespace FM06.Lower.C0.Chunk0After24580.N206
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨206, (1881237/131072 : Rat), (15049897/1048576 : Rat), (5455068308961/1024000000000 : Rat), (852462728137/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (63027275229546596161698226306309250122918044586956549918729151888331618962555984769741844859589/16760575318201136423363670739859120409973272649513570546386110367839458069102158720000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1627921136657/160000000000 : Rat)
theorem core_eq : coreData 206 = base := by
  unfold coreData; simp only [show 206<NP by decide,ite_true,FM06.Chunk0After24580Sum_206.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((603330859440+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,285100620099), (3,184328122261), (5,115896403417), (7,98729602410), (11,79496869426), (13,73373440858), (17,64522048686), (19,61180486322), (23,55852605599), (29,50028413564), (31,48472063512), (37,44584456526), (41,42478052441), (43,41537149821), (47,39837024583), (53,37651686635), (59,35807302348), (61,35250663339), (67,33738052881), (71,32834332193), (73,32410654708), (79,31234547851), (83,30521380327), (89,29541662794), (97,28376329874), (101,27843768077), (103,27592420133), (107,27102233733), (109,26869270105), (113,26420046764), (127,25009474347), (131,24646969933), (137,24133608369), (139,23970827749), (149,23197301311), (151,23050761632), (157,22632123559), (163,22232144994), (167,21980980281), (173,21613306109), (179,21267346643), (181,21156668292), (191,20620053816), (193,20519158738), (197,20320274417), (199,20222233178)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 25588 25844 603330859440 weights = [25620, 25650, 25662, 25680, 25704, 25740, 25800, 25806, 25830] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 25588≤q) (hi : q<25844) : sumDiv q (wList anchor) 0 ≤ 603330859440 ∨ Ankeny.Checker.checkGen q 206=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=603330859440) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q25620.fallback
    · exact Q25650.fallback
    · exact Q25662.fallback
    · exact Q25680.fallback
    · exact Q25704.fallback
    · exact Q25740.fallback
    · exact Q25800.fallback
    · exact Q25806.fallback
    · exact Q25830.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 25844 26100 603330859440 weights = [25872, 25950, 26010, 26040, 26070, 26082] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 25844≤q) (hi : q<26100) : sumDiv q (wList anchor) 0 ≤ 603330859440 ∨ Ankeny.Checker.checkGen q 206=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=603330859440) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q25872.fallback
    · exact Q25950.fallback
    · exact Q26010.fallback
    · exact Q26040.fallback
    · exact Q26070.fallback
    · exact Q26082.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 26100 26212 603330859440 weights = [26100, 26130, 26160, 26180, 26190, 26208] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 26100≤q) (hi : q<26212) : sumDiv q (wList anchor) 0 ≤ 603330859440 ∨ Ankeny.Checker.checkGen q 206=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=603330859440) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q26100.fallback
    · exact Q26130.fallback
    · exact Q26160.fallback
    · exact Q26180.fallback
    · exact Q26190.fallback
    · exact Q26208.fallback
theorem family (q : Nat) (lo : 25588≤q) (hi : q<26212) : sumDiv q (wList anchor) 0 ≤ 603330859440 ∨ Ankeny.Checker.checkGen q 206=true := by
  by_cases bound0 : q < 25844
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 26100
    · exact familyPart1 q (by omega) bound1
    · exact familyPart2 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨25588,25612,14994,14996⟩, ⟨25612,25637,14996,14997⟩, ⟨25637,25662,14997,14998⟩, ⟨25662,25687,14998,15000⟩, ⟨25687,25712,15000,15001⟩, ⟨25712,25737,15001,15003⟩, ⟨25737,25762,15003,15004⟩, ⟨25762,25787,15004,15006⟩, ⟨25787,25812,15006,15007⟩, ⟨25812,25837,15007,15008⟩, ⟨25837,25862,15008,15010⟩, ⟨25862,25887,15010,15011⟩, ⟨25887,25912,15011,15013⟩, ⟨25912,25937,15013,15014⟩, ⟨25937,25962,15014,15016⟩, ⟨25962,25987,15016,15017⟩, ⟨25987,26012,15017,15018⟩, ⟨26012,26037,15018,15020⟩, ⟨26037,26062,15020,15021⟩, ⟨26062,26087,15021,15023⟩, ⟨26087,26112,15023,15024⟩, ⟨26112,26137,15024,15025⟩, ⟨26137,26162,15025,15027⟩, ⟨26162,26187,15027,15028⟩, ⟨26187,26212,15028,15030⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 25588 26212) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After24580.N206
