import FamilyRows
import Chunk0After65595Lift00
namespace FM06.Chunk0After65595Sum_246
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_30 : terms 246 entries 0 30 = (838443058005327635127109/308663182464000000000000 : Rat) := by
  decide +kernel
theorem s_30_31 : terms 246 entries 30 31 = (1762668970416656448036593/3172777727006720000000000 : Rat) := by
  decide +kernel
theorem s_0_61 : terms 246 entries 0 61 = (53185425770993136803796353987137/16255066978706180352000000000000 : Rat) := by
  rw [terms_split 246 entries 0 30 31, s_0_30, s_30_31]
  decide +kernel
theorem s_61_31 : terms 246 entries 61 31 = (3532385511018023306154697697/11677432574040261120000000000 : Rat) := by
  decide +kernel
theorem s_92_31 : terms 246 entries 92 31 = (250243593517304917579084303/1535449576792778240000000000 : Rat) := by
  decide +kernel
theorem s_61_62 : terms 246 entries 61 62 = (39758015093108957444721482424288569095717/85414009640988576540584951504640000000000 : Rat) := by
  rw [terms_split 246 entries 61 31 31, s_61_31, s_92_31]
  decide +kernel
theorem s_0_123 : terms 246 entries 0 123 = (1351315017667340474520963311493230266036822859557738959403177/361565220738053318019294955368805807582648334592000000000000 : Rat) := by
  rw [terms_split 246 entries 0 61 62, s_0_61, s_61_62]
  decide +kernel
theorem s_123_31 : terms 246 entries 123 31 = (19115558969115186910963678607/187041264731820160000000000000 : Rat) := by
  decide +kernel
theorem s_154_31 : terms 246 entries 154 31 = (600317890967523317867448847/9824395822844794880000000000 : Rat) := by
  decide +kernel
theorem s_123_62 : terms 246 entries 123 62 = (1429511410324042849716006689294476912683473/8753655773298882589336593770240000000000000 : Rat) := by
  rw [terms_split 246 entries 123 31 31, s_123_31, s_154_31]
  decide +kernel
theorem s_185_31 : terms 246 entries 185 31 = (3335333306832767412670993/128019535616399360000000000 : Rat) := by
  decide +kernel
theorem s_216_31 : terms 246 entries 216 31 = (7193667693679007677148820253/881768639701457003520000000000 : Rat) := by
  decide +kernel
theorem s_185_62 : terms 246 entries 185 62 = (18397114664826471006822871073013942516707/537745864022888193565036448348160000000000 : Rat) := by
  rw [terms_split 246 entries 185 31 31, s_185_31, s_216_31]
  decide +kernel
theorem s_123_124 : terms 246 entries 123 124 = (8650578359027766263039926780563184990652664081739658158334293434917/43796838780580391451005958402596158676290571249787551085000000000000 : Rat) := by
  rw [terms_split 246 entries 123 62 62, s_123_62, s_185_62]
  decide +kernel
theorem s_0_247 : terms 246 entries 0 247 = (12989592296111602141651944465104601063535666914798132438146197387869259902287584563984138552096752439182248319897/3301107709261931028441229622027390607196691880012394894671716058915691262433071733670665680318818560000000000000 : Rat) := by
  rw [terms_split 246 entries 0 123 124, s_0_123, s_123_124]
  decide +kernel
theorem cesaro : cesLo 246 = (12989592296111602141651944465104601063535666914798132438146197387869259902287584563984138552096752439182248319897/3301107709261931028441229622027390607196691880012394894671716058915691262433071733670665680318818560000000000000 : Rat) := by
  rw [ces_terms_cap 246 700 (by decide), primes_eq, entries_eq]
  exact s_0_247
end FM06.Chunk0After65595Sum_246
namespace FM06.Lower.C0.Chunk0After65595.N246
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨246, (16446271/1048576 : Rat), (256973/16384 : Rat), (56373660173799/10240000000000 : Rat), (440473372549/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (12989592296111602141651944465104601063535666914798132438146197387869259902287584563984138552096752439182248319897/3301107709261931028441229622027390607196691880012394894671716058915691262433071733670665680318818560000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1778247431493/160000000000 : Rat)
theorem core_eq : coreData 246 = base := by
  unfold coreData; simp only [show 246<NP by decide,ite_true,FM06.Chunk0After65595Sum_246.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((696414323669+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,304706112310), (3,197718549406), (5,124119308467), (7,105912825999), (11,85520851799), (13,79029639475), (17,69647554818), (19,66105892766), (23,60459295950), (29,54286611682), (31,52637139665), (37,48516585173), (41,46283798809), (43,45286346919), (47,43483933026), (53,41166866533), (59,39210929243), (61,38620585580), (67,37016081387), (71,36057324447), (73,35607792844), (79,34359759147), (83,33602838753), (89,32562828314), (97,31325469426), (101,30759873536), (103,30492886136), (107,29972186772), (109,29724682966), (113,29247376773), (127,27748149158), (131,27362729744), (137,26816812224), (139,26643680218), (149,25820801017), (151,25664877628), (157,25219360251), (163,24793610822), (167,24526211296), (173,24134704413), (179,23766237507), (181,23648341693), (191,23076611564), (193,22969091159), (197,22757124156), (199,22652622170), (211,22055270645), (223,21504784661), (227,21331746687), (229,21246237812), (233,21080650092), (239,20835161742), (241,20756835172)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 65595 65851 696414323669 weights = [65604, 65670, 65688, 65730, 65790] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 65595≤q) (hi : q<65851) : sumDiv q (wList anchor) 0 ≤ 696414323669 ∨ Ankeny.Checker.checkGen q 246=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=696414323669) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q65604.fallback
    · exact Q65670.fallback
    · exact Q65688.fallback
    · exact Q65730.fallback
    · exact Q65790.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 65851 66107 696414323669 weights = [65910, 65940, 66000, 66030, 66066] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 65851≤q) (hi : q<66107) : sumDiv q (wList anchor) 0 ≤ 696414323669 ∨ Ankeny.Checker.checkGen q 246=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=696414323669) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q65910.fallback
    · exact Q65940.fallback
    · exact Q66000.fallback
    · exact Q66030.fallback
    · exact Q66066.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 66107 66363 696414323669 weights = [66120, 66150, 66198, 66234, 66300, 66330, 66360] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 66107≤q) (hi : q<66363) : sumDiv q (wList anchor) 0 ≤ 696414323669 ∨ Ankeny.Checker.checkGen q 246=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=696414323669) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q66120.fallback
    · exact Q66150.fallback
    · exact Q66198.fallback
    · exact Q66234.fallback
    · exact Q66300.fallback
    · exact Q66330.fallback
    · exact Q66360.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 66363 66619 696414323669 weights = [66402, 66570, 66612] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 66363≤q) (hi : q<66619) : sumDiv q (wList anchor) 0 ≤ 696414323669 ∨ Ankeny.Checker.checkGen q 246=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=696414323669) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q66402.fallback
    · exact Q66570.fallback
    · exact Q66612.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 66619 66875 696414323669 weights = [66660, 66690, 66780, 66810, 66822] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 66619≤q) (hi : q<66875) : sumDiv q (wList anchor) 0 ≤ 696414323669 ∨ Ankeny.Checker.checkGen q 246=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=696414323669) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q66660.fallback
    · exact Q66690.fallback
    · exact Q66780.fallback
    · exact Q66810.fallback
    · exact Q66822.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 66875 67074 696414323669 weights = [66930, 66990] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 66875≤q) (hi : q<67074) : sumDiv q (wList anchor) 0 ≤ 696414323669 ∨ Ankeny.Checker.checkGen q 246=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=696414323669) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q66930.fallback
    · exact Q66990.fallback
theorem family (q : Nat) (lo : 65595≤q) (hi : q<67074) : sumDiv q (wList anchor) 0 ≤ 696414323669 ∨ Ankeny.Checker.checkGen q 246=true := by
  by_cases bound0 : q < 65851
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 66107
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 66363
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 66619
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 66875
          · exact familyPart4 q (by omega) bound4
          · exact familyPart5 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨65595,65659,16385,16386⟩, ⟨65659,65723,16386,16388⟩, ⟨65723,65787,16388,16389⟩, ⟨65787,65851,16389,16391⟩, ⟨65851,65915,16391,16392⟩, ⟨65915,65979,16392,16393⟩, ⟨65979,66043,16393,16395⟩, ⟨66043,66107,16395,16396⟩, ⟨66107,66171,16396,16398⟩, ⟨66171,66235,16398,16399⟩, ⟨66235,66299,16399,16401⟩, ⟨66299,66363,16401,16402⟩, ⟨66363,66427,16402,16403⟩, ⟨66427,66491,16403,16405⟩, ⟨66491,66555,16405,16406⟩, ⟨66555,66619,16406,16408⟩, ⟨66619,66684,16408,16409⟩, ⟨66684,66749,16409,16411⟩, ⟨66749,66814,16411,16412⟩, ⟨66814,66879,16412,16413⟩, ⟨66879,66944,16413,16415⟩, ⟨66944,67009,16415,16416⟩, ⟨67009,67074,16416,16418⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 65595 67074) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After65595.N246
namespace FM06.Chunk0After65595Sum_247
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_31 : terms 247 entries 0 31 = (20453358491420971382249/7528370304000000000000 : Rat) := by
  decide +kernel
theorem s_31_31 : terms 247 entries 31 31 = (7251734711967867183557798769/11951060503202562560000000000 : Rat) := by
  decide +kernel
theorem s_0_62 : terms 247 entries 0 62 = (67559162874748952789686496559669031/20326961256872078530176000000000000 : Rat) := by
  rw [terms_split 247 entries 0 31 31, s_0_31, s_31_31]
  decide +kernel
theorem s_62_31 : terms 247 entries 62 31 = (290940737992953450413820307/1153269030702896640000000000 : Rat) := by
  decide +kernel
theorem s_93_31 : terms 247 entries 93 31 = (3024359159461236120762917607/18500294900869084160000000000 : Rat) := by
  decide +kernel
theorem s_62_62 : terms 247 entries 62 62 = (2805664602693386872611439991968064020261/6748423952442759985773525156864000000000 : Rat) := by
  rw [terms_split 247 entries 62 31 31, s_62_31, s_93_31]
  decide +kernel
theorem s_0_124 : terms 247 entries 0 124 = (169003467597387191564400447071966528921236274732783836013969/45195652592256664752411869421100725947831041824000000000000 : Rat) := by
  rw [terms_split 247 entries 0 62 62, s_0_62, s_62_62]
  decide +kernel
theorem s_124_31 : terms 247 entries 124 31 = (6092162077601808226250055351/59305766866186880000000000000 : Rat) := by
  decide +kernel
theorem s_155_31 : terms 247 entries 155 31 = (17543526976316312668972809/284548049747029120000000000 : Rat) := by
  decide +kernel
theorem s_124_62 : terms 247 entries 124 62 = (333406870047172990663467786140880310138791/2028286093813155721919454654080000000000000 : Rat) := by
  rw [terms_split 247 entries 124 31 31, s_124_31, s_155_31]
  decide +kernel
theorem s_186_31 : terms 247 entries 186 31 = (1021448063296241484227331/38561982069817856000000000 : Rat) := by
  decide +kernel
theorem s_217_31 : terms 247 entries 217 31 = (9258042623765527938908725777/1062423678079316487168000000000 : Rat) := by
  decide +kernel
theorem s_186_62 : terms 247 entries 186 62 = (120044071791884447315384446338636050459/3410095723071973910412426257817600000000 : Rat) := by
  rw [terms_split 247 entries 186 31 31, s_186_31, s_217_31]
  decide +kernel
theorem s_124_124 : terms 247 entries 124 124 = (64811498227673591426492037253151402050547460013676048496653946365473/324737536324303390270873447668030054575422772193546720240000000000000 : Rat) := by
  rw [terms_split 247 entries 124 62 62, s_124_62, s_186_62]
  decide +kernel
theorem s_0_248 : terms 247 entries 0 248 = (1625364587711463909176239647419130997290233438177758041711377201328934735600368510511562654723099999914810690159/412638463657741378555153702753423825899586485001549361833964507364461407804133966708833210039852320000000000000 : Rat) := by
  rw [terms_split 247 entries 0 124 124, s_0_124, s_124_124]
  decide +kernel
theorem cesaro : cesLo 247 = (1625364587711463909176239647419130997290233438177758041711377201328934735600368510511562654723099999914810690159/412638463657741378555153702753423825899586485001549361833964507364461407804133966708833210039852320000000000000 : Rat) := by
  rw [ces_terms_cap 247 700 (by decide), primes_eq, entries_eq]
  exact s_0_248
end FM06.Chunk0After65595Sum_247
namespace FM06.Lower.C0.Chunk0After65595.N247
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨247, (16479665/1048576 : Rat), (8239833/524288 : Rat), (56415249004617/10240000000000 : Rat), (44079828529/8000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1625364587711463909176239647419130997290233438177758041711377201328934735600368510511562654723099999914810690159/412638463657741378555153702753423825899586485001549361833964507364461407804133966708833210039852320000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (445455367911/40000000000 : Rat)
theorem core_eq : coreData 247 = base := by
  unfold coreData; simp only [show 247<NP by decide,ite_true,FM06.Chunk0After65595Sum_247.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((698726814826+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,305170252060), (3,198034491835), (5,124313765174), (7,106082540618), (11,85663012162), (13,79163068097), (17,69768395507), (19,66221991394), (23,60567847816), (29,54386921191), (31,52735248914), (37,48609194282), (41,46373426919), (43,45374641770), (47,43569817496), (53,41249649588), (59,39291088007), (61,38699952097), (67,37093288377), (71,36133239045), (73,35683100495), (79,34433379110), (83,33675432632), (89,32634008915), (97,31394962872), (101,30828593692), (103,30561240072), (107,30039826894), (109,29791982891), (113,29314019890), (127,27812720440), (131,27426765886), (137,26880088264), (139,26706714583), (149,25882683975), (151,25726541782), (157,25280397569), (163,24854047546), (167,24586269584), (173,24194207627), (179,23825216498), (181,23707152572), (191,23134605140), (193,23026930506), (197,22814659065), (199,22710006789), (211,22111793229), (223,21560508136), (227,21387217982), (229,21301584315), (233,21135754587), (239,20889906618), (241,20811465089)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 67074 67330 698726814826 weights = [67080, 67116, 67158, 67200, 67260, 67320] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 67074≤q) (hi : q<67330) : sumDiv q (wList anchor) 0 ≤ 698726814826 ∨ Ankeny.Checker.checkGen q 247=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=698726814826) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q67080.fallback
    · exact Q67116.fallback
    · exact Q67158.fallback
    · exact Q67200.fallback
    · exact Q67260.fallback
    · exact Q67320.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 67330 67586 698726814826 weights = [67410, 67452, 67470] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 67330≤q) (hi : q<67586) : sumDiv q (wList anchor) 0 ≤ 698726814826 ∨ Ankeny.Checker.checkGen q 247=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=698726814826) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q67410.fallback
    · exact Q67452.fallback
    · exact Q67470.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 67586 67842 698726814826 weights = [67620, 67650, 67704, 67710, 67782, 67830] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 67586≤q) (hi : q<67842) : sumDiv q (wList anchor) 0 ≤ 698726814826 ∨ Ankeny.Checker.checkGen q 247=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=698726814826) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q67620.fallback
    · exact Q67650.fallback
    · exact Q67704.fallback
    · exact Q67710.fallback
    · exact Q67782.fallback
    · exact Q67830.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 67842 68098 698726814826 weights = [67860, 67890, 67980, 68040] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 67842≤q) (hi : q<68098) : sumDiv q (wList anchor) 0 ≤ 698726814826 ∨ Ankeny.Checker.checkGen q 247=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=698726814826) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q67860.fallback
    · exact Q67890.fallback
    · exact Q67980.fallback
    · exact Q68040.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 68098 68354 698726814826 weights = [68172, 68250, 68310, 68340] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 68098≤q) (hi : q<68354) : sumDiv q (wList anchor) 0 ≤ 698726814826 ∨ Ankeny.Checker.checkGen q 247=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=698726814826) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q68172.fallback
    · exact Q68250.fallback
    · exact Q68310.fallback
    · exact Q68340.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 68354 68584 698726814826 weights = [68370, 68376, 68460] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 68354≤q) (hi : q<68584) : sumDiv q (wList anchor) 0 ≤ 698726814826 ∨ Ankeny.Checker.checkGen q 247=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=698726814826) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q68370.fallback
    · exact Q68376.fallback
    · exact Q68460.fallback
theorem family (q : Nat) (lo : 67074≤q) (hi : q<68584) : sumDiv q (wList anchor) 0 ≤ 698726814826 ∨ Ankeny.Checker.checkGen q 247=true := by
  by_cases bound0 : q < 67330
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 67586
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 67842
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 68098
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 68354
          · exact familyPart4 q (by omega) bound4
          · exact familyPart5 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨67074,67139,16418,16419⟩, ⟨67139,67204,16419,16421⟩, ⟨67204,67269,16421,16422⟩, ⟨67269,67334,16422,16423⟩, ⟨67334,67399,16423,16425⟩, ⟨67399,67464,16425,16426⟩, ⟨67464,67529,16426,16428⟩, ⟨67529,67594,16428,16429⟩, ⟨67594,67660,16429,16431⟩, ⟨67660,67726,16431,16432⟩, ⟨67726,67792,16432,16433⟩, ⟨67792,67858,16433,16435⟩, ⟨67858,67924,16435,16436⟩, ⟨67924,67990,16436,16438⟩, ⟨67990,68056,16438,16439⟩, ⟨68056,68122,16439,16441⟩, ⟨68122,68188,16441,16442⟩, ⟨68188,68254,16442,16444⟩, ⟨68254,68320,16444,16445⟩, ⟨68320,68386,16445,16446⟩, ⟨68386,68452,16446,16448⟩, ⟨68452,68518,16448,16449⟩, ⟨68518,68584,16449,16451⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 67074 68584) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After65595.N247
namespace FM06.Chunk0After65595Sum_248
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_31 : terms 248 entries 0 31 = (4954395260478509816473/1823277183000000000000 : Rat) := by
  decide +kernel
theorem s_31_31 : terms 248 entries 31 31 = (940334273137830110588968179/1548315530779279360000000000 : Rat) := by
  decide +kernel
theorem s_0_62 : terms 248 entries 0 62 = (1081273865440463756064810428745225421/325231380109953256482816000000000000 : Rat) := by
  rw [terms_split 248 entries 0 31 31, s_0_31, s_31_31]
  decide +kernel
theorem s_62_31 : terms 248 entries 62 31 = (1170578505404511426854758463/4631752544361431040000000000 : Rat) := by
  decide +kernel
theorem s_93_31 : terms 248 entries 93 31 = (1522897598357406615288411789/9287597440112414720000000000 : Rat) := by
  decide +kernel
theorem s_62_62 : terms 248 entries 62 62 = (28234543151838753027064041950684735165909/67757455069060909978616770805760000000000 : Rat) := by
  rw [terms_split 248 entries 62 31 31, s_62_31, s_93_31]
  decide +kernel
theorem s_0_124 : terms 248 entries 0 124 = (5410938864495297166618606325823823820188182811173515095387483/1446260882952213272077179821475223230330593338368000000000000 : Rat) := by
  rw [terms_split 248 entries 0 62 62, s_0_62, s_62_62]
  decide +kernel
theorem s_124_31 : terms 248 entries 124 31 = (235501623254390304701048451/2280991033314880000000000000 : Rat) := by
  decide +kernel
theorem s_155_31 : terms 248 entries 155 31 = (1848099938171223081543997731/29712806878847672320000000000 : Rat) := by
  decide +kernel
theorem s_124_62 : terms 248 entries 124 62 = (4380044390254369208102142371779457325558147/26474471119245401001896039695360000000000000 : Rat) := by
  rw [terms_split 248 entries 124 31 31, s_124_31, s_155_31]
  decide +kernel
theorem s_186_31 : terms 248 entries 186 31 = (10422961345426527446533641/387181034547159040000000000 : Rat) := by
  decide +kernel
theorem s_217_32 : terms 248 entries 217 32 = (12354605018895308331548584063/1333406235646105712640000000000 : Rat) := by
  decide +kernel
theorem s_186_63 : terms 248 entries 186 63 = (58850524207810811929146610802662420385929/1626353344849710634196695599882240000000000 : Rat) := by
  rw [terms_split 248 entries 186 31 32, s_186_31, s_217_32]
  decide +kernel
theorem s_124_125 : terms 248 entries 124 125 = (427321715726423907918479998823935347105789104254285038856455217875133/2119339710748085283873068816359775093018548618526304911040000000000000 : Rat) := by
  rw [terms_split 248 entries 124 62 63, s_124_62, s_186_63]
  decide +kernel
theorem s_0_249 : terms 248 entries 0 249 = (52064534609552439390614850777172158704213362687712245178377389390905034502095331464541895607256291929427399367963/13204430837047724113764918488109562428786767520049579578686864235662765049732286934682662721275274240000000000000 : Rat) := by
  rw [terms_split 248 entries 0 124 125, s_0_124, s_124_125]
  decide +kernel
theorem cesaro : cesLo 248 = (52064534609552439390614850777172158704213362687712245178377389390905034502095331464541895607256291929427399367963/13204430837047724113764918488109562428786767520049579578686864235662765049732286934682662721275274240000000000000 : Rat) := by
  rw [ces_terms_cap 248 700 (by decide), primes_eq, entries_eq]
  exact s_0_249
end FM06.Chunk0After65595Sum_248
namespace FM06.Lower.C0.Chunk0After65595.N248
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨248, (16512991/1048576 : Rat), (516031/32768 : Rat), (11291367567087/2048000000000 : Rat), (441123198031/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (52064534609552439390614850777172158704213362687712245178377389390905034502095331464541895607256291929427399367963/13204430837047724113764918488109562428786767520049579578686864235662765049732286934682662721275274240000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (357079102359/32000000000 : Rat)
theorem core_eq : coreData 248 = base := by
  unfold coreData; simp only [show 248<NP by decide,ite_true,FM06.Chunk0After65595Sum_248.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((701029058274+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,305634042237), (3,198350321646), (5,124508100924), (7,106252171491), (11,85805129065), (13,79296465670), (17,69889222636), (19,66338082899), (23,60676402586), (29,54487244222), (31,52833374442), (37,48701826425), (41,46463081619), (43,45462964780), (47,43655732919), (53,41332467095), (59,39371284108), (61,38779356799), (67,37170535847), (71,36209195461), (73,35758450588), (79,34507043216), (83,33748071669), (89,32705236047), (97,31464504448), (101,30897362694), (103,30629643197), (107,30107516849), (109,29859332957), (113,29380713735), (127,27877344242), (131,27490854997), (137,26943417906), (139,26769802751), (149,25944621661), (151,25788260838), (157,25341490284), (163,24914540126), (167,24646384022), (173,24253767404), (179,23884252443), (181,23766020531), (191,23192656384), (193,23084827633), (197,22872251972), (199,22767449512), (211,22168374512), (223,21616290847), (227,21442748681), (229,21356990305), (233,21190918728), (239,20944711372), (241,20866154959)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 68584 68840 701029058274 weights = [68586, 68628, 68640, 68670, 68730, 68820, 68838] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 68584≤q) (hi : q<68840) : sumDiv q (wList anchor) 0 ≤ 701029058274 ∨ Ankeny.Checker.checkGen q 248=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=701029058274) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q68586.fallback
    · exact Q68628.fallback
    · exact Q68640.fallback
    · exact Q68670.fallback
    · exact Q68730.fallback
    · exact Q68820.fallback
    · exact Q68838.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 68840 69096 701029058274 weights = [68880, 68970, 69006, 69030, 69090] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 68840≤q) (hi : q<69096) : sumDiv q (wList anchor) 0 ≤ 701029058274 ∨ Ankeny.Checker.checkGen q 248=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=701029058274) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q68880.fallback
    · exact Q68970.fallback
    · exact Q69006.fallback
    · exact Q69030.fallback
    · exact Q69090.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 69096 69352 701029058274 weights = [69258, 69300, 69342] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 69096≤q) (hi : q<69352) : sumDiv q (wList anchor) 0 ≤ 701029058274 ∨ Ankeny.Checker.checkGen q 248=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=701029058274) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q69258.fallback
    · exact Q69300.fallback
    · exact Q69342.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 69352 69608 701029058274 weights = [69420, 69426, 69510, 69540, 69564] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 69352≤q) (hi : q<69608) : sumDiv q (wList anchor) 0 ≤ 701029058274 ∨ Ankeny.Checker.checkGen q 248=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=701029058274) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q69420.fallback
    · exact Q69426.fallback
    · exact Q69510.fallback
    · exact Q69540.fallback
    · exact Q69564.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 69608 69864 701029058274 weights = [69630, 69690, 69720, 69762, 69810] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 69608≤q) (hi : q<69864) : sumDiv q (wList anchor) 0 ≤ 701029058274 ∨ Ankeny.Checker.checkGen q 248=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=701029058274) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q69630.fallback
    · exact Q69690.fallback
    · exact Q69720.fallback
    · exact Q69762.fallback
    · exact Q69810.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 69864 70120 701029058274 weights = [69870, 69930, 69960, 70070, 70110] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 69864≤q) (hi : q<70120) : sumDiv q (wList anchor) 0 ≤ 701029058274 ∨ Ankeny.Checker.checkGen q 248=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=701029058274) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q69870.fallback
    · exact Q69930.fallback
    · exact Q69960.fallback
    · exact Q70070.fallback
    · exact Q70110.fallback
theorem candidates_eq6 : FM06.Chunk0.CRT.budgetMisses 70120 70131 701029058274 weights = [] := by decide +kernel
theorem familyPart6 (q : Nat) (lo : 70120≤q) (hi : q<70131) : sumDiv q (wList anchor) 0 ≤ 701029058274 ∨ Ankeny.Checker.checkGen q 248=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=701029058274) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq6] at bad
    simp at bad
theorem family (q : Nat) (lo : 68584≤q) (hi : q<70131) : sumDiv q (wList anchor) 0 ≤ 701029058274 ∨ Ankeny.Checker.checkGen q 248=true := by
  by_cases bound0 : q < 68840
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 69096
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 69352
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 69608
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 69864
          · exact familyPart4 q (by omega) bound4
          · by_cases bound5 : q < 70120
            · exact familyPart5 q (by omega) bound5
            · exact familyPart6 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨68584,68650,16451,16452⟩, ⟨68650,68717,16452,16454⟩, ⟨68717,68784,16454,16455⟩, ⟨68784,68851,16455,16456⟩, ⟨68851,68918,16456,16458⟩, ⟨68918,68985,16458,16459⟩, ⟨68985,69052,16459,16461⟩, ⟨69052,69119,16461,16462⟩, ⟨69119,69186,16462,16464⟩, ⟨69186,69253,16464,16465⟩, ⟨69253,69320,16465,16466⟩, ⟨69320,69387,16466,16468⟩, ⟨69387,69454,16468,16469⟩, ⟨69454,69521,16469,16471⟩, ⟨69521,69588,16471,16472⟩, ⟨69588,69655,16472,16474⟩, ⟨69655,69723,16474,16475⟩, ⟨69723,69791,16475,16476⟩, ⟨69791,69859,16476,16478⟩, ⟨69859,69927,16478,16479⟩, ⟨69927,69995,16479,16481⟩, ⟨69995,70063,16481,16482⟩, ⟨70063,70131,16482,16484⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 68584 70131) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After65595.N248
