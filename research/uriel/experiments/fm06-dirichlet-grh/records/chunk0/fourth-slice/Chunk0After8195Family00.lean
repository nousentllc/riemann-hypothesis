import FamilyRows
import Chunk0After8195Lift00
namespace FM06.Chunk0After8195Sum_162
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
end FM06.Chunk0After8195Sum_162
namespace FM06.Lower.C0.Chunk0After8195.N162
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨162, (13346193/1048576 : Rat), (6673097/524288 : Rat), (13024235517837/2560000000000 : Rat), (814123024699/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (42740100771346633157782569839106706382525815383629759227152030912977646115631/12138950920737782059356886204137994269192861689556799061041466880000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1444670350733/160000000000 : Rat)
theorem core_eq : coreData 162 = base := by
  unfold coreData; simp only [show 162<NP by decide,ite_true,FM06.Chunk0After8195Sum_162.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((496066774019+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,260737644104), (3,167585747298), (5,105657314647), (7,89770799438), (11,71969433151), (13,66301310244), (17,58108239793), (19,55015397207), (23,50084411123), (29,44695295543), (31,43255461576), (37,39659774918), (41,37712099826), (43,36842287169), (47,35270900645), (53,33251668534), (59,31548195072), (61,31034207436), (67,29637940190), (71,28804012206), (73,28413141215), (79,27328402280), (83,26670875474), (89,25767914033), (97,24694407889), (101,24204020963), (103,23972626288), (107,23521449448), (109,23307069359), (113,22893767041), (127,21596786593), (131,21263686121), (137,20792121409), (139,20642630883), (149,19932565581), (151,19798106195), (157,19414061896)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 8195 8339 496066774019 weights = [8220, 8232, 8250, 8268, 8274, 8280, 8310, 8316, 8322, 8330] := by decide +kernel
theorem family (q : Nat) (lo : 8195≤q) (hi : q<8339) :
    sumDiv q (wList anchor) 0 ≤ 496066774019 ∨ Ankeny.Checker.checkGen q 162=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=496066774019) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q8220.fallback
    · exact Q8232.fallback
    · exact Q8250.fallback
    · exact Q8268.fallback
    · exact Q8274.fallback
    · exact Q8280.fallback
    · exact Q8310.fallback
    · exact Q8316.fallback
    · exact Q8322.fallback
    · exact Q8330.fallback
def rowData : List FM06.LowerRows.Row := [⟨8195,8203,13312,13313⟩, ⟨8203,8211,13313,13315⟩, ⟨8211,8219,13315,13316⟩, ⟨8219,8227,13316,13318⟩, ⟨8227,8235,13318,13319⟩, ⟨8235,8243,13319,13321⟩, ⟨8243,8251,13321,13322⟩, ⟨8251,8259,13322,13324⟩, ⟨8259,8267,13324,13325⟩, ⟨8267,8275,13325,13326⟩, ⟨8275,8283,13326,13328⟩, ⟨8283,8291,13328,13329⟩, ⟨8291,8299,13329,13331⟩, ⟨8299,8307,13331,13332⟩, ⟨8307,8315,13332,13334⟩, ⟨8315,8323,13334,13335⟩, ⟨8323,8331,13335,13336⟩, ⟨8331,8339,13336,13338⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 8195 8339) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After8195.N162
namespace FM06.Chunk0After8195Sum_163
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_20 : terms 163 entries 0 20 = (144511372130787442601/61325555200000000000 : Rat) := by
  decide +kernel
theorem s_20_21 : terms 163 entries 20 21 = (23153557710413249589883/47885947008000000000000 : Rat) := by
  decide +kernel
theorem s_0_41 : terms 163 entries 0 41 = (3997300943900780710429004489/1407511640406144000000000000 : Rat) := by
  rw [terms_split 163 entries 0 20 21, s_0_20, s_20_21]
  decide +kernel
theorem s_41_20 : terms 163 entries 41 20 = (14106989941156882771083/45088297253888000000000 : Rat) := by
  decide +kernel
theorem s_61_21 : terms 163 entries 61 21 = (588766507353282356141393/3142338897219840000000000 : Rat) := by
  decide +kernel
theorem s_41_41 : terms 163 entries 41 41 = (1698509933652811646783460487864093/3395387036769142018544640000000000 : Rat) := by
  rw [terms_split 163 entries 41 20 21, s_41_20, s_61_21]
  decide +kernel
theorem s_0_82 : terms 163 entries 0 82 = (455416949391854217485020045448453458807326073/136343496029179089995989990607808000000000000 : Rat) := by
  rw [terms_split 163 entries 0 41 41, s_0_41, s_41_41]
  decide +kernel
theorem s_82_20 : terms 163 entries 82 20 = (5164067097635100755211/60397473571840000000000 : Rat) := by
  decide +kernel
theorem s_102_21 : terms 163 entries 102 21 = (79453674199026017306499/1246166850565120000000000 : Rat) := by
  decide +kernel
theorem s_82_41 : terms 163 entries 82 41 = (6730546886256322562971688618979/45092821021322566243840000000000 : Rat) := by
  rw [terms_split 163 entries 82 20 21, s_82_20, s_102_21]
  decide +kernel
theorem s_123_20 : terms 163 entries 123 20 = (1019529848660460285105099/33050494549120000000000000 : Rat) := by
  decide +kernel
theorem s_143_21 : terms 163 entries 143 21 = (19208242334105555391/2947952174080000000000 : Rat) := by
  decide +kernel
theorem s_123_41 : terms 163 entries 123 41 = (2181009838992756037630625101041/58372841533561094080000000000000 : Rat) := by
  rw [terms_split 163 entries 123 20 21, s_123_20, s_143_21]
  decide +kernel
theorem s_82_82 : terms 163 entries 82 82 = (294304204096222714767456231036327209045230126287/1576996318885936714169221507798448560000000000000 : Rat) := by
  rw [terms_split 163 entries 82 41 41, s_82_41, s_123_41]
  decide +kernel
theorem s_0_164 : terms 163 entries 0 164 = (290765842343474344352517445048050660668474958213943103488557793317420219005197/82443708336677436486465518803103877744934852308239926956239962560000000000000 : Rat) := by
  rw [terms_split 163 entries 0 82 82, s_0_82, s_82_82]
  decide +kernel
theorem cesaro : cesLo 163 = (290765842343474344352517445048050660668474958213943103488557793317420219005197/82443708336677436486465518803103877744934852308239926956239962560000000000000 : Rat) := by
  rw [ces_terms_cap 163 700 (by decide), primes_eq, entries_eq]
  exact s_0_164
end FM06.Chunk0After8195Sum_163
namespace FM06.Lower.C0.Chunk0After8195.N163
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨163, (6693661/524288 : Rat), (13387323/1048576 : Rat), (2086373012703/409600000000 : Rat), (407548881461/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (290765842343474344352517445048050660668474958213943103488557793317420219005197/82443708336677436486465518803103877744934852308239926956239962560000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1449002520613/160000000000 : Rat)
theorem core_eq : coreData 163 = base := by
  unfold coreData; simp only [show 163<NP by decide,ite_true,FM06.Chunk0After8195Sum_163.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((498586787116+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,261330663177), (3,167994446456), (5,105906790751), (7,89989236099), (11,72153114161), (13,66473919375), (17,58264821746), (19,55165917113), (23,50225247399), (29,44825501514), (31,43382817166), (37,39779982983), (41,37828416698), (43,36956860379), (47,35382314198), (53,33359001057), (59,31652062251), (61,31137024680), (67,29737892683), (71,28902244646), (73,28510564861), (79,27423572050), (83,26764671860), (89,25859814753), (97,24784038943), (101,24292608794), (103,24060720746), (107,23608578266), (109,23393738233), (113,22979546485), (127,21679750851), (131,21345921073), (137,20873319382), (139,20723499123), (149,20011858027), (151,19877098490), (157,19492194793), (163,19124603438)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 8339 8571 498586787116 weights = [8340, 8346, 8358, 8364, 8370, 8382, 8400, 8418, 8430, 8436, 8442, 8448, 8460, 8466, 8470, 8484, 8490, 8502, 8514, 8520, 8526, 8550, 8556, 8568] := by decide +kernel
theorem family (q : Nat) (lo : 8339≤q) (hi : q<8571) :
    sumDiv q (wList anchor) 0 ≤ 498586787116 ∨ Ankeny.Checker.checkGen q 163=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=498586787116) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q8340.fallback
    · exact Q8346.fallback
    · exact Q8358.fallback
    · exact Q8364.fallback
    · exact Q8370.fallback
    · exact Q8382.fallback
    · exact Q8400.fallback
    · exact Q8418.fallback
    · exact Q8430.fallback
    · exact Q8436.fallback
    · exact Q8442.fallback
    · exact Q8448.fallback
    · exact Q8460.fallback
    · exact Q8466.fallback
    · exact Q8470.fallback
    · exact Q8484.fallback
    · exact Q8490.fallback
    · exact Q8502.fallback
    · exact Q8514.fallback
    · exact Q8520.fallback
    · exact Q8526.fallback
    · exact Q8550.fallback
    · exact Q8556.fallback
    · exact Q8568.fallback
def rowData : List FM06.LowerRows.Row := [⟨8339,8347,13338,13339⟩, ⟨8347,8355,13339,13341⟩, ⟨8355,8363,13341,13342⟩, ⟨8363,8371,13342,13343⟩, ⟨8371,8379,13343,13345⟩, ⟨8379,8387,13345,13346⟩, ⟨8387,8395,13346,13348⟩, ⟨8395,8403,13348,13349⟩, ⟨8403,8411,13349,13350⟩, ⟨8411,8419,13350,13352⟩, ⟨8419,8427,13352,13353⟩, ⟨8427,8435,13353,13355⟩, ⟨8435,8443,13355,13356⟩, ⟨8443,8451,13356,13357⟩, ⟨8451,8459,13357,13359⟩, ⟨8459,8467,13359,13360⟩, ⟨8467,8475,13360,13362⟩, ⟨8475,8483,13362,13363⟩, ⟨8483,8491,13363,13364⟩, ⟨8491,8499,13364,13366⟩, ⟨8499,8507,13366,13367⟩, ⟨8507,8515,13367,13369⟩, ⟨8515,8523,13369,13370⟩, ⟨8523,8531,13370,13371⟩, ⟨8531,8539,13371,13373⟩, ⟨8539,8547,13373,13374⟩, ⟨8547,8555,13374,13376⟩, ⟨8555,8563,13376,13377⟩, ⟨8563,8571,13377,13378⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 8339 8571) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After8195.N163
namespace FM06.Chunk0After8195Sum_164
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_20 : terms 164 entries 0 20 = (290884815398940058841/123403571200000000000 : Rat) := by
  decide +kernel
theorem s_20_21 : terms 164 entries 20 21 = (46652298228850653761623/96359451648000000000000 : Rat) := by
  decide +kernel
theorem s_0_41 : terms 164 entries 0 41 = (8047485115924918058302831109/2832293362289664000000000000 : Rat) := by
  rw [terms_split 164 entries 0 20 21, s_0_20, s_20_21]
  decide +kernel
theorem s_41_20 : terms 164 entries 41 20 = (3470661031431102443559/11064612823040000000000 : Rat) := by
  decide +kernel
theorem s_61_21 : terms 164 entries 61 21 = (4760817729043102374780563/25292936399708160000000000 : Rat) := by
  decide +kernel
theorem s_41_41 : terms 164 entries 41 41 = (5227430897256204749736135231071/10415297658801049136640000000000 : Rat) := by
  rw [terms_split 164 entries 41 20 21, s_41_20, s_61_21]
  decide +kernel
theorem s_0_82 : terms 164 entries 0 82 = (44743834712205892417125634522506427887180211/13383410653170953619238281286656000000000000 : Rat) := by
  rw [terms_split 164 entries 0 41 41, s_0_41, s_41_41]
  decide +kernel
theorem s_82_20 : terms 164 entries 82 20 = (10473774134062625781081/121536020439040000000000 : Rat) := by
  decide +kernel
theorem s_102_21 : terms 164 entries 102 21 = (40465903862845147408773/626906022983680000000000 : Rat) := by
  decide +kernel
theorem s_82_41 : terms 164 entries 82 41 = (1094144150816836232069928860511/7259114255211681829683200000000 : Rat) := by
  rw [terms_split 164 entries 82 20 21, s_82_20, s_102_21]
  decide +kernel
theorem s_123_21 : terms 164 entries 123 21 = (526497858952558095706911/16626629159680000000000000 : Rat) := by
  decide +kernel
theorem s_144_21 : terms 164 entries 144 21 = (702988772682494410359/96692831309824000000000 : Rat) := by
  decide +kernel
theorem s_123_42 : terms 164 entries 123 42 = (745485212074762125994915772156823/19146292023008038858240000000000000 : Rat) := by
  rw [terms_split 164 entries 123 21 21, s_123_21, s_144_21]
  decide +kernel
theorem s_82_83 : terms 164 entries 82 83 = (784833679402471944733051597468740488587087571633463/4138038340756697937980037236463129021440000000000000 : Rat) := by
  rw [terms_split 164 entries 82 41 42, s_82_41, s_123_42]
  decide +kernel
theorem s_0_165 : terms 164 entries 0 165 = (1165059635679489901615465769034359906922467402863710181393744634725524360307663/329774833346709745945862075212415510979739409232959707824959850240000000000000 : Rat) := by
  rw [terms_split 164 entries 0 82 83, s_0_82, s_82_83]
  decide +kernel
theorem cesaro : cesLo 164 = (1165059635679489901615465769034359906922467402863710181393744634725524360307663/329774833346709745945862075212415510979739409232959707824959850240000000000000 : Rat) := by
  rw [ces_terms_cap 164 700 (by decide), primes_eq, entries_eq]
  exact s_0_165
end FM06.Chunk0After8195Sum_164
namespace FM06.Lower.C0.Chunk0After8195.N164
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨164, (3357081/262144 : Rat), (13428325/1048576 : Rat), (26110854281901/5120000000000 : Rat), (163214500229/32000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1165059635679489901615465769034359906922467402863710181393744634725524360307663/329774833346709745945862075212415510979739409232959707824959850240000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (72672149737/8000000000 : Rat)
theorem core_eq : coreData 164 = base := by
  unfold coreData; simp only [show 164<NP by decide,ite_true,FM06.Chunk0After8195Sum_164.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((501057398332+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,261923174972), (3,168403044707), (5,106156100836), (7,90207569873), (11,72336760633), (13,66646515026), (17,58421419890), (19,55316464137), (23,50366127803), (29,44955769628), (31,43510239577), (37,39900269330), (41,37944817885), (43,37071520566), (47,35493819467), (53,33466431232), (59,31756031981), (61,31239945912), (67,29837953058), (71,29000587239), (73,28608099716), (79,27518855916), (83,26858584066), (89,25951833622), (97,24873790860), (101,24381318702), (103,24148937862), (107,23695830833), (109,23480531382), (113,23065451198), (127,21762843419), (131,21428285098), (137,20954647502), (139,20804497850), (149,20091282533), (151,19956223136), (157,19570460881), (163,19202044608)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 8571 8811 501057398332 weights = [8580, 8610, 8640, 8646, 8652, 8658, 8670, 8680, 8694, 8700, 8712, 8730, 8736, 8742, 8760, 8772, 8778, 8790] := by decide +kernel
theorem family (q : Nat) (lo : 8571≤q) (hi : q<8811) :
    sumDiv q (wList anchor) 0 ≤ 501057398332 ∨ Ankeny.Checker.checkGen q 164=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=501057398332) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q8580.fallback
    · exact Q8610.fallback
    · exact Q8640.fallback
    · exact Q8646.fallback
    · exact Q8652.fallback
    · exact Q8658.fallback
    · exact Q8670.fallback
    · exact Q8680.fallback
    · exact Q8694.fallback
    · exact Q8700.fallback
    · exact Q8712.fallback
    · exact Q8730.fallback
    · exact Q8736.fallback
    · exact Q8742.fallback
    · exact Q8760.fallback
    · exact Q8772.fallback
    · exact Q8778.fallback
    · exact Q8790.fallback
def rowData : List FM06.LowerRows.Row := [⟨8571,8579,13378,13380⟩, ⟨8579,8587,13380,13381⟩, ⟨8587,8595,13381,13382⟩, ⟨8595,8603,13382,13384⟩, ⟨8603,8611,13384,13385⟩, ⟨8611,8619,13385,13387⟩, ⟨8619,8627,13387,13388⟩, ⟨8627,8635,13388,13389⟩, ⟨8635,8643,13389,13391⟩, ⟨8643,8651,13391,13392⟩, ⟨8651,8659,13392,13393⟩, ⟨8659,8667,13393,13395⟩, ⟨8667,8675,13395,13396⟩, ⟨8675,8683,13396,13397⟩, ⟨8683,8691,13397,13399⟩, ⟨8691,8699,13399,13400⟩, ⟨8699,8707,13400,13402⟩, ⟨8707,8715,13402,13403⟩, ⟨8715,8723,13403,13404⟩, ⟨8723,8731,13404,13406⟩, ⟨8731,8739,13406,13407⟩, ⟨8739,8747,13407,13408⟩, ⟨8747,8755,13408,13410⟩, ⟨8755,8763,13410,13411⟩, ⟨8763,8771,13411,13412⟩, ⟨8771,8779,13412,13414⟩, ⟨8779,8787,13414,13415⟩, ⟨8787,8795,13415,13416⟩, ⟨8795,8803,13416,13418⟩, ⟨8803,8811,13418,13419⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 8571 8811) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After8195.N164
