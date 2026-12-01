import FamilyRows
import Chunk0After8195Lift02
namespace FM06.Chunk0After8195Sum_168
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_21 : terms 168 entries 0 21 = (14206338092780988257/6019686400000000000 : Rat) := by
  decide +kernel
theorem s_21_21 : terms 168 entries 21 21 = (748817851201602300597047/1349032323072000000000000 : Rat) := by
  decide +kernel
theorem s_0_42 : terms 168 entries 0 42 = (16512596201594650870793399743/5664586724579328000000000000 : Rat) := by
  rw [terms_split 168 entries 0 21 21, s_0_21, s_21_21]
  decide +kernel
theorem s_42_21 : terms 168 entries 42 21 = (4794051874706068209799/16461984931840000000000 : Rat) := by
  decide +kernel
theorem s_63_21 : terms 168 entries 63 21 = (515846019510979961338369/2937864064020480000000000 : Rat) := by
  decide +kernel
theorem s_42_42 : terms 168 entries 42 42 = (157478530441464601755578203667093/337354031485068128133120000000000 : Rat) := by
  rw [terms_split 168 entries 42 21 21, s_42_21, s_63_21]
  decide +kernel
theorem s_0_84 : terms 168 entries 0 84 = (7513301818077985716296487259118369812662865201/2221646168426378300793554693584896000000000000 : Rat) := by
  rw [terms_split 168 entries 0 42 42, s_0_42, s_42_42]
  decide +kernel
theorem s_84_21 : terms 168 entries 84 21 = (4082756731405251594929/51500129730560000000000 : Rat) := by
  decide +kernel
theorem s_105_21 : terms 168 entries 105 21 = (55597260398607140527649/1039152773120000000000000 : Rat) := by
  decide +kernel
theorem s_84_42 : terms 168 entries 84 42 = (442559322597339110313151296817/3333049081330664960000000000000 : Rat) := by
  rw [terms_split 168 entries 84 21 21, s_84_21, s_105_21]
  decide +kernel
theorem s_126_21 : terms 168 entries 126 21 = (163753235820716925001/5190752518144000000000 : Rat) := by
  decide +kernel
theorem s_147_22 : terms 168 entries 147 22 = (286197882121984780579747/27569248731996160000000000 : Rat) := by
  decide +kernel
theorem s_126_43 : terms 168 entries 126 43 = (732438484658537650081393047387259/17468890048699627258757120000000000 : Rat) := by
  rw [terms_split 168 entries 126 21 22, s_126_21, s_147_22]
  decide +kernel
theorem s_84_85 : terms 168 entries 84 85 = (496693045161243579920728994344276524285404299285973/2843001363705307017042999429577077770240000000000000 : Rat) := by
  rw [terms_split 168 entries 84 42 43, s_84_42, s_126_43]
  decide +kernel
theorem s_0_169 : terms 168 entries 0 169 = (391737645008924783817576202147317378135784848985032201087096521806941951246847567/110144794337801055145917933120946780667232962683808542413536589980160000000000000 : Rat) := by
  rw [terms_split 168 entries 0 84 85, s_0_84, s_84_85]
  decide +kernel
theorem cesaro : cesLo 168 = (391737645008924783817576202147317378135784848985032201087096521806941951246847567/110144794337801055145917933120946780667232962683808542413536589980160000000000000 : Rat) := by
  rw [ces_terms_cap 168 700 (by decide), primes_eq, entries_eq]
  exact s_0_169
end FM06.Chunk0After8195Sum_168
namespace FM06.Lower.C0.Chunk0After8195.N168
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨168, (6795549/524288 : Rat), (13591099/1048576 : Rat), (52464310076907/10240000000000 : Rat), (81986314979/16000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (391737645008924783817576202147317378135784848985032201087096521806941951246847567/110144794337801055145917933120946780667232962683808542413536589980160000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (735494141377/80000000000 : Rat)
theorem core_eq : coreData 168 = base := by
  unfold coreData; simp only [show 168<NP by decide,ite_true,FM06.Chunk0After8195Sum_168.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((510937699010+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,264258027852), (3,170009641572), (5,107137832305), (7,91066766578), (11,73058819732), (13,67324907863), (17,59036626648), (19,55907780314), (23,50919293465), (29,45467074184), (31,44010324042), (37,40372226383), (41,38401468078), (43,37521312824), (47,35931187116), (53,33887756532), (59,32163739330), (61,31643528563), (67,30230282421), (71,29386161814), (73,28990498428), (79,27892406091), (83,27226743482), (89,26312553588), (97,25225605866), (101,24729041647), (103,24494725312), (107,24037831425), (109,23820728171), (113,23402160296), (127,22088516623), (131,21751100046), (137,21273398742), (139,21121956939), (149,20402568046), (151,20266332964), (157,19877204299), (163,19505554367), (167,19272228337)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 9561 9817 510937699010 weights = [9570, 9576, 9588, 9594, 9600, 9618, 9630, 9636, 9660, 9672, 9690, 9702, 9720, 9744, 9750, 9768, 9780, 9786, 9798, 9804, 9810] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 9561≤q) (hi : q<9817) : sumDiv q (wList anchor) 0 ≤ 510937699010 ∨ Ankeny.Checker.checkGen q 168=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=510937699010) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q9570.fallback
    · exact Q9576.fallback
    · exact Q9588.fallback
    · exact Q9594.fallback
    · exact Q9600.fallback
    · exact Q9618.fallback
    · exact Q9630.fallback
    · exact Q9636.fallback
    · exact Q9660.fallback
    · exact Q9672.fallback
    · exact Q9690.fallback
    · exact Q9702.fallback
    · exact Q9720.fallback
    · exact Q9744.fallback
    · exact Q9750.fallback
    · exact Q9768.fallback
    · exact Q9780.fallback
    · exact Q9786.fallback
    · exact Q9798.fallback
    · exact Q9804.fallback
    · exact Q9810.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 9817 9831 510937699010 weights = [9828] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 9817≤q) (hi : q<9831) : sumDiv q (wList anchor) 0 ≤ 510937699010 ∨ Ankeny.Checker.checkGen q 168=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=510937699010) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q9828.fallback
theorem family (q : Nat) (lo : 9561≤q) (hi : q<9831) : sumDiv q (wList anchor) 0 ≤ 510937699010 ∨ Ankeny.Checker.checkGen q 168=true := by
  by_cases bound0 : q < 9817
  · exact familyPart0 q (by omega) bound0
  · exact familyPart1 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨9561,9570,13540,13541⟩, ⟨9570,9579,13541,13543⟩, ⟨9579,9588,13543,13544⟩, ⟨9588,9597,13544,13545⟩, ⟨9597,9606,13545,13547⟩, ⟨9606,9615,13547,13548⟩, ⟨9615,9624,13548,13549⟩, ⟨9624,9633,13549,13551⟩, ⟨9633,9642,13551,13552⟩, ⟨9642,9651,13552,13554⟩, ⟨9651,9660,13554,13555⟩, ⟨9660,9669,13555,13556⟩, ⟨9669,9678,13556,13558⟩, ⟨9678,9687,13558,13559⟩, ⟨9687,9696,13559,13561⟩, ⟨9696,9705,13561,13562⟩, ⟨9705,9714,13562,13563⟩, ⟨9714,9723,13563,13565⟩, ⟨9723,9732,13565,13566⟩, ⟨9732,9741,13566,13567⟩, ⟨9741,9750,13567,13569⟩, ⟨9750,9759,13569,13570⟩, ⟨9759,9768,13570,13571⟩, ⟨9768,9777,13571,13573⟩, ⟨9777,9786,13573,13574⟩, ⟨9786,9795,13574,13576⟩, ⟨9795,9804,13576,13577⟩, ⟨9804,9813,13577,13578⟩, ⟨9813,9822,13578,13580⟩, ⟨9822,9831,13580,13581⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 9561 9831) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After8195.N168
namespace FM06.Chunk0After8195Sum_169
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_21 : terms 169 entries 0 21 = (5772984059341652443/2445497600000000000 : Rat) := by
  decide +kernel
theorem s_21_21 : terms 169 entries 21 21 = (565696983336413815317607/1017796708032000000000000 : Rat) := by
  decide +kernel
theorem s_0_42 : terms 169 entries 0 42 = (516267551362339694158976849/177018335143104000000000000 : Rat) := by
  rw [terms_split 169 entries 0 21 21, s_0_21, s_21_21]
  decide +kernel
theorem s_42_21 : terms 169 entries 42 21 = (25385076370533027468027/86939857921280000000000 : Rat) := by
  decide +kernel
theorem s_63_22 : terms 169 entries 63 22 = (18509314370851545386329/104923716572160000000000 : Rat) := by
  decide +kernel
theorem s_42_43 : terms 169 entries 42 43 = (3338041968661392895729848260084773/7126603915122064206812160000000000 : Rat) := by
  rw [terms_split 169 entries 42 21 22, s_42_21, s_63_22]
  decide +kernel
theorem s_0_85 : terms 169 entries 0 85 = (6109960200205443773150488538540776197026453593/1805087511846432369394763188537728000000000000 : Rat) := by
  rw [terms_split 169 entries 0 42 43, s_0_42, s_42_43]
  decide +kernel
theorem s_85_21 : terms 169 entries 85 21 = (238873443821093097279/2988846814720000000000 : Rat) := by
  decide +kernel
theorem s_106_21 : terms 169 entries 106 21 = (84891737153136915202563/1568007309440000000000000 : Rat) := by
  decide +kernel
theorem s_85_42 : terms 169 entries 85 42 = (18878717071177281551785701356487/140821323686220594560000000000000 : Rat) := by
  rw [terms_split 169 entries 85 21 21, s_85_21, s_106_21]
  decide +kernel
theorem s_127_21 : terms 169 entries 127 21 = (680299392141230429319/21087432104960000000000 : Rat) := by
  decide +kernel
theorem s_148_22 : terms 169 entries 148 22 = (187561497140487864554931/16640010841811968000000000 : Rat) := by
  decide +kernel
theorem s_127_43 : terms 169 entries 127 43 = (573744726463448501888457738408573/13179653652813558065758720000000000 : Rat) := by
  rw [terms_split 169 entries 127 21 22, s_127_21, s_148_22]
  decide +kernel
theorem s_85_85 : terms 169 entries 85 85 = (761858460258290291664133175152555841910108169637601/4289885986305329338216668782129697706880000000000000 : Rat) := by
  rw [terms_split 169 entries 85 42 43, s_85_42, s_127_43]
  decide +kernel
theorem s_0_170 : terms 169 entries 0 170 = (637626059360008990596419701756403219467699764643484127525559302746876008990978937/178985290798926714612116641321538518584253564361188881421996958717760000000000000 : Rat) := by
  rw [terms_split 169 entries 0 85 85, s_0_85, s_85_85]
  decide +kernel
theorem cesaro : cesLo 169 = (637626059360008990596419701756403219467699764643484127525559302746876008990978937/178985290798926714612116641321538518584253564361188881421996958717760000000000000 : Rat) := by
  rw [ces_terms_cap 169 700 (by decide), primes_eq, entries_eq]
  exact s_0_170
end FM06.Chunk0After8195Sum_169
namespace FM06.Lower.C0.Chunk0After8195.N169
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨169, (13/1 : Rat), (13631489/1048576 : Rat), (26263346661567/5120000000000 : Rat), (820837888013/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (637626059360008990596419701756403219467699764643484127525559302746876008990978937/178985290798926714612116641321538518584253564361188881421996958717760000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (737660226317/80000000000 : Rat)
theorem core_eq : coreData 169 = base := by
  unfold coreData; simp only [show 169<NP by decide,ite_true,FM06.Chunk0After8195Sum_169.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((513412959658+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,264848099456), (3,170417765319), (5,107386346953), (7,91284610415), (11,73242307021), (13,67497446222), (17,59193311090), (19,56058466502), (23,51060395348), (29,45597650958), (31,44138077748), (37,40492899489), (41,38518285212), (43,37636401847), (47,36043144153), (53,33995667200), (59,32268213248), (61,31746960947), (67,30330872785), (71,29485045389), (73,29088579376), (79,27988250017), (83,27321224083), (89,26405152133), (97,25315950591), (101,24818350232), (103,24583543920), (107,24125690771), (109,23908130629), (113,23488679137), (127,22172238035), (131,21834096607), (137,21355364586), (139,21203595040), (149,20482639537), (151,20346106007), (157,19956122851), (163,19583651783), (167,19349808851)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 9831 10087 513412959658 weights = [9834, 9840, 9870, 9894, 9900, 9906, 9912, 9918, 9930, 9954, 9960, 9966, 9990, 9996, 10010, 10020, 10032, 10038, 10050, 10062, 10074, 10080] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 9831≤q) (hi : q<10087) : sumDiv q (wList anchor) 0 ≤ 513412959658 ∨ Ankeny.Checker.checkGen q 169=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=513412959658) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q9834.fallback
    · exact Q9840.fallback
    · exact Q9870.fallback
    · exact Q9894.fallback
    · exact Q9900.fallback
    · exact Q9906.fallback
    · exact Q9912.fallback
    · exact Q9918.fallback
    · exact Q9930.fallback
    · exact Q9954.fallback
    · exact Q9960.fallback
    · exact Q9966.fallback
    · exact Q9990.fallback
    · exact Q9996.fallback
    · exact Q10010.fallback
    · exact Q10020.fallback
    · exact Q10032.fallback
    · exact Q10038.fallback
    · exact Q10050.fallback
    · exact Q10062.fallback
    · exact Q10074.fallback
    · exact Q10080.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 10087 10101 513412959658 weights = [10098] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 10087≤q) (hi : q<10101) : sumDiv q (wList anchor) 0 ≤ 513412959658 ∨ Ankeny.Checker.checkGen q 169=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=513412959658) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q10098.fallback
theorem family (q : Nat) (lo : 9831≤q) (hi : q<10101) : sumDiv q (wList anchor) 0 ≤ 513412959658 ∨ Ankeny.Checker.checkGen q 169=true := by
  by_cases bound0 : q < 10087
  · exact familyPart0 q (by omega) bound0
  · exact familyPart1 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨9831,9840,13581,13582⟩, ⟨9840,9849,13582,13584⟩, ⟨9849,9858,13584,13585⟩, ⟨9858,9867,13585,13586⟩, ⟨9867,9876,13586,13588⟩, ⟨9876,9885,13588,13589⟩, ⟨9885,9894,13589,13590⟩, ⟨9894,9903,13590,13592⟩, ⟨9903,9912,13592,13593⟩, ⟨9912,9921,13593,13594⟩, ⟨9921,9930,13594,13596⟩, ⟨9930,9939,13596,13597⟩, ⟨9939,9948,13597,13598⟩, ⟨9948,9957,13598,13600⟩, ⟨9957,9966,13600,13601⟩, ⟨9966,9975,13601,13602⟩, ⟨9975,9984,13602,13604⟩, ⟨9984,9993,13604,13605⟩, ⟨9993,10002,13605,13606⟩, ⟨10002,10011,13606,13608⟩, ⟨10011,10020,13608,13609⟩, ⟨10020,10029,13609,13610⟩, ⟨10029,10038,13610,13612⟩, ⟨10038,10047,13612,13613⟩, ⟨10047,10056,13613,13614⟩, ⟨10056,10065,13614,13616⟩, ⟨10065,10074,13616,13617⟩, ⟨10074,10083,13617,13618⟩, ⟨10083,10092,13618,13620⟩, ⟨10092,10101,13620,13621⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 9831 10101) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After8195.N169
namespace FM06.Chunk0After8195Sum_170
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_21 : terms 170 entries 0 21 = (710722922877955531/300984320000000000 : Rat) := by
  decide +kernel
theorem s_21_21 : terms 170 entries 21 21 = (455824462617300724149943/819055339008000000000000 : Rat) := by
  decide +kernel
theorem s_0_42 : terms 170 entries 0 42 = (4132108343628183508426768297/1416146681144832000000000000 : Rat) := by
  rw [terms_split 170 entries 0 21 21, s_0_21, s_21_21]
  decide +kernel
theorem s_42_21 : terms 170 entries 42 21 = (102405521595436787338437/349817179801600000000000 : Rat) := by
  decide +kernel
theorem s_63_22 : terms 170 entries 63 22 = (46486355004146214302191/262309291430400000000000 : Rat) := by
  decide +kernel
theorem s_42_43 : terms 170 entries 42 43 = (3369034798052029154592554243160593/7168773169057697722828800000000000 : Rat) := by
  rw [terms_split 170 entries 42 21 22, s_42_21, s_63_22]
  decide +kernel
theorem s_0_85 : terms 170 entries 0 85 = (1881630496835827954842343194854524660934769619/555411542106594575198388673396224000000000000 : Rat) := by
  rw [terms_split 170 entries 0 42 43, s_0_42, s_42_43]
  decide +kernel
theorem s_85_21 : terms 170 entries 85 21 = (12594567963177927332229/156339679539200000000000 : Rat) := by
  decide +kernel
theorem s_106_22 : terms 170 entries 106 22 = (5161500229768944256326447/80126101327360000000000000 : Rat) := by
  decide +kernel
theorem s_85_43 : terms 170 entries 85 43 = (260814125783476069610689465591857/1799013241648226412160000000000000 : Rat) := by
  rw [terms_split 170 entries 85 21 22, s_85_21, s_106_22]
  decide +kernel
theorem s_128_21 : terms 170 entries 128 21 = (101265767133426475833/4342657126400000000000 : Rat) := by
  decide +kernel
theorem s_149_22 : terms 170 entries 149 22 = (346278531302914302510877623/28288018431080345600000000000 : Rat) := by
  decide +kernel
theorem s_128_43 : terms 170 entries 128 43 = (250940763947023478645130033968229/7056822428278125578516480000000000 : Rat) := by
  rw [terms_split 170 entries 128 21 22, s_128_21, s_149_22]
  decide +kernel
theorem s_85_86 : terms 170 entries 85 86 = (26332315368228437168512638957666366025892052475947759/145856123534381197499366738592409722033920000000000000 : Rat) := by
  rw [terms_split 170 entries 85 43 43, s_85_43, s_128_43]
  decide +kernel
theorem s_0_171 : terms 170 entries 0 171 = (5109456343298404397720966922348047657767888896320965603273050015103746227204239171/1431882326391413716896933130572308148674028514889511051375975669742080000000000000 : Rat) := by
  rw [terms_split 170 entries 0 85 86, s_0_85, s_85_86]
  decide +kernel
theorem cesaro : cesLo 170 = (5109456343298404397720966922348047657767888896320965603273050015103746227204239171/1431882326391413716896933130572308148674028514889511051375975669742080000000000000 : Rat) := by
  rw [ces_terms_cap 170 700 (by decide), primes_eq, entries_eq]
  exact s_0_171
end FM06.Chunk0After8195Sum_170
namespace FM06.Lower.C0.Chunk0After8195.N170
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨170, (6835879/524288 : Rat), (13671759/1048576 : Rat), (52589076569361/10240000000000 : Rat), (205453156559/40000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (5109456343298404397720966922348047657767888896320965603273050015103746227204239171/1431882326391413716896933130572308148674028514889511051375975669742080000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1477594841821/160000000000 : Rat)
theorem core_eq : coreData 170 = base := by
  unfold coreData; simp only [show 170<NP by decide,ite_true,FM06.Chunk0After8195Sum_170.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((517097327049+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,265437699276), (3,170825805268), (5,107634709903), (7,91502362908), (11,73425768307), (13,67669978709), (17,59350018027), (19,56209185629), (23,51201546432), (29,45728294155), (31,44265902349), (37,40613654447), (41,38635189965), (43,37751581035), (47,36155195885), (53,34103678238), (59,32372792217), (61,31850499758), (67,30431573299), (71,29584041286), (73,29186773656), (79,28084210032), (83,27415822422), (89,26497870643), (97,25406417874), (101,24907782536), (103,24672486803), (107,24213675435), (109,23995658907), (113,23575324749), (127,22256089125), (131,21917223576), (137,21437461864), (139,21285364900), (149,20562844290), (151,20426012591), (157,20035175748), (163,19661884291), (167,19427524933)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 10101 10245 517097327049 weights = [10110, 10122, 10140, 10146, 10164, 10170, 10200, 10206, 10212, 10218, 10230] := by decide +kernel
theorem family (q : Nat) (lo : 10101≤q) (hi : q<10245) :
    sumDiv q (wList anchor) 0 ≤ 517097327049 ∨ Ankeny.Checker.checkGen q 170=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=517097327049) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q10110.fallback
    · exact Q10122.fallback
    · exact Q10140.fallback
    · exact Q10146.fallback
    · exact Q10164.fallback
    · exact Q10170.fallback
    · exact Q10200.fallback
    · exact Q10206.fallback
    · exact Q10212.fallback
    · exact Q10218.fallback
    · exact Q10230.fallback
def rowData : List FM06.LowerRows.Row := [⟨10101,10110,13621,13622⟩, ⟨10110,10119,13622,13624⟩, ⟨10119,10128,13624,13625⟩, ⟨10128,10137,13625,13626⟩, ⟨10137,10146,13626,13628⟩, ⟨10146,10155,13628,13629⟩, ⟨10155,10164,13629,13630⟩, ⟨10164,10173,13630,13631⟩, ⟨10173,10182,13631,13633⟩, ⟨10182,10191,13633,13634⟩, ⟨10191,10200,13634,13635⟩, ⟨10200,10209,13635,13637⟩, ⟨10209,10218,13637,13638⟩, ⟨10218,10227,13638,13639⟩, ⟨10227,10236,13639,13641⟩, ⟨10236,10245,13641,13642⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 10101 10245) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After8195.N170
