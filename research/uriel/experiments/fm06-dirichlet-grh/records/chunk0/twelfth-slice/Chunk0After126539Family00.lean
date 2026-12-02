import FamilyRows
import Chunk0After126539Lift00
namespace FM06.Chunk0After126539Sum_276
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_17 : terms 276 entries 0 17 = (225489564547345603/107161600000000000 : Rat) := by
  decide +kernel
theorem s_17_17 : terms 276 entries 17 17 = (662095682478074408819/892038144000000000000 : Rat) := by
  decide +kernel
theorem s_0_34 : terms 276 entries 0 34 = (5314385260500484187398027/1867035835392000000000000 : Rat) := by
  rw [terms_split 276 entries 0 17 17, s_0_17, s_17_17]
  decide +kernel
theorem s_34_17 : terms 276 entries 34 17 = (202392012664883753329/602237640704000000000 : Rat) := by
  decide +kernel
theorem s_51_18 : terms 276 entries 51 18 = (671774300328011373413/3009957140480000000000 : Rat) := by
  decide +kernel
theorem s_34_35 : terms 276 entries 34 35 = (21521719034729690674466932593/38483132789207572480000000000 : Rat) := by
  rw [terms_split 276 entries 34 17 18, s_34_17, s_51_18]
  decide +kernel
theorem s_0_69 : terms 276 entries 0 69 = (18552868906335378372472135093140240133/5447625616841717046087168000000000000 : Rat) := by
  rw [terms_split 276 entries 0 34 35, s_0_34, s_34_35]
  decide +kernel
theorem s_69_17 : terms 276 entries 69 17 = (50168235884803355847889/288148714168320000000000 : Rat) := by
  decide +kernel
theorem s_86_17 : terms 276 entries 86 17 = (76991429466088110257/821430640640000000000 : Rat) := by
  decide +kernel
theorem s_69_34 : terms 276 entries 69 34 = (1682306904542789646938955871/6281159319773144064000000000 : Rat) := by
  rw [terms_split 276 entries 69 17 17, s_69_17, s_86_17]
  decide +kernel
theorem s_103_17 : terms 276 entries 103 17 = (1351528328114748613397/12788326854656000000000 : Rat) := by
  decide +kernel
theorem s_120_18 : terms 276 entries 120 18 = (234133287155751300689793/2952473891840000000000000 : Rat) := by
  decide +kernel
theorem s_103_35 : terms 276 entries 103 35 = (74139405427816527303736047382751/400785508223167738880000000000000 : Rat) := by
  rw [terms_split 276 entries 103 17 18, s_103_17, s_120_18]
  decide +kernel
theorem s_69_69 : terms 276 entries 69 69 = (48400375555787002712537439944103567284414768857/106886787967304946984809610534620160000000000000 : Rat) := by
  rw [terms_split 276 entries 69 34 35, s_69_34, s_103_35]
  decide +kernel
theorem s_0_138 : terms 276 entries 0 138 = (63596118962837957050518247673823562676134168226472020478613646833577/16482087982128040962170407872570052884861905738743464960000000000000 : Rat) := by
  rw [terms_split 276 entries 0 69 69, s_0_69, s_69_69]
  decide +kernel
theorem s_138_17 : terms 276 entries 138 17 = (141772218015387562583/2946224250880000000000 : Rat) := by
  decide +kernel
theorem s_155_17 : terms 276 entries 155 17 = (6078054472536585837321/136084359077888000000000 : Rat) := by
  decide +kernel
theorem s_138_34 : terms 276 entries 138 34 = (49359254135571765733027352431/531981146612728616960000000000 : Rat) := by
  rw [terms_split 276 entries 138 17 17, s_138_17, s_155_17]
  decide +kernel
theorem s_172_17 : terms 276 entries 172 17 = (951857996659931743/30522449920000000000 : Rat) := by
  decide +kernel
theorem s_189_18 : terms 276 entries 189 18 = (10810913482961028827959/340359417313280000000000 : Rat) := by
  decide +kernel
theorem s_172_35 : terms 276 entries 172 35 = (2776619388932112619794293991/44109219046131834880000000000 : Rat) := by
  rw [terms_split 276 entries 172 17 18, s_172_17, s_189_18]
  decide +kernel
theorem s_138_69 : terms 276 entries 138 69 = (15515910830718677021912692556920155981129107/99631763435603011072805800373002240000000000 : Rat) := by
  rw [terms_split 276 entries 138 34 35, s_138_34, s_172_35]
  decide +kernel
theorem s_207_17 : terms 276 entries 207 17 = (235586024932275837/22163845120000000000 : Rat) := by
  decide +kernel
theorem s_224_18 : terms 276 entries 224 18 = (11754597089677222922658071/657233948274810880000000000 : Rat) := by
  decide +kernel
theorem s_207_35 : terms 276 entries 207 35 = (881798154441695829342226485077/30924828968174676336640000000000 : Rat) := by
  rw [terms_split 276 entries 207 17 18, s_207_17, s_224_18]
  decide +kernel
theorem s_242_17 : terms 276 entries 242 17 = (3459485490700966169/820405186560000000000 : Rat) := by
  decide +kernel
theorem s_259_18 : terms 276 entries 259 18 = (8578517719447721293/4515492362240000000000 : Rat) := by
  decide +kernel
theorem s_242_35 : terms 276 entries 242 35 = (96208987519412724216451607/15729166753794846720000000000 : Rat) := by
  rw [terms_split 276 entries 242 17 18, s_242_17, s_259_18]
  decide +kernel
theorem s_207_70 : terms 276 entries 207 70 = (35761711741340578711525556859573776072673623/1032654958544932305117884573715947520000000000 : Rat) := by
  rw [terms_split 276 entries 207 35 35, s_207_35, s_242_35]
  decide +kernel
theorem s_138_139 : terms 276 entries 138 139 = (1299357847790801520371221497972879423255727431930989964136470531367288747/6825669963030682745625684958838274615645335957692397541152924160000000000 : Rat) := by
  rw [terms_split 276 entries 138 69 70, s_138_69, s_207_70]
  decide +kernel
theorem s_0_277 : terms 276 entries 0 277 = (66120611723326247537366551113233181744266594262510960273767355963544331346332402705892692784483733177210447249320830909210567/16330664261026390881708700018887985253087887361917876264610940873064940375048854467779504943287580990341094620160000000000000 : Rat) := by
  rw [terms_split 276 entries 0 138 139, s_0_138, s_138_139]
  decide +kernel
theorem cesaro : cesLo 276 = (66120611723326247537366551113233181744266594262510960273767355963544331346332402705892692784483733177210447249320830909210567/16330664261026390881708700018887985253087887361917876264610940873064940375048854467779504943287580990341094620160000000000000 : Rat) := by
  rw [ces_terms_cap 276 700 (by decide), primes_eq, entries_eq]
  exact s_0_277
end FM06.Chunk0After126539Sum_276
namespace FM06.Lower.C0.Chunk0After126539.N276
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨276, (4355063/262144 : Rat), (17420253/1048576 : Rat), (57552010380309/10240000000000 : Rat), (56209904193/10000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (66120611723326247537366551113233181744266594262510960273767355963544331346332402705892692784483733177210447249320830909210567/16330664261026390881708700018887985253087887361917876264610940873064940375048854467779504943287580990341094620160000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1883085942589/160000000000 : Rat)
theorem core_eq : coreData 276 = base := by
  unfold coreData; simp only [show 276<NP by decide,ite_true,FM06.Chunk0After126539Sum_276.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((764573433540+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,318158367865), (3,206856264813), (5,129751444662), (7,110825487622), (11,89632835777), (13,82888070993), (17,73140657037), (19,69461444028), (23,63596051407), (29,57184569007), (31,55471389390), (37,51191648203), (41,48872637525), (43,47836631682), (47,45964538839), (53,43557864232), (59,41526141064), (61,40912929912), (67,39246101478), (71,38250062950), (73,37783025840), (79,36486330932), (83,35699834725), (89,34619100221), (97,33333145628), (101,32745285348), (103,32467751763), (107,31926508484), (109,31669212814), (113,31173006133), (127,29614187852), (131,29213383147), (137,28645616039), (139,28465537010), (149,27609574948), (151,27447366939), (157,26983843596), (163,26540848924), (167,26262581703), (173,25855142866), (179,25471629226), (181,25348907924), (191,24753729014), (193,24641783226), (197,24421082780), (199,24312270363), (211,23690199783), (223,23116805897), (227,22936539343), (229,22847454065), (233,22674929542), (239,22419137571), (241,22337516508), (251,21938002168), (257,21708355496), (263,21486790232), (269,21269427509), (271,21199065679)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 126539 126795 764573433540 weights = [126540, 126630, 126672] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 126539≤q) (hi : q<126795) : sumDiv q (wList anchor) 0 ≤ 764573433540 ∨ Ankeny.Checker.checkGen q 276=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=764573433540) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q126540.fallback
    · exact Q126630.fallback
    · exact Q126672.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 126795 127051 764573433540 weights = [126840, 127050] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 126795≤q) (hi : q<127051) : sumDiv q (wList anchor) 0 ≤ 764573433540 ∨ Ankeny.Checker.checkGen q 276=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=764573433540) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q126840.fallback
    · exact Q127050.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 127051 127307 764573433540 weights = [127260] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 127051≤q) (hi : q<127307) : sumDiv q (wList anchor) 0 ≤ 764573433540 ∨ Ankeny.Checker.checkGen q 276=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=764573433540) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q127260.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 127307 127563 764573433540 weights = [127380, 127470, 127512, 127530] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 127307≤q) (hi : q<127563) : sumDiv q (wList anchor) 0 ≤ 764573433540 ∨ Ankeny.Checker.checkGen q 276=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=764573433540) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q127380.fallback
    · exact Q127470.fallback
    · exact Q127512.fallback
    · exact Q127530.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 127563 127819 764573433540 weights = [127650, 127680, 127710] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 127563≤q) (hi : q<127819) : sumDiv q (wList anchor) 0 ≤ 764573433540 ∨ Ankeny.Checker.checkGen q 276=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=764573433540) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q127650.fallback
    · exact Q127680.fallback
    · exact Q127710.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 127819 128075 764573433540 weights = [127890, 127920, 128040] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 127819≤q) (hi : q<128075) : sumDiv q (wList anchor) 0 ≤ 764573433540 ∨ Ankeny.Checker.checkGen q 276=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=764573433540) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q127890.fallback
    · exact Q127920.fallback
    · exact Q128040.fallback
theorem candidates_eq6 : FM06.Chunk0.CRT.budgetMisses 128075 128331 764573433540 weights = [128100, 128310] := by decide +kernel
theorem familyPart6 (q : Nat) (lo : 128075≤q) (hi : q<128331) : sumDiv q (wList anchor) 0 ≤ 764573433540 ∨ Ankeny.Checker.checkGen q 276=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=764573433540) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq6] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q128100.fallback
    · exact Q128310.fallback
theorem candidates_eq7 : FM06.Chunk0.CRT.budgetMisses 128331 128587 764573433540 weights = [128340, 128478, 128520] := by decide +kernel
theorem familyPart7 (q : Nat) (lo : 128331≤q) (hi : q<128587) : sumDiv q (wList anchor) 0 ≤ 764573433540 ∨ Ankeny.Checker.checkGen q 276=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=764573433540) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq7] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q128340.fallback
    · exact Q128478.fallback
    · exact Q128520.fallback
theorem candidates_eq8 : FM06.Chunk0.CRT.budgetMisses 128587 128843 764573433540 weights = [128700, 128730] := by decide +kernel
theorem familyPart8 (q : Nat) (lo : 128587≤q) (hi : q<128843) : sumDiv q (wList anchor) 0 ≤ 764573433540 ∨ Ankeny.Checker.checkGen q 276=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=764573433540) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq8] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q128700.fallback
    · exact Q128730.fallback
theorem candidates_eq9 : FM06.Chunk0.CRT.budgetMisses 128843 129099 764573433540 weights = [128898, 128940, 129030] := by decide +kernel
theorem familyPart9 (q : Nat) (lo : 128843≤q) (hi : q<129099) : sumDiv q (wList anchor) 0 ≤ 764573433540 ∨ Ankeny.Checker.checkGen q 276=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=764573433540) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq9] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q128898.fallback
    · exact Q128940.fallback
    · exact Q129030.fallback
theorem candidates_eq10 : FM06.Chunk0.CRT.budgetMisses 129099 129148 764573433540 weights = [] := by decide +kernel
theorem familyPart10 (q : Nat) (lo : 129099≤q) (hi : q<129148) : sumDiv q (wList anchor) 0 ≤ 764573433540 ∨ Ankeny.Checker.checkGen q 276=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=764573433540) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq10] at bad
    simp at bad
theorem family (q : Nat) (lo : 126539≤q) (hi : q<129148) : sumDiv q (wList anchor) 0 ≤ 764573433540 ∨ Ankeny.Checker.checkGen q 276=true := by
  by_cases bound0 : q < 126795
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 127051
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 127307
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 127563
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 127819
          · exact familyPart4 q (by omega) bound4
          · by_cases bound5 : q < 128075
            · exact familyPart5 q (by omega) bound5
            · by_cases bound6 : q < 128331
              · exact familyPart6 q (by omega) bound6
              · by_cases bound7 : q < 128587
                · exact familyPart7 q (by omega) bound7
                · by_cases bound8 : q < 128843
                  · exact familyPart8 q (by omega) bound8
                  · by_cases bound9 : q < 129099
                    · exact familyPart9 q (by omega) bound9
                    · exact familyPart10 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨126539,126662,17356,17357⟩, ⟨126662,126785,17357,17358⟩, ⟨126785,126908,17358,17360⟩, ⟨126908,127031,17360,17361⟩, ⟨127031,127155,17361,17363⟩, ⟨127155,127279,17363,17364⟩, ⟨127279,127403,17364,17366⟩, ⟨127403,127527,17366,17367⟩, ⟨127527,127651,17367,17368⟩, ⟨127651,127775,17368,17370⟩, ⟨127775,127899,17370,17371⟩, ⟨127899,128023,17371,17373⟩, ⟨128023,128148,17373,17374⟩, ⟨128148,128273,17374,17376⟩, ⟨128273,128398,17376,17377⟩, ⟨128398,128523,17377,17378⟩, ⟨128523,128648,17378,17380⟩, ⟨128648,128773,17380,17381⟩, ⟨128773,128898,17381,17383⟩, ⟨128898,129023,17383,17384⟩, ⟨129023,129148,17384,17386⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 126539 129148) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After126539.N276
namespace FM06.Chunk0After126539Sum_277
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_17 : terms 277 entries 0 17 = (1357953168946538291/645299200000000000 : Rat) := by
  decide +kernel
theorem s_17_17 : terms 277 entries 17 17 = (527454054567957153524003/710396876928000000000000 : Rat) := by
  decide +kernel
theorem s_0_34 : terms 277 entries 0 34 = (46009538924426072122013297/16161528950112000000000000 : Rat) := by
  rw [terms_split 277 entries 0 17 17, s_0_17, s_17_17]
  decide +kernel
theorem s_34_17 : terms 277 entries 34 17 = (1524440754929081421627/4533147458560000000000 : Rat) := by
  decide +kernel
theorem s_51_18 : terms 277 entries 51 18 = (2024646513219276284181/9062588346880000000000 : Rat) := by
  decide +kernel
theorem s_34_35 : terms 277 entries 34 35 = (32425259782563700000136979201/57933846644622269440000000000 : Rat) := by
  rw [terms_split 277 entries 34 17 18, s_34_17, s_51_18]
  decide +kernel
theorem s_0_69 : terms 277 entries 0 69 = (1285114486739413304989741307886682409029/377248073966288905441536384000000000000 : Rat) := by
  rw [terms_split 277 entries 0 34 35, s_0_34, s_34_35]
  decide +kernel
theorem s_69_17 : terms 277 entries 69 17 = (37814816486086995452519/216894548436480000000000 : Rat) := by
  decide +kernel
theorem s_86_18 : terms 277 entries 86 18 = (3890187325331769827547/31842714141440000000000 : Rat) := by
  decide +kernel
theorem s_69_35 : terms 277 entries 69 35 = (5775854058378364591755029167007/19479103973092127531520000000000 : Rat) := by
  rw [terms_split 277 entries 69 17 18, s_69_17, s_86_18]
  decide +kernel
theorem s_104_17 : terms 277 entries 104 17 = (145171206884030303499/1869125442560000000000 : Rat) := by
  decide +kernel
theorem s_121_18 : terms 277 entries 121 18 = (176798343880954490461227/2222378445760000000000000 : Rat) := by
  decide +kernel
theorem s_104_35 : terms 277 entries 104 35 = (920977611510603012738900220851/5857829557715146880000000000000 : Rat) := by
  rw [terms_split 277 entries 104 17 18, s_104_17, s_121_18]
  decide +kernel
theorem s_69_70 : terms 277 entries 69 70 = (73011320052632638587391713606563597404730709121/160911088407301469102131859337444480000000000000 : Rat) := by
  rw [terms_split 277 entries 69 35 35, s_69_35, s_104_35]
  decide +kernel
theorem s_0_139 : terms 277 entries 0 139 = (137689760229122912802410821988555779726883980534076274340962967983193/35668268523823963644696898286733630071146467887749529640000000000000 : Rat) := by
  rw [terms_split 277 entries 0 69 70, s_0_69, s_69_70]
  decide +kernel
theorem s_139_17 : terms 277 entries 139 17 = (214296427305631360521/4435348464640000000000 : Rat) := by
  decide +kernel
theorem s_156_17 : terms 277 entries 156 17 = (45989487314245413692451/1024330637624320000000000 : Rat) := by
  decide +kernel
theorem s_139_34 : terms 277 entries 139 34 = (74650587695208544309510119741/800862921802857754880000000000 : Rat) := by
  rw [terms_split 277 entries 139 17 17, s_139_17, s_156_17]
  decide +kernel
theorem s_173_17 : terms 277 entries 173 17 = (1442299026837273309/45949557760000000000 : Rat) := by
  decide +kernel
theorem s_190_18 : terms 277 entries 190 18 = (32832938826031256422167/1024777810823680000000000 : Rat) := by
  decide +kernel
theorem s_173_35 : terms 277 entries 173 35 = (4211833058287306575656492667/66403552585752816640000000000 : Rat) := by
  rw [terms_split 277 entries 173 17 18, s_173_17, s_190_18]
  decide +kernel
theorem s_139_69 : terms 277 entries 139 69 = (4698874748861671459673548814011760762972259/29997824425719602246920876851436544000000000 : Rat) := by
  rw [terms_split 277 entries 139 34 35, s_139_34, s_173_35]
  decide +kernel
theorem s_208_17 : terms 277 entries 208 17 = (71870968584756567/6673244672000000000 : Rat) := by
  decide +kernel
theorem s_225_18 : terms 277 entries 225 18 = (2256085960186537165104891/123677855755518080000000000 : Rat) := by
  decide +kernel
theorem s_208_35 : terms 277 entries 208 35 = (675323242865063948549909238327/23277656587457568872960000000000 : Rat) := by
  rw [terms_split 277 entries 208 17 18, s_208_17, s_225_18]
  decide +kernel
theorem s_243_17 : terms 277 entries 243 17 = (2166345730443106673/494026601472000000000 : Rat) := by
  decide +kernel
theorem s_260_18 : terms 277 entries 260 18 = (57621419220794612937/27191117050880000000000 : Rat) := by
  decide +kernel
theorem s_243_35 : terms 277 entries 243 35 = (154014613603471886236745549/23679234732615068160000000000 : Rat) := by
  rw [terms_split 277 entries 243 17 18, s_243_17, s_260_18]
  decide +kernel
theorem s_208_70 : terms 277 entries 208 70 = (6901595242379376098612479223618169553934107/194324336628360223177754094374536320000000000 : Rat) := by
  rw [terms_split 277 entries 208 35 35, s_208_35, s_243_35]
  decide +kernel
theorem s_139_139 : terms 277 entries 139 139 = (31592355618529312246762734678144825059313544267611733117937143667863769623/164409615631260793090288237704191484220326787850503836426031303680000000000 : Rat) := by
  rw [terms_split 277 entries 139 69 70, s_139_69, s_208_70]
  decide +kernel
theorem s_0_278 : terms 277 entries 0 278 = (2291451176672799158819188087086712132580229071814036603038302780575070963660913632732200101839395932637421105131787650830535523/565449250038038784279163738153996489388168099906406465662153827729873560486066585946865358661332491790560401223040000000000000 : Rat) := by
  rw [terms_split 277 entries 0 139 139, s_0_139, s_139_139]
  decide +kernel
theorem cesaro : cesLo 277 = (2291451176672799158819188087086712132580229071814036603038302780575070963660913632732200101839395932637421105131787650830535523/565449250038038784279163738153996489388168099906406465662153827729873560486066585946865358661332491790560401223040000000000000 : Rat) := by
  rw [ces_terms_cap 277 700 (by decide), primes_eq, entries_eq]
  exact s_0_278
end FM06.Chunk0After126539Sum_277
namespace FM06.Lower.C0.Chunk0After126539.N277
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨277, (8725891/524288 : Rat), (17451783/1048576 : Rat), (14396666934831/2560000000000 : Rat), (899899988323/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (2291451176672799158819188087086712132580229071814036603038302780575070963660913632732200101839395932637421105131787650830535523/565449250038038784279163738153996489388168099906406465662153827729873560486066585946865358661332491790560401223040000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1885468636023/160000000000 : Rat)
theorem core_eq : coreData 277 = base := by
  unfold coreData; simp only [show 277<NP by decide,ite_true,FM06.Chunk0After126539Sum_277.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((767533599015+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,318579810900), (3,207139441525), (5,129927265066), (7,110978341181), (11,89760184897), (13,83007360397), (17,73248352696), (19,69564781574), (23,63692467214), (29,57273446015), (31,55558258848), (37,51273507850), (41,48951788626), (43,47914572662), (47,46040294886), (53,43630814950), (59,41596722719), (61,40982797834), (67,39314024977), (71,38316824956), (73,37849242763), (79,36551034090), (83,35763618727), (89,34681619783), (97,33394158284), (101,32805608468), (103,32527748064), (107,31985869310), (109,31728270673), (113,31231479618), (127,29670821684), (131,29269542645), (137,28701102228), (139,28520809128), (149,27663829051), (151,27501427859), (157,27037350889), (163,26593826648), (167,26315225562), (173,25907298085), (179,25523322929), (181,25400453602), (191,24804556454), (193,24692475070), (197,24471507215), (199,24362562909), (211,23739736447), (223,23165642716), (227,22985155385), (229,22895960941), (233,22723224576), (239,22467118355), (241,22385396743), (251,21985389617), (257,21755458908), (263,21533618971), (269,21315986383), (271,21245537031), (277,21040344253)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 129148 129404 767533599015 weights = [129150, 129360] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 129148≤q) (hi : q<129404) : sumDiv q (wList anchor) 0 ≤ 767533599015 ∨ Ankeny.Checker.checkGen q 277=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=767533599015) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q129150.fallback
    · exact Q129360.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 129404 129660 767533599015 weights = [129480] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 129404≤q) (hi : q<129660) : sumDiv q (wList anchor) 0 ≤ 767533599015 ∨ Ankeny.Checker.checkGen q 277=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=767533599015) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q129480.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 129660 129916 767533599015 weights = [129690, 129780, 129870] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 129660≤q) (hi : q<129916) : sumDiv q (wList anchor) 0 ≤ 767533599015 ∨ Ankeny.Checker.checkGen q 277=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=767533599015) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q129690.fallback
    · exact Q129780.fallback
    · exact Q129870.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 129916 130172 767533599015 weights = [129948, 130020] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 129916≤q) (hi : q<130172) : sumDiv q (wList anchor) 0 ≤ 767533599015 ∨ Ankeny.Checker.checkGen q 277=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=767533599015) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q129948.fallback
    · exact Q130020.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 130172 130428 767533599015 weights = [130200, 130284, 130350, 130410, 130416] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 130172≤q) (hi : q<130428) : sumDiv q (wList anchor) 0 ≤ 767533599015 ∨ Ankeny.Checker.checkGen q 277=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=767533599015) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q130200.fallback
    · exact Q130284.fallback
    · exact Q130350.fallback
    · exact Q130410.fallback
    · exact Q130416.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 130428 130684 767533599015 weights = [130650] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 130428≤q) (hi : q<130684) : sumDiv q (wList anchor) 0 ≤ 767533599015 ∨ Ankeny.Checker.checkGen q 277=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=767533599015) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q130650.fallback
theorem candidates_eq6 : FM06.Chunk0.CRT.budgetMisses 130684 130940 767533599015 weights = [130830] := by decide +kernel
theorem familyPart6 (q : Nat) (lo : 130684≤q) (hi : q<130940) : sumDiv q (wList anchor) 0 ≤ 767533599015 ∨ Ankeny.Checker.checkGen q 277=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=767533599015) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq6] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q130830.fallback
theorem candidates_eq7 : FM06.Chunk0.CRT.budgetMisses 130940 131072 767533599015 weights = [131040] := by decide +kernel
theorem familyPart7 (q : Nat) (lo : 130940≤q) (hi : q<131072) : sumDiv q (wList anchor) 0 ≤ 767533599015 ∨ Ankeny.Checker.checkGen q 277=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=767533599015) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq7] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q131040.fallback
theorem family (q : Nat) (lo : 129148≤q) (hi : q<131072) : sumDiv q (wList anchor) 0 ≤ 767533599015 ∨ Ankeny.Checker.checkGen q 277=true := by
  by_cases bound0 : q < 129404
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 129660
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 129916
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 130172
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 130428
          · exact familyPart4 q (by omega) bound4
          · by_cases bound5 : q < 130684
            · exact familyPart5 q (by omega) bound5
            · by_cases bound6 : q < 130940
              · exact familyPart6 q (by omega) bound6
              · exact familyPart7 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨129148,129274,17386,17387⟩, ⟨129274,129400,17387,17389⟩, ⟨129400,129526,17389,17390⟩, ⟨129526,129652,17390,17391⟩, ⟨129652,129778,17391,17393⟩, ⟨129778,129904,17393,17394⟩, ⟨129904,130030,17394,17396⟩, ⟨130030,130156,17396,17397⟩, ⟨130156,130283,17397,17399⟩, ⟨130283,130410,17399,17400⟩, ⟨130410,130537,17400,17401⟩, ⟨130537,130664,17401,17403⟩, ⟨130664,130791,17403,17404⟩, ⟨130791,130918,17404,17406⟩, ⟨130918,131045,17406,17407⟩, ⟨131045,131072,17407,17408⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 129148 131072) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After126539.N277
