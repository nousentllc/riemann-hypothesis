import FamilyRows
import Chunk0After32803Lift04
namespace FM06.Chunk0After32803Sum_228
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_28 : terms 228 entries 0 28 = (2705953791611522994649/1038395904000000000000 : Rat) := by
  decide +kernel
theorem s_28_29 : terms 228 entries 28 29 = (70680560715131234733643483/118522069666488320000000000 : Rat) := by
  decide +kernel
theorem s_0_57 : terms 228 entries 0 57 = (144688986336456888475662074816977/45183576008607009792000000000000 : Rat) := by
  rw [terms_split 228 entries 0 28 29, s_0_28, s_28_29]
  decide +kernel
theorem s_57_28 : terms 228 entries 57 28 = (4487415291801095453763958303/14349577325841745920000000000 : Rat) := by
  decide +kernel
theorem s_85_29 : terms 228 entries 85 29 = (3218386323056326251551989511/18422671285900402688000000000 : Rat) := by
  decide +kernel
theorem s_57_57 : terms 228 entries 57 57 = (3311386211227967346114321283990678866218857/6793728057298319773090606164910080000000000 : Rat) := by
  rw [terms_split 228 entries 57 28 29, s_57_28, s_85_29]
  decide +kernel
theorem s_0_114 : terms 228 entries 0 114 = (121277701033198032337328959125914625093712754842176362616257/32869565521641210729026814124436891598422575872000000000000 : Rat) := by
  rw [terms_split 228 entries 0 57 57, s_0_57, s_57_57]
  decide +kernel
theorem s_114_28 : terms 228 entries 114 28 = (13290591518146522183042303/169510511920640000000000000 : Rat) := by
  decide +kernel
theorem s_142_29 : terms 228 entries 142 29 = (681885132387107788155814379/12646408239777095680000000000 : Rat) := by
  decide +kernel
theorem s_114_57 : terms 228 entries 114 57 = (728990912696884705647248940772531298317/5509095226876067271487144960000000000000 : Rat) := by
  rw [terms_split 228 entries 114 28 29, s_114_28, s_142_29]
  decide +kernel
theorem s_171_29 : terms 228 entries 171 29 = (255138438495941589782528043/7287610103273955328000000000 : Rat) := by
  decide +kernel
theorem s_200_29 : terms 228 entries 200 29 = (5252699694470387741/2078101391360000000000 : Rat) := by
  decide +kernel
theorem s_171_58 : terms 228 entries 171 58 = (14609456501611852884551936887319869/389195947144911591754915840000000000 : Rat) := by
  rw [terms_split 228 entries 171 29 29, s_171_29, s_200_29]
  decide +kernel
theorem s_114_115 : terms 228 entries 114 115 = (58498213245171956469814642802102608389015143561051421706909/344385654607759594054881142064922956342589921920000000000000 : Rat) := by
  rw [terms_split 228 entries 114 57 58, s_114_57, s_171_58]
  decide +kernel
theorem s_0_229 : terms 228 entries 0 229 = (1381867134134716149035548222449964298707947787149361288419917472509298172686347302930242153899301345893/358040449103082404746352982892456401463314468681813163853273965616629309318560598910480640000000000000 : Rat) := by
  rw [terms_split 228 entries 0 114 115, s_0_114, s_114_115]
  decide +kernel
theorem cesaro : cesLo 228 = (1381867134134716149035548222449964298707947787149361288419917472509298172686347302930242153899301345893/358040449103082404746352982892456401463314468681813163853273965616629309318560598910480640000000000000 : Rat) := by
  rw [ces_terms_cap 228 700 (by decide), primes_eq, entries_eq]
  exact s_0_229
end FM06.Chunk0After32803Sum_228
namespace FM06.Lower.C0.Chunk0After32803.N228
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨228, (7916575/524288 : Rat), (15833151/1048576 : Rat), (2779520193003/512000000000 : Rat), (868708365187/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1381867134134716149035548222449964298707947787149361288419917472509298172686347302930242153899301345893/358040449103082404746352982892456401463314468681813163853273965616629309318560598910480640000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (171229014507/16000000000 : Rat)
theorem core_eq : coreData 228 = base := by
  unfold coreData; simp only [show 228<NP by decide,ite_true,FM06.Chunk0After32803Sum_228.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((654760130437+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,296129359892), (3,191868038336), (5,120523526804), (7,102772688828), (11,82888467645), (13,76558257283), (17,67408389425), (19,63954248347), (23,58446998464), (29,52426596997), (31,50817797734), (37,46798953520), (41,44621322191), (43,43648544164), (47,41890750252), (53,39631122301), (59,37723807830), (61,37148149337), (67,35583679125), (71,34648890509), (73,34210616868), (79,32993895663), (83,32256017915), (89,31242242773), (97,30036214554), (101,29484983758), (103,29224798310), (107,28717363701), (109,28476181289), (113,28011082050), (127,26550376335), (131,26174910544), (137,25643132761), (139,25474496542), (149,24673044801), (151,24521194475), (157,24087344978), (163,23672778845), (167,23412425141), (173,23031257414), (179,22672554866), (181,22557790275), (191,22001289246), (193,21896642379), (197,21690348631), (199,21588647855), (211,21007366261), (223,20471780936), (227,20303445600)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 43372 43628 654760130437 weights = [43428, 43470, 43500, 43554, 43560] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 43372≤q) (hi : q<43628) : sumDiv q (wList anchor) 0 ≤ 654760130437 ∨ Ankeny.Checker.checkGen q 228=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=654760130437) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q43428.fallback
    · exact Q43470.fallback
    · exact Q43500.fallback
    · exact Q43554.fallback
    · exact Q43560.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 43628 43884 654760130437 weights = [43680, 43710, 43758, 43860] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 43628≤q) (hi : q<43884) : sumDiv q (wList anchor) 0 ≤ 654760130437 ∨ Ankeny.Checker.checkGen q 228=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=654760130437) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q43680.fallback
    · exact Q43710.fallback
    · exact Q43758.fallback
    · exact Q43860.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 43884 44140 654760130437 weights = [43890, 44022, 44070, 44100] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 43884≤q) (hi : q<44140) : sumDiv q (wList anchor) 0 ≤ 654760130437 ∨ Ankeny.Checker.checkGen q 228=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=654760130437) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q43890.fallback
    · exact Q44022.fallback
    · exact Q44070.fallback
    · exact Q44100.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 44140 44396 654760130437 weights = [44160, 44220, 44226, 44268, 44310, 44352, 44370] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 44140≤q) (hi : q<44396) : sumDiv q (wList anchor) 0 ≤ 654760130437 ∨ Ankeny.Checker.checkGen q 228=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=654760130437) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q44160.fallback
    · exact Q44220.fallback
    · exact Q44226.fallback
    · exact Q44268.fallback
    · exact Q44310.fallback
    · exact Q44352.fallback
    · exact Q44370.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 44396 44431 654760130437 weights = [44400] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 44396≤q) (hi : q<44431) : sumDiv q (wList anchor) 0 ≤ 654760130437 ∨ Ankeny.Checker.checkGen q 228=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=654760130437) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q44400.fallback
theorem family (q : Nat) (lo : 43372≤q) (hi : q<44431) : sumDiv q (wList anchor) 0 ≤ 654760130437 ∨ Ankeny.Checker.checkGen q 228=true := by
  by_cases bound0 : q < 43628
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 43884
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 44140
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 44396
        · exact familyPart3 q (by omega) bound3
        · exact familyPart4 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨43372,43414,15774,15775⟩, ⟨43414,43456,15775,15777⟩, ⟨43456,43498,15777,15778⟩, ⟨43498,43540,15778,15779⟩, ⟨43540,43582,15779,15781⟩, ⟨43582,43624,15781,15782⟩, ⟨43624,43666,15782,15784⟩, ⟨43666,43708,15784,15785⟩, ⟨43708,43750,15785,15787⟩, ⟨43750,43792,15787,15788⟩, ⟨43792,43834,15788,15789⟩, ⟨43834,43876,15789,15791⟩, ⟨43876,43918,15791,15792⟩, ⟨43918,43960,15792,15794⟩, ⟨43960,44002,15794,15795⟩, ⟨44002,44044,15795,15796⟩, ⟨44044,44087,15796,15798⟩, ⟨44087,44130,15798,15799⟩, ⟨44130,44173,15799,15801⟩, ⟨44173,44216,15801,15802⟩, ⟨44216,44259,15802,15804⟩, ⟨44259,44302,15804,15805⟩, ⟨44302,44345,15805,15806⟩, ⟨44345,44388,15806,15808⟩, ⟨44388,44431,15808,15809⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 43372 44431) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After32803.N228
namespace FM06.Chunk0After32803Sum_229
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_28 : terms 229 entries 0 28 = (154944440377313048068249/59448165504000000000000 : Rat) := by
  decide +kernel
theorem s_28_29 : terms 229 entries 28 29 = (26645694926923571734860987/44640713739516160000000000 : Rat) := by
  decide +kernel
theorem s_0_57 : terms 229 entries 0 57 = (4143046285479377889700092019101251/1293379863246375655296000000000000 : Rat) := by
  rw [terms_split 229 entries 0 28 29, s_0_28, s_28_29]
  decide +kernel
theorem s_57_29 : terms 229 entries 57 29 = (6773698428636157907783902919/21618771102748419840000000000 : Rat) := by
  decide +kernel
theorem s_86_29 : terms 229 entries 86 29 = (24329889362239397809021665717/138776043568131322880000000000 : Rat) := by
  decide +kernel
theorem s_57_58 : terms 229 entries 57 58 = (200055864809940148127717143339153846518479/409411506610872428430986529411686400000000 : Rat) := by
  rw [terms_split 229 entries 57 29 29, s_57_29, s_86_29]
  decide +kernel
theorem s_0_115 : terms 229 entries 0 115 = (6947378806625722769578037979696963961098430359328204968878357/1881782626113959314236785108624012044009692468672000000000000 : Rat) := by
  rw [terms_split 229 entries 0 57 58, s_0_57, s_57_58]
  decide +kernel
theorem s_115_28 : terms 229 entries 115 28 = (40284093973226534139104487/510761937234560000000000000 : Rat) := by
  decide +kernel
theorem s_143_29 : terms 229 entries 143 29 = (207495499829681317588048737/3810562482774940672000000000 : Rat) := by
  decide +kernel
theorem s_115_57 : terms 229 entries 115 57 = (553284193776052620590374757838132819717/4149943443929669095955776960000000000000 : Rat) := by
  rw [terms_split 229 entries 115 28 29, s_115_28, s_143_29]
  decide +kernel
theorem s_172_29 : terms 229 entries 172 29 = (1960442263608699569334012003/54896799791109729280000000000 : Rat) := by
  decide +kernel
theorem s_201_29 : terms 229 entries 201 29 = (8884020768031337613/3130823806720000000000 : Rat) := by
  decide +kernel
theorem s_172_58 : terms 229 entries 172 58 = (4520676596649044583466365992753373/117270884073927308568257536000000000 : Rat) := by
  rw [terms_split 229 entries 172 29 29, s_172_29, s_201_29]
  decide +kernel
theorem s_115_115 : terms 229 entries 115 115 = (713399620911553219095061366678842994938715351457848412636469/4150753416061944580977251659624597736971215374720000000000000 : Rat) := by
  rw [terms_split 229 entries 115 57 58, s_115_57, s_172_58]
  decide +kernel
theorem s_0_230 : terms 229 entries 0 230 = (158398342114469896027381865627367647286713938696642131120430833995132372942376711003146116018719302866561/40995631422302935343457416541186257967549506664067607261199869063104055916975188575250033280000000000000 : Rat) := by
  rw [terms_split 229 entries 0 115 115, s_0_115, s_115_115]
  decide +kernel
theorem cesaro : cesLo 229 = (158398342114469896027381865627367647286713938696642131120430833995132372942376711003146116018719302866561/40995631422302935343457416541186257967549506664067607261199869063104055916975188575250033280000000000000 : Rat) := by
  rw [ces_terms_cap 229 700 (by decide), primes_eq, entries_eq]
  exact s_0_230
end FM06.Chunk0After32803Sum_229
namespace FM06.Lower.C0.Chunk0After32803.N229
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨229, (7933917/524288 : Rat), (15867835/1048576 : Rat), (55638924162681/10240000000000 : Rat), (217366623729/40000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (158398342114469896027381865627367647286713938696642131120430833995132372942376711003146116018719302866561/40995631422302935343457416541186257967549506664067607261199869063104055916975188575250033280000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (343216158743/32000000000 : Rat)
theorem core_eq : coreData 229 = base := by
  unfold coreData; simp only [show 229<NP by decide,ite_true,FM06.Chunk0After32803Sum_229.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((657023475899+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,296632114587), (3,192214731686), (5,120735057809), (7,102958028441), (11,83044556063), (13,76705050645), (17,67541753860), (19,64082543175), (23,58567209328), (29,52537954957), (31,50926786872), (37,46902011365), (41,44721157725), (43,43746937051), (47,41986531777), (53,39723536972), (59,37813368261), (61,37236846435), (67,35670021694), (71,34733821513), (73,34294884515), (79,33076316599), (83,32337314733), (89,31321989508), (97,30114107895), (101,29562026319), (103,29301438253), (107,28793217130), (109,28551659993), (113,28085836653), (127,26622842621), (131,26246784820), (137,25714165682), (139,25545261942), (149,24742533520), (151,24590440277), (157,24155895074), (163,23740661356), (167,23479887212), (173,23098101597), (179,22738815543), (181,22623863854), (191,22066451613), (193,21961632864), (197,21754999554), (199,21653131010), (211,21070886434), (223,20534407445), (227,20365790001), (229,20282468908)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 44431 44687 657023475899 weights = [44460, 44520, 44550, 44574, 44640] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 44431≤q) (hi : q<44687) : sumDiv q (wList anchor) 0 ≤ 657023475899 ∨ Ankeny.Checker.checkGen q 229=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=657023475899) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q44460.fallback
    · exact Q44520.fallback
    · exact Q44550.fallback
    · exact Q44574.fallback
    · exact Q44640.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 44687 44943 657023475899 weights = [44730, 44772, 44814, 44850, 44880, 44940] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 44687≤q) (hi : q<44943) : sumDiv q (wList anchor) 0 ≤ 657023475899 ∨ Ankeny.Checker.checkGen q 229=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=657023475899) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q44730.fallback
    · exact Q44772.fallback
    · exact Q44814.fallback
    · exact Q44850.fallback
    · exact Q44880.fallback
    · exact Q44940.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 44943 45199 657023475899 weights = [44982, 45030, 45066, 45150] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 44943≤q) (hi : q<45199) : sumDiv q (wList anchor) 0 ≤ 657023475899 ∨ Ankeny.Checker.checkGen q 229=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=657023475899) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q44982.fallback
    · exact Q45030.fallback
    · exact Q45066.fallback
    · exact Q45150.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 45199 45455 657023475899 weights = [45210, 45240, 45276, 45318, 45360, 45390, 45402] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 45199≤q) (hi : q<45455) : sumDiv q (wList anchor) 0 ≤ 657023475899 ∨ Ankeny.Checker.checkGen q 229=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=657023475899) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q45210.fallback
    · exact Q45240.fallback
    · exact Q45276.fallback
    · exact Q45318.fallback
    · exact Q45360.fallback
    · exact Q45390.fallback
    · exact Q45402.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 45455 45472 657023475899 weights = [] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 45455≤q) (hi : q<45472) : sumDiv q (wList anchor) 0 ≤ 657023475899 ∨ Ankeny.Checker.checkGen q 229=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=657023475899) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp at bad
theorem family (q : Nat) (lo : 44431≤q) (hi : q<45472) : sumDiv q (wList anchor) 0 ≤ 657023475899 ∨ Ankeny.Checker.checkGen q 229=true := by
  by_cases bound0 : q < 44687
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 44943
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 45199
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 45455
        · exact familyPart3 q (by omega) bound3
        · exact familyPart4 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨44431,44474,15809,15811⟩, ⟨44474,44517,15811,15812⟩, ⟨44517,44560,15812,15814⟩, ⟨44560,44603,15814,15815⟩, ⟨44603,44646,15815,15816⟩, ⟨44646,44689,15816,15818⟩, ⟨44689,44732,15818,15819⟩, ⟨44732,44775,15819,15821⟩, ⟨44775,44818,15821,15822⟩, ⟨44818,44861,15822,15824⟩, ⟨44861,44904,15824,15825⟩, ⟨44904,44947,15825,15826⟩, ⟨44947,44990,15826,15828⟩, ⟨44990,45033,15828,15829⟩, ⟨45033,45076,15829,15831⟩, ⟨45076,45120,15831,15832⟩, ⟨45120,45164,15832,15833⟩, ⟨45164,45208,15833,15835⟩, ⟨45208,45252,15835,15836⟩, ⟨45252,45296,15836,15838⟩, ⟨45296,45340,15838,15839⟩, ⟨45340,45384,15839,15841⟩, ⟨45384,45428,15841,15842⟩, ⟨45428,45472,15842,15844⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 44431 45472) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After32803.N229
namespace FM06.Chunk0After32803Sum_230
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_28 : terms 230 entries 0 28 = (1353474040284950308187/519197952000000000000 : Rat) := by
  decide +kernel
theorem s_28_29 : terms 230 entries 28 29 = (214289436685383443556845343/358685210832793600000000000 : Rat) := by
  decide +kernel
theorem s_0_57 : terms 230 entries 0 57 = (72390547136864947092935911407281/22591788004303504896000000000000 : Rat) := by
  rw [terms_split 230 entries 0 28 29, s_0_28, s_28_29]
  decide +kernel
theorem s_57_29 : terms 230 entries 57 29 = (13632547839141345269843736767/43426352433468441600000000000 : Rat) := by
  decide +kernel
theorem s_86_29 : terms 230 entries 86 29 = (49043762603112697462806820203/278764104984019251200000000000 : Rat) := by
  decide +kernel
theorem s_57_58 : terms 230 entries 57 58 = (10071427847310112774428750481943348053191329/20559966489192283523826834446438400000000000 : Rat) := by
  rw [terms_split 230 entries 57 29 29, s_57_29, s_86_29]
  decide +kernel
theorem s_0_115 : terms 230 entries 0 115 = (60712423081383979964594132949711254711784640805672671901131/16434782760820605364513407062218445799211287936000000000000 : Rat) := by
  rw [terms_split 230 entries 0 57 58, s_0_57, s_57_58]
  decide +kernel
theorem s_115_29 : terms 230 entries 115 29 = (8139282678402700345816413/102598467741440000000000000 : Rat) := by
  decide +kernel
theorem s_144_29 : terms 230 entries 144 29 = (91489330410100129882327461/1664001084181196800000000000 : Rat) := by
  decide +kernel
theorem s_115_58 : terms 230 entries 115 58 = (447860162423553369556250248077493732557/3334452374161830190636956160000000000000 : Rat) := by
  rw [terms_split 230 entries 115 29 29, s_115_29, s_144_29]
  decide +kernel
theorem s_173_29 : terms 230 entries 173 29 = (4014692476995674430598127367/110273047615329587200000000000 : Rat) := by
  decide +kernel
theorem s_202_29 : terms 230 entries 202 29 = (149687315259603522447/46085726434918400000000 : Rat) := by
  decide +kernel
theorem s_173_58 : terms 230 entries 173 58 = (5347913543918263149644364770966650479/134861516685016404853496166400000000000 : Rat) := by
  rw [terms_split 230 entries 173 29 29, s_173_29, s_202_29]
  decide +kernel
theorem s_115_116 : terms 230 entries 115 116 = (66432968563662244866983834298226454734087898217355718471970423/381869314277698901449907152685462991801351814474240000000000000 : Rat) := by
  rw [terms_split 230 entries 115 58 58, s_115_58, s_173_58]
  decide +kernel
theorem s_0_231 : terms 230 entries 0 231 = (634302434592544243011034704647144915577894006363120383934192192290305109989769910152930490959231451336619/163982525689211741373829666164745031870198026656270429044799476252416223667900754301000133120000000000000 : Rat) := by
  rw [terms_split 230 entries 0 115 116, s_0_115, s_115_116]
  decide +kernel
theorem cesaro : cesLo 230 = (634302434592544243011034704647144915577894006363120383934192192290305109989769910152930490959231451336619/163982525689211741373829666164745031870198026656270429044799476252416223667900754301000133120000000000000 : Rat) := by
  rw [ces_terms_cap 230 700 (by decide), primes_eq, entries_eq]
  exact s_0_231
end FM06.Chunk0After32803Sum_230
namespace FM06.Lower.C0.Chunk0After32803.N230
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨230, (7951221/524288 : Rat), (15902443/1048576 : Rat), (55680512993499/10240000000000 : Rat), (435058160199/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (634302434592544243011034704647144915577894006363120383934192192290305109989769910152930490959231451336619/163982525689211741373829666164745031870198026656270429044799476252416223667900754301000133120000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1719763138113/160000000000 : Rat)
theorem core_eq : coreData 230 = base := by
  unfold coreData; simp only [show 230<NP by decide,ite_true,FM06.Chunk0After32803Sum_230.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((659389687196+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,297102446085), (3,192532665573), (5,120931659985), (7,103129229495), (11,83187489351), (13,76839032387), (17,67662837914), (19,64198771121), (23,58675712941), (29,52638028145), (31,51024610972), (37,46994215675), (41,44810318070), (43,43834736335), (47,42071871210), (53,39805713024), (59,37892868904), (61,37315539810), (67,35746514902), (71,34808998616), (73,34369443645), (79,33149157913), (83,32409111979), (89,31392349143), (97,30182752047), (101,29629884517), (103,29368924160), (107,28859977822), (109,28618075023), (113,28151584483), (127,26686486870), (131,26309885964), (137,25776495529), (139,25607346558), (149,24803450309), (151,24651135219), (157,24215954406), (163,23800111935), (167,23538954162), (173,23156606156), (179,22796788958), (181,22681666930), (191,22123426960), (193,22018451998), (197,21811510402), (199,21709489703), (211,21126372564), (223,20589084946), (227,20420212340), (229,20336765004)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 45472 45728 659389687196 weights = [45474, 45510, 45540, 45570, 45600, 45630, 45696] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 45472≤q) (hi : q<45728) : sumDiv q (wList anchor) 0 ≤ 659389687196 ∨ Ankeny.Checker.checkGen q 230=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=659389687196) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q45474.fallback
    · exact Q45510.fallback
    · exact Q45540.fallback
    · exact Q45570.fallback
    · exact Q45600.fallback
    · exact Q45630.fallback
    · exact Q45696.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 45728 45984 659389687196 weights = [45738, 45780, 45864, 45870, 45900, 45942] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 45728≤q) (hi : q<45984) : sumDiv q (wList anchor) 0 ≤ 659389687196 ∨ Ankeny.Checker.checkGen q 230=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=659389687196) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q45738.fallback
    · exact Q45780.fallback
    · exact Q45864.fallback
    · exact Q45870.fallback
    · exact Q45900.fallback
    · exact Q45942.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 45984 46240 659389687196 weights = [45990, 46002, 46020, 46110, 46170, 46200, 46230] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 45984≤q) (hi : q<46240) : sumDiv q (wList anchor) 0 ≤ 659389687196 ∨ Ankeny.Checker.checkGen q 230=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=659389687196) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q45990.fallback
    · exact Q46002.fallback
    · exact Q46020.fallback
    · exact Q46110.fallback
    · exact Q46170.fallback
    · exact Q46200.fallback
    · exact Q46230.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 46240 46496 659389687196 weights = [46284, 46398, 46410] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 46240≤q) (hi : q<46496) : sumDiv q (wList anchor) 0 ≤ 659389687196 ∨ Ankeny.Checker.checkGen q 230=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=659389687196) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q46284.fallback
    · exact Q46398.fallback
    · exact Q46410.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 46496 46538 659389687196 weights = [46500, 46530] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 46496≤q) (hi : q<46538) : sumDiv q (wList anchor) 0 ≤ 659389687196 ∨ Ankeny.Checker.checkGen q 230=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=659389687196) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q46500.fallback
    · exact Q46530.fallback
theorem family (q : Nat) (lo : 45472≤q) (hi : q<46538) : sumDiv q (wList anchor) 0 ≤ 659389687196 ∨ Ankeny.Checker.checkGen q 230=true := by
  by_cases bound0 : q < 45728
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 45984
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 46240
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 46496
        · exact familyPart3 q (by omega) bound3
        · exact familyPart4 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨45472,45516,15844,15845⟩, ⟨45516,45560,15845,15846⟩, ⟨45560,45604,15846,15848⟩, ⟨45604,45648,15848,15849⟩, ⟨45648,45692,15849,15851⟩, ⟨45692,45736,15851,15852⟩, ⟨45736,45780,15852,15854⟩, ⟨45780,45824,15854,15855⟩, ⟨45824,45868,15855,15856⟩, ⟨45868,45912,15856,15858⟩, ⟨45912,45956,15858,15859⟩, ⟨45956,46000,15859,15861⟩, ⟨46000,46044,15861,15862⟩, ⟨46044,46088,15862,15863⟩, ⟨46088,46133,15863,15865⟩, ⟨46133,46178,15865,15866⟩, ⟨46178,46223,15866,15868⟩, ⟨46223,46268,15868,15869⟩, ⟨46268,46313,15869,15871⟩, ⟨46313,46358,15871,15872⟩, ⟨46358,46403,15872,15873⟩, ⟨46403,46448,15873,15875⟩, ⟨46448,46493,15875,15876⟩, ⟨46493,46538,15876,15878⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 45472 46538) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After32803.N230
