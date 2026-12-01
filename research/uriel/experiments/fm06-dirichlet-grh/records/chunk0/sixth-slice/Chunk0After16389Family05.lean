import FamilyRows
import Chunk0After16389Lift05
namespace FM06.Chunk0After16389Sum_203
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_25 : terms 203 entries 0 25 = (627521246254492212509/250945676800000000000 : Rat) := by
  decide +kernel
theorem s_25_26 : terms 203 entries 25 26 = (681253268635622908842979/1103420459904000000000000 : Rat) := by
  decide +kernel
theorem s_0_51 : terms 203 entries 0 51 = (11457678793204858666365685937/3674656474349952000000000000 : Rat) := by
  rw [terms_split 203 entries 0 25 26, s_0_25, s_25_26]
  decide +kernel
theorem s_51_25 : terms 203 entries 51 25 = (1911414039592703797558227/6884616076954112000000000 : Rat) := by
  decide +kernel
theorem s_76_26 : terms 203 entries 76 26 = (1996353436953924960632353/13370166492399360000000000 : Rat) := by
  decide +kernel
theorem s_51_51 : terms 203 entries 51 51 = (756235585602672047766934422807655117/1771252755255653516789322240000000000 : Rat) := by
  rw [terms_split 203 entries 51 25 26, s_51_25, s_76_26]
  decide +kernel
theorem s_0_102 : terms 203 entries 0 102 = (429191799145592694523614878689214251777132484308663/121070413035907331934114157790097445248000000000000 : Rat) := by
  rw [terms_split 203 entries 0 51 51, s_0_51, s_51_51]
  decide +kernel
theorem s_102_25 : terms 203 entries 102 25 = (9140930610530794400005959/96998416665920000000000000 : Rat) := by
  decide +kernel
theorem s_127_26 : terms 203 entries 127 26 = (64630861782652140710236287/926082359525841280000000000 : Rat) := by
  decide +kernel
theorem s_102_51 : terms 203 entries 102 51 = (113410913244562225823121543241804085031/691414120814700431672265280000000000000 : Rat) := by
  rw [terms_split 203 entries 102 25 26, s_102_25, s_127_26]
  decide +kernel
theorem s_153_25 : terms 203 entries 153 25 = (19392242952459631017717/750682741652480000000000 : Rat) := by
  decide +kernel
theorem s_178_26 : terms 203 entries 178 26 = (105342992466887354233308843/9732795072135611392000000000 : Rat) := by
  decide +kernel
theorem s_153_51 : terms 203 entries 153 51 = (644194247046921140528432158563132591/17573894725341815184643504640000000000 : Rat) := by
  rw [terms_split 203 entries 153 25 26, s_153_25, s_178_26]
  decide +kernel
theorem s_102_102 : terms 203 entries 102 102 = (2346132667238151571944534912926449876956689971989666651937869/11690693283186107281396098547043722187087358746720000000000000 : Rat) := by
  rw [terms_split 203 entries 102 51 51, s_102_51, s_153_51]
  decide +kernel
theorem s_0_204 : terms 203 entries 0 204 = (62779425617297026767638013150941037318887316057291922440269133919192186895452846419728954985839/16760575318201136423363670739859120409973272649513570546386110367839458069102158720000000000000 : Rat) := by
  rw [terms_split 203 entries 0 102 102, s_0_102, s_102_102]
  decide +kernel
theorem cesaro : cesLo 203 = (62779425617297026767638013150941037318887316057291922440269133919192186895452846419728954985839/16760575318201136423363670739859120409973272649513570546386110367839458069102158720000000000000 : Rat) := by
  rw [ces_terms_cap 203 700 (by decide), primes_eq, entries_eq]
  exact s_0_204
end FM06.Chunk0After16389Sum_203
namespace FM06.Lower.C0.Chunk0After16389.N203
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨203, (3734977/262144 : Rat), (14939909/1048576 : Rat), (54405122181747/10240000000000 : Rat), (17003766779/3200000000 : Rat), (0/1 : Rat), (0/1 : Rat), (62779425617297026767638013150941037318887316057291922440269133919192186895452846419728954985839/16760575318201136423363670739859120409973272649513570546386110367839458069102158720000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (808057986867/80000000000 : Rat)
theorem core_eq : coreData 203 = base := by
  unfold coreData; simp only [show 203<NP by decide,ite_true,FM06.Chunk0After16389Sum_203.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((596113829432+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,283564222331), (3,183280119246), (5,115252274016), (7,98167212102), (11,79025659228), (13,72931171412), (17,64121553577), (19,60795747719), (23,55492971651), (29,49696241493), (31,48147232398), (37,44277993889), (41,42181559126), (43,41245117962), (47,39553064381), (53,37378124582), (59,35542548497), (61,34988571622), (67,33483219920), (71,32583847804), (73,32162213344), (79,30991791304), (83,30282082499), (89,29307132069), (97,28147495369), (101,27617546731), (103,27367435798), (107,26879663695), (109,26647850481), (113,26200849354), (127,24797294342), (131,24436604206), (137,23925820469), (139,23763859493), (149,22994241947), (151,22848445639), (157,22431936818), (163,22034000190), (167,21784121729), (173,21418336366), (179,21074160657), (181,20964054292), (191,20430223520), (193,20329853615), (197,20132006461), (199,20034477483)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 23752 24008 596113829432 weights = [23760, 23790, 23826, 23850, 23856, 23868, 23870, 23880, 23940, 23970] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 23752≤q) (hi : q<24008) : sumDiv q (wList anchor) 0 ≤ 596113829432 ∨ Ankeny.Checker.checkGen q 203=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=596113829432) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q23760.fallback
    · exact Q23790.fallback
    · exact Q23826.fallback
    · exact Q23850.fallback
    · exact Q23856.fallback
    · exact Q23868.fallback
    · exact Q23870.fallback
    · exact Q23880.fallback
    · exact Q23940.fallback
    · exact Q23970.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 24008 24264 596113829432 weights = [24024, 24030, 24090, 24108, 24120, 24150, 24180, 24240] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 24008≤q) (hi : q<24264) : sumDiv q (wList anchor) 0 ≤ 596113829432 ∨ Ankeny.Checker.checkGen q 203=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=596113829432) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q24024.fallback
    · exact Q24030.fallback
    · exact Q24090.fallback
    · exact Q24108.fallback
    · exact Q24120.fallback
    · exact Q24150.fallback
    · exact Q24180.fallback
    · exact Q24240.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 24264 24350 596113829432 weights = [24276, 24288, 24310] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 24264≤q) (hi : q<24350) : sumDiv q (wList anchor) 0 ≤ 596113829432 ∨ Ankeny.Checker.checkGen q 203=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=596113829432) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q24276.fallback
    · exact Q24288.fallback
    · exact Q24310.fallback
theorem family (q : Nat) (lo : 23752≤q) (hi : q<24350) : sumDiv q (wList anchor) 0 ≤ 596113829432 ∨ Ankeny.Checker.checkGen q 203=true := by
  by_cases bound0 : q < 24008
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 24264
    · exact familyPart1 q (by omega) bound1
    · exact familyPart2 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨23752,23775,14884,14886⟩, ⟨23775,23798,14886,14887⟩, ⟨23798,23821,14887,14888⟩, ⟨23821,23844,14888,14890⟩, ⟨23844,23867,14890,14891⟩, ⟨23867,23890,14891,14893⟩, ⟨23890,23913,14893,14894⟩, ⟨23913,23936,14894,14896⟩, ⟨23936,23959,14896,14897⟩, ⟨23959,23982,14897,14898⟩, ⟨23982,24005,14898,14900⟩, ⟨24005,24028,14900,14901⟩, ⟨24028,24051,14901,14903⟩, ⟨24051,24074,14903,14904⟩, ⟨24074,24097,14904,14905⟩, ⟨24097,24120,14905,14907⟩, ⟨24120,24143,14907,14908⟩, ⟨24143,24166,14908,14910⟩, ⟨24166,24189,14910,14911⟩, ⟨24189,24212,14911,14912⟩, ⟨24212,24235,14912,14914⟩, ⟨24235,24258,14914,14915⟩, ⟨24258,24281,14915,14917⟩, ⟨24281,24304,14917,14918⟩, ⟨24304,24327,14918,14919⟩, ⟨24327,24350,14919,14921⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 23752 24350) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After16389.N203
namespace FM06.Chunk0After16389Sum_204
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
end FM06.Chunk0After16389Sum_204
namespace FM06.Lower.C0.Chunk0After16389.N204
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨204, (3744165/262144 : Rat), (14976661/1048576 : Rat), (3403352655273/640000000000 : Rat), (850946468679/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (15715713030191663266736465669273597498688467117717961517159915710861250566111269815758486832241/4190143829550284105840917684964780102493318162378392636596527591959864517275539680000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (202204029149/20000000000 : Rat)
theorem core_eq : coreData 204 = base := by
  unfold coreData; simp only [show 204<NP by decide,ite_true,FM06.Chunk0After16389Sum_204.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((600045931963+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,284076780217), (3,183629578410), (5,115467129577), (7,98354774314), (11,79182777201), (13,73078626797), (17,64255062100), (19,60923995942), (23,55612838996), (29,49806941471), (31,48255481909), (37,44380112044), (41,42280349685), (43,41342419387), (47,39647671727), (53,37469261460), (59,35630745664), (61,35075880340), (67,33568106155), (71,32667282824), (73,32244966570), (79,31072647443), (83,30361784449), (89,29385243251), (97,28223705791), (101,27692885197), (103,27442361494), (107,26953783812), (109,26721586738), (113,26273844132), (127,24867947721), (131,24506652258), (137,23995008448), (139,23832774003), (149,23061852323), (151,22915808007), (157,22498588810), (163,22099970955), (167,21849663373), (173,21483247885), (179,21138477097), (181,21028179912), (191,20493420495), (193,20392875391), (197,20194682240), (199,20096982376)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 24350 24580 600045931963 weights = [24360, 24420, 24450, 24480, 24486, 24510, 24570] := by decide +kernel
theorem family (q : Nat) (lo : 24350≤q) (hi : q<24580) :
    sumDiv q (wList anchor) 0 ≤ 600045931963 ∨ Ankeny.Checker.checkGen q 204=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=600045931963) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q24360.fallback
    · exact Q24420.fallback
    · exact Q24450.fallback
    · exact Q24480.fallback
    · exact Q24486.fallback
    · exact Q24510.fallback
    · exact Q24570.fallback
def rowData : List FM06.LowerRows.Row := [⟨24350,24373,14921,14922⟩, ⟨24373,24396,14922,14924⟩, ⟨24396,24419,14924,14925⟩, ⟨24419,24442,14925,14926⟩, ⟨24442,24465,14926,14928⟩, ⟨24465,24488,14928,14929⟩, ⟨24488,24511,14929,14931⟩, ⟨24511,24534,14931,14932⟩, ⟨24534,24557,14932,14933⟩, ⟨24557,24580,14933,14935⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 24350 24580) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After16389.N204
