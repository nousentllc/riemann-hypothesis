import FamilyRows
import Chunk0After32803Lift02
namespace FM06.Chunk0After32803Sum_222
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_27 : terms 222 entries 0 27 = (32877589949562867080921/12806882816000000000000 : Rat) := by
  decide +kernel
theorem s_27_28 : terms 222 entries 27 28 = (1470757735346391477120119/2339251374996480000000000 : Rat) := by
  decide +kernel
theorem s_0_55 : terms 222 entries 0 55 = (72201352454898773201694266871701/22591788004303504896000000000000 : Rat) := by
  rw [terms_split 222 entries 0 27 28, s_0_27, s_27_28]
  decide +kernel
theorem s_55_28 : terms 222 entries 55 28 = (46402048482633898567331791/168336829757813760000000000 : Rat) := by
  decide +kernel
theorem s_83_28 : terms 222 entries 83 28 = (6049312819534100682083544451/32938998322659604480000000000 : Rat) := by
  decide +kernel
theorem s_55_56 : terms 222 entries 55 56 = (13443618767900759551763101042711748662001/29269671415933608710334469969920000000000 : Rat) := by
  rw [terms_split 222 entries 55 28 28, s_55_28, s_83_28]
  decide +kernel
theorem s_0_111 : terms 222 entries 0 111 = (2126465061370344483979137356585948003691123005455524210503/581762221621968331487200249990033479618098688000000000000 : Rat) := by
  rw [terms_split 222 entries 0 55 56, s_0_55, s_55_56]
  decide +kernel
theorem s_111_28 : terms 222 entries 111 28 = (1388660580852128238179203/16772137692640000000000000 : Rat) := by
  decide +kernel
theorem s_139_28 : terms 222 entries 139 28 = (3194415716352037401773549/60645272125173760000000000 : Rat) := by
  decide +kernel
theorem s_111_56 : terms 222 entries 111 56 = (2909478020639121375803391871239999423/21477002839760066222666240000000000000 : Rat) := by
  rw [terms_split 222 entries 111 28 28, s_111_28, s_139_28]
  decide +kernel
theorem s_167_28 : terms 222 entries 167 28 = (922268499647221669745062943/25542131368685301760000000000 : Rat) := by
  decide +kernel
theorem s_195_28 : terms 222 entries 195 28 = (44076458824569342777/6268064174080000000000 : Rat) := by
  decide +kernel
theorem s_167_56 : terms 222 entries 167 56 = (4557277266604770613901411601797423/105640122572913122856663040000000000 : Rat) := by
  rw [terms_split 222 entries 167 28 28, s_167_28, s_195_28]
  decide +kernel
theorem s_111_112 : terms 222 entries 111 112 = (1069558360219483978260228354691852318507787475220129070959/5988263335333236415273702946139236495227665920000000000000 : Rat) := by
  rw [terms_split 222 entries 111 56 56, s_111_56, s_167_56]
  decide +kernel
theorem s_0_223 : terms 222 entries 0 223 = (27116483824118882372718124635358925622155135653545534081468295311720728613111898482418317493996183/7072962784280879570659469052220548813008721058094726770574938575228251305161110979840000000000000 : Rat) := by
  rw [terms_split 222 entries 0 111 112, s_0_111, s_111_112]
  decide +kernel
theorem cesaro : cesLo 222 = (27116483824118882372718124635358925622155135653545534081468295311720728613111898482418317493996183/7072962784280879570659469052220548813008721058094726770574938575228251305161110979840000000000000 : Rat) := by
  rw [ces_terms_cap 222 700 (by decide), primes_eq, entries_eq]
  exact s_0_223
end FM06.Chunk0After32803Sum_222
namespace FM06.Lower.C0.Chunk0After32803.N222
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨222, (7811715/524288 : Rat), (15623431/1048576 : Rat), (55320076459743/10240000000000 : Rat), (432242249777/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (27116483824118882372718124635358925622155135653545534081468295311720728613111898482418317493996183/7072962784280879570659469052220548813008721058094726770574938575228251305161110979840000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1689654557447/160000000000 : Rat)
theorem core_eq : coreData 222 = base := by
  unfold coreData; simp only [show 222<NP by decide,ite_true,FM06.Chunk0After32803Sum_222.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((640911540747+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,293201008848), (3,189871395054), (5,119296007217), (7,101700939199), (11,81990349345), (13,75715209787), (17,66644788227), (19,63220596027), (23,57761038435), (29,51792770158), (31,50197898155), (37,46213887363), (41,44055149684), (43,43090824648), (47,41348318866), (53,39108374936), (59,37217726387), (61,36647102314), (67,35096357390), (71,34169787493), (73,33735374447), (79,32529392190), (83,31798046081), (89,30793270664), (97,29597991731), (101,29051690209), (103,28793838629), (107,28290956380), (109,28051943353), (113,27591033670), (127,26143551454), (131,25771503001), (137,25244580030), (139,25077487425), (149,24283393933), (151,24132942483), (157,23703100146), (163,23292375314), (167,23034441632), (173,22656825764), (179,22301477590), (181,22187788662), (191,21636520156), (193,21532860560), (197,21328516152), (199,21227777952), (211,20652018847)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 37679 37935 640911540747 weights = [37740, 37758, 37800, 37830, 37842, 37884] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 37679≤q) (hi : q<37935) : sumDiv q (wList anchor) 0 ≤ 640911540747 ∨ Ankeny.Checker.checkGen q 222=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=640911540747) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q37740.fallback
    · exact Q37758.fallback
    · exact Q37800.fallback
    · exact Q37830.fallback
    · exact Q37842.fallback
    · exact Q37884.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 37935 38191 640911540747 weights = [37950, 38010, 38070, 38130, 38160, 38190] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 37935≤q) (hi : q<38191) : sumDiv q (wList anchor) 0 ≤ 640911540747 ∨ Ankeny.Checker.checkGen q 222=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=640911540747) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q37950.fallback
    · exact Q38010.fallback
    · exact Q38070.fallback
    · exact Q38130.fallback
    · exact Q38160.fallback
    · exact Q38190.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 38191 38447 640911540747 weights = [38220, 38250, 38280, 38304, 38346, 38430] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 38191≤q) (hi : q<38447) : sumDiv q (wList anchor) 0 ≤ 640911540747 ∨ Ankeny.Checker.checkGen q 222=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=640911540747) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q38220.fallback
    · exact Q38250.fallback
    · exact Q38280.fallback
    · exact Q38304.fallback
    · exact Q38346.fallback
    · exact Q38430.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 38447 38561 640911540747 weights = [38454, 38556] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 38447≤q) (hi : q<38561) : sumDiv q (wList anchor) 0 ≤ 640911540747 ∨ Ankeny.Checker.checkGen q 222=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=640911540747) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q38454.fallback
    · exact Q38556.fallback
theorem family (q : Nat) (lo : 37679≤q) (hi : q<38561) : sumDiv q (wList anchor) 0 ≤ 640911540747 ∨ Ankeny.Checker.checkGen q 222=true := by
  by_cases bound0 : q < 37935
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 38191
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 38447
      · exact familyPart2 q (by omega) bound2
      · exact familyPart3 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨37679,37715,15566,15567⟩, ⟨37715,37751,15567,15569⟩, ⟨37751,37787,15569,15570⟩, ⟨37787,37823,15570,15571⟩, ⟨37823,37859,15571,15573⟩, ⟨37859,37895,15573,15574⟩, ⟨37895,37932,15574,15576⟩, ⟨37932,37969,15576,15577⟩, ⟨37969,38006,15577,15579⟩, ⟨38006,38043,15579,15580⟩, ⟨38043,38080,15580,15581⟩, ⟨38080,38117,15581,15583⟩, ⟨38117,38154,15583,15584⟩, ⟨38154,38191,15584,15586⟩, ⟨38191,38228,15586,15587⟩, ⟨38228,38265,15587,15589⟩, ⟨38265,38302,15589,15590⟩, ⟨38302,38339,15590,15591⟩, ⟨38339,38376,15591,15593⟩, ⟨38376,38413,15593,15594⟩, ⟨38413,38450,15594,15596⟩, ⟨38450,38487,15596,15597⟩, ⟨38487,38524,15597,15599⟩, ⟨38524,38561,15599,15600⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 37679 38561) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After32803.N222
namespace FM06.Chunk0After32803Sum_223
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_28 : terms 223 entries 0 28 = (150713994844575623828713/57890571648000000000000 : Rat) := by
  decide +kernel
theorem s_28_28 : terms 223 entries 28 28 = (103211147897709677905571607/173884352208071680000000000 : Rat) := by
  decide +kernel
theorem s_0_56 : terms 223 entries 0 56 = (1006646309034309620209438674549203/314873045309980099488000000000000 : Rat) := by
  rw [terms_split 223 entries 0 28 28, s_0_28, s_28_28]
  decide +kernel
theorem s_56_28 : terms 223 entries 56 28 = (1629561370757267386239027533/5263085104708403520000000000 : Rat) := by
  decide +kernel
theorem s_84_28 : terms 223 entries 84 28 = (36087612238548713391092703/239185823052852224000000000 : Rat) := by
  decide +kernel
theorem s_56_56 : terms 223 entries 56 56 = (40618003931958344672285533942389404369941/88204550348016145167629551395840000000000 : Rat) := by
  rw [terms_split 223 entries 56 28 28, s_56_28, s_84_28]
  decide +kernel
theorem s_0_112 : terms 223 entries 0 112 = (118624228840071296160946510704747237832244709326225715115961/32433243855424734480411413936944366488709001856000000000000 : Rat) := by
  rw [terms_split 223 entries 0 56 56, s_0_56, s_56_56]
  decide +kernel
theorem s_112_28 : terms 223 entries 112 28 = (2716121845447966024429985511/28101943354527680000000000000 : Rat) := by
  decide +kernel
theorem s_140_28 : terms 223 entries 140 28 = (5215354809872628298687011/109784686914913280000000000 : Rat) := by
  decide +kernel
theorem s_112_56 : terms 223 entries 112 56 = (779060734070322142411784117936709599541/5404223396996652879718334080000000000000 : Rat) := by
  rw [terms_split 223 entries 112 28 28, s_112_28, s_140_28]
  decide +kernel
theorem s_168_28 : terms 223 entries 168 28 = (6704837277426164401013901/230453766597217280000000000 : Rat) := by
  decide +kernel
theorem s_196_28 : terms 223 entries 196 28 = (17362730383526652909/2361112011520000000000 : Rat) := by
  decide +kernel
theorem s_168_56 : terms 223 entries 168 56 = (69479324713822994164914509071641/1906275071513159604874240000000000 : Rat) := by
  rw [terms_split 223 entries 168 28 28, s_168_28, s_196_28]
  decide +kernel
theorem s_112_112 : terms 223 entries 112 112 = (203697126451593149853425537422004046429594281733520511523/1127857030219013277538881551511021738543724240000000000000 : Rat) := by
  rw [terms_split 223 entries 112 56 56, s_112_56, s_168_56]
  decide +kernel
theorem s_0_224 : terms 223 entries 0 224 = (3026856869317808876029024857343189427781496312328625805115990806170122698359034476279153215794417967/788635350447318072128530799322591192650472397977562034919105651137950020525463874252160000000000000 : Rat) := by
  rw [terms_split 223 entries 0 112 112, s_0_112, s_112_112]
  decide +kernel
theorem cesaro : cesLo 223 = (3026856869317808876029024857343189427781496312328625805115990806170122698359034476279153215794417967/788635350447318072128530799322591192650472397977562034919105651137950020525463874252160000000000000 : Rat) := by
  rw [ces_terms_cap 223 700 (by decide), primes_eq, entries_eq]
  exact s_0_224
end FM06.Chunk0After32803Sum_223
namespace FM06.Lower.C0.Chunk0After32803.N223
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨223, (7829289/524288 : Rat), (15658579/1048576 : Rat), (13842149190591/2560000000000 : Rat), (865242629283/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (3026856869317808876029024857343189427781496312328625805115990806170122698359034476279153215794417967/788635350447318072128530799322591192650472397977562034919105651137950020525463874252160000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1693553510339/160000000000 : Rat)
theorem core_eq : coreData 223 = base := by
  unfold coreData; simp only [show 223<NP by decide,ite_true,FM06.Chunk0After32803Sum_223.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((643135163046+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,293705979992), (3,190218712138), (5,119508287811), (7,101886778754), (11,82146667423), (13,75862149545), (17,66778181720), (19,63348876712), (23,57881167891), (29,51903975468), (31,50306716147), (37,46316728738), (41,44154744896), (43,43188966681), (47,41443830798), (53,39200496541), (59,37306974388), (61,36735481293), (67,35182366444), (71,34254375999), (73,33819295420), (79,32611455039), (83,31878978000), (89,30872643282), (97,29675500224), (101,29128343125), (103,28870086627), (107,28366413546), (109,28127023723), (113,27665386003), (127,26215603444), (131,25842959965), (137,25315191397), (139,25147829924), (149,24352453532), (151,24201758011), (157,23771216645), (163,23359821138), (167,23101465049), (173,22723228521), (179,22367294219), (181,22253417349), (191,21701233681), (193,21597401453), (197,21392716024), (199,21291809350), (211,20715083276), (223,20183721894)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 38561 38817 643135163046 weights = [38610, 38640, 38700, 38760, 38766, 38808] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 38561≤q) (hi : q<38817) : sumDiv q (wList anchor) 0 ≤ 643135163046 ∨ Ankeny.Checker.checkGen q 223=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=643135163046) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q38610.fallback
    · exact Q38640.fallback
    · exact Q38700.fallback
    · exact Q38760.fallback
    · exact Q38766.fallback
    · exact Q38808.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 38817 39073 643135163046 weights = [38850, 38874, 38940, 39000, 39060] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 38817≤q) (hi : q<39073) : sumDiv q (wList anchor) 0 ≤ 643135163046 ∨ Ankeny.Checker.checkGen q 223=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=643135163046) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q38850.fallback
    · exact Q38874.fallback
    · exact Q38940.fallback
    · exact Q39000.fallback
    · exact Q39060.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 39073 39329 643135163046 weights = [39102, 39150, 39270, 39312] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 39073≤q) (hi : q<39329) : sumDiv q (wList anchor) 0 ≤ 643135163046 ∨ Ankeny.Checker.checkGen q 223=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=643135163046) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q39102.fallback
    · exact Q39150.fallback
    · exact Q39270.fallback
    · exact Q39312.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 39329 39501 643135163046 weights = [39330, 39360, 39390, 39468, 39480] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 39329≤q) (hi : q<39501) : sumDiv q (wList anchor) 0 ≤ 643135163046 ∨ Ankeny.Checker.checkGen q 223=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=643135163046) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q39330.fallback
    · exact Q39360.fallback
    · exact Q39390.fallback
    · exact Q39468.fallback
    · exact Q39480.fallback
theorem family (q : Nat) (lo : 38561≤q) (hi : q<39501) : sumDiv q (wList anchor) 0 ≤ 643135163046 ∨ Ankeny.Checker.checkGen q 223=true := by
  by_cases bound0 : q < 38817
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 39073
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 39329
      · exact familyPart2 q (by omega) bound2
      · exact familyPart3 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨38561,38598,15600,15601⟩, ⟨38598,38635,15601,15603⟩, ⟨38635,38672,15603,15604⟩, ⟨38672,38709,15604,15606⟩, ⟨38709,38746,15606,15607⟩, ⟨38746,38783,15607,15608⟩, ⟨38783,38820,15608,15610⟩, ⟨38820,38857,15610,15611⟩, ⟨38857,38894,15611,15613⟩, ⟨38894,38931,15613,15614⟩, ⟨38931,38969,15614,15616⟩, ⟨38969,39007,15616,15617⟩, ⟨39007,39045,15617,15618⟩, ⟨39045,39083,15618,15620⟩, ⟨39083,39121,15620,15621⟩, ⟨39121,39159,15621,15623⟩, ⟨39159,39197,15623,15624⟩, ⟨39197,39235,15624,15626⟩, ⟨39235,39273,15626,15627⟩, ⟨39273,39311,15627,15628⟩, ⟨39311,39349,15628,15630⟩, ⟨39349,39387,15630,15631⟩, ⟨39387,39425,15631,15633⟩, ⟨39425,39463,15633,15634⟩, ⟨39463,39501,15634,15636⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 38561 39501) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After32803.N223
namespace FM06.Chunk0After32803Sum_224
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_28 : terms 224 entries 0 28 = (21631295585718837314567/8307167232000000000000 : Rat) := by
  decide +kernel
theorem s_28_28 : terms 224 entries 28 28 = (29649453295059175069871523/49904029333258240000000000 : Rat) := by
  decide +kernel
theorem s_0_56 : terms 224 entries 0 56 = (1155998688865027156851850738575491/361468608068856078336000000000000 : Rat) := by
  rw [terms_split 224 entries 0 28 28, s_0_28, s_28_28]
  decide +kernel
theorem s_56_28 : terms 224 entries 56 28 = (13121641947927168544188151193/42293491065638830080000000000 : Rat) := by
  decide +kernel
theorem s_84_28 : terms 224 entries 84 28 = (181912773703870431979858371/1201292026095042560000000000 : Rat) := by
  decide +kernel
theorem s_56_56 : terms 224 entries 56 56 = (5843593080030630098468823536663366107697/12657155206890209172036527554560000000000 : Rat) := by
  rw [terms_split 224 entries 56 28 28, s_56_28, s_84_28]
  decide +kernel
theorem s_0_112 : terms 224 entries 0 112 = (34065613364025278131728828033992674702752026242762810442573/9308195545951493303795203999840535673889579008000000000000 : Rat) := by
  rw [terms_split 224 entries 0 56 56, s_0_56, s_56_56]
  decide +kernel
theorem s_112_28 : terms 224 entries 112 28 = (10978756909307880549730255797/112911844150927360000000000000 : Rat) := by
  decide +kernel
theorem s_140_28 : terms 224 entries 140 28 = (211782745968364531188897/4411079797119385600000000 : Rat) := by
  decide +kernel
theorem s_112_56 : terms 224 entries 112 56 = (225272519502502049815792245221796137463/1550987880752402620188221440000000000000 : Rat) := by
  rw [terms_split 224 entries 112 28 28, s_112_28, s_140_28]
  decide +kernel
theorem s_168_28 : terms 224 entries 168 28 = (13735044404362017243359217/462974383119073280000000000 : Rat) := by
  decide +kernel
theorem s_196_29 : terms 224 entries 196 29 = (32921070840648822954711/4231112724643840000000000 : Rat) := by
  decide +kernel
theorem s_168_57 : terms 224 entries 168 57 = (2284338304696001426953093971065949/61000802288421107355975680000000000 : Rat) := by
  rw [terms_split 224 entries 168 28 29, s_168_28, s_196_29]
  decide +kernel
theorem s_112_113 : terms 224 entries 112 113 = (105497958064627703861731526591255193180292831012170371408151/577462799472134798099907354373643130134386810880000000000000 : Rat) := by
  rw [terms_split 224 entries 112 56 57, s_112_56, s_168_57]
  decide +kernel
theorem s_0_225 : terms 224 entries 0 225 = (96968994526975424054927459251405441927293821782972678301076158202391591216332367327899644411659707319/25236331214314178308112985578322918164815116735281985117411380836414400656814843976069120000000000000 : Rat) := by
  rw [terms_split 224 entries 0 112 113, s_0_112, s_112_113]
  decide +kernel
theorem cesaro : cesLo 224 = (96968994526975424054927459251405441927293821782972678301076158202391591216332367327899644411659707319/25236331214314178308112985578322918164815116735281985117411380836414400656814843976069120000000000000 : Rat) := by
  rw [ces_terms_cap 224 700 (by decide), primes_eq, entries_eq]
  exact s_0_225
end FM06.Chunk0After32803Sum_224
namespace FM06.Lower.C0.Chunk0After32803.N224
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨224, (980853/65536 : Rat), (15693649/1048576 : Rat), (27705092796591/5120000000000 : Rat), (173178490953/32000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (96968994526975424054927459251405441927293821782972678301076158202391591216332367327899644411659707319/25236331214314178308112985578322918164815116735281985117411380836414400656814843976069120000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1697235854737/160000000000 : Rat)
theorem core_eq : coreData 224 = base := by
  unfold coreData; simp only [show 224<NP by decide,ite_true,FM06.Chunk0After32803Sum_224.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((645530945420+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,294178664920), (3,190537414895), (5,119705709806), (7,102058551245), (11,82289903236), (13,75996350970), (17,66899368713), (19,63465164615), (23,57989664536), (29,52003970809), (31,50404443995), (37,46408791704), (41,44243740164), (43,43276590410), (47,41528976032), (53,39282455038), (59,37386238212), (61,36813932187), (67,35258601855), (71,34329286368), (73,33893583659), (79,32684014108), (83,31950486223), (89,30942704723), (97,29743835507), (101,29195887680), (103,28937256604), (107,28432854009), (109,28193116466), (113,27730807629), (127,26278909524), (131,25905719938), (137,25377175855), (139,25209567809), (149,24413017401), (151,24262098887), (157,23830918604), (163,23418911269), (167,23160169595), (173,22781367917), (179,22424899862), (181,22310851815), (191,21757836489), (193,21653847299), (197,21448852135), (199,21347792603), (211,20770189997), (223,20238016399)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 39501 39757 645530945420 weights = [39600, 39606, 39690, 39732] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 39501≤q) (hi : q<39757) : sumDiv q (wList anchor) 0 ≤ 645530945420 ∨ Ankeny.Checker.checkGen q 224=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=645530945420) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q39600.fallback
    · exact Q39606.fallback
    · exact Q39690.fallback
    · exact Q39732.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 39757 40013 645530945420 weights = [39780, 39858, 39900, 39930, 39960, 39984, 39990] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 39757≤q) (hi : q<40013) : sumDiv q (wList anchor) 0 ≤ 645530945420 ∨ Ankeny.Checker.checkGen q 224=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=645530945420) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q39780.fallback
    · exact Q39858.fallback
    · exact Q39900.fallback
    · exact Q39930.fallback
    · exact Q39960.fallback
    · exact Q39984.fallback
    · exact Q39990.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 40013 40269 645530945420 weights = [40020, 40040, 40110, 40170, 40194, 40260] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 40013≤q) (hi : q<40269) : sumDiv q (wList anchor) 0 ≤ 645530945420 ∨ Ankeny.Checker.checkGen q 224=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=645530945420) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q40020.fallback
    · exact Q40040.fallback
    · exact Q40110.fallback
    · exact Q40170.fallback
    · exact Q40194.fallback
    · exact Q40260.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 40269 40425 645530945420 weights = [40290, 40320, 40326, 40404] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 40269≤q) (hi : q<40425) : sumDiv q (wList anchor) 0 ≤ 645530945420 ∨ Ankeny.Checker.checkGen q 224=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=645530945420) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q40290.fallback
    · exact Q40320.fallback
    · exact Q40326.fallback
    · exact Q40404.fallback
theorem family (q : Nat) (lo : 39501≤q) (hi : q<40425) : sumDiv q (wList anchor) 0 ≤ 645530945420 ∨ Ankeny.Checker.checkGen q 224=true := by
  by_cases bound0 : q < 39757
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 40013
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 40269
      · exact familyPart2 q (by omega) bound2
      · exact familyPart3 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨39501,39539,15636,15637⟩, ⟨39539,39577,15637,15638⟩, ⟨39577,39615,15638,15640⟩, ⟨39615,39653,15640,15641⟩, ⟨39653,39691,15641,15643⟩, ⟨39691,39729,15643,15644⟩, ⟨39729,39767,15644,15645⟩, ⟨39767,39805,15645,15647⟩, ⟨39805,39843,15647,15648⟩, ⟨39843,39881,15648,15650⟩, ⟨39881,39919,15650,15651⟩, ⟨39919,39957,15651,15653⟩, ⟨39957,39996,15653,15654⟩, ⟨39996,40035,15654,15655⟩, ⟨40035,40074,15655,15657⟩, ⟨40074,40113,15657,15658⟩, ⟨40113,40152,15658,15660⟩, ⟨40152,40191,15660,15661⟩, ⟨40191,40230,15661,15663⟩, ⟨40230,40269,15663,15664⟩, ⟨40269,40308,15664,15665⟩, ⟨40308,40347,15665,15667⟩, ⟨40347,40386,15667,15668⟩, ⟨40386,40425,15668,15670⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 39501 40425) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After32803.N224
