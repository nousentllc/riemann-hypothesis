import FamilyRows
import Chunk0After98385Lift02
namespace FM06.Chunk0After98385Sum_270
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_16 : terms 270 entries 0 16 = (2402237872275109/1164800000000000 : Rat) := by
  decide +kernel
theorem s_16_17 : terms 270 entries 16 17 = (24049171810525449024263/30775315968000000000000 : Rat) := by
  decide +kernel
theorem s_0_33 : terms 270 entries 0 33 = (7964226943317386681257973/2800553753088000000000000 : Rat) := by
  rw [terms_split 270 entries 0 16 17, s_0_16, s_16_17]
  decide +kernel
theorem s_33_17 : terms 270 entries 33 17 = (985957423554605680007/2945727590400000000000 : Rat) := by
  decide +kernel
theorem s_50_17 : terms 270 entries 50 17 = (6139806132939485759/35158487040000000000 : Rat) := by
  decide +kernel
theorem s_33_34 : terms 270 entries 33 34 = (143096157832962695276450417/280944350343014400000000000 : Rat) := by
  rw [terms_split 270 entries 33 17 17, s_33_17, s_50_17]
  decide +kernel
theorem s_0_67 : terms 270 entries 0 67 = (817910790688929519018255553656478637/243923535082464942362112000000000000 : Rat) := by
  rw [terms_split 270 entries 0 33 34, s_0_33, s_33_34]
  decide +kernel
theorem s_67_17 : terms 270 entries 67 17 = (28827691705873549442581/131154645715200000000000 : Rat) := by
  decide +kernel
theorem s_84_17 : terms 270 entries 84 17 = (169800567432359731/2652057600000000000 : Rat) := by
  decide +kernel
theorem s_67_34 : terms 270 entries 67 34 = (5141814174106769755072754129/18116128903349145600000000000 : Rat) := by
  rw [terms_split 270 entries 67 17 17, s_67_17, s_84_17]
  decide +kernel
theorem s_101_17 : terms 270 entries 101 17 = (83885381512090114888987/631771147330560000000000 : Rat) := by
  decide +kernel
theorem s_118_17 : terms 270 entries 118 17 = (253218656019336278431/4216481280000000000000 : Rat) := by
  decide +kernel
theorem s_101_34 : terms 270 entries 101 34 = (11147512622617720417519075395367/57809271179761896960000000000000 : Rat) := by
  rw [terms_split 270 entries 101 17 17, s_101_17, s_118_17]
  decide +kernel
theorem s_67_68 : terms 270 entries 67 68 = (90276747969100120590598795536605547078174587/189395292336015853379409814498560000000000000 : Rat) := by
  rw [terms_split 270 entries 67 34 34, s_67_34, s_101_34]
  decide +kernel
theorem s_0_135 : terms 270 entries 0 135 = (230376402093337654615555278968959832404115440600366821662133355873/60153605774189930518870101724708222207525203426071040000000000000 : Rat) := by
  rw [terms_split 270 entries 0 67 68, s_0_67, s_67_68]
  decide +kernel
theorem s_135_17 : terms 270 entries 135 17 = (8503277128808132249491/131619365990400000000000 : Rat) := by
  decide +kernel
theorem s_152_17 : terms 270 entries 152 17 = (8216685478392412819/218813286400000000000 : Rat) := by
  decide +kernel
theorem s_135_34 : terms 270 entries 135 34 = (2298519489791405801883934397/22500051583002980352000000000 : Rat) := by
  rw [terms_split 270 entries 135 17 17, s_135_17, s_152_17]
  decide +kernel
theorem s_169_17 : terms 270 entries 169 17 = (44925260561450543149/1261539302400000000000 : Rat) := by
  decide +kernel
theorem s_186_17 : terms 270 entries 186 17 = (10010516728664688951379/332960299545600000000000 : Rat) := by
  decide +kernel
theorem s_169_34 : terms 270 entries 169 34 = (3991173105359937017674552817/60770038196708805120000000000 : Rat) := by
  rw [terms_split 270 entries 169 17 17, s_169_17, s_186_17]
  decide +kernel
theorem s_135_68 : terms 270 entries 135 68 = (149402811157419359906160263682805811105582659/890188147218105164150503998984867840000000000 : Rat) := by
  rw [terms_split 270 entries 135 34 34, s_135_34, s_169_34]
  decide +kernel
theorem s_203_17 : terms 270 entries 203 17 = (538868791399427/97228800000000000 : Rat) := by
  decide +kernel
theorem s_220_17 : terms 270 entries 220 17 = (36928326190707374550893/2489227496755200000000000 : Rat) := by
  decide +kernel
theorem s_203_34 : terms 270 entries 203 34 = (1189203282751192345930629/58358555757260800000000000 : Rat) := by
  rw [terms_split 270 entries 203 17 17, s_203_17, s_220_17]
  decide +kernel
theorem s_237_17 : terms 270 entries 237 17 = (282838103954993347631/39971678515200000000000 : Rat) := by
  decide +kernel
theorem s_254_17 : terms 270 entries 254 17 = (30264972131639307767/16756511846400000000000 : Rat) := by
  decide +kernel
theorem s_237_34 : terms 270 entries 237 34 = (3227605130128328117642165399/363382109679058790400000000000 : Rat) := by
  rw [terms_split 270 entries 237 17 17, s_237_17, s_254_17]
  decide +kernel
theorem s_203_68 : terms 270 entries 203 68 = (12119015071726671408011953614976387106059/414188576345633043926634274713600000000000 : Rat) := by
  rw [terms_split 270 entries 203 34 34, s_203_34, s_237_34]
  decide +kernel
theorem s_135_136 : terms 270 entries 135 136 = (295691492627505055292303075342242610031941558373295409805297053704543171/1500267583724055087679638760405653172378326690524399908772582400000000000 : Rat) := by
  rw [terms_split 270 entries 135 68 68, s_135_68, s_203_68]
  decide +kernel
theorem s_0_271 : terms 270 entries 0 271 = (121331850158223075879355205323419258688635516330911096902260096893122686551305203303018437052135084084517370458902481128901/30130376865362344800200553540383736629313445317191653624743433345138266374628882781881005430419891126090580480000000000000 : Rat) := by
  rw [terms_split 270 entries 0 135 136, s_0_135, s_135_136]
  decide +kernel
theorem cesaro : cesLo 270 = (121331850158223075879355205323419258688635516330911096902260096893122686551305203303018437052135084084517370458902481128901/30130376865362344800200553540383736629313445317191653624743433345138266374628882781881005430419891126090580480000000000000 : Rat) := by
  rw [ces_terms_cap 270 700 (by decide), primes_eq, entries_eq]
  exact s_0_271
end FM06.Chunk0After98385Sum_270
namespace FM06.Lower.C0.Chunk0After98385.N270
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨270, (17229861/1048576 : Rat), (8614931/524288 : Rat), (5732327181081/1024000000000 : Rat), (895784426937/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (121331850158223075879355205323419258688635516330911096902260096893122686551305203303018437052135084084517370458902481128901/30130376865362344800200553540383736629313445317191653624743433345138266374628882781881005430419891126090580480000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1862724744153/160000000000 : Rat)
theorem core_eq : coreData 270 = base := by
  unfold coreData; simp only [show 270<NP by decide,ite_true,FM06.Chunk0After98385Sum_270.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((750935704127+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,315523966515), (3,205065891453), (5,128648286344), (7,109863042097), (11,88826952792), (13,82131757244), (17,72455753705), (19,68803423480), (23,62980785923), (29,56615958113), (31,54915223067), (37,50666573470), (41,48364400783), (43,47335923241), (47,45477435135), (53,43088253781), (59,41071323437), (61,40462575201), (67,38807909757), (71,37819146025), (73,37355524613), (79,36068323709), (83,35287597345), (89,34214806872), (97,32938330698), (101,32354812508), (103,32079335797), (107,31542098622), (109,31286712431), (113,30794191228), (127,29246991129), (131,28849185671), (137,28285677792), (139,28106952969), (149,27257439037), (151,27096455833), (157,26636441745), (163,26196807679), (167,25920658342), (173,25516323839), (179,25135742064), (181,25013961021), (191,24423350545), (193,24312266965), (197,24093267965), (199,23985295251), (211,23368039852), (223,22799107961), (227,22620249354), (229,22531860632), (233,22360687212), (239,22106901868), (241,22025922449), (251,21629555847), (257,21401724585), (263,21181915288), (269,20966279339)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 111195 111451 750935704127 weights = [111300, 111384] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 111195≤q) (hi : q<111451) : sumDiv q (wList anchor) 0 ≤ 750935704127 ∨ Ankeny.Checker.checkGen q 270=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=750935704127) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q111300.fallback
    · exact Q111384.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 111451 111707 750935704127 weights = [111510, 111540, 111690] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 111451≤q) (hi : q<111707) : sumDiv q (wList anchor) 0 ≤ 750935704127 ∨ Ankeny.Checker.checkGen q 270=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=750935704127) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q111510.fallback
    · exact Q111540.fallback
    · exact Q111690.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 111707 111963 750935704127 weights = [111720, 111870, 111930] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 111707≤q) (hi : q<111963) : sumDiv q (wList anchor) 0 ≤ 750935704127 ∨ Ankeny.Checker.checkGen q 270=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=750935704127) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q111720.fallback
    · exact Q111870.fallback
    · exact Q111930.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 111963 112219 750935704127 weights = [112140, 112200] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 111963≤q) (hi : q<112219) : sumDiv q (wList anchor) 0 ≤ 750935704127 ∨ Ankeny.Checker.checkGen q 270=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=750935704127) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q112140.fallback
    · exact Q112200.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 112219 112475 750935704127 weights = [112230, 112350] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 112219≤q) (hi : q<112475) : sumDiv q (wList anchor) 0 ≤ 750935704127 ∨ Ankeny.Checker.checkGen q 270=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=750935704127) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q112230.fallback
    · exact Q112350.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 112475 112731 750935704127 weights = [112530, 112560, 112710, 112728] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 112475≤q) (hi : q<112731) : sumDiv q (wList anchor) 0 ≤ 750935704127 ∨ Ankeny.Checker.checkGen q 270=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=750935704127) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q112530.fallback
    · exact Q112560.fallback
    · exact Q112710.fallback
    · exact Q112728.fallback
theorem candidates_eq6 : FM06.Chunk0.CRT.budgetMisses 112731 112987 750935704127 weights = [112770, 112860, 112980] := by decide +kernel
theorem familyPart6 (q : Nat) (lo : 112731≤q) (hi : q<112987) : sumDiv q (wList anchor) 0 ≤ 750935704127 ∨ Ankeny.Checker.checkGen q 270=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=750935704127) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq6] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q112770.fallback
    · exact Q112860.fallback
    · exact Q112980.fallback
theorem candidates_eq7 : FM06.Chunk0.CRT.budgetMisses 112987 113243 750935704127 weights = [113022, 113100, 113160, 113190, 113220] := by decide +kernel
theorem familyPart7 (q : Nat) (lo : 112987≤q) (hi : q<113243) : sumDiv q (wList anchor) 0 ≤ 750935704127 ∨ Ankeny.Checker.checkGen q 270=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=750935704127) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq7] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q113022.fallback
    · exact Q113100.fallback
    · exact Q113160.fallback
    · exact Q113190.fallback
    · exact Q113220.fallback
theorem candidates_eq8 : FM06.Chunk0.CRT.budgetMisses 113243 113499 750935704127 weights = [113400, 113490] := by decide +kernel
theorem familyPart8 (q : Nat) (lo : 113243≤q) (hi : q<113499) : sumDiv q (wList anchor) 0 ≤ 750935704127 ∨ Ankeny.Checker.checkGen q 270=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=750935704127) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq8] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q113400.fallback
    · exact Q113490.fallback
theorem candidates_eq9 : FM06.Chunk0.CRT.budgetMisses 113499 113707 750935704127 weights = [113520, 113610, 113652] := by decide +kernel
theorem familyPart9 (q : Nat) (lo : 113499≤q) (hi : q<113707) : sumDiv q (wList anchor) 0 ≤ 750935704127 ∨ Ankeny.Checker.checkGen q 270=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=750935704127) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq9] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q113520.fallback
    · exact Q113610.fallback
    · exact Q113652.fallback
theorem family (q : Nat) (lo : 111195≤q) (hi : q<113707) : sumDiv q (wList anchor) 0 ≤ 750935704127 ∨ Ankeny.Checker.checkGen q 270=true := by
  by_cases bound0 : q < 111451
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 111707
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 111963
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 112219
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 112475
          · exact familyPart4 q (by omega) bound4
          · by_cases bound5 : q < 112731
            · exact familyPart5 q (by omega) bound5
            · by_cases bound6 : q < 112987
              · exact familyPart6 q (by omega) bound6
              · by_cases bound7 : q < 113243
                · exact familyPart7 q (by omega) bound7
                · by_cases bound8 : q < 113499
                  · exact familyPart8 q (by omega) bound8
                  · exact familyPart9 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨111195,111303,17165,17166⟩, ⟨111303,111411,17166,17167⟩, ⟨111411,111519,17167,17169⟩, ⟨111519,111627,17169,17170⟩, ⟨111627,111736,17170,17172⟩, ⟨111736,111845,17172,17173⟩, ⟨111845,111954,17173,17175⟩, ⟨111954,112063,17175,17176⟩, ⟨112063,112172,17176,17177⟩, ⟨112172,112281,17177,17179⟩, ⟨112281,112390,17179,17180⟩, ⟨112390,112499,17180,17182⟩, ⟨112499,112608,17182,17183⟩, ⟨112608,112717,17183,17185⟩, ⟨112717,112827,17185,17186⟩, ⟨112827,112937,17186,17188⟩, ⟨112937,113047,17188,17189⟩, ⟨113047,113157,17189,17190⟩, ⟨113157,113267,17190,17192⟩, ⟨113267,113377,17192,17193⟩, ⟨113377,113487,17193,17195⟩, ⟨113487,113597,17195,17196⟩, ⟨113597,113707,17196,17198⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 111195 113707) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After98385.N270
namespace FM06.Chunk0After98385Sum_271
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_17 : terms 271 entries 0 17 = (1327858478971750253/631321600000000000 : Rat) := by
  decide +kernel
theorem s_17_17 : terms 271 entries 17 17 = (128741817859581623191811/173752304736000000000000 : Rat) := by
  decide +kernel
theorem s_0_34 : terms 271 entries 0 34 = (179886970435078784351125649/63245838923904000000000000 : Rat) := by
  rw [terms_split 271 entries 0 17 17, s_0_17, s_17_17]
  decide +kernel
theorem s_34_17 : terms 271 entries 34 17 = (148543679527436179167/443495653888000000000 : Rat) := by
  decide +kernel
theorem s_51_17 : terms 271 entries 51 17 = (1968704839807823300529/8866286794240000000000 : Rat) := by
  decide +kernel
theorem s_34_34 : terms 271 entries 34 34 = (7892293099937179017379374333/14169740469939201280000000000 : Rat) := by
  rw [terms_split 271 entries 34 17 17, s_34_17, s_51_17]
  decide +kernel
theorem s_0_68 : terms 271 entries 0 68 = (1255315293525780121254757389126647369917/369076635541026329872405632000000000000 : Rat) := by
  rw [terms_split 271 entries 0 34 34, s_0_34, s_34_34]
  decide +kernel
theorem s_68_17 : terms 271 entries 68 17 = (73365958102360248105811/424392943150080000000000 : Rat) := by
  decide +kernel
theorem s_85_17 : terms 271 entries 85 17 = (112288766203442721663/1209824476160000000000 : Rat) := by
  decide +kernel
theorem s_68_34 : terms 271 entries 68 34 = (4915766684477873696758372247/18502110604983935232000000000 : Rat) := by
  rw [terms_split 271 entries 68 17 17, s_68_17, s_85_17]
  decide +kernel
theorem s_102_17 : terms 271 entries 102 17 = (786796163078842463127/7533992560025600000000 : Rat) := by
  decide +kernel
theorem s_119_17 : terms 271 entries 119 17 = (1912428513814823044791/31740734080000000000000 : Rat) := by
  decide +kernel
theorem s_102_34 : terms 271 entries 102 34 = (177392533000026778458382187703/1077166700337972640000000000000 : Rat) := by
  rw [terms_split 271 entries 102 17 17, s_102_17, s_119_17]
  decide +kernel
theorem s_68_68 : terms 271 entries 68 68 = (61817029269597016475742990209911330959089173/143636541669012023131959122376240000000000000 : Rat) := by
  rw [terms_split 271 entries 68 34 34, s_68_34, s_102_34]
  decide +kernel
theorem s_0_136 : terms 271 entries 0 136 = (15615341993252443899909065863649160699627224088989590460872356430427/4075406791201367792653449391848982054559832532116312960000000000000 : Rat) := by
  rw [terms_split 271 entries 0 68 68, s_0_68, s_68_68]
  decide +kernel
theorem s_136_17 : terms 271 entries 136 17 = (19283970908081735223051/297240401528320000000000 : Rat) := by
  decide +kernel
theorem s_153_17 : terms 271 entries 153 17 = (4356501469291929421719/100214297038336000000000 : Rat) := by
  decide +kernel
theorem s_136_34 : terms 271 entries 136 34 = (11630311039308197958523774010679/107341652338536822618880000000000 : Rat) := by
  rw [terms_split 271 entries 136 17 17, s_136_17, s_153_17]
  decide +kernel
theorem s_170_17 : terms 271 entries 170 17 = (677613417876509571/22477130240000000000 : Rat) := by
  decide +kernel
theorem s_187_17 : terms 271 entries 187 17 = (30431748563142236792427/1002580457520640000000000 : Rat) := by
  decide +kernel
theorem s_170_34 : terms 271 entries 170 34 = (491301151119060087483272823/8120651060802803840000000000 : Rat) := by
  rw [terms_split 271 entries 170 17 17, s_170_17, s_187_17]
  decide +kernel
theorem s_136_68 : terms 271 entries 136 68 = (169721834681468827153933075363607681937086823/1005170782900443747853277432187079936000000000 : Rat) := by
  rw [terms_split 271 entries 136 34 34, s_136_34, s_170_34]
  decide +kernel
theorem s_204_17 : terms 271 entries 204 17 = (82200324111777/14638336000000000 : Rat) := by
  decide +kernel
theorem s_221_17 : terms 271 entries 221 17 = (56709894880275278255337/3747670286781440000000000 : Rat) := by
  decide +kernel
theorem s_204_34 : terms 271 entries 204 34 = (16406224170025079601407487/790758430510883840000000000 : Rat) := by
  rw [terms_split 271 entries 204 17 17, s_204_17, s_221_17]
  decide +kernel
theorem s_238_17 : terms 271 entries 238 17 = (990653746324674651679/135404060970240000000000 : Rat) := by
  decide +kernel
theorem s_255_17 : terms 271 entries 255 17 = (5156755777455095997/2522785950208000000000 : Rat) := by
  decide +kernel
theorem s_238_34 : terms 271 entries 238 34 = (46088748651521801776032599137/4923827586151246609920000000000 : Rat) := by
  rw [terms_split 271 entries 238 17 17, s_238_17, s_255_17]
  decide +kernel
theorem s_204_68 : terms 271 entries 204 68 = (168972678881513521989781707717480452017337/5612255209483327745205894422369280000000000 : Rat) := by
  rw [terms_split 271 entries 204 34 34, s_204_34, s_238_34]
  decide +kernel
theorem s_136_136 : terms 271 entries 136 136 = (16178053660837433365047060959859440822043266334934633821354964187245837247/81314503037843785752236420813986401942905306626422475055473966080000000000 : Rat) := by
  rw [terms_split 271 entries 136 68 68, s_136_68, s_204_68]
  decide +kernel
theorem s_0_272 : terms 271 entries 0 272 = (4113857460082172409850434769383225015059113751419899928926805870070704373406345380920271028027957757371691983303457092350387/1020666516314149430106793751180499078317992960119867266538183804566558773440553404236219058955473811896318413760000000000000 : Rat) := by
  rw [terms_split 271 entries 0 136 136, s_0_136, s_136_136]
  decide +kernel
theorem cesaro : cesLo 271 = (4113857460082172409850434769383225015059113751419899928926805870070704373406345380920271028027957757371691983303457092350387/1020666516314149430106793751180499078317992960119867266538183804566558773440553404236219058955473811896318413760000000000000 : Rat) := by
  rw [ces_terms_cap 271 700 (by decide), primes_eq, entries_eq]
  exact s_0_272
end FM06.Chunk0After98385Sum_271
namespace FM06.Lower.C0.Chunk0After98385.N271
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨271, (17261739/1048576 : Rat), (4315435/262144 : Rat), (14341215160407/2560000000000 : Rat), (896434252419/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (4113857460082172409850434769383225015059113751419899928926805870070704373406345380920271028027957757371691983303457092350387/1020666516314149430106793751180499078317992960119867266538183804566558773440553404236219058955473811896318413760000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (186608217581/16000000000 : Rat)
theorem core_eq : coreData 271 = base := by
  unfold coreData; simp only [show 271<NP by decide,ite_true,FM06.Chunk0After98385Sum_271.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((753230063418+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,315980304133), (3,205379349056), (5,128840053758), (7,110030902971), (11,88968164024), (13,82264515412), (17,72576316660), (19,68919388964), (23,63089429778), (29,56716598048), (31,55013724650), (37,50759726608), (41,48454652753), (43,47424877201), (47,45564041434), (53,43171837229), (59,41152347401), (61,40542825963), (67,38886052516), (71,37896026456), (73,37431812078), (79,36142961683), (83,35361232035), (89,34287059133), (97,33008931719), (101,32424656295), (103,32148821063), (107,31610884529), (109,31355165068), (113,30862000234), (127,29312768547), (131,28914438047), (137,28350184260), (139,28171222272), (149,27320577748), (151,27159379601), (157,26698749800), (163,26258525483), (167,25982004292), (173,25577123995), (179,25196026772), (181,25074080439), (191,24482665878), (193,24371430584), (197,24152132025), (199,24044011387), (211,23425907302), (223,22856188371), (227,22677081364), (229,22588569692), (233,22417157879), (239,22163018100), (241,22081925412), (251,21685002647), (257,21456850453), (263,21236730669), (269,21020789148), (271,20950888190)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 113707 113963 753230063418 weights = [113820, 113850, 113880] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 113707≤q) (hi : q<113963) : sumDiv q (wList anchor) 0 ≤ 753230063418 ∨ Ankeny.Checker.checkGen q 271=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=753230063418) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q113820.fallback
    · exact Q113850.fallback
    · exact Q113880.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 113963 114219 753230063418 weights = [114030, 114114, 114180] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 113963≤q) (hi : q<114219) : sumDiv q (wList anchor) 0 ≤ 753230063418 ∨ Ankeny.Checker.checkGen q 271=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=753230063418) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q114030.fallback
    · exact Q114114.fallback
    · exact Q114180.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 114219 114475 753230063418 weights = [114240, 114390, 114450] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 114219≤q) (hi : q<114475) : sumDiv q (wList anchor) 0 ≤ 753230063418 ∨ Ankeny.Checker.checkGen q 271=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=753230063418) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q114240.fallback
    · exact Q114390.fallback
    · exact Q114450.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 114475 114731 753230063418 weights = [114570, 114576, 114660] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 114475≤q) (hi : q<114731) : sumDiv q (wList anchor) 0 ≤ 753230063418 ∨ Ankeny.Checker.checkGen q 271=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=753230063418) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q114570.fallback
    · exact Q114576.fallback
    · exact Q114660.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 114731 114987 753230063418 weights = [114840, 114870, 114954] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 114731≤q) (hi : q<114987) : sumDiv q (wList anchor) 0 ≤ 753230063418 ∨ Ankeny.Checker.checkGen q 271=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=753230063418) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q114840.fallback
    · exact Q114870.fallback
    · exact Q114954.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 114987 115243 753230063418 weights = [115038, 115050, 115080] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 114987≤q) (hi : q<115243) : sumDiv q (wList anchor) 0 ≤ 753230063418 ∨ Ankeny.Checker.checkGen q 271=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=753230063418) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q115038.fallback
    · exact Q115050.fallback
    · exact Q115080.fallback
theorem candidates_eq6 : FM06.Chunk0.CRT.budgetMisses 115243 115499 753230063418 weights = [115260, 115290, 115440] := by decide +kernel
theorem familyPart6 (q : Nat) (lo : 115243≤q) (hi : q<115499) : sumDiv q (wList anchor) 0 ≤ 753230063418 ∨ Ankeny.Checker.checkGen q 271=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=753230063418) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq6] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q115260.fallback
    · exact Q115290.fallback
    · exact Q115440.fallback
theorem candidates_eq7 : FM06.Chunk0.CRT.budgetMisses 115499 115755 753230063418 weights = [115500, 115710, 115752] := by decide +kernel
theorem familyPart7 (q : Nat) (lo : 115499≤q) (hi : q<115755) : sumDiv q (wList anchor) 0 ≤ 753230063418 ∨ Ankeny.Checker.checkGen q 271=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=753230063418) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq7] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q115500.fallback
    · exact Q115710.fallback
    · exact Q115752.fallback
theorem candidates_eq8 : FM06.Chunk0.CRT.budgetMisses 115755 116011 753230063418 weights = [115830, 115920] := by decide +kernel
theorem familyPart8 (q : Nat) (lo : 115755≤q) (hi : q<116011) : sumDiv q (wList anchor) 0 ≤ 753230063418 ∨ Ankeny.Checker.checkGen q 271=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=753230063418) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq8] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q115830.fallback
    · exact Q115920.fallback
theorem candidates_eq9 : FM06.Chunk0.CRT.budgetMisses 116011 116166 753230063418 weights = [116130] := by decide +kernel
theorem familyPart9 (q : Nat) (lo : 116011≤q) (hi : q<116166) : sumDiv q (wList anchor) 0 ≤ 753230063418 ∨ Ankeny.Checker.checkGen q 271=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=753230063418) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq9] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q116130.fallback
theorem family (q : Nat) (lo : 113707≤q) (hi : q<116166) : sumDiv q (wList anchor) 0 ≤ 753230063418 ∨ Ankeny.Checker.checkGen q 271=true := by
  by_cases bound0 : q < 113963
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 114219
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 114475
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 114731
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 114987
          · exact familyPart4 q (by omega) bound4
          · by_cases bound5 : q < 115243
            · exact familyPart5 q (by omega) bound5
            · by_cases bound6 : q < 115499
              · exact familyPart6 q (by omega) bound6
              · by_cases bound7 : q < 115755
                · exact familyPart7 q (by omega) bound7
                · by_cases bound8 : q < 116011
                  · exact familyPart8 q (by omega) bound8
                  · exact familyPart9 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨113707,113818,17198,17199⟩, ⟨113818,113929,17199,17200⟩, ⟨113929,114040,17200,17202⟩, ⟨114040,114151,17202,17203⟩, ⟨114151,114262,17203,17205⟩, ⟨114262,114373,17205,17206⟩, ⟨114373,114484,17206,17208⟩, ⟨114484,114595,17208,17209⟩, ⟨114595,114706,17209,17210⟩, ⟨114706,114818,17210,17212⟩, ⟨114818,114930,17212,17213⟩, ⟨114930,115042,17213,17215⟩, ⟨115042,115154,17215,17216⟩, ⟨115154,115266,17216,17218⟩, ⟨115266,115378,17218,17219⟩, ⟨115378,115490,17219,17221⟩, ⟨115490,115602,17221,17222⟩, ⟨115602,115714,17222,17223⟩, ⟨115714,115827,17223,17225⟩, ⟨115827,115940,17225,17226⟩, ⟨115940,116053,17226,17228⟩, ⟨116053,116166,17228,17229⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 113707 116166) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After98385.N271
namespace FM06.Chunk0After98385Sum_272
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_17 : terms 272 entries 0 17 = (39202184136300439/18636800000000000 : Rat) := by
  decide +kernel
theorem s_17_17 : terms 272 entries 17 17 = (60829223759991953281573/82067509248000000000000 : Rat) := by
  decide +kernel
theorem s_0_34 : terms 272 entries 0 34 = (21244568781825455102817283/7468143341568000000000000 : Rat) := by
  rw [terms_split 272 entries 0 17 17, s_0_17, s_17_17]
  decide +kernel
theorem s_34_17 : terms 272 entries 34 17 = (2983874910433630126659/8902643384320000000000 : Rat) := by
  decide +kernel
theorem s_51_17 : terms 272 entries 51 17 = (1978028452043065464471/8899003719680000000000 : Rat) := by
  decide +kernel
theorem s_34_34 : terms 272 entries 34 34 = (3730806309437397653876950311/6692718745949143040000000000 : Rat) := by
  rw [terms_split 272 entries 34 17 17, s_34_17, s_51_17]
  decide +kernel
theorem s_0_68 : terms 272 entries 0 68 = (74134225042826606973171845622744306457/21790502467366868184348672000000000000 : Rat) := by
  rw [terms_split 272 entries 0 34 34, s_0_34, s_34_34]
  decide +kernel
theorem s_68_17 : terms 272 entries 68 17 = (147486474494658410478031/851917937541120000000000 : Rat) := by
  decide +kernel
theorem s_85_17 : terms 272 entries 85 17 = (45171376721032244163/485715509248000000000 : Rat) := by
  decide +kernel
theorem s_68_34 : terms 272 entries 68 34 = (24709987451539863727850356601/92851920379255173120000000000 : Rat) := by
  rw [terms_split 272 entries 68 17 17, s_68_17, s_85_17]
  decide +kernel
theorem s_102_17 : terms 272 entries 102 17 = (19790508245921095102731/189044831764480000000000 : Rat) := by
  decide +kernel
theorem s_119_17 : terms 272 entries 119 17 = (226554953821720470747/3747983360000000000000 : Rat) := by
  decide +kernel
theorem s_102_34 : terms 272 entries 102 34 = (1428265853543600267788686557493/8649131881680547840000000000000 : Rat) := by
  rw [terms_split 272 entries 102 17 17, s_102_17, s_119_17]
  decide +kernel
theorem s_68_68 : terms 272 entries 68 68 = (994764382975295865755040705361049290580379251/2306665052928193079964155352698880000000000000 : Rat) := by
  rw [terms_split 272 entries 68 34 34, s_68_34, s_102_34]
  decide +kernel
theorem s_0_136 : terms 272 entries 0 136 = (1844738452377011307443311811399239142585488933818167112888318981109/481228846193519444150960813797665777660201627408568320000000000000 : Rat) := by
  rw [terms_split 272 entries 0 68 68, s_0_68, s_68_68]
  decide +kernel
theorem s_136_17 : terms 272 entries 136 17 = (77742273105380691538989/1193348918312960000000000 : Rat) := by
  decide +kernel
theorem s_153_17 : terms 272 entries 153 17 = (87938186926280628259467/2011681829847040000000000 : Rat) := by
  decide +kernel
theorem s_136_34 : terms 272 entries 136 34 = (11728338733627338310056072927087/107737746996612604252160000000000 : Rat) := by
  rw [terms_split 272 entries 136 17 17, s_136_17, s_153_17]
  decide +kernel
theorem s_170_17 : terms 272 entries 170 17 = (2739477735200789673/90240286720000000000 : Rat) := by
  decide +kernel
theorem s_187_17 : terms 272 entries 187 17 = (30831946940290406730717/1006280016404480000000000 : Rat) := by
  decide +kernel
theorem s_170_34 : terms 272 entries 170 34 = (467919198099013923038968737/7671168529762058240000000000 : Rat) := by
  rw [terms_split 272 entries 170 17 17, s_170_17, s_187_17]
  decide +kernel
theorem s_136_68 : terms 272 entries 136 68 = (1370924054486726995307486832672470611043145237/8071039201444153488297902924129468416000000000 : Rat) := by
  rw [terms_split 272 entries 136 34 34, s_136_34, s_170_34]
  decide +kernel
theorem s_204_17 : terms 272 entries 204 17 = (1671406590272799/293847040000000000 : Rat) := by
  decide +kernel
theorem s_221_17 : terms 272 entries 221 17 = (116054600948978989368669/7522998656860160000000000 : Rat) := by
  decide +kernel
theorem s_204_34 : terms 272 entries 204 34 = (6703281609163625013100593/317470543319498752000000000 : Rat) := by
  rw [terms_split 272 entries 204 17 17, s_204_17, s_221_17]
  decide +kernel
theorem s_238_17 : terms 272 entries 238 17 = (8213831134409974040827/1087229655613440000000000 : Rat) := by
  decide +kernel
theorem s_255_18 : terms 272 entries 255 18 = (32336816976114490214721/13723955569131520000000000 : Rat) := by
  decide +kernel
theorem s_238_35 : terms 272 entries 238 35 = (26547384809708078053199391341263/2678562206866278155796480000000000 : Rat) := by
  rw [terms_split 272 entries 238 17 18, s_238_17, s_255_18]
  decide +kernel
theorem s_204_69 : terms 272 entries 204 69 = (94723580607828610361684682582043789638321497/3053066833958930293392006565768888320000000000 : Rat) := by
  rw [terms_split 272 entries 204 34 35, s_204_34, s_238_35]
  decide +kernel
theorem s_136_137 : terms 272 entries 136 137 = (2221518346008691928798764185617513768529418921213583999357642823352717778333/11058772413146754862304153230702150664235121701193456607544459386880000000000 : Rat) := by
  rw [terms_split 272 entries 136 68 69, s_136_68, s_204_69]
  decide +kernel
theorem s_0_273 : terms 272 entries 0 273 = (263529507715597772343409143374808861242949555650234615890783268401307447364551168922081070348924734414013850585963850413727143/65322657044105563526834800075551941012351549447671505058443763492259761500195417871118019773150323961364378480640000000000000 : Rat) := by
  rw [terms_split 272 entries 0 136 137, s_0_136, s_136_137]
  decide +kernel
theorem cesaro : cesLo 272 = (263529507715597772343409143374808861242949555650234615890783268401307447364551168922081070348924734414013850585963850413727143/65322657044105563526834800075551941012351549447671505058443763492259761500195417871118019773150323961364378480640000000000000 : Rat) := by
  rw [ces_terms_cap 272 700 (by decide), primes_eq, entries_eq]
  exact s_0_273
end FM06.Chunk0After98385Sum_272
namespace FM06.Lower.C0.Chunk0After98385.N272
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨272, (8646779/524288 : Rat), (17293559/1048576 : Rat), (57399518000643/10240000000000 : Rat), (448487886827/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (263529507715597772343409143374808861242949555650234615890783268401307447364551168922081070348924734414013850585963850413727143/65322657044105563526834800075551941012351549447671505058443763492259761500195417871118019773150323961364378480640000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (934773955857/80000000000 : Rat)
theorem core_eq : coreData 272 = base := by
  unfold coreData; simp only [show 272<NP by decide,ite_true,FM06.Chunk0After98385Sum_272.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((755482566671+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,316403339041), (3,205663096461), (5,129016436380), (7,110184158137), (11,89095740864), (13,82383978968), (17,72684110982), (19,69022797378), (23,63185873178), (29,56805456817), (31,55100563969), (37,50841526956), (41,48533729210), (43,47502736761), (47,45639704005), (53,43244679368), (59,41222808020), (61,40612569189), (67,38953841415), (71,37962648083), (73,37497885935), (79,36207514432), (83,35424861246), (89,34349417973), (97,33069776750), (101,32484808704), (103,32208645173), (107,31670070385), (109,31414046626), (113,30920294885), (127,29369215809), (131,28970409034), (137,28405479209), (139,28226302283), (149,27374635742), (151,27213243671), (157,26752058105), (163,26311302230), (167,26034445910), (173,25629075188), (179,25247514763), (181,25125419862), (191,24533284522), (193,24421913149), (197,24202346243), (199,24094093261), (211,23475230728), (223,22904809632), (227,22725481122), (229,22636859929), (233,22465235579), (239,22210780555), (241,22129586993), (251,21732169896), (257,21503732790), (263,21283337491), (269,21067125303), (271,20997136562)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 116166 116422 755482566671 weights = [116220, 116280, 116340] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 116166≤q) (hi : q<116422) : sumDiv q (wList anchor) 0 ≤ 755482566671 ∨ Ankeny.Checker.checkGen q 272=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=755482566671) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q116220.fallback
    · exact Q116280.fallback
    · exact Q116340.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 116422 116678 755482566671 weights = [116550, 116610] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 116422≤q) (hi : q<116678) : sumDiv q (wList anchor) 0 ≤ 755482566671 ∨ Ankeny.Checker.checkGen q 272=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=755482566671) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q116550.fallback
    · exact Q116610.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 116678 116934 755482566671 weights = [116688, 116760, 116820, 116850, 116886] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 116678≤q) (hi : q<116934) : sumDiv q (wList anchor) 0 ≤ 755482566671 ∨ Ankeny.Checker.checkGen q 272=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=755482566671) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q116688.fallback
    · exact Q116760.fallback
    · exact Q116820.fallback
    · exact Q116850.fallback
    · exact Q116886.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 116934 117190 755482566671 weights = [116970, 117150, 117180] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 116934≤q) (hi : q<117190) : sumDiv q (wList anchor) 0 ≤ 755482566671 ∨ Ankeny.Checker.checkGen q 272=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=755482566671) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q116970.fallback
    · exact Q117150.fallback
    · exact Q117180.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 117190 117446 755482566671 weights = [117300, 117390] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 117190≤q) (hi : q<117446) : sumDiv q (wList anchor) 0 ≤ 755482566671 ∨ Ankeny.Checker.checkGen q 272=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=755482566671) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q117300.fallback
    · exact Q117390.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 117446 117702 755482566671 weights = [117480, 117600] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 117446≤q) (hi : q<117702) : sumDiv q (wList anchor) 0 ≤ 755482566671 ∨ Ankeny.Checker.checkGen q 272=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=755482566671) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q117480.fallback
    · exact Q117600.fallback
theorem candidates_eq6 : FM06.Chunk0.CRT.budgetMisses 117702 117958 755482566671 weights = [117780, 117810] := by decide +kernel
theorem familyPart6 (q : Nat) (lo : 117702≤q) (hi : q<117958) : sumDiv q (wList anchor) 0 ≤ 755482566671 ∨ Ankeny.Checker.checkGen q 272=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=755482566671) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq6] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q117780.fallback
    · exact Q117810.fallback
theorem candidates_eq7 : FM06.Chunk0.CRT.budgetMisses 117958 118214 755482566671 weights = [117990, 118020, 118140, 118170] := by decide +kernel
theorem familyPart7 (q : Nat) (lo : 117958≤q) (hi : q<118214) : sumDiv q (wList anchor) 0 ≤ 755482566671 ∨ Ankeny.Checker.checkGen q 272=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=755482566671) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq7] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q117990.fallback
    · exact Q118020.fallback
    · exact Q118140.fallback
    · exact Q118170.fallback
theorem candidates_eq8 : FM06.Chunk0.CRT.budgetMisses 118214 118470 755482566671 weights = [118230, 118320, 118404, 118440] := by decide +kernel
theorem familyPart8 (q : Nat) (lo : 118214≤q) (hi : q<118470) : sumDiv q (wList anchor) 0 ≤ 755482566671 ∨ Ankeny.Checker.checkGen q 272=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=755482566671) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq8] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q118230.fallback
    · exact Q118320.fallback
    · exact Q118404.fallback
    · exact Q118440.fallback
theorem candidates_eq9 : FM06.Chunk0.CRT.budgetMisses 118470 118675 755482566671 weights = [118482, 118560, 118650] := by decide +kernel
theorem familyPart9 (q : Nat) (lo : 118470≤q) (hi : q<118675) : sumDiv q (wList anchor) 0 ≤ 755482566671 ∨ Ankeny.Checker.checkGen q 272=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=755482566671) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq9] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q118482.fallback
    · exact Q118560.fallback
    · exact Q118650.fallback
theorem family (q : Nat) (lo : 116166≤q) (hi : q<118675) : sumDiv q (wList anchor) 0 ≤ 755482566671 ∨ Ankeny.Checker.checkGen q 272=true := by
  by_cases bound0 : q < 116422
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 116678
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 116934
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 117190
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 117446
          · exact familyPart4 q (by omega) bound4
          · by_cases bound5 : q < 117702
            · exact familyPart5 q (by omega) bound5
            · by_cases bound6 : q < 117958
              · exact familyPart6 q (by omega) bound6
              · by_cases bound7 : q < 118214
                · exact familyPart7 q (by omega) bound7
                · by_cases bound8 : q < 118470
                  · exact familyPart8 q (by omega) bound8
                  · exact familyPart9 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨116166,116279,17229,17231⟩, ⟨116279,116392,17231,17232⟩, ⟨116392,116505,17232,17233⟩, ⟨116505,116618,17233,17235⟩, ⟨116618,116731,17235,17236⟩, ⟨116731,116844,17236,17238⟩, ⟨116844,116958,17238,17239⟩, ⟨116958,117072,17239,17241⟩, ⟨117072,117186,17241,17242⟩, ⟨117186,117300,17242,17243⟩, ⟨117300,117414,17243,17245⟩, ⟨117414,117528,17245,17246⟩, ⟨117528,117642,17246,17248⟩, ⟨117642,117756,17248,17249⟩, ⟨117756,117870,17249,17251⟩, ⟨117870,117985,17251,17252⟩, ⟨117985,118100,17252,17254⟩, ⟨118100,118215,17254,17255⟩, ⟨118215,118330,17255,17256⟩, ⟨118330,118445,17256,17258⟩, ⟨118445,118560,17258,17259⟩, ⟨118560,118675,17259,17261⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 116166 118675) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After98385.N272
