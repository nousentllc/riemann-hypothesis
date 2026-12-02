import FamilyRows
import Chunk0After98385Lift01
namespace FM06.Chunk0After98385Sum_267
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_16 : terms 267 entries 0 16 = (427487957576506627/207334400000000000 : Rat) := by
  decide +kernel
theorem s_16_17 : terms 267 entries 16 17 = (89088277405006262202323/114125130048000000000000 : Rat) := by
  decide +kernel
theorem s_0_33 : terms 267 entries 0 33 = (59039837864442816086613541/20770773668736000000000000 : Rat) := by
  rw [terms_split 267 entries 0 16 17, s_0_16, s_16_17]
  decide +kernel
theorem s_33_17 : terms 267 entries 33 17 = (60809756479356196043/182062330240000000000 : Rat) := by
  decide +kernel
theorem s_50_17 : terms 267 entries 50 17 = (7566240766896170011/43459796480000000000 : Rat) := by
  decide +kernel
theorem s_33_34 : terms 267 entries 33 34 = (70581233598475824539845993/138911373225157120000000000 : Rat) := by
  rw [terms_split 267 entries 33 17 17, s_33_17, s_50_17]
  decide +kernel
theorem s_0_67 : terms 267 entries 0 67 = (6061479096279660946665685412378616209/1809099551861614989185664000000000000 : Rat) := by
  rw [terms_split 267 entries 0 33 34, s_0_33, s_33_34]
  decide +kernel
theorem s_67_16 : terms 267 entries 67 16 = (20495469028609145976007/112508563553280000000000 : Rat) := by
  decide +kernel
theorem s_83_17 : terms 267 entries 83 17 = (368106768755235543/3668679680000000000 : Rat) := by
  decide +kernel
theorem s_67_33 : terms 267 entries 67 33 = (25589552875750235953011341/90580644516745728000000000 : Rat) := by
  rw [terms_split 267 entries 67 16 17, s_67_16, s_83_17]
  decide +kernel
theorem s_100_17 : terms 267 entries 100 17 = (32938608293721086939287/249900587166310400000000 : Rat) := by
  decide +kernel
theorem s_117_17 : terms 267 entries 117 17 = (619758046378539739519/10424078720000000000000 : Rat) := by
  decide +kernel
theorem s_100_34 : terms 267 entries 100 34 = (854205091621374932937022420169/4466167651908688220000000000000 : Rat) := by
  rw [terms_split 267 entries 100 17 17, s_100_17, s_117_17]
  decide +kernel
theorem s_67_67 : terms 267 entries 67 67 = (67296938563564827578758484068079813058867559/142046469252011890034557360873920000000000000 : Rat) := by
  rw [terms_split 267 entries 67 33 34, s_67_33, s_100_34]
  decide +kernel
theorem s_0_134 : terms 267 entries 0 134 = (57511620170201629387538306107384541761159163652173297626063433687/15038401443547482629717525431177055551881300856517760000000000000 : Rat) := by
  rw [terms_split 267 entries 0 67 67, s_0_67, s_67_67]
  decide +kernel
theorem s_134_16 : terms 267 entries 134 16 = (15949350682265930543/323237405440000000000 : Rat) := by
  decide +kernel
theorem s_150_17 : terms 267 entries 150 17 = (70213302415083687571/1760857338880000000000 : Rat) := by
  decide +kernel
theorem s_134_33 : terms 267 entries 134 33 = (445752255084835287529419849/4996268939339484160000000000 : Rat) := by
  rw [terms_split 267 entries 134 16 17, s_134_16, s_150_17]
  decide +kernel
theorem s_167_17 : terms 267 entries 167 17 = (19306465531434523782937/416672414479360000000000 : Rat) := by
  decide +kernel
theorem s_184_17 : terms 267 entries 184 17 = (9610318351516519013089/329260740661760000000000 : Rat) := by
  decide +kernel
theorem s_167_34 : terms 267 entries 167 34 = (45475841344287929843061781218999/602150051811788646999040000000000 : Rat) := by
  rw [terms_split 267 entries 167 17 17, s_167_17, s_184_17]
  decide +kernel
theorem s_134_67 : terms 267 entries 134 67 = (108764764109320425410614640321202069442574331/660222875853427996744957132580443648000000000 : Rat) := by
  rw [terms_split 267 entries 134 33 34, s_134_33, s_167_34]
  decide +kernel
theorem s_201_16 : terms 267 entries 201 16 = (63933585420271/12018560000000000 : Rat) := by
  decide +kernel
theorem s_217_17 : terms 267 entries 217 17 = (17146757501139470846449/1230784706728960000000000 : Rat) := by
  decide +kernel
theorem s_201_33 : terms 267 entries 201 33 = (999886983899276525068767/51939114623962112000000000 : Rat) := by
  rw [terms_split 267 entries 201 16 17, s_201_16, s_217_17]
  decide +kernel
theorem s_234_17 : terms 267 entries 234 17 = (1780574653384198067/354330616320000000000 : Rat) := by
  decide +kernel
theorem s_251_17 : terms 267 entries 251 17 = (19764205719967732677/7730766586880000000000 : Rat) := by
  decide +kernel
theorem s_234_34 : terms 267 entries 234 34 = (18230574288675765433375963/2404535893043586048000000000 : Rat) := by
  rw [terms_split 267 entries 234 17 17, s_234_17, s_251_17]
  decide +kernel
theorem s_201_67 : terms 267 entries 201 67 = (4596350549471520240837012087269979269/171295461406883554412037409152000000000 : Rat) := by
  rw [terms_split 267 entries 201 33 34, s_201_33, s_234_34]
  decide +kernel
theorem s_134_134 : terms 267 entries 134 134 = (1901819367197986442136025892223671983530409248452682035912944858339397/9927421185980736267917312243576441066295247245849188987417088000000000 : Rat) := by
  rw [terms_split 267 entries 134 67 67, s_134_67, s_201_67]
  decide +kernel
theorem s_0_268 : terms 267 entries 0 268 = (112453783663369528376016240318700592628422090258637318428865610654798130347557978655572646641049882643522379884621084501/28002208982678759107993079498497896495644465908170681807382372997340396258948775819592012481802872793764480000000000000 : Rat) := by
  rw [terms_split 267 entries 0 134 134, s_0_134, s_134_134]
  decide +kernel
theorem cesaro : cesLo 267 = (112453783663369528376016240318700592628422090258637318428865610654798130347557978655572646641049882643522379884621084501/28002208982678759107993079498497896495644465908170681807382372997340396258948775819592012481802872793764480000000000000 : Rat) := by
  rw [ces_terms_cap 267 700 (by decide), primes_eq, entries_eq]
  exact s_0_268
end FM06.Chunk0After98385Sum_267
namespace FM06.Lower.C0.Chunk0After98385.N267
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨267, (17133873/1048576 : Rat), (8566937/524288 : Rat), (28606184130981/5120000000000 : Rat), (178810311797/32000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (112453783663369528376016240318700592628422090258637318428865610654798130347557978655572646641049882643522379884621084501/28002208982678759107993079498497896495644465908170681807382372997340396258948775819592012481802872793764480000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (115777240043/10000000000 : Rat)
theorem core_eq : coreData 267 = base := by
  unfold coreData; simp only [show 267<NP by decide,ite_true,FM06.Chunk0After98385Sum_267.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((744124228582+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,314219009373), (3,204184053724), (5,128102859288), (7,109388038197), (11,88430238524), (13,81759809893), (17,72119463042), (19,68480547389), (23,62679232004), (29,56337652059), (31,54643113656), (37,50409937959), (41,48116139225), (43,47091404527), (47,45239677705), (53,42859184673), (59,40849597151), (61,40243062870), (67,38594430221), (71,37609272778), (73,37147344251), (79,35864847017), (83,35086978153), (89,34018120514), (97,32746334448), (101,32164963765), (103,31890504584), (107,31355247803), (109,31100805649), (113,30610106018), (127,29068644891), (131,28672320188), (137,28110914739), (139,27932858368), (149,27086525581), (151,26926146378), (157,26467863019), (163,26029885558), (167,25754780395), (173,25351975441), (179,24972838269), (181,24851520535), (191,24263159842), (193,24152500922), (197,23934339703), (199,23826780343), (211,23211894704), (223,22645157965), (227,22466991947), (229,22378945794), (233,22208436972), (239,21955638179), (241,21874974307), (251,21480155052), (257,21253215972), (263,21034269560)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 104289 104545 744124228582 weights = [104310, 104370, 104412, 104520] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 104289≤q) (hi : q<104545) : sumDiv q (wList anchor) 0 ≤ 744124228582 ∨ Ankeny.Checker.checkGen q 267=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=744124228582) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q104310.fallback
    · exact Q104370.fallback
    · exact Q104412.fallback
    · exact Q104520.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 104545 104801 744124228582 weights = [104550, 104580, 104790] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 104545≤q) (hi : q<104801) : sumDiv q (wList anchor) 0 ≤ 744124228582 ∨ Ankeny.Checker.checkGen q 267=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=744124228582) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q104550.fallback
    · exact Q104580.fallback
    · exact Q104790.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 104801 105057 744124228582 weights = [104880, 104940, 105000] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 104801≤q) (hi : q<105057) : sumDiv q (wList anchor) 0 ≤ 744124228582 ∨ Ankeny.Checker.checkGen q 267=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=744124228582) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q104880.fallback
    · exact Q104940.fallback
    · exact Q105000.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 105057 105313 744124228582 weights = [105060, 105210, 105270] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 105057≤q) (hi : q<105313) : sumDiv q (wList anchor) 0 ≤ 744124228582 ∨ Ankeny.Checker.checkGen q 267=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=744124228582) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q105060.fallback
    · exact Q105210.fallback
    · exact Q105270.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 105313 105569 744124228582 weights = [105336, 105420, 105450] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 105313≤q) (hi : q<105569) : sumDiv q (wList anchor) 0 ≤ 744124228582 ∨ Ankeny.Checker.checkGen q 267=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=744124228582) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q105336.fallback
    · exact Q105420.fallback
    · exact Q105450.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 105569 105825 744124228582 weights = [105570, 105630, 105672] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 105569≤q) (hi : q<105825) : sumDiv q (wList anchor) 0 ≤ 744124228582 ∨ Ankeny.Checker.checkGen q 267=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=744124228582) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q105570.fallback
    · exact Q105630.fallback
    · exact Q105672.fallback
theorem candidates_eq6 : FM06.Chunk0.CRT.budgetMisses 105825 106081 744124228582 weights = [105840, 105930, 106020, 106050, 106080] := by decide +kernel
theorem familyPart6 (q : Nat) (lo : 105825≤q) (hi : q<106081) : sumDiv q (wList anchor) 0 ≤ 744124228582 ∨ Ankeny.Checker.checkGen q 267=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=744124228582) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq6] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q105840.fallback
    · exact Q105930.fallback
    · exact Q106020.fallback
    · exact Q106050.fallback
    · exact Q106080.fallback
theorem candidates_eq7 : FM06.Chunk0.CRT.budgetMisses 106081 106337 744124228582 weights = [106260] := by decide +kernel
theorem familyPart7 (q : Nat) (lo : 106081≤q) (hi : q<106337) : sumDiv q (wList anchor) 0 ≤ 744124228582 ∨ Ankeny.Checker.checkGen q 267=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=744124228582) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq7] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q106260.fallback
theorem candidates_eq8 : FM06.Chunk0.CRT.budgetMisses 106337 106593 744124228582 weights = [106470, 106590] := by decide +kernel
theorem familyPart8 (q : Nat) (lo : 106337≤q) (hi : q<106593) : sumDiv q (wList anchor) 0 ≤ 744124228582 ∨ Ankeny.Checker.checkGen q 267=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=744124228582) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq8] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q106470.fallback
    · exact Q106590.fallback
theorem candidates_eq9 : FM06.Chunk0.CRT.budgetMisses 106593 106645 744124228582 weights = [] := by decide +kernel
theorem familyPart9 (q : Nat) (lo : 106593≤q) (hi : q<106645) : sumDiv q (wList anchor) 0 ≤ 744124228582 ∨ Ankeny.Checker.checkGen q 267=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=744124228582) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq9] at bad
    simp at bad
theorem family (q : Nat) (lo : 104289≤q) (hi : q<106645) : sumDiv q (wList anchor) 0 ≤ 744124228582 ∨ Ankeny.Checker.checkGen q 267=true := by
  by_cases bound0 : q < 104545
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 104801
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 105057
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 105313
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 105569
          · exact familyPart4 q (by omega) bound4
          · by_cases bound5 : q < 105825
            · exact familyPart5 q (by omega) bound5
            · by_cases bound6 : q < 106081
              · exact familyPart6 q (by omega) bound6
              · by_cases bound7 : q < 106337
                · exact familyPart7 q (by omega) bound7
                · by_cases bound8 : q < 106593
                  · exact familyPart8 q (by omega) bound8
                  · exact familyPart9 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨104289,104390,17070,17071⟩, ⟨104390,104491,17071,17073⟩, ⟨104491,104593,17073,17074⟩, ⟨104593,104695,17074,17076⟩, ⟨104695,104797,17076,17077⟩, ⟨104797,104899,17077,17078⟩, ⟨104899,105001,17078,17080⟩, ⟨105001,105103,17080,17081⟩, ⟨105103,105205,17081,17083⟩, ⟨105205,105307,17083,17084⟩, ⟨105307,105409,17084,17086⟩, ⟨105409,105511,17086,17087⟩, ⟨105511,105614,17087,17088⟩, ⟨105614,105717,17088,17090⟩, ⟨105717,105820,17090,17091⟩, ⟨105820,105923,17091,17093⟩, ⟨105923,106026,17093,17094⟩, ⟨106026,106129,17094,17096⟩, ⟨106129,106232,17096,17097⟩, ⟨106232,106335,17097,17099⟩, ⟨106335,106438,17099,17100⟩, ⟨106438,106541,17100,17101⟩, ⟨106541,106645,17101,17103⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 104289 106645) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After98385.N267
namespace FM06.Chunk0After98385Sum_268
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_16 : terms 268 entries 0 16 = (643689366081266437/312166400000000000 : Rat) := by
  decide +kernel
theorem s_16_17 : terms 268 entries 16 17 = (1073443796397931832982529/1374630779904000000000000 : Rat) := by
  decide +kernel
theorem s_0_33 : terms 268 entries 0 33 = (355622755607532064565323759/125091400971264000000000000 : Rat) := by
  rw [terms_split 268 entries 0 16 17, s_0_16, s_16_17]
  decide +kernel
theorem s_33_17 : terms 268 entries 33 17 = (2931869630894003953383/8771722158080000000000 : Rat) := by
  decide +kernel
theorem s_50_17 : terms 268 entries 50 17 = (91228956799866788883/523470807040000000000 : Rat) := by
  decide +kernel
theorem s_33_34 : terms 268 entries 33 34 = (425421092226865993435834389/836589843243642880000000000 : Rat) := by
  rw [terms_split 268 entries 33 17 17, s_33_17, s_50_17]
  decide +kernel
theorem s_0_67 : terms 268 entries 0 67 = (36514578245452586571936574954361644391/10895251233683434092174336000000000000 : Rat) := by
  rw [terms_split 268 entries 0 33 34, s_0_33, s_33_34]
  decide +kernel
theorem s_67_16 : terms 268 entries 67 16 = (461216276530017632353/2528282327040000000000 : Rat) := by
  decide +kernel
theorem s_83_17 : terms 268 entries 83 17 = (39535143860662698603/393282461696000000000 : Rat) := by
  decide +kernel
theorem s_67_33 : terms 268 entries 67 33 = (2050375161263160713259330763/7246451561339658240000000000 : Rat) := by
  rw [terms_split 268 entries 67 16 17, s_67_16, s_83_17]
  decide +kernel
theorem s_100_17 : terms 268 entries 100 17 = (124289211490347774792711/940637041581056000000000 : Rat) := by
  decide +kernel
theorem s_117_17 : terms 268 entries 117 17 = (3745125465610840350231/62778721280000000000000 : Rat) := by
  decide +kernel
theorem s_100_34 : terms 268 entries 100 34 = (165075814840624593503534246758467/860715815343121576960000000000000 : Rat) := by
  rw [terms_split 268 entries 100 17 17, s_100_17, s_117_17]
  decide +kernel
theorem s_67_67 : terms 268 entries 67 67 = (539478673200859625339833697398181526932991347/1136371754016095120276458886991360000000000000 : Rat) := by
  rw [terms_split 268 entries 67 33 34, s_67_33, s_100_34]
  decide +kernel
theorem s_0_134 : terms 268 entries 0 134 = (460314550370029470442740664594508795897878463987913446711560946371/120307211548379861037740203449416444415050406852142080000000000000 : Rat) := by
  rw [terms_split 268 entries 0 67 67, s_0_67, s_67_67]
  decide +kernel
theorem s_134_16 : terms 268 entries 134 16 = (77166968910942404823/1557350555648000000000 : Rat) := by
  decide +kernel
theorem s_150_17 : terms 268 entries 150 17 = (212552682115028615559/5302356930560000000000 : Rat) := by
  decide +kernel
theorem s_134_33 : terms 268 entries 134 33 = (2697155761760858944753002741/30089889342538915840000000000 : Rat) := by
  rw [terms_split 268 entries 134 16 17, s_134_16, s_150_17]
  decide +kernel
theorem s_167_17 : terms 268 entries 167 17 = (43689165598145545677/936342504448000000000 : Rat) := by
  decide +kernel
theorem s_184_17 : terms 268 entries 184 17 = (29231153431697726977557/991481780869120000000000 : Rat) := by
  decide +kernel
theorem s_167_34 : terms 268 entries 167 34 = (69030647582104333318591969323699/906607943177299760650240000000000 : Rat) := by
  rw [terms_split 268 entries 167 17 17, s_167_17, s_184_17]
  decide +kernel
theorem s_134_67 : terms 268 entries 134 67 = (10546612370774571864027183308944271910858741/63618779587853915731289352460785221632000000 : Rat) := by
  rw [terms_split 268 entries 134 33 34, s_134_33, s_167_34]
  decide +kernel
theorem s_201_17 : terms 268 entries 201 17 = (23310539673489/4321280000000000 : Rat) := by
  decide +kernel
theorem s_218_17 : terms 268 entries 218 17 = (105515356195265257936689/7412366323671040000000000 : Rat) := by
  decide +kernel
theorem s_201_34 : terms 268 entries 201 34 = (30700569222746261614751001/1564009294294589440000000000 : Rat) := by
  rw [terms_split 268 entries 201 17 17, s_201_17, s_218_17]
  decide +kernel
theorem s_235_17 : terms 268 entries 235 17 = (7059426479159666731247/1071240984207360000000000 : Rat) := by
  decide +kernel
theorem s_252_17 : terms 268 entries 252 17 = (65043413407027143/46372833280000000000 : Rat) := by
  decide +kernel
theorem s_235_34 : terms 268 entries 235 34 = (578712070552761443584697933/72406249363559669760000000000 : Rat) := by
  rw [terms_split 268 entries 235 17 17, s_235_17, s_252_17]
  decide +kernel
theorem s_201_68 : terms 268 entries 201 68 = (142477195070653940241988750029719763313/5158110523263459840722025354240000000000 : Rat) := by
  rw [terms_split 268 entries 201 34 34, s_201_34, s_235_34]
  decide +kernel
theorem s_134_135 : terms 268 entries 134 135 = (115629404595616591801336059952965776834560686261689273113139712340683119/597876152324233105573447119388423866464522755480355651377029120000000000 : Rat) := by
  rw [terms_split 268 entries 134 67 68, s_134_67, s_201_68]
  decide +kernel
theorem s_0_269 : terms 268 entries 0 269 = (112556545492217999643252355381354259537803965699934155977555873706442601492302671482592667325656428991928153857557433001/28002208982678759107993079498497896495644465908170681807382372997340396258948775819592012481802872793764480000000000000 : Rat) := by
  rw [terms_split 268 entries 0 134 135, s_0_134, s_134_135]
  decide +kernel
theorem cesaro : cesLo 268 = (112556545492217999643252355381354259537803965699934155977555873706442601492302671482592667325656428991928153857557433001/28002208982678759107993079498497896495644465908170681807382372997340396258948775819592012481802872793764480000000000000 : Rat) := by
  rw [ces_terms_cap 268 700 (by decide), primes_eq, entries_eq]
  exact s_0_269
end FM06.Chunk0After98385Sum_268
namespace FM06.Lower.C0.Chunk0After98385.N268
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨268, (2145741/131072 : Rat), (17165929/1048576 : Rat), (57247025620977/10240000000000 : Rat), (44729654011/8000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (112556545492217999643252355381354259537803965699934155977555873706442601492302671482592667325656428991928153857557433001/28002208982678759107993079498497896495644465908170681807382372997340396258948775819592012481802872793764480000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (371158654469/32000000000 : Rat)
theorem core_eq : coreData 268 = base := by
  unfold coreData; simp only [show 268<NP by decide,ite_true,FM06.Chunk0After98385Sum_268.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((746457228366+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,314643339397), (3,204468264638), (5,128279699421), (7,109541620121), (11,88558000560), (13,81879415036), (17,72227337495), (19,68584013308), (23,62775697678), (29,56426495789), (31,54729928248), (37,50491689842), (41,48195154725), (43,47169197614), (47,45315263988), (53,42931938229), (59,40919959046), (61,40312704391), (67,38662109352), (71,37675779932), (73,37213301448), (79,35929277129), (83,35150481159), (89,34080348321), (97,32807042825), (101,32224977008), (103,31950188324), (107,31414291026), (109,31159543490), (113,30668254890), (127,29124940075), (131,28728137517), (137,28166053809), (139,27987781796), (149,27140423734), (151,26979850003), (157,26521009137), (163,26082498500), (167,25807057178), (173,25403760348), (179,25024158599), (181,24902691856), (191,24313608316), (193,24202812923), (197,23984382594), (199,23876690519), (211,23261044345), (223,22693603551), (227,22515215439), (229,22427059477), (233,22256337552), (239,22003222702), (241,21922457691), (251,21527142845), (257,21299918141), (263,21080695530)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 106645 106901 746457228366 weights = [106680, 106860, 106890] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 106645≤q) (hi : q<106901) : sumDiv q (wList anchor) 0 ≤ 746457228366 ∨ Ankeny.Checker.checkGen q 268=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=746457228366) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q106680.fallback
    · exact Q106860.fallback
    · exact Q106890.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 106901 107157 746457228366 weights = [106950, 107010, 107100] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 106901≤q) (hi : q<107157) : sumDiv q (wList anchor) 0 ≤ 746457228366 ∨ Ankeny.Checker.checkGen q 268=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=746457228366) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q106950.fallback
    · exact Q107010.fallback
    · exact Q107100.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 107157 107413 746457228366 weights = [107160, 107184, 107250, 107310] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 107157≤q) (hi : q<107413) : sumDiv q (wList anchor) 0 ≤ 746457228366 ∨ Ankeny.Checker.checkGen q 268=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=746457228366) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q107160.fallback
    · exact Q107184.fallback
    · exact Q107250.fallback
    · exact Q107310.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 107413 107669 746457228366 weights = [107520, 107580, 107640] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 107413≤q) (hi : q<107669) : sumDiv q (wList anchor) 0 ≤ 746457228366 ∨ Ankeny.Checker.checkGen q 268=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=746457228366) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q107520.fallback
    · exact Q107580.fallback
    · exact Q107640.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 107669 107925 746457228366 weights = [107730, 107880, 107910] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 107669≤q) (hi : q<107925) : sumDiv q (wList anchor) 0 ≤ 746457228366 ∨ Ankeny.Checker.checkGen q 268=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=746457228366) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q107730.fallback
    · exact Q107880.fallback
    · exact Q107910.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 107925 108181 746457228366 weights = [107940, 108108, 108120, 108150] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 107925≤q) (hi : q<108181) : sumDiv q (wList anchor) 0 ≤ 746457228366 ∨ Ankeny.Checker.checkGen q 268=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=746457228366) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q107940.fallback
    · exact Q108108.fallback
    · exact Q108120.fallback
    · exact Q108150.fallback
theorem candidates_eq6 : FM06.Chunk0.CRT.budgetMisses 108181 108437 746457228366 weights = [108240, 108360, 108420] := by decide +kernel
theorem familyPart6 (q : Nat) (lo : 108181≤q) (hi : q<108437) : sumDiv q (wList anchor) 0 ≤ 746457228366 ∨ Ankeny.Checker.checkGen q 268=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=746457228366) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq6] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q108240.fallback
    · exact Q108360.fallback
    · exact Q108420.fallback
theorem candidates_eq7 : FM06.Chunk0.CRT.budgetMisses 108437 108693 746457228366 weights = [108528, 108570, 108630] := by decide +kernel
theorem familyPart7 (q : Nat) (lo : 108437≤q) (hi : q<108693) : sumDiv q (wList anchor) 0 ≤ 746457228366 ∨ Ankeny.Checker.checkGen q 268=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=746457228366) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq7] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q108528.fallback
    · exact Q108570.fallback
    · exact Q108630.fallback
theorem candidates_eq8 : FM06.Chunk0.CRT.budgetMisses 108693 108949 746457228366 weights = [108780, 108810] := by decide +kernel
theorem familyPart8 (q : Nat) (lo : 108693≤q) (hi : q<108949) : sumDiv q (wList anchor) 0 ≤ 746457228366 ∨ Ankeny.Checker.checkGen q 268=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=746457228366) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq8] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q108780.fallback
    · exact Q108810.fallback
theorem family (q : Nat) (lo : 106645≤q) (hi : q<108949) : sumDiv q (wList anchor) 0 ≤ 746457228366 ∨ Ankeny.Checker.checkGen q 268=true := by
  by_cases bound0 : q < 106901
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 107157
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 107413
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 107669
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 107925
          · exact familyPart4 q (by omega) bound4
          · by_cases bound5 : q < 108181
            · exact familyPart5 q (by omega) bound5
            · by_cases bound6 : q < 108437
              · exact familyPart6 q (by omega) bound6
              · by_cases bound7 : q < 108693
                · exact familyPart7 q (by omega) bound7
                · exact familyPart8 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨106645,106749,17103,17104⟩, ⟨106749,106853,17104,17106⟩, ⟨106853,106957,17106,17107⟩, ⟨106957,107061,17107,17109⟩, ⟨107061,107165,17109,17110⟩, ⟨107165,107269,17110,17111⟩, ⟨107269,107373,17111,17113⟩, ⟨107373,107477,17113,17114⟩, ⟨107477,107581,17114,17116⟩, ⟨107581,107686,17116,17117⟩, ⟨107686,107791,17117,17119⟩, ⟨107791,107896,17119,17120⟩, ⟨107896,108001,17120,17121⟩, ⟨108001,108106,17121,17123⟩, ⟨108106,108211,17123,17124⟩, ⟨108211,108316,17124,17126⟩, ⟨108316,108421,17126,17127⟩, ⟨108421,108526,17127,17129⟩, ⟨108526,108631,17129,17130⟩, ⟨108631,108737,17130,17132⟩, ⟨108737,108843,17132,17133⟩, ⟨108843,108949,17133,17134⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 106645 108949) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After98385.N268
namespace FM06.Chunk0After98385Sum_269
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_16 : terms 269 entries 0 16 = (1292293591595545867/626662400000000000 : Rat) := by
  decide +kernel
theorem s_16_17 : terms 269 entries 16 17 = (538914131967894259768591/689879999616000000000000 : Rat) := by
  decide +kernel
theorem s_0_33 : terms 269 entries 0 33 = (1394556578235965752386587/490461562227000000000000 : Rat) := by
  rw [terms_split 269 entries 0 16 17, s_0_16, s_16_17]
  decide +kernel
theorem s_33_17 : terms 269 entries 33 17 = (1472435475389455248351/4402226232320000000000 : Rat) := by
  decide +kernel
theorem s_50_17 : terms 269 entries 50 17 = (45831512198489768817/262712028160000000000 : Rat) := by
  decide +kernel
theorem s_33_34 : terms 269 entries 33 34 = (21367739143143851981629641/41985572356817152000000000 : Rat) := by
  rw [terms_split 269 entries 33 17 17, s_33_17, s_50_17]
  decide +kernel
theorem s_0_67 : terms 269 entries 0 67 = (4582535239153400932984879679306448941/1366988144524647281154336000000000000 : Rat) := by
  rw [terms_split 269 entries 0 33 34, s_0_33, s_33_34]
  decide +kernel
theorem s_67_17 : terms 269 entries 67 17 = (6194919765271414481798741/28224479757911040000000000 : Rat) := by
  decide +kernel
theorem s_84_17 : terms 269 entries 84 17 = (379894429703417343/5945029120000000000 : Rat) := by
  decide +kernel
theorem s_67_34 : terms 269 entries 67 34 = (69051029626378637793834880651/243661933750046008320000000000 : Rat) := by
  rw [terms_split 269 entries 67 17 17, s_67_17, s_84_17]
  decide +kernel
theorem s_101_17 : terms 269 entries 101 17 = (500234567516965894252383/3776587525153792000000000 : Rat) := by
  decide +kernel
theorem s_118_17 : terms 269 entries 118 17 = (942925663237610565837/15753242560000000000000 : Rat) := by
  decide +kernel
theorem s_101_34 : terms 269 entries 101 34 = (83072126044972599941580094422243/431963720759887507840000000000000 : Rat) := by
  rw [terms_split 269 entries 101 17 17, s_101_17, s_118_17]
  decide +kernel
theorem s_67_68 : terms 269 entries 67 68 = (4544197126996446483560085619875213054448195499/9552625057197799604823982518771120000000000000 : Rat) := by
  rw [terms_split 269 entries 67 34 34, s_67_34, s_101_34]
  decide +kernel
theorem s_0_135 : terms 269 entries 0 135 = (3871368072337034868297724199290104168732090098014982615878911653107/1011332497078568206848503585246656985864017482600819360000000000000 : Rat) := by
  rw [terms_split 269 entries 0 67 68, s_0_67, s_67_68]
  decide +kernel
theorem s_135_16 : terms 269 entries 135 16 = (194442636367520857599/3907903912960000000000 : Rat) := by
  decide +kernel
theorem s_151_17 : terms 269 entries 151 17 = (9228581739501285906303/177759537605632000000000 : Rat) := by
  decide +kernel
theorem s_135_33 : terms 269 entries 135 33 = (128202768903888154234013340279/1260940390797458690560000000000 : Rat) := by
  rw [terms_split 269 entries 135 16 17, s_135_16, s_151_17]
  decide +kernel
theorem s_168_17 : terms 269 entries 168 17 = (266673576902252711907/7541201607680000000000 : Rat) := by
  decide +kernel
theorem s_185_17 : terms 269 entries 185 17 = (29631351808845896915847/995181339752960000000000 : Rat) := by
  decide +kernel
theorem s_168_34 : terms 269 entries 168 34 = (709869547857949315002710640537/10898093516609779051520000000000 : Rat) := by
  rw [terms_split 269 entries 168 17 17, s_168_17, s_185_17]
  decide +kernel
theorem s_135_67 : terms 269 entries 135 67 = (665737961690898930539710071690821572201896639/3991010193361171485941426262115490816000000000 : Rat) := by
  rw [terms_split 269 entries 135 33 34, s_135_33, s_168_34]
  decide +kernel
theorem s_202_17 : terms 269 entries 202 17 = (794603133080511/145303040000000000 : Rat) := by
  decide +kernel
theorem s_219_17 : terms 269 entries 219 17 = (27037541845923422698671/1860006101742080000000000 : Rat) := by
  decide +kernel
theorem s_202_34 : terms 269 entries 202 34 = (1962783058032139217339937/98115321866894720000000000 : Rat) := by
  rw [terms_split 269 entries 202 17 17, s_202_17, s_219_17]
  decide +kernel
theorem s_236_17 : terms 269 entries 236 17 = (3674013821486121779321/537619076029440000000000 : Rat) := by
  decide +kernel
theorem s_253_17 : terms 269 entries 253 17 = (145826611971624399/93091732480000000000 : Rat) := by
  decide +kernel
theorem s_236_34 : terms 269 entries 236 34 = (38156682027828120260507311/4542276370988234880000000000 : Rat) := by
  rw [terms_split 269 entries 236 17 17, s_236_17, s_253_17]
  decide +kernel
theorem s_202_68 : terms 269 entries 202 68 = (36765968414290568314716784360335037139/1294339301080103262270732108480000000000 : Rat) := by
  rw [terms_split 269 entries 202 34 34, s_202_34, s_236_34]
  decide +kernel
theorem s_135_135 : terms 269 entries 135 135 = (58574823579676998537255283186255617328648408808108812035751366590501209/300053516744811017535927752081130634475665338104879981754516480000000000 : Rat) := by
  rw [terms_split 269 entries 135 67 68, s_135_67, s_202_68]
  decide +kernel
theorem s_0_270 : terms 269 entries 0 270 = (30305148145709183732386926319312824880474227516108543583462830261822133597076251613631773033391527273853015038456954526769/7532594216340586200050138385095934157328361329297913406185858336284566593657220695470251357604972781522645120000000000000 : Rat) := by
  rw [terms_split 269 entries 0 135 135, s_0_135, s_135_135]
  decide +kernel
theorem cesaro : cesLo 269 = (30305148145709183732386926319312824880474227516108543583462830261822133597076251613631773033391527273853015038456954526769/7532594216340586200050138385095934157328361329297913406185858336284566593657220695470251357604972781522645120000000000000 : Rat) := by
  rw [ces_terms_cap 269 700 (by decide), primes_eq, entries_eq]
  exact s_0_270
end FM06.Chunk0After98385Sum_269
namespace FM06.Lower.C0.Chunk0After98385.N269
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨269, (17197925/1048576 : Rat), (8598963/524288 : Rat), (11457722890359/2048000000000 : Rat), (447621452851/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (30305148145709183732386926319312824880474227516108543583462830261822133597076251613631773033391527273853015038456954526769/7532594216340586200050138385095934157328361329297913406185858336284566593657220695470251357604972781522645120000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (929575352001/80000000000 : Rat)
theorem core_eq : coreData 269 = base := by
  unfold coreData; simp only [show 269<NP by decide,ite_true,FM06.Chunk0After98385Sum_269.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((748754562717+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,315100291004), (3,204781915886), (5,128471677685), (7,109709625743), (11,88699284974), (13,82012224339), (17,72347920515), (19,68699987419), (23,62884332349), (29,56527107676), (31,54828396885), (37,50584798032), (41,48285355432), (43,47258097523), (47,45401811274), (53,43015456449), (59,41000912654), (61,40392883290), (67,38740176173), (71,37752582046), (73,37289509489), (79,36003832657), (83,35224031600), (89,34152513893), (97,32877554316), (101,32294729994), (103,32019582179), (107,31482984380), (109,31227903025), (113,30735969752), (127,29190620166), (131,28793291766), (137,28230461027), (139,28051951492), (149,27203461191), (151,27042672211), (157,26583214753), (163,26144113047), (167,25868299350), (173,25464455991), (179,25084338101), (181,24962705844), (191,24372817173), (193,24261869868), (197,24043139593), (199,23935299407), (211,23318803491), (223,22750574702), (227,22571937891), (229,22483658833), (233,22312698230), (239,22059228535), (241,21978350121), (251,21582478476), (257,21354932479), (263,21135399036), (269,20920034079)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 108949 109205 748754562717 weights = [108990, 109032, 109140, 109200] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 108949≤q) (hi : q<109205) : sumDiv q (wList anchor) 0 ≤ 748754562717 ∨ Ankeny.Checker.checkGen q 269=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=748754562717) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q108990.fallback
    · exact Q109032.fallback
    · exact Q109140.fallback
    · exact Q109200.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 109205 109461 748754562717 weights = [109410] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 109205≤q) (hi : q<109461) : sumDiv q (wList anchor) 0 ≤ 748754562717 ∨ Ankeny.Checker.checkGen q 269=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=748754562717) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q109410.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 109461 109717 748754562717 weights = [109494, 109560, 109620, 109650, 109710] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 109461≤q) (hi : q<109717) : sumDiv q (wList anchor) 0 ≤ 748754562717 ∨ Ankeny.Checker.checkGen q 269=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=748754562717) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q109494.fallback
    · exact Q109560.fallback
    · exact Q109620.fallback
    · exact Q109650.fallback
    · exact Q109710.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 109717 109973 748754562717 weights = [109746, 109830, 109890, 109956] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 109717≤q) (hi : q<109973) : sumDiv q (wList anchor) 0 ≤ 748754562717 ∨ Ankeny.Checker.checkGen q 269=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=748754562717) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q109746.fallback
    · exact Q109830.fallback
    · exact Q109890.fallback
    · exact Q109956.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 109973 110229 748754562717 weights = [109980, 110040, 110124, 110220] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 109973≤q) (hi : q<110229) : sumDiv q (wList anchor) 0 ≤ 748754562717 ∨ Ankeny.Checker.checkGen q 269=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=748754562717) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q109980.fallback
    · exact Q110040.fallback
    · exact Q110124.fallback
    · exact Q110220.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 110229 110485 748754562717 weights = [110250, 110460] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 110229≤q) (hi : q<110485) : sumDiv q (wList anchor) 0 ≤ 748754562717 ∨ Ankeny.Checker.checkGen q 269=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=748754562717) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q110250.fallback
    · exact Q110460.fallback
theorem candidates_eq6 : FM06.Chunk0.CRT.budgetMisses 110485 110741 748754562717 weights = [110550, 110580, 110670] := by decide +kernel
theorem familyPart6 (q : Nat) (lo : 110485≤q) (hi : q<110741) : sumDiv q (wList anchor) 0 ≤ 748754562717 ∨ Ankeny.Checker.checkGen q 269=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=748754562717) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq6] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q110550.fallback
    · exact Q110580.fallback
    · exact Q110670.fallback
theorem candidates_eq7 : FM06.Chunk0.CRT.budgetMisses 110741 110997 748754562717 weights = [110760, 110838, 110880] := by decide +kernel
theorem familyPart7 (q : Nat) (lo : 110741≤q) (hi : q<110997) : sumDiv q (wList anchor) 0 ≤ 748754562717 ∨ Ankeny.Checker.checkGen q 269=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=748754562717) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq7] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q110760.fallback
    · exact Q110838.fallback
    · exact Q110880.fallback
theorem candidates_eq8 : FM06.Chunk0.CRT.budgetMisses 110997 111195 748754562717 weights = [111090, 111150, 111180] := by decide +kernel
theorem familyPart8 (q : Nat) (lo : 110997≤q) (hi : q<111195) : sumDiv q (wList anchor) 0 ≤ 748754562717 ∨ Ankeny.Checker.checkGen q 269=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=748754562717) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq8] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q111090.fallback
    · exact Q111150.fallback
    · exact Q111180.fallback
theorem family (q : Nat) (lo : 108949≤q) (hi : q<111195) : sumDiv q (wList anchor) 0 ≤ 748754562717 ∨ Ankeny.Checker.checkGen q 269=true := by
  by_cases bound0 : q < 109205
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 109461
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 109717
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 109973
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 110229
          · exact familyPart4 q (by omega) bound4
          · by_cases bound5 : q < 110485
            · exact familyPart5 q (by omega) bound5
            · by_cases bound6 : q < 110741
              · exact familyPart6 q (by omega) bound6
              · by_cases bound7 : q < 110997
                · exact familyPart7 q (by omega) bound7
                · exact familyPart8 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨108949,109055,17134,17136⟩, ⟨109055,109161,17136,17137⟩, ⟨109161,109267,17137,17139⟩, ⟨109267,109373,17139,17140⟩, ⟨109373,109479,17140,17142⟩, ⟨109479,109585,17142,17143⟩, ⟨109585,109692,17143,17144⟩, ⟨109692,109799,17144,17146⟩, ⟨109799,109906,17146,17147⟩, ⟨109906,110013,17147,17149⟩, ⟨110013,110120,17149,17150⟩, ⟨110120,110227,17150,17152⟩, ⟨110227,110334,17152,17153⟩, ⟨110334,110441,17153,17154⟩, ⟨110441,110548,17154,17156⟩, ⟨110548,110655,17156,17157⟩, ⟨110655,110763,17157,17159⟩, ⟨110763,110871,17159,17160⟩, ⟨110871,110979,17160,17162⟩, ⟨110979,111087,17162,17163⟩, ⟨111087,111195,17163,17165⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 108949 111195) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After98385.N269
