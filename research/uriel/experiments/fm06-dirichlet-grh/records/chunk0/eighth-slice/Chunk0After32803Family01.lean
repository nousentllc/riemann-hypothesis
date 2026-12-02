import FamilyRows
import Chunk0After32803Lift01
namespace FM06.Chunk0After32803Sum_219
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_27 : terms 219 entries 0 27 = (16207291190169673193121/6316908416000000000000 : Rat) := by
  decide +kernel
theorem s_27_28 : terms 219 entries 27 28 = (107055074000595730540101929/170765350374743040000000000 : Rat) := by
  decide +kernel
theorem s_0_55 : terms 219 entries 0 55 = (658157422762635368043810525154531/206150065539269482176000000000000 : Rat) := by
  rw [terms_split 219 entries 0 27 28, s_0_27, s_27_28]
  decide +kernel
theorem s_55_27 : terms 219 entries 55 27 = (155812471362645455930153/568705505938560000000000 : Rat) := by
  decide +kernel
theorem s_82_28 : terms 219 entries 82 28 = (5903213979542023289476239499/32493876723704744960000000000 : Rat) := by
  decide +kernel
theorem s_55_55 : terms 219 entries 55 55 = (180225632049927308695436578472021784631/395536100215319036626141486080000000000 : Rat) := by
  rw [terms_split 219 entries 55 27 28, s_55_27, s_82_28]
  decide +kernel
theorem s_0_110 : terms 219 entries 0 110 = (530605283579920488404241831268670060834224562705247622757/145440555405492082871800062497508369904524672000000000000 : Rat) := by
  rw [terms_split 219 entries 0 55 55, s_0_55, s_55_55]
  decide +kernel
theorem s_110_27 : terms 219 entries 110 27 = (8196034665780527849313/120769979440000000000000 : Rat) := by
  decide +kernel
theorem s_137_28 : terms 219 entries 137 28 = (264614405070057530917550673/4098063287323397120000000000 : Rat) := by
  decide +kernel
theorem s_110_55 : terms 219 entries 110 55 = (1402939747973111090616738395628141723/10593386535827600231450240000000000000 : Rat) := by
  rw [terms_split 219 entries 110 27 28, s_110_27, s_137_28]
  decide +kernel
theorem s_165_27 : terms 219 entries 165 27 = (401964995689228760106021/13055423539518464000000000 : Rat) := by
  decide +kernel
theorem s_192_28 : terms 219 entries 192 28 = (277049071304183339021/29834714915072000000000 : Rat) := by
  decide +kernel
theorem s_165_55 : terms 219 entries 165 55 = (835268836650933756250145489444137/20842510669790967482530816000000000 : Rat) := by
  rw [terms_split 219 entries 165 27 28, s_165_27, s_192_28]
  decide +kernel
theorem s_110_110 : terms 219 entries 110 110 = (254769854413111378846526205003836132789410348286047024867/1476835214457183305118176740095149541052768960000000000000 : Rat) := by
  rw [terms_split 219 entries 110 55 55, s_110_55, s_165_55]
  decide +kernel
theorem s_0_220 : terms 219 entries 0 220 = (13512092282901174179907638201231939236951558416385112862209820547459522416185294508476133881055029/3536481392140439785329734526110274406504360529047363385287469287614125652580555489920000000000000 : Rat) := by
  rw [terms_split 219 entries 0 110 110, s_0_110, s_110_110]
  decide +kernel
theorem cesaro : cesLo 219 = (13512092282901174179907638201231939236951558416385112862209820547459522416185294508476133881055029/3536481392140439785329734526110274406504360529047363385287469287614125652580555489920000000000000 : Rat) := by
  rw [ces_terms_cap 219 700 (by decide), primes_eq, entries_eq]
  exact s_0_220
end FM06.Chunk0After32803Sum_219
namespace FM06.Lower.C0.Chunk0After32803.N219
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨219, (15517507/1048576 : Rat), (3879377/262144 : Rat), (55181447023683/10240000000000 : Rat), (431159207307/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (13512092282901174179907638201231939236951558416385112862209820547459522416185294508476133881055029/3536481392140439785329734526110274406504360529047363385287469287614125652580555489920000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (209785326439/20000000000 : Rat)
theorem core_eq : coreData 219 = base := by
  unfold coreData; simp only [show 219<NP by decide,ite_true,FM06.Chunk0After32803Sum_219.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((633936375815+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,291715664631), (3,188857245939), (5,118673093695), (7,101156855715), (11,81534168621), (13,75286919634), (17,66256745314), (19,62847729467), (23,57412346008), (29,51470512497), (31,49882704734), (37,45916366246), (41,43767217107), (43,42807182557), (47,41072437877), (53,38842489400), (59,36960305883), (61,36392239586), (67,34848468398), (71,33926075377), (73,33493624522), (79,32293101327), (83,31565076069), (89,30564877054), (97,29375065357), (101,28831271452), (103,28574607037), (107,28074041131), (109,27836131887), (113,27377354106), (127,25936602497), (131,25566293811), (137,25041842617), (139,24875535931), (149,24085189691), (151,23935450754), (157,23507649366), (163,23098881410), (167,22842180477), (173,22466374393), (179,22112735362), (181,21999594503), (191,21450992700), (193,21347836228), (197,21144485339), (199,21044237791), (211,20471293925)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 35090 35346 633936375815 weights = [35100, 35112, 35178, 35190, 35250, 35280, 35310, 35340] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 35090≤q) (hi : q<35346) : sumDiv q (wList anchor) 0 ≤ 633936375815 ∨ Ankeny.Checker.checkGen q 219=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=633936375815) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q35100.fallback
    · exact Q35112.fallback
    · exact Q35178.fallback
    · exact Q35190.fallback
    · exact Q35250.fallback
    · exact Q35280.fallback
    · exact Q35310.fallback
    · exact Q35340.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 35346 35602 633936375815 weights = [35400, 35420, 35490, 35520, 35574] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 35346≤q) (hi : q<35602) : sumDiv q (wList anchor) 0 ≤ 633936375815 ∨ Ankeny.Checker.checkGen q 219=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=633936375815) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q35400.fallback
    · exact Q35420.fallback
    · exact Q35490.fallback
    · exact Q35520.fallback
    · exact Q35574.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 35602 35858 633936375815 weights = [35640, 35670, 35700, 35742] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 35602≤q) (hi : q<35858) : sumDiv q (wList anchor) 0 ≤ 633936375815 ∨ Ankeny.Checker.checkGen q 219=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=633936375815) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q35640.fallback
    · exact Q35670.fallback
    · exact Q35700.fallback
    · exact Q35742.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 35858 35907 633936375815 weights = [35880] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 35858≤q) (hi : q<35907) : sumDiv q (wList anchor) 0 ≤ 633936375815 ∨ Ankeny.Checker.checkGen q 219=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=633936375815) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q35880.fallback
theorem family (q : Nat) (lo : 35090≤q) (hi : q<35907) : sumDiv q (wList anchor) 0 ≤ 633936375815 ∨ Ankeny.Checker.checkGen q 219=true := by
  by_cases bound0 : q < 35346
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 35602
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 35858
      · exact familyPart2 q (by omega) bound2
      · exact familyPart3 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨35090,35124,15461,15462⟩, ⟨35124,35158,15462,15464⟩, ⟨35158,35192,15464,15465⟩, ⟨35192,35226,15465,15466⟩, ⟨35226,35260,15466,15468⟩, ⟨35260,35294,15468,15469⟩, ⟨35294,35328,15469,15471⟩, ⟨35328,35362,15471,15472⟩, ⟨35362,35396,15472,15473⟩, ⟨35396,35430,15473,15475⟩, ⟨35430,35464,15475,15476⟩, ⟨35464,35498,15476,15478⟩, ⟨35498,35532,15478,15479⟩, ⟨35532,35566,15479,15481⟩, ⟨35566,35600,15481,15482⟩, ⟨35600,35634,15482,15483⟩, ⟨35634,35668,15483,15485⟩, ⟨35668,35702,15485,15486⟩, ⟨35702,35736,15486,15488⟩, ⟨35736,35770,15488,15489⟩, ⟨35770,35804,15489,15490⟩, ⟨35804,35838,15490,15492⟩, ⟨35838,35872,15492,15493⟩, ⟨35872,35907,15493,15495⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 35090 35907) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After32803.N219
namespace FM06.Chunk0After32803Sum_220
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_27 : terms 220 entries 0 27 = (19541350942048311970681/7614903296000000000000 : Rat) := by
  decide +kernel
theorem s_27_28 : terms 220 entries 27 28 = (40368277552103053798386583/64329412812403200000000000 : Rat) := by
  decide +kernel
theorem s_0_55 : terms 220 entries 0 55 = (1587341884586467510562634415097837/497019336094677107712000000000000 : Rat) := by
  rw [terms_split 220 entries 0 27 28, s_0_27, s_27_28]
  decide +kernel
theorem s_55_27 : terms 220 entries 55 27 = (137396531758418844830541143/500460845225932800000000000 : Rat) := by
  decide +kernel
theorem s_82_28 : terms 220 entries 82 28 = (17855740778618147261036023449/97926751770069094400000000000 : Rat) := by
  decide +kernel
theorem s_55_55 : terms 220 entries 55 55 = (39756561047190146621296841499626929218127/87017942047370188057751126937600000000000 : Rat) := by
  rw [terms_split 220 entries 55 27 28, s_55_27, s_82_28]
  decide +kernel
theorem s_0_110 : terms 220 entries 0 110 = (46723190015207905704253339384826346780033024702357340326731/12798768875683303292718405499780736551598171136000000000000 : Rat) := by
  rw [terms_split 220 entries 0 55 55, s_0_55, s_55_55]
  decide +kernel
theorem s_110_27 : terms 220 entries 110 27 = (1806909704206170393771/26470132480000000000000 : Rat) := by
  decide +kernel
theorem s_137_28 : terms 220 entries 137 28 = (322065732334438481016357537/4940131086088478720000000000 : Rat) := by
  decide +kernel
theorem s_110_55 : terms 220 entries 110 55 = (154931582046028467968551735522773933/1160919072419463039063040000000000000 : Rat) := by
  rw [terms_split 220 entries 110 27 28, s_110_27, s_137_28]
  decide +kernel
theorem s_165_28 : terms 220 entries 165 28 = (12346527906770291415898617/393451120369049600000000000 : Rat) := by
  decide +kernel
theorem s_193_28 : terms 220 entries 193 28 = (34979404495983613270959/3596513578803200000000000 : Rat) := by
  decide +kernel
theorem s_165_56 : terms 220 entries 165 56 = (12909965633114108176402866496238793/314065229270822797681971200000000000 : Rat) := by
  rw [terms_split 220 entries 165 28 28, s_165_28, s_193_28]
  decide +kernel
theorem s_110_111 : terms 220 entries 110 111 = (56503949009534091073317054449500752378601277481972823089/323689910018012779203983943034553324066360320000000000000 : Rat) := by
  rw [terms_split 220 entries 110 55 56, s_110_55, s_165_56]
  decide +kernel
theorem s_0_221 : terms 220 entries 0 221 = (54110461359926728691947014343420788665721228144971113434490195026595586026330786219763514434761691/14145925568561759141318938104441097626017442116189453541149877150456502610322221959680000000000000 : Rat) := by
  rw [terms_split 220 entries 0 110 111, s_0_110, s_110_111]
  decide +kernel
theorem cesaro : cesLo 220 = (54110461359926728691947014343420788665721228144971113434490195026595586026330786219763514434761691/14145925568561759141318938104441097626017442116189453541149877150456502610322221959680000000000000 : Rat) := by
  rw [ces_terms_cap 220 700 (by decide), primes_eq, entries_eq]
  exact s_0_221
end FM06.Chunk0After32803Sum_220
namespace FM06.Lower.C0.Chunk0After32803.N220
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨220, (15552895/1048576 : Rat), (121507/8192 : Rat), (1725936478947/320000000000 : Rat), (863076544343/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (54110461359926728691947014343420788665721228144971113434490195026595586026330786219763514434761691/14145925568561759141318938104441097626017442116189453541149877150456502610322221959680000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1682073260157/160000000000 : Rat)
theorem core_eq : coreData 220 = base := by
  unfold coreData; simp only [show 220<NP by decide,ite_true,FM06.Chunk0After32803Sum_220.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((636265260900+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,292221780044), (3,189204886277), (5,118885761876), (7,101342954216), (11,81690606370), (13,75433936158), (17,66390155109), (19,62976004193), (23,57532434844), (29,51581640477), (31,49991435865), (37,46019097404), (41,43866689811), (43,42905196656), (47,41167812218), (53,38934461318), (59,37049394219), (61,36480455968), (67,34934306923), (71,34010488726), (73,33577368185), (79,32374980985), (83,31645821286), (89,30644058221), (97,29452376870), (101,28907724916), (103,28650654397), (107,28149295433), (109,27911008328), (113,27451500480), (127,26008442331), (131,25637537065), (137,25112238089), (139,24945661841), (149,24154029495), (151,24004045894), (157,23575543764), (163,23166103539), (167,22908979186), (173,22532551014), (179,22178324504), (181,22064995268), (191,21515476269), (193,21412146778), (197,21208454117), (199,21108037731), (211,20534124840)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 35907 36163 636265260900 weights = [35910, 35970, 36036, 36120] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 35907≤q) (hi : q<36163) : sumDiv q (wList anchor) 0 ≤ 636265260900 ∨ Ankeny.Checker.checkGen q 220=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=636265260900) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q35910.fallback
    · exact Q35970.fallback
    · exact Q36036.fallback
    · exact Q36120.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 36163 36419 636265260900 weights = [36210, 36270, 36300, 36330, 36366, 36414] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 36163≤q) (hi : q<36419) : sumDiv q (wList anchor) 0 ≤ 636265260900 ∨ Ankeny.Checker.checkGen q 220=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=636265260900) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q36210.fallback
    · exact Q36270.fallback
    · exact Q36300.fallback
    · exact Q36330.fallback
    · exact Q36366.fallback
    · exact Q36414.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 36419 36675 636265260900 weights = [36480, 36498, 36540, 36570, 36582, 36600, 36630, 36660] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 36419≤q) (hi : q<36675) : sumDiv q (wList anchor) 0 ≤ 636265260900 ∨ Ankeny.Checker.checkGen q 220=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=636265260900) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q36480.fallback
    · exact Q36498.fallback
    · exact Q36540.fallback
    · exact Q36570.fallback
    · exact Q36582.fallback
    · exact Q36600.fallback
    · exact Q36630.fallback
    · exact Q36660.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 36675 36782 636265260900 weights = [36708, 36720, 36750] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 36675≤q) (hi : q<36782) : sumDiv q (wList anchor) 0 ≤ 636265260900 ∨ Ankeny.Checker.checkGen q 220=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=636265260900) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q36708.fallback
    · exact Q36720.fallback
    · exact Q36750.fallback
theorem family (q : Nat) (lo : 35907≤q) (hi : q<36782) : sumDiv q (wList anchor) 0 ≤ 636265260900 ∨ Ankeny.Checker.checkGen q 220=true := by
  by_cases bound0 : q < 36163
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 36419
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 36675
      · exact familyPart2 q (by omega) bound2
      · exact familyPart3 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨35907,35942,15495,15496⟩, ⟨35942,35977,15496,15498⟩, ⟨35977,36012,15498,15499⟩, ⟨36012,36047,15499,15500⟩, ⟨36047,36082,15500,15502⟩, ⟨36082,36117,15502,15503⟩, ⟨36117,36152,15503,15505⟩, ⟨36152,36187,15505,15506⟩, ⟨36187,36222,15506,15508⟩, ⟨36222,36257,15508,15509⟩, ⟨36257,36292,15509,15510⟩, ⟨36292,36327,15510,15512⟩, ⟨36327,36362,15512,15513⟩, ⟨36362,36397,15513,15515⟩, ⟨36397,36432,15515,15516⟩, ⟨36432,36467,15516,15518⟩, ⟨36467,36502,15518,15519⟩, ⟨36502,36537,15519,15520⟩, ⟨36537,36572,15520,15522⟩, ⟨36572,36607,15522,15523⟩, ⟨36607,36642,15523,15525⟩, ⟨36642,36677,15525,15526⟩, ⟨36677,36712,15526,15527⟩, ⟨36712,36747,15527,15529⟩, ⟨36747,36782,15529,15530⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 35907 36782) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After32803.N220
namespace FM06.Chunk0After32803Sum_221
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_27 : terms 221 entries 0 27 = (6532456899086044753/2545088000000000000 : Rat) := by
  decide +kernel
theorem s_27_28 : terms 221 entries 27 28 = (324727218831861669153879541/516974553874222080000000000 : Rat) := by
  decide +kernel
theorem s_0_55 : terms 221 entries 0 55 = (18044185006138123730996872961819/5647947001075876224000000000000 : Rat) := by
  rw [terms_split 221 entries 0 27 28, s_0_27, s_27_28]
  decide +kernel
theorem s_55_28 : terms 221 entries 55 28 = (69150669301580135133134129/251367833624843520000000000 : Rat) := by
  decide +kernel
theorem s_83_28 : terms 221 entries 83 28 = (18001839618610224653643328401/98371873369023953920000000000 : Rat) := by
  decide +kernel
theorem s_55_56 : terms 221 entries 55 56 = (8008741735089242527658614462776217520413/17482695629517101418875453684736000000000 : Rat) := by
  rw [terms_split 221 entries 55 28 28, s_55_28, s_83_28]
  decide +kernel
theorem s_0_111 : terms 221 entries 0 111 = (33205145071277415599756147023838515434804848495287746677/9090034712843255179487503906094273119032792000000000000 : Rat) := by
  rw [terms_split 221 entries 0 55 56, s_0_55, s_55_56]
  decide +kernel
theorem s_111_27 : terms 221 entries 111 27 = (8245293463389196170469449/100179525137120000000000000 : Rat) := by
  decide +kernel
theorem s_138_28 : terms 221 entries 138 28 = (2361851259319592366660877/45279071417781760000000000 : Rat) := by
  decide +kernel
theorem s_111_55 : terms 221 entries 111 55 = (2156208884306116233210065133434070573/16035194687793833227058240000000000000 : Rat) := by
  rw [terms_split 221 entries 111 27 28, s_111_27, s_138_28]
  decide +kernel
theorem s_166_28 : terms 221 entries 166 28 = (51959459356956518568289317/1466946734012331520000000000 : Rat) := by
  decide +kernel
theorem s_194_28 : terms 221 entries 194 28 = (12555690987920283339/1871948895232000000000 : Rat) := by
  decide +kernel
theorem s_166_56 : terms 221 entries 166 56 = (1022376824343400769927196203908887/24268676807290852548152320000000000 : Rat) := by
  rw [terms_split 221 entries 166 28 28, s_166_28, s_194_28]
  decide +kernel
theorem s_111_111 : terms 221 entries 111 111 = (121469082234285133534867751130732660314354474753247932361/687841058788277155808465878948425813641015680000000000000 : Rat) := by
  rw [terms_split 221 entries 111 55 56, s_111_55, s_166_56]
  decide +kernel
theorem s_0_222 : terms 221 entries 0 222 = (13542997916907615433096827202291819277542732139178655027013442321411217437790981840804132433813279/3536481392140439785329734526110274406504360529047363385287469287614125652580555489920000000000000 : Rat) := by
  rw [terms_split 221 entries 0 111 111, s_0_111, s_111_111]
  decide +kernel
theorem cesaro : cesLo 221 = (13542997916907615433096827202291819277542732139178655027013442321411217437790981840804132433813279/3536481392140439785329734526110274406504360529047363385287469287614125652580555489920000000000000 : Rat) := by
  rw [ces_terms_cap 221 700 (by decide), primes_eq, entries_eq]
  exact s_0_222
end FM06.Chunk0After32803Sum_221
namespace FM06.Lower.C0.Chunk0After32803.N221
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨221, (7794101/524288 : Rat), (15588203/1048576 : Rat), (27635778078561/5120000000000 : Rat), (34549054793/6400000000 : Rat), (0/1 : Rat), (0/1 : Rat), (13542997916907615433096827202291819277542732139178655027013442321411217437790981840804132433813279/3536481392140439785329734526110274406504360529047363385287469287614125652580555489920000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1685972213049/160000000000 : Rat)
theorem core_eq : coreData 221 = base := by
  unfold coreData; simp only [show 221<NP by decide,ite_true,FM06.Chunk0After32803Sum_221.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((638536734736+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,292695663988), (3,189523978516), (5,119083601488), (7,101515017492), (11,81833995652), (13,75568248751), (17,66511393658), (19,63092321704), (23,57640926922), (29,51681595057), (31,50089113556), (37,46111087186), (41,43955599778), (43,42992729733), (47,41252857280), (53,39016307717), (59,37128536107), (61,36558782036), (67,35010409687), (71,34085261884), (73,33651517091), (79,32447394923), (83,31717180917), (89,30713966387), (97,29520553426), (101,28975108308), (103,28717662041), (107,28215571369), (109,27976935493), (113,27516754527), (127,26071574724), (131,25700121817), (137,25174045171), (139,25007221666), (149,24214412146), (151,24064204965), (157,23635062230), (163,23225008606), (167,22967497669), (173,22590502939), (179,22235741344), (181,22122240503), (191,21571887838), (193,21468401004), (197,21264397867), (199,21163828263), (211,20589036815)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 36782 37038 638536734736 weights = [36894, 36900, 36960] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 36782≤q) (hi : q<37038) : sumDiv q (wList anchor) 0 ≤ 638536734736 ∨ Ankeny.Checker.checkGen q 221=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=638536734736) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q36894.fallback
    · exact Q36900.fallback
    · exact Q36960.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 37038 37294 638536734736 weights = [37050, 37128, 37170, 37200, 37230, 37260, 37290] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 37038≤q) (hi : q<37294) : sumDiv q (wList anchor) 0 ≤ 638536734736 ∨ Ankeny.Checker.checkGen q 221=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=638536734736) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q37050.fallback
    · exact Q37128.fallback
    · exact Q37170.fallback
    · exact Q37200.fallback
    · exact Q37230.fallback
    · exact Q37260.fallback
    · exact Q37290.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 37294 37550 638536734736 weights = [37380, 37410, 37422, 37440, 37506] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 37294≤q) (hi : q<37550) : sumDiv q (wList anchor) 0 ≤ 638536734736 ∨ Ankeny.Checker.checkGen q 221=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=638536734736) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q37380.fallback
    · exact Q37410.fallback
    · exact Q37422.fallback
    · exact Q37440.fallback
    · exact Q37506.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 37550 37679 638536734736 weights = [37590, 37620, 37674] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 37550≤q) (hi : q<37679) : sumDiv q (wList anchor) 0 ≤ 638536734736 ∨ Ankeny.Checker.checkGen q 221=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=638536734736) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q37590.fallback
    · exact Q37620.fallback
    · exact Q37674.fallback
theorem family (q : Nat) (lo : 36782≤q) (hi : q<37679) : sumDiv q (wList anchor) 0 ≤ 638536734736 ∨ Ankeny.Checker.checkGen q 221=true := by
  by_cases bound0 : q < 37038
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 37294
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 37550
      · exact familyPart2 q (by omega) bound2
      · exact familyPart3 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨36782,36817,15530,15532⟩, ⟨36817,36852,15532,15533⟩, ⟨36852,36887,15533,15534⟩, ⟨36887,36923,15534,15536⟩, ⟨36923,36959,15536,15537⟩, ⟨36959,36995,15537,15539⟩, ⟨36995,37031,15539,15540⟩, ⟨37031,37067,15540,15542⟩, ⟨37067,37103,15542,15543⟩, ⟨37103,37139,15543,15544⟩, ⟨37139,37175,15544,15546⟩, ⟨37175,37211,15546,15547⟩, ⟨37211,37247,15547,15549⟩, ⟨37247,37283,15549,15550⟩, ⟨37283,37319,15550,15552⟩, ⟨37319,37355,15552,15553⟩, ⟨37355,37391,15553,15554⟩, ⟨37391,37427,15554,15556⟩, ⟨37427,37463,15556,15557⟩, ⟨37463,37499,15557,15559⟩, ⟨37499,37535,15559,15560⟩, ⟨37535,37571,15560,15562⟩, ⟨37571,37607,15562,15563⟩, ⟨37607,37643,15563,15564⟩, ⟨37643,37679,15564,15566⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 36782 37679) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After32803.N221
