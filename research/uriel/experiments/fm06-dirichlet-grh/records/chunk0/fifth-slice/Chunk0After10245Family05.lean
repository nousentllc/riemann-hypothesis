import FamilyRows
import Chunk0After10245Lift05
namespace FM06.Chunk0After10245Sum_185
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_23 : terms 185 entries 0 23 = (16499415464180435263/6960262400000000000 : Rat) := by
  decide +kernel
theorem s_23_23 : terms 185 entries 23 23 = (164058044421219302843359/258966026304000000000000 : Rat) := by
  decide +kernel
theorem s_0_46 : terms 185 entries 0 46 = (22866026592483604070333918477/7611788411153472000000000000 : Rat) := by
  rw [terms_split 185 entries 0 23 23, s_0_23, s_23_23]
  decide +kernel
theorem s_46_23 : terms 185 entries 46 23 = (167905953715127183635617/593157858227200000000000 : Rat) := by
  decide +kernel
theorem s_69_24 : terms 185 entries 69 24 = (67448046919344498365203/402884560018800000000000 : Rat) := by
  decide +kernel
theorem s_46_47 : terms 185 entries 46 47 = (7273922658063654751850170923622819/16146901536051298632883200000000000 : Rat) := by
  rw [terms_split 185 entries 46 23 24, s_46_23, s_69_24]
  decide +kernel
theorem s_0_93 : terms 185 entries 0 93 = (42690540550780137439709264641023834742934502749/12357906811871729298164147983065984000000000000 : Rat) := by
  rw [terms_split 185 entries 0 46 47, s_0_46, s_46_47]
  decide +kernel
theorem s_93_23 : terms 185 entries 93 23 = (145485533624362620042462087/1259681470982988800000000000 : Rat) := by
  decide +kernel
theorem s_116_23 : terms 185 entries 116 23 = (3327376028999055781203/74212998640000000000000 : Rat) := by
  decide +kernel
theorem s_93_46 : terms 185 entries 93 46 = (126590807767969290346709595073398321/789567054838629622276480000000000000 : Rat) := by
  rw [terms_split 185 entries 93 23 23, s_93_23, s_116_23]
  decide +kernel
theorem s_139_23 : terms 185 entries 139 23 = (12250518226576623857529/465071105254400000000000 : Rat) := by
  decide +kernel
theorem s_162_24 : terms 185 entries 162 24 = (202996881500420157196833/17647130138518400000000000 : Rat) := by
  decide +kernel
theorem s_139_47 : terms 185 entries 139 47 = (2623264133879106310951510723970307/69317316875751564679654400000000000 : Rat) := by
  rw [terms_split 185 entries 139 23 24, s_139_23, s_162_24]
  decide +kernel
theorem s_93_93 : terms 185 entries 93 93 = (22364803153085274620955880308926452826567013319221291/112854560099221723873521517715768583483861250000000000 : Rat) := by
  rw [terms_split 185 entries 93 46 47, s_93_46, s_139_47]
  decide +kernel
theorem s_0_186 : terms 185 entries 0 186 = (42363445550835442320974054560199471039575691121738696316054810336251299058845849363201/11597888873188853253435934124353052927222462463476317138382558930993412480000000000000 : Rat) := by
  rw [terms_split 185 entries 0 93 93, s_0_93, s_93_93]
  decide +kernel
theorem cesaro : cesLo 185 = (42363445550835442320974054560199471039575691121738696316054810336251299058845849363201/11597888873188853253435934124353052927222462463476317138382558930993412480000000000000 : Rat) := by
  rw [ces_terms_cap 185 700 (by decide), primes_eq, entries_eq]
  exact s_0_186
end FM06.Chunk0After10245Sum_185
namespace FM06.Lower.C0.Chunk0After10245.N185
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨185, (14262175/1048576 : Rat), (445693/32768 : Rat), (1670484704523/320000000000 : Rat), (835350657111/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (42363445550835442320974054560199471039575691121738696316054810336251299058845849363201/11597888873188853253435934124353052927222462463476317138382558930993412480000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (192889863907/20000000000 : Rat)
theorem core_eq : coreData 185 = base := by
  unfold coreData; simp only [show 185<NP by decide,ite_true,FM06.Chunk0After10245Sum_185.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((552713319732+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,273920362525), (3,176663792520), (5,111201485046), (7,94624435955), (11,76050401194), (13,70136299984), (17,61587347999), (19,58359967269), (23,53214169132), (29,47589393093), (31,46086405119), (37,42332417166), (41,40298609067), (43,39390208924), (47,37748918875), (53,35639441604), (59,33859371058), (61,33322186209), (67,31862632968), (71,30990722041), (73,30581993616), (79,29447504511), (83,28759671040), (89,27814888465), (97,26691328040), (101,26177942188), (103,25935668765), (107,25463210449), (109,25238693089), (113,24805791275), (127,23446800802), (131,23097641652), (137,22603246465), (139,22446496480), (149,21701751046), (151,21560687776), (157,21157733813), (163,20772805952), (167,20531119942), (173,20177376547), (179,19844572681), (181,19738112607)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 15047 15303 552713319732 weights = [15048, 15060, 15090, 15096, 15120, 15150, 15162, 15180, 15204, 15210, 15240, 15246, 15270, 15288, 15300] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 15047≤q) (hi : q<15303) : sumDiv q (wList anchor) 0 ≤ 552713319732 ∨ Ankeny.Checker.checkGen q 185=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=552713319732) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q15048.fallback
    · exact Q15060.fallback
    · exact Q15090.fallback
    · exact Q15096.fallback
    · exact Q15120.fallback
    · exact Q15150.fallback
    · exact Q15162.fallback
    · exact Q15180.fallback
    · exact Q15204.fallback
    · exact Q15210.fallback
    · exact Q15240.fallback
    · exact Q15246.fallback
    · exact Q15270.fallback
    · exact Q15288.fallback
    · exact Q15300.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 15303 15429 552713319732 weights = [15312, 15330, 15360, 15372, 15390, 15400, 15420] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 15303≤q) (hi : q<15429) : sumDiv q (wList anchor) 0 ≤ 552713319732 ∨ Ankeny.Checker.checkGen q 185=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=552713319732) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q15312.fallback
    · exact Q15330.fallback
    · exact Q15360.fallback
    · exact Q15372.fallback
    · exact Q15390.fallback
    · exact Q15400.fallback
    · exact Q15420.fallback
theorem family (q : Nat) (lo : 15047≤q) (hi : q<15429) : sumDiv q (wList anchor) 0 ≤ 552713319732 ∨ Ankeny.Checker.checkGen q 185=true := by
  by_cases bound0 : q < 15303
  · exact familyPart0 q (by omega) bound0
  · exact familyPart1 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨15047,15061,14210,14211⟩, ⟨15061,15075,14211,14212⟩, ⟨15075,15089,14212,14214⟩, ⟨15089,15103,14214,14215⟩, ⟨15103,15117,14215,14217⟩, ⟨15117,15131,14217,14218⟩, ⟨15131,15145,14218,14219⟩, ⟨15145,15159,14219,14221⟩, ⟨15159,15173,14221,14222⟩, ⟨15173,15187,14222,14223⟩, ⟨15187,15201,14223,14225⟩, ⟨15201,15215,14225,14226⟩, ⟨15215,15229,14226,14228⟩, ⟨15229,15243,14228,14229⟩, ⟨15243,15257,14229,14230⟩, ⟨15257,15271,14230,14232⟩, ⟨15271,15285,14232,14233⟩, ⟨15285,15299,14233,14234⟩, ⟨15299,15313,14234,14236⟩, ⟨15313,15327,14236,14237⟩, ⟨15327,15341,14237,14238⟩, ⟨15341,15355,14238,14240⟩, ⟨15355,15369,14240,14241⟩, ⟨15369,15384,14241,14242⟩, ⟨15384,15399,14242,14244⟩, ⟨15399,15414,14244,14245⟩, ⟨15414,15429,14245,14247⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 15047 15429) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After10245.N185
namespace FM06.Chunk0After10245Sum_186
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_23 : terms 186 entries 0 23 = (3568283660440579343/1504921600000000000 : Rat) := by
  decide +kernel
theorem s_23_23 : terms 186 entries 23 23 = (1313934730346469776034257/2071728210432000000000000 : Rat) := by
  decide +kernel
theorem s_0_46 : terms 186 entries 0 46 = (183005521071228235247027578231/60894307289227776000000000000 : Rat) := by
  rw [terms_split 186 entries 0 23 23, s_0_23, s_23_23]
  decide +kernel
theorem s_46_23 : terms 186 entries 46 23 = (112806381738570972744169/397576077946880000000000 : Rat) := by
  decide +kernel
theorem s_69_24 : terms 186 entries 69 24 = (181553416924647461550959/1080166171726080000000000 : Rat) := by
  decide +kernel
theorem s_46_47 : terms 186 entries 46 47 = (4889892463396648943614032419309483/10822788056596546110689280000000000 : Rat) := by
  rw [terms_split 186 entries 46 23 24, s_46_23, s_69_24]
  decide +kernel
theorem s_0_93 : terms 186 entries 0 93 = (85445340327466121348849851072997978719096414333/24715813623743458596328295966131968000000000000 : Rat) := by
  rw [terms_split 186 entries 0 46 47, s_0_46, s_46_47]
  decide +kernel
theorem s_93_23 : terms 186 entries 93 23 = (49099781285941644434729937/422163520005109760000000000 : Rat) := by
  decide +kernel
theorem s_116_24 : terms 186 entries 116 24 = (7518119655128975923356211/138284891303680000000000000 : Rat) := by
  decide +kernel
theorem s_93_47 : terms 186 entries 93 47 = (980857974694996695322388150128518667/5747034525844011895927960000000000000 : Rat) := by
  rw [terms_split 186 entries 93 23 24, s_93_23, s_116_24]
  decide +kernel
theorem s_140_23 : terms 186 entries 140 23 = (40262325685792879487/2242613923840000000000 : Rat) := by
  decide +kernel
theorem s_163_24 : terms 186 entries 163 24 = (1166365414516802857982799/94626773499514880000000000 : Rat) := by
  decide +kernel
theorem s_140_47 : terms 186 entries 140 47 = (5060484888572658038247373114147/167127110491798444881920000000000 : Rat) := by
  rw [terms_split 186 entries 140 23 24, s_140_23, s_163_24]
  decide +kernel
theorem s_93_94 : terms 186 entries 93 94 = (19456727871547510979410855696344467345959385176458284367/96823112318640389260569379955928592273288960000000000000 : Rat) := by
  rw [terms_split 186 entries 93 47 47, s_93_47, s_140_47]
  decide +kernel
theorem s_0_187 : terms 186 entries 0 187 = (21212906723576517145723720261278385965727732247630429980105593478045157773333868445613/5798944436594426626717967062176526463611231231738158569191279465496706240000000000000 : Rat) := by
  rw [terms_split 186 entries 0 93 94, s_0_93, s_93_94]
  decide +kernel
theorem cesaro : cesLo 186 = (21212906723576517145723720261278385965727732247630429980105593478045157773333868445613/5798944436594426626717967062176526463611231231738158569191279465496706240000000000000 : Rat) := by
  rw [ces_terms_cap 186 700 (by decide), primes_eq, entries_eq]
  exact s_0_187
end FM06.Chunk0After10245Sum_186
namespace FM06.Lower.C0.Chunk0After10245.N186
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨186, (7150335/524288 : Rat), (14300671/1048576 : Rat), (1337774057979/256000000000 : Rat), (836217091087/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (21212906723576517145723720261278385965727732247630429980105593478045157773333868445613/5798944436594426626717967062176526463611231231738158569191279465496706240000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1547342776889/160000000000 : Rat)
theorem core_eq : coreData 186 = base := by
  unfold coreData; simp only [show 186<NP by decide,ite_true,FM06.Chunk0After10245Sum_186.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((555094032247+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,274471952474), (3,177043053686), (5,111433341943), (7,94827339865), (11,76220936209), (13,70296538944), (17,61732700243), (19,58499695271), (23,53344922382), (29,47710308407), (31,46204685820), (37,42444097172), (41,40406700068), (43,39496692530), (47,37852491632), (53,35739258678), (59,33956002158), (61,33417852980), (67,31955669282), (71,31082180400), (73,30672710251), (79,29536155422), (83,28847063988), (89,27900546075), (97,26774909610), (101,26260570270), (103,26017845741), (107,25544505508), (109,25319568015), (113,24885854112), (127,23524295626), (131,23174471740), (137,22679131651), (139,22522081217), (149,21775901136), (151,21634564772), (157,21230828764), (163,20845150081), (167,20602991289), (173,20248552620), (179,19915092182), (181,19808421590)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 15429 15685 555094032247 weights = [15444, 15450, 15456, 15470, 15480, 15498, 15504, 15510, 15540, 15570, 15576, 15582, 15600, 15624, 15630, 15642, 15660] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 15429≤q) (hi : q<15685) : sumDiv q (wList anchor) 0 ≤ 555094032247 ∨ Ankeny.Checker.checkGen q 186=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=555094032247) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q15444.fallback
    · exact Q15450.fallback
    · exact Q15456.fallback
    · exact Q15470.fallback
    · exact Q15480.fallback
    · exact Q15498.fallback
    · exact Q15504.fallback
    · exact Q15510.fallback
    · exact Q15540.fallback
    · exact Q15570.fallback
    · exact Q15576.fallback
    · exact Q15582.fallback
    · exact Q15600.fallback
    · exact Q15624.fallback
    · exact Q15630.fallback
    · exact Q15642.fallback
    · exact Q15660.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 15685 15849 555094032247 weights = [15690, 15708, 15720, 15732, 15750, 15780, 15792, 15810, 15834, 15840] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 15685≤q) (hi : q<15849) : sumDiv q (wList anchor) 0 ≤ 555094032247 ∨ Ankeny.Checker.checkGen q 186=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=555094032247) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q15690.fallback
    · exact Q15708.fallback
    · exact Q15720.fallback
    · exact Q15732.fallback
    · exact Q15750.fallback
    · exact Q15780.fallback
    · exact Q15792.fallback
    · exact Q15810.fallback
    · exact Q15834.fallback
    · exact Q15840.fallback
theorem family (q : Nat) (lo : 15429≤q) (hi : q<15849) : sumDiv q (wList anchor) 0 ≤ 555094032247 ∨ Ankeny.Checker.checkGen q 186=true := by
  by_cases bound0 : q < 15685
  · exact familyPart0 q (by omega) bound0
  · exact familyPart1 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨15429,15444,14247,14248⟩, ⟨15444,15459,14248,14250⟩, ⟨15459,15474,14250,14251⟩, ⟨15474,15489,14251,14253⟩, ⟨15489,15504,14253,14254⟩, ⟨15504,15519,14254,14255⟩, ⟨15519,15534,14255,14257⟩, ⟨15534,15549,14257,14258⟩, ⟨15549,15564,14258,14260⟩, ⟨15564,15579,14260,14261⟩, ⟨15579,15594,14261,14262⟩, ⟨15594,15609,14262,14264⟩, ⟨15609,15624,14264,14265⟩, ⟨15624,15639,14265,14267⟩, ⟨15639,15654,14267,14268⟩, ⟨15654,15669,14268,14270⟩, ⟨15669,15684,14270,14271⟩, ⟨15684,15699,14271,14272⟩, ⟨15699,15714,14272,14274⟩, ⟨15714,15729,14274,14275⟩, ⟨15729,15744,14275,14277⟩, ⟨15744,15759,14277,14278⟩, ⟨15759,15774,14278,14279⟩, ⟨15774,15789,14279,14281⟩, ⟨15789,15804,14281,14282⟩, ⟨15804,15819,14282,14284⟩, ⟨15819,15834,14284,14285⟩, ⟨15834,15849,14285,14286⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 15429 15849) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After10245.N186
namespace FM06.Chunk0After10245Sum_187
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_23 : terms 187 entries 0 23 = (9815072104657030957/4138534400000000000 : Rat) := by
  decide +kernel
theorem s_23_24 : terms 187 entries 23 24 = (61494453486370547119143071/96853293837696000000000000 : Rat) := by
  decide +kernel
theorem s_0_47 : terms 187 entries 0 47 = (45770500643878568833957299139/15223576822306944000000000000 : Rat) := by
  rw [terms_split 187 entries 0 23 24, s_0_23, s_23_24]
  decide +kernel
theorem s_47_23 : terms 187 entries 47 23 = (17051319150058573459689/59957037561344000000000 : Rat) := by
  decide +kernel
theorem s_70_24 : terms 187 entries 70 24 = (54973612619312878238413/325792055020608000000000 : Rat) := by
  decide +kernel
theorem s_47_47 : terms 187 entries 47 47 = (739575473212629207899192633430563/1632146263373833969918464000000000 : Rat) := by
  rw [terms_split 187 entries 47 23 24, s_47_23, s_70_24]
  decide +kernel
theorem s_0_94 : terms 187 entries 0 94 = (470299017589080773208226961234600859665238238669/135936974930589022279805627813725824000000000000 : Rat) := by
  rw [terms_split 187 entries 0 47 47, s_0_47, s_47_47]
  decide +kernel
theorem s_94_23 : terms 187 entries 94 23 = (29822630818257449313183507/254659929809533952000000000 : Rat) := by
  decide +kernel
theorem s_117_24 : terms 187 entries 117 24 = (2087879853106717760004201/37916825034880000000000000 : Rat) := by
  decide +kernel
theorem s_94_47 : terms 187 entries 94 47 = (4340947766070418711531632875730158277/25212796629509213478909760000000000000 : Rat) := by
  rw [terms_split 187 entries 94 23 24, s_94_23, s_117_24]
  decide +kernel
theorem s_141_23 : terms 187 entries 141 23 = (12346952211337602082221/551267056552960000000000 : Rat) := by
  decide +kernel
theorem s_164_24 : terms 187 entries 164 24 = (7992572017386782679291/875480241658880000000000 : Rat) := by
  decide +kernel
theorem s_141_47 : terms 187 entries 141 47 = (3972978556370334381258825420609/126019232507928666100480000000000 : Rat) := by
  rw [terms_split 187 entries 141 23 24, s_141_23, s_164_24]
  decide +kernel
theorem s_94_94 : terms 187 entries 94 94 = (2703930507153943765764458208509776583624761680070145511/13274136366265214656690963381054726360047680000000000000 : Rat) := by
  rw [terms_split 187 entries 94 47 47, s_94_47, s_141_47]
  decide +kernel
theorem s_0_188 : terms 187 entries 0 188 = (42487514307146373941381004175156240728234919436980647522611880403524636670983507975101/11597888873188853253435934124353052927222462463476317138382558930993412480000000000000 : Rat) := by
  rw [terms_split 187 entries 0 94 94, s_0_94, s_94_94]
  decide +kernel
theorem cesaro : cesLo 187 = (42487514307146373941381004175156240728234919436980647522611880403524636670983507975101/11597888873188853253435934124353052927222462463476317138382558930993412480000000000000 : Rat) := by
  rw [ces_terms_cap 187 700 (by decide), primes_eq, entries_eq]
  exact s_0_188
end FM06.Chunk0After10245Sum_187
namespace FM06.Lower.C0.Chunk0After10245.N187
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨187, (14339061/1048576 : Rat), (7169531/524288 : Rat), (3347900880849/640000000000 : Rat), (837083525063/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (42487514307146373941381004175156240728234919436980647522611880403524636670983507975101/11597888873188853253435934124353052927222462463476317138382558930993412480000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (62058333531/6400000000 : Rat)
theorem core_eq : coreData 187 = base := by
  unfold coreData; simp only [show 187<NP by decide,ite_true,FM06.Chunk0After10245Sum_187.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((557525112304+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,275023090036), (3,177422206198), (5,111665048344), (7,95030146909), (11,76391432421), (13,70456756988), (17,61878056779), (19,58639436845), (23,53475703654), (29,47831267046), (31,46323013822), (37,42555834214), (41,40514853230), (43,39603240559), (47,37956132838), (53,35839149244), (59,34052710909), (61,33513598626), (67,32048787778), (71,31173722871), (73,30763511895), (79,29624893793), (83,28934545860), (89,27986294589), (97,26858584389), (101,26343292591), (103,26100117451), (107,25625896229), (109,25400539048), (113,24966013901), (127,23601889986), (131,23251402010), (137,22755117932), (139,22597767338), (149,21850153946), (151,21708544736), (157,21304027396), (163,20917598555), (167,20674967404), (173,20319834056), (179,19985717610), (181,19878836682)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 15849 16105 557525112304 weights = [15870, 15900, 15912, 15930, 15960, 15990, 16002, 16020, 16050, 16080, 16104] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 15849≤q) (hi : q<16105) : sumDiv q (wList anchor) 0 ≤ 557525112304 ∨ Ankeny.Checker.checkGen q 187=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=557525112304) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q15870.fallback
    · exact Q15900.fallback
    · exact Q15912.fallback
    · exact Q15930.fallback
    · exact Q15960.fallback
    · exact Q15990.fallback
    · exact Q16002.fallback
    · exact Q16020.fallback
    · exact Q16050.fallback
    · exact Q16080.fallback
    · exact Q16104.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 16105 16254 557525112304 weights = [16110, 16140, 16146, 16170, 16200, 16230, 16236] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 16105≤q) (hi : q<16254) : sumDiv q (wList anchor) 0 ≤ 557525112304 ∨ Ankeny.Checker.checkGen q 187=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=557525112304) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q16110.fallback
    · exact Q16140.fallback
    · exact Q16146.fallback
    · exact Q16170.fallback
    · exact Q16200.fallback
    · exact Q16230.fallback
    · exact Q16236.fallback
theorem family (q : Nat) (lo : 15849≤q) (hi : q<16254) : sumDiv q (wList anchor) 0 ≤ 557525112304 ∨ Ankeny.Checker.checkGen q 187=true := by
  by_cases bound0 : q < 16105
  · exact familyPart0 q (by omega) bound0
  · exact familyPart1 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨15849,15864,14286,14288⟩, ⟨15864,15879,14288,14289⟩, ⟨15879,15894,14289,14291⟩, ⟨15894,15909,14291,14292⟩, ⟨15909,15924,14292,14293⟩, ⟨15924,15939,14293,14295⟩, ⟨15939,15954,14295,14296⟩, ⟨15954,15969,14296,14298⟩, ⟨15969,15984,14298,14299⟩, ⟨15984,15999,14299,14300⟩, ⟨15999,16014,14300,14302⟩, ⟨16014,16029,14302,14303⟩, ⟨16029,16044,14303,14305⟩, ⟨16044,16059,14305,14306⟩, ⟨16059,16074,14306,14307⟩, ⟨16074,16089,14307,14309⟩, ⟨16089,16104,14309,14310⟩, ⟨16104,16119,14310,14311⟩, ⟨16119,16134,14311,14313⟩, ⟨16134,16149,14313,14314⟩, ⟨16149,16164,14314,14316⟩, ⟨16164,16179,14316,14317⟩, ⟨16179,16194,14317,14318⟩, ⟨16194,16209,14318,14320⟩, ⟨16209,16224,14320,14321⟩, ⟨16224,16239,14321,14322⟩, ⟨16239,16254,14322,14324⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 15849 16254) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After10245.N187
