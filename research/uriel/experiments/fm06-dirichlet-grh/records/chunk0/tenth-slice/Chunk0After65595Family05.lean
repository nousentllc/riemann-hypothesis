import FamilyRows
import Chunk0After65595Lift05
namespace FM06.Chunk0After65595Sum_261
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_32 : terms 261 entries 0 32 = (164569624564385552015311/58344869856000000000000 : Rat) := by
  decide +kernel
theorem s_32_16 : terms 261 entries 32 16 = (9277979655399502373/29056496640000000000 : Rat) := by
  decide +kernel
theorem s_48_17 : terms 261 entries 48 17 = (854484727833690662147/4163350840320000000000 : Rat) := by
  decide +kernel
theorem s_32_33 : terms 261 entries 32 33 = (11871373813534619221708323/22631628222076160000000000 : Rat) := by
  rw [terms_split 261 entries 32 16 17, s_32_16, s_48_17]
  decide +kernel
theorem s_0_65 : terms 261 entries 0 65 = (4249838669903046016324154405379791/1270435078554504908136000000000000 : Rat) := by
  rw [terms_split 261 entries 0 32 33, s_0_32, s_32_33]
  decide +kernel
theorem s_65_16 : terms 261 entries 65 16 = (83704802716750869347/488801249894400000000 : Rat) := by
  decide +kernel
theorem s_81_17 : terms 261 entries 81 17 = (25980238558372980203/239381349120000000000 : Rat) := by
  decide +kernel
theorem s_65_33 : terms 261 entries 65 33 = (7349259537097400732961831103/26268386909856261120000000000 : Rat) := by
  rw [terms_split 261 entries 65 16 17, s_65_16, s_81_17]
  decide +kernel
theorem s_98_16 : terms 261 entries 98 16 = (158537598357455844533357/1221424218172416000000000 : Rat) := by
  decide +kernel
theorem s_114_17 : terms 261 entries 114 17 = (192893472754178137/4861560000000000000 : Rat) := by
  decide +kernel
theorem s_98_33 : terms 261 entries 98 33 = (60245737896312697184260853723/355485340163930240000000000000 : Rat) := by
  rw [terms_split 261 entries 98 16 17, s_98_16, s_114_17]
  decide +kernel
theorem s_65_66 : terms 261 entries 65 66 = (14126860113241546772305002919392416691615931/31445401590140036725207354697280000000000000 : Rat) := by
  rw [terms_split 261 entries 65 33 33, s_65_33, s_98_33]
  decide +kernel
theorem s_0_131 : terms 261 entries 0 131 = (217794744692675845421569848578615179748949273512142417854574401/57398478792165964235563074164797921953745423116480000000000000 : Rat) := by
  rw [terms_split 261 entries 0 65 66, s_0_65, s_65_66]
  decide +kernel
theorem s_131_32 : terms 261 entries 131 32 = (366745231007132106774388819/3925172475470607360000000000 : Rat) := by
  decide +kernel
theorem s_163_16 : terms 261 entries 163 16 = (1042691395447441743/27322392780800000000 : Rat) := by
  decide +kernel
theorem s_179_17 : terms 261 entries 179 17 = (4307228966349884661817/132999958168320000000000 : Rat) := by
  decide +kernel
theorem s_163_33 : terms 261 entries 163 33 = (5953703589300955278293643133/84392582697885895680000000000 : Rat) := by
  rw [terms_split 261 entries 163 16 17, s_163_16, s_179_17]
  decide +kernel
theorem s_131_65 : terms 261 entries 131 65 = (117881707232333623722914241566385840944001/718870318445353144446378400493056000000000 : Rat) := by
  rw [terms_split 261 entries 131 32 33, s_131_32, s_163_33]
  decide +kernel
theorem s_196_16 : terms 261 entries 196 16 = (4360617485104562567/245640352768000000000 : Rat) := by
  decide +kernel
theorem s_212_17 : terms 261 entries 212 17 = (24966128645107353/3758103040000000000 : Rat) := by
  decide +kernel
theorem s_196_33 : terms 261 entries 196 33 = (1516725382185078890696633/62172801487344640000000000 : Rat) := by
  rw [terms_split 261 entries 196 16 17, s_196_16, s_212_17]
  decide +kernel
theorem s_229_16 : terms 261 entries 229 16 = (115882927693083430897361/12320776228193280000000000 : Rat) := by
  decide +kernel
theorem s_245_17 : terms 261 entries 245 17 = (17615335144894267/14366999040000000000 : Rat) := by
  decide +kernel
theorem s_229_33 : terms 261 entries 229 33 = (1689946581738317150454545497/158955262430412782592000000000 : Rat) := by
  rw [terms_split 261 entries 229 16 17, s_229_16, s_245_17]
  decide +kernel
theorem s_196_66 : terms 261 entries 196 66 = (2914198835792113201290875826248887387649/83198864968807460812935435544320000000000 : Rat) := by
  rw [terms_split 261 entries 196 33 33, s_196_33, s_229_33]
  decide +kernel
theorem s_131_131 : terms 261 entries 131 131 = (1603253675567668754952433085441107266275604275266164513234013512860761/8056195387179223540354994064456551375839630086508537822702080000000000 : Rat) := by
  rw [terms_split 261 entries 131 65 66, s_131_65, s_196_66]
  decide +kernel
theorem s_0_262 : terms 261 entries 0 262 = (53148869790531079328903459777755720771729562671013094735197956495107974725748948457006838490204023278409073695319369/13309034687584961553228649951757555368652312693997472341911774238279656016610634895243351940020376803120000000000000 : Rat) := by
  rw [terms_split 261 entries 0 131 131, s_0_131, s_131_131]
  decide +kernel
theorem cesaro : cesLo 261 = (53148869790531079328903459777755720771729562671013094735197956495107974725748948457006838490204023278409073695319369/13309034687584961553228649951757555368652312693997472341911774238279656016610634895243351940020376803120000000000000 : Rat) := by
  rw [ces_terms_cap 261 700 (by decide), primes_eq, entries_eq]
  exact s_0_262
end FM06.Chunk0After65595Sum_261
namespace FM06.Lower.C0.Chunk0After65595.N261
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨261, (16940263/1048576 : Rat), (2117533/131072 : Rat), (2848834911033/512000000000 : Rat), (890369214587/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (53148869790531079328903459777755720771729562671013094735197956495107974725748948457006838490204023278409073695319369/13309034687584961553228649951757555368652312693997472341911774238279656016610634895243351940020376803120000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (183142481677/16000000000 : Rat)
theorem core_eq : coreData 261 = base := by
  unfold coreData; simp only [show 261<NP by decide,ite_true,FM06.Chunk0After65595Sum_261.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((730662494117+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,311534609619), (3,202358418430), (5,126978515471), (7,108406938479), (11,87608569724), (13,80988634521), (17,71421047637), (19,67809529553), (23,62051797971), (29,55757791931), (31,54075946828), (37,49874490314), (41,47597874262), (43,46580822899), (47,44742983014), (53,42380350410), (59,40385869584), (61,39783893967), (67,38147686034), (71,37169961491), (73,36711523176), (79,35438728433), (83,34666756972), (89,33606020116), (97,32343925217), (101,31766994906), (103,31494638966), (107,30963479708), (109,30710990531), (113,30224060735), (127,28694486391), (131,28301230881), (137,27744184295), (139,27567513816), (149,26727781386), (151,26568656102), (157,26113965271), (163,25679428802), (167,25406492052), (173,25006866262), (179,24630731601), (181,24510376766), (191,23926695534), (193,23816919731), (197,23600501401), (199,23493802284), (211,22883850059), (223,22321685500), (227,22144962253), (229,22057629947), (233,21888505668), (239,21637763562), (241,21557757272), (251,21166164458), (257,20941086358)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 91567 91823 730662494117 weights = [91650, 91740, 91770] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 91567≤q) (hi : q<91823) : sumDiv q (wList anchor) 0 ≤ 730662494117 ∨ Ankeny.Checker.checkGen q 261=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=730662494117) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q91650.fallback
    · exact Q91740.fallback
    · exact Q91770.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 91823 92079 730662494117 weights = [91938, 91980, 92040, 92070] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 91823≤q) (hi : q<92079) : sumDiv q (wList anchor) 0 ≤ 730662494117 ∨ Ankeny.Checker.checkGen q 261=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=730662494117) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q91938.fallback
    · exact Q91980.fallback
    · exact Q92040.fallback
    · exact Q92070.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 92079 92335 730662494117 weights = [92106, 92190, 92220, 92310] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 92079≤q) (hi : q<92335) : sumDiv q (wList anchor) 0 ≤ 730662494117 ∨ Ankeny.Checker.checkGen q 261=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=730662494117) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q92106.fallback
    · exact Q92190.fallback
    · exact Q92220.fallback
    · exact Q92310.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 92335 92591 730662494117 weights = [92400, 92430, 92460, 92568] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 92335≤q) (hi : q<92591) : sumDiv q (wList anchor) 0 ≤ 730662494117 ∨ Ankeny.Checker.checkGen q 261=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=730662494117) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q92400.fallback
    · exact Q92430.fallback
    · exact Q92460.fallback
    · exact Q92568.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 92591 92847 730662494117 weights = [92610, 92820] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 92591≤q) (hi : q<92847) : sumDiv q (wList anchor) 0 ≤ 730662494117 ∨ Ankeny.Checker.checkGen q 261=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=730662494117) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q92610.fallback
    · exact Q92820.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 92847 93103 730662494117 weights = [92862, 92910, 93030, 93060] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 92847≤q) (hi : q<93103) : sumDiv q (wList anchor) 0 ≤ 730662494117 ∨ Ankeny.Checker.checkGen q 261=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=730662494117) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q92862.fallback
    · exact Q92910.fallback
    · exact Q93030.fallback
    · exact Q93060.fallback
theorem candidates_eq6 : FM06.Chunk0.CRT.budgetMisses 93103 93359 730662494117 weights = [93210, 93240, 93324, 93330] := by decide +kernel
theorem familyPart6 (q : Nat) (lo : 93103≤q) (hi : q<93359) : sumDiv q (wList anchor) 0 ≤ 730662494117 ∨ Ankeny.Checker.checkGen q 261=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=730662494117) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq6] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q93210.fallback
    · exact Q93240.fallback
    · exact Q93324.fallback
    · exact Q93330.fallback
theorem candidates_eq7 : FM06.Chunk0.CRT.budgetMisses 93359 93543 730662494117 weights = [93366, 93450, 93480] := by decide +kernel
theorem familyPart7 (q : Nat) (lo : 93359≤q) (hi : q<93543) : sumDiv q (wList anchor) 0 ≤ 730662494117 ∨ Ankeny.Checker.checkGen q 261=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=730662494117) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq7] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q93366.fallback
    · exact Q93450.fallback
    · exact Q93480.fallback
theorem family (q : Nat) (lo : 91567≤q) (hi : q<93543) : sumDiv q (wList anchor) 0 ≤ 730662494117 ∨ Ankeny.Checker.checkGen q 261=true := by
  by_cases bound0 : q < 91823
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 92079
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 92335
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 92591
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 92847
          · exact familyPart4 q (by omega) bound4
          · by_cases bound5 : q < 93103
            · exact familyPart5 q (by omega) bound5
            · by_cases bound6 : q < 93359
              · exact familyPart6 q (by omega) bound6
              · exact familyPart7 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨91567,91656,16878,16879⟩, ⟨91656,91745,16879,16880⟩, ⟨91745,91834,16880,16882⟩, ⟨91834,91923,16882,16883⟩, ⟨91923,92012,16883,16885⟩, ⟨92012,92101,16885,16886⟩, ⟨92101,92190,16886,16888⟩, ⟨92190,92280,16888,16889⟩, ⟨92280,92370,16889,16891⟩, ⟨92370,92460,16891,16892⟩, ⟨92460,92550,16892,16893⟩, ⟨92550,92640,16893,16895⟩, ⟨92640,92730,16895,16896⟩, ⟨92730,92820,16896,16898⟩, ⟨92820,92910,16898,16899⟩, ⟨92910,93000,16899,16901⟩, ⟨93000,93090,16901,16902⟩, ⟨93090,93180,16902,16903⟩, ⟨93180,93270,16903,16905⟩, ⟨93270,93361,16905,16906⟩, ⟨93361,93452,16906,16908⟩, ⟨93452,93543,16908,16909⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 91567 93543) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After65595.N261
namespace FM06.Chunk0After65595Sum_262
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_32 : terms 262 entries 0 32 = (344994994115805786436852681/122290847218176000000000000 : Rat) := by
  decide +kernel
theorem s_32_16 : terms 262 entries 32 16 = (55921159893938800227/175006945280000000000 : Rat) := by
  decide +kernel
theorem s_48_17 : terms 262 entries 48 17 = (1030395511955547264543/5015162851328000000000 : Rat) := by
  decide +kernel
theorem s_32_33 : terms 262 entries 32 33 = (429370764515014795042550523/817860219887441920000000000 : Rat) := by
  rw [terms_split 262 entries 32 16 17, s_32_16, s_48_17]
  decide +kernel
theorem s_0_65 : terms 262 entries 0 65 = (35640356238804861220281800073821961569/10651327698600969149812224000000000000 : Rat) := by
  rw [terms_split 262 entries 0 32 33, s_0_32, s_32_33]
  decide +kernel
theorem s_65_16 : terms 262 entries 65 16 = (12622260028522797578637/73601107742720000000000 : Rat) := by
  decide +kernel
theorem s_81_17 : terms 262 entries 81 17 = (470358293857250927273/4325373342720000000000 : Rat) := by
  decide +kernel
theorem s_65_33 : terms 262 entries 65 33 = (26602719023175744198521512007/94928515453549522944000000000 : Rat) := by
  rw [terms_split 262 entries 65 16 17, s_65_16, s_81_17]
  decide +kernel
theorem s_98_16 : terms 262 entries 98 16 = (47869051662794232868161/367831201334681600000000 : Rat) := by
  decide +kernel
theorem s_114_17 : terms 262 entries 114 17 = (18654107941845092109/468497920000000000000 : Rat) := by
  decide +kernel
theorem s_98_33 : terms 262 entries 98 33 = (1091666942631326953336995244413/6423252353306877440000000000000 : Rat) := by
  rw [terms_split 262 entries 98 16 17, s_98_16, s_114_17]
  decide +kernel
theorem s_65_66 : terms 262 entries 65 66 = (127897212978069423516183859807226243125647743/284092938504023780069114721747840000000000000 : Rat) := by
  rw [terms_split 262 entries 65 33 33, s_65_33, s_98_33]
  decide +kernel
theorem s_0_131 : terms 262 entries 0 131 = (228360541117594384221056157168695009167108665024937862416550171123/60153605774189930518870101724708222207525203426071040000000000000 : Rat) := by
  rw [terms_split 262 entries 0 65 66, s_0_65, s_65_66]
  decide +kernel
theorem s_131_16 : terms 262 entries 131 16 = (21418587513388347/408720670720000000 : Rat) := by
  decide +kernel
theorem s_147_17 : terms 262 entries 147 17 = (41146979432832591311871/772363469608960000000000 : Rat) := by
  decide +kernel
theorem s_131_33 : terms 262 entries 131 33 = (3108651486262258524021971781/29416235103526850560000000000 : Rat) := by
  rw [terms_split 262 entries 131 16 17, s_131_16, s_147_17]
  decide +kernel
theorem s_164_16 : terms 262 entries 164 16 = (485178254953314090543/13553687080960000000000 : Rat) := by
  decide +kernel
theorem s_180_17 : terms 262 entries 180 17 = (131518279713450831/5593974995200000000 : Rat) := by
  decide +kernel
theorem s_164_33 : terms 262 entries 164 33 = (5363349994138706756600962629/90432951602642554880000000000 : Rat) := by
  rw [terms_split 262 entries 164 16 17, s_164_16, s_180_17]
  decide +kernel
theorem s_131_66 : terms 262 entries 131 66 = (81795326995005595862886987836464289308827/495772633410588375480260965857280000000000 : Rat) := by
  rw [terms_split 262 entries 131 33 33, s_131_33, s_164_33]
  decide +kernel
theorem s_197_16 : terms 262 entries 197 16 = (399128040253915825971/22192335319040000000000 : Rat) := by
  decide +kernel
theorem s_213_17 : terms 262 entries 213 17 = (304480134994150758891/31100505681920000000000 : Rat) := by
  decide +kernel
theorem s_197_33 : terms 262 entries 197 33 = (3572692244436438188716538571/128629094608196679680000000000 : Rat) := by
  rw [terms_split 262 entries 197 16 17, s_197_16, s_213_17]
  decide +kernel
theorem s_230_16 : terms 262 entries 230 16 = (6564464248366801953629/972155811409920000000000 : Rat) := by
  decide +kernel
theorem s_246_17 : terms 262 entries 246 17 = (241973362335796731/173064540160000000000 : Rat) := by
  decide +kernel
theorem s_230_33 : terms 262 entries 230 33 = (255567113874176939922720391/31355427463309854720000000000 : Rat) := by
  rw [terms_split 262 entries 230 16 17, s_230_16, s_246_17]
  decide +kernel
theorem s_197_66 : terms 262 entries 197 66 = (216031516860122999712335079329185617233/6013269688780015098755609410375680000000 : Rat) := by
  rw [terms_split 262 entries 197 33 33, s_197_33, s_230_33]
  decide +kernel
theorem s_131_132 : terms 262 entries 131 132 = (223252577273804258441603909548141927917216782152651146070613086405697/1111199363748858419359309526131938120805466218828763837614080000000000 : Rat) := by
  rw [terms_split 262 entries 131 66 66, s_131_66, s_197_66]
  decide +kernel
theorem s_0_263 : terms 262 entries 0 263 = (1702364594525644320999811841431788594952204401020585138880830123135825875454622768041236095798987014453141049429949183/425889110002718769703316798456241771796874006207919114941176775624948992531540316647787262080652057699840000000000000 : Rat) := by
  rw [terms_split 262 entries 0 131 132, s_0_131, s_131_132]
  decide +kernel
theorem cesaro : cesLo 262 = (1702364594525644320999811841431788594952204401020585138880830123135825875454622768041236095798987014453141049429949183/425889110002718769703316798456241771796874006207919114941176775624948992531540316647787262080652057699840000000000000 : Rat) := by
  rw [ces_terms_cap 262 700 (by decide), primes_eq, entries_eq]
  exact s_0_263
end FM06.Chunk0After65595Sum_262
namespace FM06.Lower.C0.Chunk0After65595.N262
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨262, (16972685/1048576 : Rat), (8486343/524288 : Rat), (28509143525739/5120000000000 : Rat), (891019040069/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1702364594525644320999811841431788594952204401020585138880830123135825875454622768041236095798987014453141049429949183/425889110002718769703316798456241771796874006207919114941176775624948992531540316647787262080652057699840000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (917445276337/80000000000 : Rat)
theorem core_eq : coreData 262 = base := by
  unfold coreData; simp only [show 262<NP by decide,ite_true,FM06.Chunk0After65595Sum_262.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((732935070018+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,311993749545), (3,202672761244), (5,127171246103), (7,108575461173), (11,87750116463), (13,81121627672), (17,71541703913), (19,67925536201), (23,62160401780), (29,55858305811), (31,54174300024), (37,49967440345), (41,47687894329), (43,46669532241), (47,44829322071), (53,42463638276), (59,40466574589), (61,39863818900), (67,38225484378), (71,37246486662), (73,36787450339), (79,35512992326), (83,34740009357), (89,33677878944), (97,32414119849), (101,31836426513), (103,31563709274), (107,31031845444), (109,30779020498), (113,30291442317), (127,28759821868), (131,28366037673), (137,27808240059), (139,27631330788), (149,26790460258), (151,26631118637), (157,26175808082), (163,25740677631), (167,25467366652), (173,25067191720), (179,24690538446), (181,24570017303), (191,23985527217), (193,23875598794), (197,23658879145), (199,23552031251), (211,22941225525), (223,22378269571), (227,22201296562), (229,22113840641), (233,21944476665), (239,21693378254), (241,21613258086), (251,21221106206), (257,20995705532)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 93543 93799 732935070018 weights = [93660, 93720, 93786] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 93543≤q) (hi : q<93799) : sumDiv q (wList anchor) 0 ≤ 732935070018 ∨ Ankeny.Checker.checkGen q 262=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=732935070018) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q93660.fallback
    · exact Q93720.fallback
    · exact Q93786.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 93799 94055 732935070018 weights = [93840, 93870, 93912, 93990, 94050] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 93799≤q) (hi : q<94055) : sumDiv q (wList anchor) 0 ≤ 732935070018 ∨ Ankeny.Checker.checkGen q 262=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=732935070018) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q93840.fallback
    · exact Q93870.fallback
    · exact Q93912.fallback
    · exact Q93990.fallback
    · exact Q94050.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 94055 94311 732935070018 weights = [94080, 94248, 94290] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 94055≤q) (hi : q<94311) : sumDiv q (wList anchor) 0 ≤ 732935070018 ∨ Ankeny.Checker.checkGen q 262=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=732935070018) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q94080.fallback
    · exact Q94248.fallback
    · exact Q94290.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 94311 94567 732935070018 weights = [94350, 94380, 94500] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 94311≤q) (hi : q<94567) : sumDiv q (wList anchor) 0 ≤ 732935070018 ∨ Ankeny.Checker.checkGen q 262=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=732935070018) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q94350.fallback
    · exact Q94380.fallback
    · exact Q94500.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 94567 94823 732935070018 weights = [94620, 94710] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 94567≤q) (hi : q<94823) : sumDiv q (wList anchor) 0 ≤ 732935070018 ∨ Ankeny.Checker.checkGen q 262=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=732935070018) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q94620.fallback
    · exact Q94710.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 94823 95079 732935070018 weights = [94860, 94920, 94962, 95004] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 94823≤q) (hi : q<95079) : sumDiv q (wList anchor) 0 ≤ 732935070018 ∨ Ankeny.Checker.checkGen q 262=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=732935070018) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q94860.fallback
    · exact Q94920.fallback
    · exact Q94962.fallback
    · exact Q95004.fallback
theorem candidates_eq6 : FM06.Chunk0.CRT.budgetMisses 95079 95335 732935070018 weights = [95130, 95160, 95172, 95190, 95238] := by decide +kernel
theorem familyPart6 (q : Nat) (lo : 95079≤q) (hi : q<95335) : sumDiv q (wList anchor) 0 ≤ 732935070018 ∨ Ankeny.Checker.checkGen q 262=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=732935070018) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq6] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q95130.fallback
    · exact Q95160.fallback
    · exact Q95172.fallback
    · exact Q95190.fallback
    · exact Q95238.fallback
theorem candidates_eq7 : FM06.Chunk0.CRT.budgetMisses 95335 95562 732935070018 weights = [95340, 95370, 95460, 95550] := by decide +kernel
theorem familyPart7 (q : Nat) (lo : 95335≤q) (hi : q<95562) : sumDiv q (wList anchor) 0 ≤ 732935070018 ∨ Ankeny.Checker.checkGen q 262=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=732935070018) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq7] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q95340.fallback
    · exact Q95370.fallback
    · exact Q95460.fallback
    · exact Q95550.fallback
theorem family (q : Nat) (lo : 93543≤q) (hi : q<95562) : sumDiv q (wList anchor) 0 ≤ 732935070018 ∨ Ankeny.Checker.checkGen q 262=true := by
  by_cases bound0 : q < 93799
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 94055
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 94311
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 94567
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 94823
          · exact familyPart4 q (by omega) bound4
          · by_cases bound5 : q < 95079
            · exact familyPart5 q (by omega) bound5
            · by_cases bound6 : q < 95335
              · exact familyPart6 q (by omega) bound6
              · exact familyPart7 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨93543,93634,16909,16911⟩, ⟨93634,93725,16911,16912⟩, ⟨93725,93816,16912,16913⟩, ⟨93816,93907,16913,16915⟩, ⟨93907,93998,16915,16916⟩, ⟨93998,94089,16916,16918⟩, ⟨94089,94180,16918,16919⟩, ⟨94180,94271,16919,16921⟩, ⟨94271,94363,16921,16922⟩, ⟨94363,94455,16922,16923⟩, ⟨94455,94547,16923,16925⟩, ⟨94547,94639,16925,16926⟩, ⟨94639,94731,16926,16928⟩, ⟨94731,94823,16928,16929⟩, ⟨94823,94915,16929,16931⟩, ⟨94915,95007,16931,16932⟩, ⟨95007,95099,16932,16934⟩, ⟨95099,95191,16934,16935⟩, ⟨95191,95283,16935,16936⟩, ⟨95283,95376,16936,16938⟩, ⟨95376,95469,16938,16939⟩, ⟨95469,95562,16939,16941⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 93543 95562) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After65595.N262
namespace FM06.Chunk0After65595Sum_263
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_16 : terms 263 entries 0 16 = (1262804434997467909/612684800000000000 : Rat) := by
  decide +kernel
theorem s_16_17 : terms 263 entries 16 17 = (65720091169290525013079/84311542704000000000000 : Rat) := by
  decide +kernel
theorem s_0_33 : terms 263 entries 0 33 = (174352056751578112168555597/61378803088512000000000000 : Rat) := by
  rw [terms_split 263 entries 0 16 17, s_0_16, s_16_17]
  decide +kernel
theorem s_33_16 : terms 263 entries 33 16 = (1320804310875874749/4391872768000000000 : Rat) := by
  decide +kernel
theorem s_49_17 : terms 263 entries 49 17 = (1294261688138332168137/6292880867840000000000 : Rat) := by
  decide +kernel
theorem s_33_33 : terms 263 entries 33 33 = (207876319523405381226021117/410490911890071040000000000 : Rat) := by
  rw [terms_split 263 entries 33 16 17, s_33_16, s_49_17]
  decide +kernel
theorem s_0_66 : terms 263 entries 0 66 = (17893029953289741056112131276955954353/5345990810557356653436288000000000000 : Rat) := by
  rw [terms_split 263 entries 0 33 33, s_0_33, s_33_33]
  decide +kernel
theorem s_66_16 : terms 263 entries 66 16 = (60220111209047738698897/332469126005760000000000 : Rat) := by
  decide +kernel
theorem s_82_17 : terms 263 entries 82 17 = (768568781452899711/7718902046720000000 : Rat) := by
  decide +kernel
theorem s_66_33 : terms 263 entries 66 33 = (16717564820500528598987770027/59556773769760316160000000000 : Rat) := by
  rw [terms_split 263 entries 66 16 17, s_66_16, s_82_17]
  decide +kernel
theorem s_99_16 : terms 263 entries 99 16 = (481768238183517123763149/3692351372176384000000000 : Rat) := by
  decide +kernel
theorem s_115_17 : terms 263 entries 115 17 = (1806119764456415392323/30803738240000000000000 : Rat) := by
  decide +kernel
theorem s_99_33 : terms 263 entries 99 33 = (39933407148505390401351134082093/211164421114963595840000000000000 : Rat) := by
  rw [terms_split 263 entries 99 16 17, s_99_16, s_115_17]
  decide +kernel
theorem s_66_66 : terms 263 entries 66 66 = (17551270773443855022104860779530225824567350767/37358221413279127079088585909840960000000000000 : Rat) := by
  rw [terms_split 263 entries 66 33 33, s_66_33, s_99_33]
  decide +kernel
theorem s_0_132 : terms 263 entries 0 132 = (15095863177635226193036389597694184600831769301270950471445517158431/3955099579652987931615709188399565610144782125264170880000000000000 : Rat) := by
  rw [terms_split 263 entries 0 66 66, s_0_66, s_66_66]
  decide +kernel
theorem s_132_16 : terms 263 entries 132 16 = (435153093322985763/12821271040000000000 : Rat) := by
  decide +kernel
theorem s_148_17 : terms 263 entries 148 17 = (41530979795785857834933/775311421783040000000000 : Rat) := by
  decide +kernel
theorem s_132_33 : terms 263 entries 132 33 = (1291972302750811423435292253/14764255405014430720000000000 : Rat) := by
  rw [terms_split 263 entries 132 16 17, s_132_16, s_148_17]
  decide +kernel
theorem s_165_16 : terms 263 entries 165 16 = (122647151280077274483/3401354677760000000000 : Rat) := by
  decide +kernel
theorem s_181_17 : terms 263 entries 181 17 = (53926765055402442335937/1769950769320960000000000 : Rat) := by
  decide +kernel
theorem s_165_33 : terms 263 entries 165 33 = (118970851455814680021426896907/1788328876139127256064000000000 : Rat) := by
  rw [terms_split 263 entries 165 16 17, s_165_16, s_181_17]
  decide +kernel
theorem s_132_66 : terms 263 entries 132 66 = (1887674617556458543242884720380955546774067/12254998048490455306301431728068480000000000 : Rat) := by
  rw [terms_split 263 entries 132 33 33, s_132_33, s_165_33]
  decide +kernel
theorem s_198_16 : terms 263 entries 198 16 = (162368916003074049/14135176960000000000 : Rat) := by
  decide +kernel
theorem s_214_17 : terms 263 entries 214 17 = (156505785038393051409/15609604951040000000000 : Rat) := by
  decide +kernel
theorem s_198_33 : terms 263 entries 198 33 = (2820075809124280381909893/131086340457843712000000000 : Rat) := by
  rw [terms_split 263 entries 198 16 17, s_198_16, s_214_17]
  decide +kernel
theorem s_231_16 : terms 263 entries 231 16 = (427343295063635485633/60991645610880000000000 : Rat) := by
  decide +kernel
theorem s_247_17 : terms 263 entries 247 17 = (136281351466431129/86862545920000000000 : Rat) := by
  decide +kernel
theorem s_231_33 : terms 263 entries 231 33 = (269915342698915729049837309/31475104667368289280000000000 : Rat) := by
  rw [terms_split 263 entries 231 16 17, s_231_16, s_247_17]
  decide +kernel
theorem s_198_66 : terms 263 entries 198 66 = (57621084360298496556760811060111115113/1915044765166844231909856428160000000000 : Rat) := by
  rw [terms_split 263 entries 198 33 33, s_198_33, s_231_33]
  decide +kernel
theorem s_132_132 : terms 263 entries 132 132 = (12836049403152277261818384963787843122728140386056026416507201537439/69715036418404046825262024182418827712747522793884754125120000000000 : Rat) := by
  rw [terms_split 263 entries 132 66 66, s_132_66, s_198_66]
  decide +kernel
theorem s_0_264 : terms 263 entries 0 264 = (112034921760230512412224927211610360967367449676621311386295412969007738457191778235171649782121298288043331599496500501/28002208982678759107993079498497896495644465908170681807382372997340396258948775819592012481802872793764480000000000000 : Rat) := by
  rw [terms_split 263 entries 0 132 132, s_0_132, s_132_132]
  decide +kernel
theorem cesaro : cesLo 263 = (112034921760230512412224927211610360967367449676621311386295412969007738457191778235171649782121298288043331599496500501/28002208982678759107993079498497896495644465908170681807382372997340396258948775819592012481802872793764480000000000000 : Rat) := by
  rw [ces_terms_cap 263 700 (by decide), primes_eq, entries_eq]
  exact s_0_264
end FM06.Chunk0After65595Sum_263
namespace FM06.Lower.C0.Chunk0After65595.N263
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨263, (17005045/1048576 : Rat), (8502523/524288 : Rat), (57052944410493/10240000000000 : Rat), (111445070163/20000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (112034921760230512412224927211610360967367449676621311386295412969007738457191778235171649782121298288043331599496500501/28002208982678759107993079498497896495644465908170681807382372997340396258948775819592012481802872793764480000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (73538583713/6400000000 : Rat)
theorem core_eq : coreData 263 = base := by
  unfold coreData; simp only [show 263<NP by decide,ite_true,FM06.Chunk0After65595Sum_263.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((735150707272+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,312419756799), (3,202957576757), (5,127348679911), (7,108729468149), (11,87878120991), (13,81241419067), (17,71649685362), (19,68029079936), (23,62256899837), (29,55947133804), (31,54261086386), (37,50049133384), (41,47766834873), (43,46747243259), (47,44904813627), (53,42536281252), (59,40536812824), (61,39933332918), (67,38293025607), (71,37312849848), (73,36853260745), (79,35577267939), (83,34803353262), (89,33739941425), (97,32474655653), (101,31896263941), (103,31623215646), (107,31090708382), (109,30837576656), (113,30349406848), (127,28815924588), (131,28421660500), (137,27863181762), (139,27686055939), (149,26844155933), (151,26684619005), (157,26228748699), (163,25793082984), (167,25519434517), (173,25118765837), (179,24741646215), (181,24620975494), (191,24035759894), (193,23925694489), (197,23708704745), (199,23601723659), (211,22990154703), (223,22426492261), (227,22249296393), (229,22161730292), (233,21992152483), (239,21740736969), (241,21660515321), (251,21267866227), (257,21042179009), (263,20824443560)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 95562 95818 735150707272 weights = [95634, 95700, 95760] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 95562≤q) (hi : q<95818) : sumDiv q (wList anchor) 0 ≤ 735150707272 ∨ Ankeny.Checker.checkGen q 263=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=735150707272) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q95634.fallback
    · exact Q95700.fallback
    · exact Q95760.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 95818 96074 735150707272 weights = [95880, 95940, 95970, 96030] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 95818≤q) (hi : q<96074) : sumDiv q (wList anchor) 0 ≤ 735150707272 ∨ Ankeny.Checker.checkGen q 263=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=735150707272) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q95880.fallback
    · exact Q95940.fallback
    · exact Q95970.fallback
    · exact Q96030.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 96074 96330 735150707272 weights = [96096, 96180] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 96074≤q) (hi : q<96330) : sumDiv q (wList anchor) 0 ≤ 735150707272 ∨ Ankeny.Checker.checkGen q 263=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=735150707272) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q96096.fallback
    · exact Q96180.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 96330 96586 735150707272 weights = [96330, 96360, 96390, 96558, 96570] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 96330≤q) (hi : q<96586) : sumDiv q (wList anchor) 0 ≤ 735150707272 ∨ Ankeny.Checker.checkGen q 263=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=735150707272) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q96330.fallback
    · exact Q96360.fallback
    · exact Q96390.fallback
    · exact Q96558.fallback
    · exact Q96570.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 96586 96842 735150707272 weights = [96600, 96642, 96720, 96810] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 96586≤q) (hi : q<96842) : sumDiv q (wList anchor) 0 ≤ 735150707272 ∨ Ankeny.Checker.checkGen q 263=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=735150707272) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q96600.fallback
    · exact Q96642.fallback
    · exact Q96720.fallback
    · exact Q96810.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 96842 97098 735150707272 weights = [96900, 97020] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 96842≤q) (hi : q<97098) : sumDiv q (wList anchor) 0 ≤ 735150707272 ∨ Ankeny.Checker.checkGen q 263=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=735150707272) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q96900.fallback
    · exact Q97020.fallback
theorem candidates_eq6 : FM06.Chunk0.CRT.budgetMisses 97098 97354 735150707272 weights = [97110, 97188, 97230, 97290, 97350] := by decide +kernel
theorem familyPart6 (q : Nat) (lo : 97098≤q) (hi : q<97354) : sumDiv q (wList anchor) 0 ≤ 735150707272 ∨ Ankeny.Checker.checkGen q 263=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=735150707272) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq6] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q97110.fallback
    · exact Q97188.fallback
    · exact Q97230.fallback
    · exact Q97290.fallback
    · exact Q97350.fallback
theorem candidates_eq7 : FM06.Chunk0.CRT.budgetMisses 97354 97610 735150707272 weights = [97410, 97440] := by decide +kernel
theorem familyPart7 (q : Nat) (lo : 97354≤q) (hi : q<97610) : sumDiv q (wList anchor) 0 ≤ 735150707272 ∨ Ankeny.Checker.checkGen q 263=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=735150707272) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq7] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q97410.fallback
    · exact Q97440.fallback
theorem candidates_eq8 : FM06.Chunk0.CRT.budgetMisses 97610 97720 735150707272 weights = [97650, 97680] := by decide +kernel
theorem familyPart8 (q : Nat) (lo : 97610≤q) (hi : q<97720) : sumDiv q (wList anchor) 0 ≤ 735150707272 ∨ Ankeny.Checker.checkGen q 263=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=735150707272) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq8] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q97650.fallback
    · exact Q97680.fallback
theorem family (q : Nat) (lo : 95562≤q) (hi : q<97720) : sumDiv q (wList anchor) 0 ≤ 735150707272 ∨ Ankeny.Checker.checkGen q 263=true := by
  by_cases bound0 : q < 95818
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 96074
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 96330
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 96586
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 96842
          · exact familyPart4 q (by omega) bound4
          · by_cases bound5 : q < 97098
            · exact familyPart5 q (by omega) bound5
            · by_cases bound6 : q < 97354
              · exact familyPart6 q (by omega) bound6
              · by_cases bound7 : q < 97610
                · exact familyPart7 q (by omega) bound7
                · exact familyPart8 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨95562,95655,16941,16942⟩, ⟨95655,95748,16942,16944⟩, ⟨95748,95841,16944,16945⟩, ⟨95841,95934,16945,16946⟩, ⟨95934,96027,16946,16948⟩, ⟨96027,96120,16948,16949⟩, ⟨96120,96213,16949,16951⟩, ⟨96213,96306,16951,16952⟩, ⟨96306,96400,16952,16954⟩, ⟨96400,96494,16954,16955⟩, ⟨96494,96588,16955,16956⟩, ⟨96588,96682,16956,16958⟩, ⟨96682,96776,16958,16959⟩, ⟨96776,96870,16959,16961⟩, ⟨96870,96964,16961,16962⟩, ⟨96964,97058,16962,16964⟩, ⟨97058,97152,16964,16965⟩, ⟨97152,97246,16965,16967⟩, ⟨97246,97340,16967,16968⟩, ⟨97340,97435,16968,16969⟩, ⟨97435,97530,16969,16971⟩, ⟨97530,97625,16971,16972⟩, ⟨97625,97720,16972,16974⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 95562 97720) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After65595.N263
