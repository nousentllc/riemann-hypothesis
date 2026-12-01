import FamilyRows
import Chunk0After24580Lift03
namespace FM06.Chunk0After24580Sum_213
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_26 : terms 213 entries 0 26 = (7872141810473076249221/3071921216000000000000 : Rat) := by
  decide +kernel
theorem s_26_27 : terms 213 entries 26 27 = (71054925761645647500251/125348564245094400000000 : Rat) := by
  decide +kernel
theorem s_0_53 : terms 213 entries 0 53 = (23677942801832132755227639672533/7566117680686551168000000000000 : Rat) := by
  rw [terms_split 213 entries 0 26 27, s_0_26, s_26_27]
  decide +kernel
theorem s_53_27 : terms 213 entries 53 27 = (852942905059656228460341/2679234827977216000000000 : Rat) := by
  decide +kernel
theorem s_80_27 : terms 213 entries 80 27 = (1746195430025526562091069/12193805270177280000000000 : Rat) := by
  decide +kernel
theorem s_53_54 : terms 213 entries 53 54 = (103701909822401778985425842480049023/224678613043512699789778560000000000 : Rat) := by
  rw [terms_split 213 entries 53 27 27, s_53_27, s_80_27]
  decide +kernel
theorem s_0_107 : terms 213 entries 0 107 = (44781016739051533820492722526650621293661920795018289/12470252542698455189213758252380036860544000000000000 : Rat) := by
  rw [terms_split 213 entries 0 53 54, s_0_53, s_53_54]
  decide +kernel
theorem s_107_26 : terms 213 entries 107 26 = (1185252816868064070938598129/10959601006555520000000000000 : Rat) := by
  decide +kernel
theorem s_133_27 : terms 213 entries 133 27 = (1305117096802683972139027/24452684544916480000000000 : Rat) := by
  decide +kernel
theorem s_107_53 : terms 213 entries 107 53 = (29768771927706829466340232093848521999/184303247518328607581681120000000000000 : Rat) := by
  rw [terms_split 213 entries 107 26 27, s_107_26, s_133_27]
  decide +kernel
theorem s_160_27 : terms 213 entries 160 27 = (171334033520498869358721/5418145901988352000000000 : Rat) := by
  decide +kernel
theorem s_187_27 : terms 213 entries 187 27 = (130255683715941095725919/13855772909701760000000000 : Rat) := by
  decide +kernel
theorem s_160_54 : terms 213 entries 160 54 = (338876513985417986714997401452628471/8260629314434618721757847040000000000 : Rat) := by
  rw [terms_split 213 entries 160 27 27, s_160_27, s_187_27]
  decide +kernel
theorem s_107_107 : terms 213 entries 107 107 = (3393098944497537710509931757870015074789463445710896796209117/16752429678646618507111287228778229669975199328960000000000000 : Rat) := by
  rw [terms_split 213 entries 107 53 54, s_107_53, s_160_54]
  decide +kernel
theorem s_0_214 : terms 213 entries 0 214 = (13415893055923378166459599197932876012012834575013664715426716152483119602454915628976307399934279/3536481392140439785329734526110274406504360529047363385287469287614125652580555489920000000000000 : Rat) := by
  rw [terms_split 213 entries 0 107 107, s_0_107, s_107_107]
  decide +kernel
theorem cesaro : cesLo 213 = (13415893055923378166459599197932876012012834575013664715426716152483119602454915628976307399934279/3536481392140439785329734526110274406504360529047363385287469287614125652580555489920000000000000 : Rat) := by
  rw [ces_terms_cap 213 700 (by decide), primes_eq, entries_eq]
  exact s_0_214
end FM06.Chunk0After24580Sum_213
namespace FM06.Lower.C0.Chunk0After24580.N213
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨213, (7651731/524288 : Rat), (15303463/1048576 : Rat), (686215708497/128000000000 : Rat), (857877940487/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (13415893055923378166459599197932876012012834575013664715426716152483119602454915628976307399934279/3536481392140439785329734526110274406504360529047363385287469287614125652580555489920000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1655213806901/160000000000 : Rat)
theorem core_eq : coreData 213 = base := by
  unfold coreData; simp only [show 213<NP by decide,ite_true,FM06.Chunk0After24580Sum_213.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((619891239256+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,288702586101), (3,186797462643), (5,117408979065), (7,100052325603), (11,80607655378), (13,74416909320), (17,65468293795), (19,62090040420), (23,56703670453), (29,50815452608), (31,49241977092), (37,45311500626), (41,43181815274), (43,42230491132), (47,40511505300), (53,38301857844), (59,36436871191), (61,35874002363), (67,34344402952), (71,33430499951), (73,33002037838), (79,31812613509), (83,31091340952), (89,30100449088), (97,28921758527), (101,28383066478), (103,28128817165), (107,27632964866), (109,27397301657), (113,26942862463), (127,25515811439), (131,25149044898), (137,24629626583), (139,24464920145), (149,23682205519), (151,23533917918), (157,23110273624), (163,22705492289), (167,22451302602), (173,22079184176), (179,21729027706), (181,21617003575), (191,21073836603), (193,20971705464), (197,20770379513), (199,20671132091), (211,20103927240)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 30351 30607 619891239256 weights = [30360, 30420, 30450, 30492, 30498, 30576, 30590, 30600] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 30351≤q) (hi : q<30607) : sumDiv q (wList anchor) 0 ≤ 619891239256 ∨ Ankeny.Checker.checkGen q 213=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=619891239256) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q30360.fallback
    · exact Q30420.fallback
    · exact Q30450.fallback
    · exact Q30492.fallback
    · exact Q30498.fallback
    · exact Q30576.fallback
    · exact Q30590.fallback
    · exact Q30600.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 30607 30863 619891239256 weights = [30660, 30690, 30702, 30750, 30780, 30810] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 30607≤q) (hi : q<30863) : sumDiv q (wList anchor) 0 ≤ 619891239256 ∨ Ankeny.Checker.checkGen q 213=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=619891239256) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q30660.fallback
    · exact Q30690.fallback
    · exact Q30702.fallback
    · exact Q30750.fallback
    · exact Q30780.fallback
    · exact Q30810.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 30863 31088 619891239256 weights = [30870, 30888, 30900, 30912, 30940, 30954, 30960, 31020, 31050, 31080] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 30863≤q) (hi : q<31088) : sumDiv q (wList anchor) 0 ≤ 619891239256 ∨ Ankeny.Checker.checkGen q 213=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=619891239256) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q30870.fallback
    · exact Q30888.fallback
    · exact Q30900.fallback
    · exact Q30912.fallback
    · exact Q30940.fallback
    · exact Q30954.fallback
    · exact Q30960.fallback
    · exact Q31020.fallback
    · exact Q31050.fallback
    · exact Q31080.fallback
theorem family (q : Nat) (lo : 30351≤q) (hi : q<31088) : sumDiv q (wList anchor) 0 ≤ 619891239256 ∨ Ankeny.Checker.checkGen q 213=true := by
  by_cases bound0 : q < 30607
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 30863
    · exact familyPart1 q (by omega) bound1
    · exact familyPart2 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨30351,30380,15246,15248⟩, ⟨30380,30409,15248,15249⟩, ⟨30409,30438,15249,15251⟩, ⟨30438,30467,15251,15252⟩, ⟨30467,30496,15252,15253⟩, ⟨30496,30525,15253,15255⟩, ⟨30525,30554,15255,15256⟩, ⟨30554,30583,15256,15258⟩, ⟨30583,30612,15258,15259⟩, ⟨30612,30641,15259,15260⟩, ⟨30641,30670,15260,15262⟩, ⟨30670,30699,15262,15263⟩, ⟨30699,30728,15263,15265⟩, ⟨30728,30758,15265,15266⟩, ⟨30758,30788,15266,15267⟩, ⟨30788,30818,15267,15269⟩, ⟨30818,30848,15269,15270⟩, ⟨30848,30878,15270,15272⟩, ⟨30878,30908,15272,15273⟩, ⟨30908,30938,15273,15275⟩, ⟨30938,30968,15275,15276⟩, ⟨30968,30998,15276,15277⟩, ⟨30998,31028,15277,15279⟩, ⟨31028,31058,15279,15280⟩, ⟨31058,31088,15280,15282⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 30351 31088) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After24580.N213
namespace FM06.Chunk0After24580Sum_214
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_26 : terms 214 entries 0 26 = (94928709294900435685331/37036120576000000000000 : Rat) := by
  decide +kernel
theorem s_26_27 : terms 214 entries 26 27 = (10718834110661218797792323/18890558273556480000000000 : Rat) := by
  decide +kernel
theorem s_0_53 : terms 214 entries 0 53 = (71392075740486337795361731608247/22804918079815802112000000000000 : Rat) := by
  rw [terms_split 214 entries 0 26 27, s_0_26, s_26_27]
  decide +kernel
theorem s_53_27 : terms 214 entries 53 27 = (1829068526861199270475576509/5733562531871242240000000000 : Rat) := by
  decide +kernel
theorem s_80_27 : terms 214 entries 80 27 = (5282394637622406480155689/36753159546731520000000000 : Rat) := by
  decide +kernel
theorem s_53_54 : terms 214 entries 53 54 = (177991726347956048573991607795698042631/384649785530493742040100894720000000000 : Rat) := by
  rw [terms_split 214 entries 53 27 27, s_53_27, s_80_27]
  decide +kernel
theorem s_0_107 : terms 214 entries 0 107 = (1198648075487557369361940392705638099460852223708672737/333579255517183676311468033251165986019552000000000000 : Rat) := by
  rw [terms_split 214 entries 0 53 54, s_0_53, s_53_54]
  decide +kernel
theorem s_107_27 : terms 214 entries 107 27 = (67160983173284143206780921/617442310228480000000000000 : Rat) := by
  decide +kernel
theorem s_134_27 : terms 214 entries 134 27 = (3974043501472844802032403/73702457642424320000000000 : Rat) := by
  decide +kernel
theorem s_107_54 : terms 214 entries 107 54 = (6757148180171599568453395141246571079/41533126201313489032491520000000000000 : Rat) := by
  rw [terms_split 214 entries 107 27 27, s_107_27, s_134_27]
  decide +kernel
theorem s_161_27 : terms 214 entries 161 27 = (10531188150773618220322329/326614992401551360000000000 : Rat) := by
  decide +kernel
theorem s_188_27 : terms 214 entries 188 27 = (3334617121646698901682387/334099763681822720000000000 : Rat) := by
  decide +kernel
theorem s_161_54 : terms 214 entries 161 54 = (841049105269968803433544352686318893/19918587868045165143168217088000000000 : Rat) := by
  rw [terms_split 214 entries 161 27 27, s_161_27, s_188_27]
  decide +kernel
theorem s_107_108 : terms 214 entries 107 108 = (193400728765274643424566753779476683317303221367163322334283/943798855135020760964016181902998854646490103040000000000000 : Rat) := by
  rw [terms_split 214 entries 107 54 54, s_107_54, s_161_54]
  decide +kernel
theorem s_0_215 : terms 214 entries 0 215 = (26864601736002733477693529457738796955897289899654038378120566047177815865668324987875452805110683/7072962784280879570659469052220548813008721058094726770574938575228251305161110979840000000000000 : Rat) := by
  rw [terms_split 214 entries 0 107 108, s_0_107, s_107_108]
  decide +kernel
theorem cesaro : cesLo 214 = (26864601736002733477693529457738796955897289899654038378120566047177815865668324987875452805110683/7072962784280879570659469052220548813008721058094726770574938575228251305161110979840000000000000 : Rat) := by
  rw [ces_terms_cap 214 700 (by decide), primes_eq, entries_eq]
  exact s_0_215
end FM06.Chunk0After24580Sum_214
namespace FM06.Lower.C0.Chunk0After24580.N214
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨214, (958709/65536 : Rat), (15339345/1048576 : Rat), (54945776982381/10240000000000 : Rat), (107329508777/20000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (26864601736002733477693529457738796955897289899654038378120566047177815865668324987875452805110683/7072962784280879570659469052220548813008721058094726770574938575228251305161110979840000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (41480526601/4000000000 : Rat)
theorem core_eq : coreData 214 = base := by
  unfold coreData; simp only [show 214<NP by decide,ite_true,FM06.Chunk0After24580Sum_214.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((622155774020+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,289211043694), (3,187145762266), (5,117622440966), (7,100238954271), (11,80764337955), (13,74564082771), (17,65601736643), (19,62218302592), (23,56823675722), (29,50926421812), (31,49350529919), (37,45414005632), (41,43281036645), (43,42328242779), (47,40606597406), (53,38393522747), (59,36525632070), (61,35961885280), (67,34429891759), (71,33514554099), (73,33085417890), (79,31894117509), (83,31171703319), (89,30179237674), (97,28998666131), (101,28459110968), (103,28204453124), (107,27707803206), (109,27471759951), (113,27016586535), (127,25587216275), (131,25219849969), (137,24699579395), (139,24534601972), (149,23750594676), (151,23602061192), (157,23177712647), (163,22772255781), (167,22517640598), (173,22144897157), (179,21794150440), (181,21681937043), (191,21137848705), (193,21035543752), (197,20833874491), (199,20734457484), (211,20166279398)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 31088 31344 622155774020 weights = [31110, 31122, 31200, 31248, 31290, 31320] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 31088≤q) (hi : q<31344) : sumDiv q (wList anchor) 0 ≤ 622155774020 ∨ Ankeny.Checker.checkGen q 214=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=622155774020) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q31110.fallback
    · exact Q31122.fallback
    · exact Q31200.fallback
    · exact Q31248.fallback
    · exact Q31290.fallback
    · exact Q31320.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 31344 31600 622155774020 weights = [31350, 31416, 31500, 31570, 31590] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 31344≤q) (hi : q<31600) : sumDiv q (wList anchor) 0 ≤ 622155774020 ∨ Ankeny.Checker.checkGen q 214=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=622155774020) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q31350.fallback
    · exact Q31416.fallback
    · exact Q31500.fallback
    · exact Q31570.fallback
    · exact Q31590.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 31600 31856 622155774020 weights = [31620, 31668, 31680, 31710, 31740, 31746, 31800] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 31600≤q) (hi : q<31856) : sumDiv q (wList anchor) 0 ≤ 622155774020 ∨ Ankeny.Checker.checkGen q 214=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=622155774020) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q31620.fallback
    · exact Q31668.fallback
    · exact Q31680.fallback
    · exact Q31710.fallback
    · exact Q31740.fallback
    · exact Q31746.fallback
    · exact Q31800.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 31856 31872 622155774020 weights = [31860] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 31856≤q) (hi : q<31872) : sumDiv q (wList anchor) 0 ≤ 622155774020 ∨ Ankeny.Checker.checkGen q 214=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=622155774020) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q31860.fallback
theorem family (q : Nat) (lo : 31088≤q) (hi : q<31872) : sumDiv q (wList anchor) 0 ≤ 622155774020 ∨ Ankeny.Checker.checkGen q 214=true := by
  by_cases bound0 : q < 31344
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 31600
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 31856
      · exact familyPart2 q (by omega) bound2
      · exact familyPart3 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨31088,31118,15282,15283⟩, ⟨31118,31148,15283,15285⟩, ⟨31148,31178,15285,15286⟩, ⟨31178,31208,15286,15287⟩, ⟨31208,31238,15287,15289⟩, ⟨31238,31268,15289,15290⟩, ⟨31268,31298,15290,15292⟩, ⟨31298,31328,15292,15293⟩, ⟨31328,31358,15293,15295⟩, ⟨31358,31388,15295,15296⟩, ⟨31388,31418,15296,15297⟩, ⟨31418,31448,15297,15299⟩, ⟨31448,31478,15299,15300⟩, ⟨31478,31508,15300,15302⟩, ⟨31508,31538,15302,15303⟩, ⟨31538,31568,15303,15304⟩, ⟨31568,31598,15304,15306⟩, ⟨31598,31628,15306,15307⟩, ⟨31628,31658,15307,15309⟩, ⟨31658,31688,15309,15310⟩, ⟨31688,31718,15310,15311⟩, ⟨31718,31748,15311,15313⟩, ⟨31748,31779,15313,15314⟩, ⟨31779,31810,15314,15316⟩, ⟨31810,31841,15316,15317⟩, ⟨31841,31872,15317,15319⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 31088 31872) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After24580.N214
namespace FM06.Chunk0After24580Sum_215
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_27 : terms 215 entries 0 27 = (9539171686412395638001/3720918656000000000000 : Rat) := by
  decide +kernel
theorem s_27_27 : terms 215 entries 27 27 = (7303284380038098524492053/11696256874982400000000000 : Rat) := by
  decide +kernel
theorem s_0_54 : terms 215 entries 0 54 = (2250758044775805776562774188173/705993375134484528000000000000 : Rat) := by
  rw [terms_split 215 entries 0 27 27, s_0_27, s_27_27]
  decide +kernel
theorem s_54_27 : terms 215 entries 54 27 = (28608468793229511591467781/108685941134924800000000000 : Rat) := by
  decide +kernel
theorem s_81_27 : terms 215 entries 81 27 = (41035848022398100039253311/246935290704602400000000000 : Rat) := by
  decide +kernel
theorem s_54_54 : terms 215 entries 54 54 = (335013381414353355234387146995476864863/780185885745812778666242380800000000000 : Rat) := by
  rw [terms_split 215 entries 54 27 27, s_54_27, s_81_27]
  decide +kernel
theorem s_0_108 : terms 215 entries 0 108 = (4826857767981738088742914029035113846852172958590569433/1334317022068734705245872133004663944078208000000000000 : Rat) := by
  rw [terms_split 215 entries 0 54 54, s_0_54, s_54_54]
  decide +kernel
theorem s_108_27 : terms 215 entries 108 27 = (2712572632406579969765313/31016377733440000000000000 : Rat) := by
  decide +kernel
theorem s_135_27 : terms 215 entries 135 27 = (161309428501505507505909/2961874466003968000000000 : Rat) := by
  decide +kernel
theorem s_108_54 : terms 215 entries 108 54 = (592184492345305412407527461543640249/4172720623029158944853120000000000000 : Rat) := by
  rw [terms_split 215 entries 108 27 27, s_108_27, s_135_27]
  decide +kernel
theorem s_162_27 : terms 215 entries 162 27 = (5391167145158652139560699/164070615341900800000000000 : Rat) := by
  decide +kernel
theorem s_189_27 : terms 215 entries 189 27 = (1771548917055405752971359/167830488765401600000000000 : Rat) := by
  decide +kernel
theorem s_162_54 : terms 215 entries 162 54 = (2171986442437336096877737354715823639/50029163453618113385294003200000000000 : Rat) := by
  rw [terms_split 215 entries 162 27 27, s_162_27, s_189_27]
  decide +kernel
theorem s_108_108 : terms 215 entries 108 108 = (17573395432203468616163130552482396028814661428402970892423/94820913015901618508067046312684464368689426240000000000000 : Rat) := by
  rw [terms_split 215 entries 108 54 54, s_108_54, s_162_54]
  decide +kernel
theorem s_0_216 : terms 215 entries 0 216 = (13448556049269327510560561278122790502340866390921179667590281830777433115954067527597178716779929/3536481392140439785329734526110274406504360529047363385287469287614125652580555489920000000000000 : Rat) := by
  rw [terms_split 215 entries 0 108 108, s_0_108, s_108_108]
  decide +kernel
theorem cesaro : cesLo 215 = (13448556049269327510560561278122790502340866390921179667590281830777433115954067527597178716779929/3536481392140439785329734526110274406504360529047363385287469287614125652580555489920000000000000 : Rat) := by
  rw [ces_terms_cap 215 700 (by decide), primes_eq, entries_eq]
  exact s_0_216
end FM06.Chunk0After24580Sum_215
namespace FM06.Lower.C0.Chunk0After24580.N215
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨215, (7687571/524288 : Rat), (15375143/1048576 : Rat), (27497148642501/5120000000000 : Rat), (171878839989/32000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (13448556049269327510560561278122790502340866390921179667590281830777433115954067527597178716779929/3536481392140439785329734526110274406504360529047363385287469287614125652580555489920000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (831451704219/80000000000 : Rat)
theorem core_eq : coreData 215 = base := by
  unfold coreData; simp only [show 215<NP by decide,ite_true,FM06.Chunk0After24580Sum_215.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((624614373702+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,289719105116), (3,187493951349), (5,117835768768), (7,100425493562), (11,80920979576), (13,74711230180), (17,65735174471), (19,62346567482), (23,56943695759), (29,51037418546), (31,49459113591), (37,45516549602), (41,43380301253), (43,42426039550), (47,40701737993), (53,38485240335), (59,36614449103), (61,36049825371), (67,34515440498), (71,33598669788), (73,33168860232), (79,31975685842), (83,31252131241), (89,30258093466), (97,29075642863), (101,28535225445), (103,28280159483), (107,27782712720), (109,27546289789), (113,27090382855), (127,25658695515), (131,25290729983), (137,24769607911), (139,24604359745), (149,23819060890), (151,23670281732), (157,23245229531), (163,22839097688), (167,22584057361), (173,22210689402), (179,21859352907), (181,21746950394), (191,21201941398), (193,21099462767), (197,20897450456), (199,20797863992), (211,20228713385)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 31872 32128 624614373702 weights = [31878, 31920, 31950, 31980, 32010, 32040] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 31872≤q) (hi : q<32128) : sumDiv q (wList anchor) 0 ≤ 624614373702 ∨ Ankeny.Checker.checkGen q 215=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=624614373702) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q31878.fallback
    · exact Q31920.fallback
    · exact Q31950.fallback
    · exact Q31980.fallback
    · exact Q32010.fallback
    · exact Q32040.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 32128 32384 624614373702 weights = [32130, 32160, 32190, 32214, 32250, 32340, 32370] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 32128≤q) (hi : q<32384) : sumDiv q (wList anchor) 0 ≤ 624614373702 ∨ Ankeny.Checker.checkGen q 215=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=624614373702) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q32130.fallback
    · exact Q32160.fallback
    · exact Q32190.fallback
    · exact Q32214.fallback
    · exact Q32250.fallback
    · exact Q32340.fallback
    · exact Q32370.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 32384 32616 624614373702 weights = [32430, 32490, 32538, 32550, 32604] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 32384≤q) (hi : q<32616) : sumDiv q (wList anchor) 0 ≤ 624614373702 ∨ Ankeny.Checker.checkGen q 215=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=624614373702) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q32430.fallback
    · exact Q32490.fallback
    · exact Q32538.fallback
    · exact Q32550.fallback
    · exact Q32604.fallback
theorem family (q : Nat) (lo : 31872≤q) (hi : q<32616) : sumDiv q (wList anchor) 0 ≤ 624614373702 ∨ Ankeny.Checker.checkGen q 215=true := by
  by_cases bound0 : q < 32128
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 32384
    · exact familyPart1 q (by omega) bound1
    · exact familyPart2 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨31872,31903,15319,15320⟩, ⟨31903,31934,15320,15321⟩, ⟨31934,31965,15321,15323⟩, ⟨31965,31996,15323,15324⟩, ⟨31996,32027,15324,15326⟩, ⟨32027,32058,15326,15327⟩, ⟨32058,32089,15327,15329⟩, ⟨32089,32120,15329,15330⟩, ⟨32120,32151,15330,15331⟩, ⟨32151,32182,15331,15333⟩, ⟨32182,32213,15333,15334⟩, ⟨32213,32244,15334,15336⟩, ⟨32244,32275,15336,15337⟩, ⟨32275,32306,15337,15339⟩, ⟨32306,32337,15339,15340⟩, ⟨32337,32368,15340,15341⟩, ⟨32368,32399,15341,15343⟩, ⟨32399,32430,15343,15344⟩, ⟨32430,32461,15344,15346⟩, ⟨32461,32492,15346,15347⟩, ⟨32492,32523,15347,15348⟩, ⟨32523,32554,15348,15350⟩, ⟨32554,32585,15350,15351⟩, ⟨32585,32616,15351,15353⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 31872 32616) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After24580.N215
