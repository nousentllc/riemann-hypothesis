import FamilyRows
import Chunk0After65595Lift03
namespace FM06.Chunk0After65595Sum_255
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_32 : terms 255 entries 0 32 = (657607192035734332616999/233379479424000000000000 : Rat) := by
  decide +kernel
theorem s_32_32 : terms 255 entries 32 32 = (68150704901299690512543991/132668165439756800000000000 : Rat) := by
  decide +kernel
theorem s_0_64 : terms 255 entries 0 64 = (67718300800692417171249178873490971/20326961256872078530176000000000000 : Rat) := by
  rw [terms_split 255 entries 0 32 32, s_0_32, s_32_32]
  decide +kernel
theorem s_64_32 : terms 255 entries 64 32 = (101523948286116233604258259/396873957934195200000000000 : Rat) := by
  decide +kernel
theorem s_96_32 : terms 255 entries 96 32 = (243869568702076145524716491843/1263351995539484840000000000000 : Rat) := by
  decide +kernel
theorem s_64_64 : terms 255 entries 64 64 = (8273748662235680147808133938046097645840563/18433511276978642218225001029440000000000000 : Rat) := by
  rw [terms_split 255 entries 64 32 32, s_64_32, s_96_32]
  decide +kernel
theorem s_0_128 : terms 255 entries 0 128 = (433966369477254089436779314442493460430819992773973096195657327/114796957584331928471126148329595843907490846232960000000000000 : Rat) := by
  rw [terms_split 255 entries 0 64 64, s_0_64, s_64_64]
  decide +kernel
theorem s_128_32 : terms 255 entries 128 32 = (358352685569809492076984813/3834938625459788800000000000 : Rat) := by
  decide +kernel
theorem s_160_32 : terms 255 entries 160 32 = (748533583467662213962341451/12389239256166323200000000000 : Rat) := by
  decide +kernel
theorem s_128_64 : terms 255 entries 128 64 = (8398779309866816950773965454376804899351/54586365077590689010132360230400000000000 : Rat) := by
  rw [terms_split 255 entries 128 32 32, s_128_32, s_160_32]
  decide +kernel
theorem s_192_32 : terms 255 entries 192 32 = (2013258815645487211122297/77468085097971200000000000 : Rat) := by
  decide +kernel
theorem s_224_32 : terms 255 entries 224 32 = (848258183755161977167422991/82303549942165963776000000000 : Rat) := by
  decide +kernel
theorem s_192_64 : terms 255 entries 192 64 = (26586774430627255869821207552778217594643/732525093150831286534928656972800000000000 : Rat) := by
  rw [terms_split 255 entries 192 32 32, s_192_32, s_224_32]
  decide +kernel
theorem s_128_128 : terms 255 entries 128 128 = (279543822486001371602853635056136844686083887103598759257432345207/1470069197177478064522043731069490120909955308956341263769600000000 : Rat) := by
  rw [terms_split 255 entries 128 64 64, s_128_64, s_192_64]
  decide +kernel
theorem s_0_256 : terms 255 entries 0 256 = (102807164979951263594828114111857613138938021587997620562299843135921717347243627008120809612769179804206759662271/25893063594523271504335894847777345075199051933847222455081272837119953339709406410979283930000733080000000000000 : Rat) := by
  rw [terms_split 255 entries 0 128 128, s_0_128, s_128_128]
  decide +kernel
theorem cesaro : cesLo 255 = (102807164979951263594828114111857613138938021587997620562299843135921717347243627008120809612769179804206759662271/25893063594523271504335894847777345075199051933847222455081272837119953339709406410979283930000733080000000000000 : Rat) := by
  rw [ces_terms_cap 255 700 (by decide), primes_eq, entries_eq]
  exact s_0_256
end FM06.Chunk0After65595Sum_255
namespace FM06.Lower.C0.Chunk0After65595.N255
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨255, (16744415/1048576 : Rat), (523263/32768 : Rat), (28370514089679/5120000000000 : Rat), (886686870189/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (102807164979951263594828114111857613138938021587997620562299843135921717347243627008120809612769179804206759662271/25893063594523271504335894847777345075199051933847222455081272837119953339709406410979283930000733080000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (362061097721/32000000000 : Rat)
theorem core_eq : coreData 255 = base := by
  unfold coreData; simp only [show 255<NP by decide,ite_true,FM06.Chunk0After65595Sum_255.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((717028119005+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,308838441806), (3,200528873938), (5,125850079990), (7,107422982220), (11,86785381600), (13,80216351772), (17,70722105381), (19,67138198602), (23,61424383619), (29,55178303948), (31,53509243658), (37,49339730564), (41,47080415202), (43,46071099279), (47,44247239045), (53,41902583004), (59,39923304675), (61,39325915874), (67,37702208820), (71,36731961619), (73,36277034183), (79,35013998393), (83,34247958039), (89,33195387571), (97,31943036928), (101,31370570722), (103,31100329403), (107,30573289037), (109,30322763077), (113,29839622593), (127,28321994528), (131,27931823138), (137,27379156395), (139,27203878474), (149,26370777174), (151,26212911512), (157,25761829654), (163,25330749467), (167,25059990859), (173,24663557948), (179,24290438770), (181,24171051007), (191,23592068774), (193,23483179807), (197,23268511578), (199,23162676201), (211,22557677122), (223,22000102583), (227,21824827696), (229,21738211958), (233,21570477569), (239,21321799812), (241,21242453602), (251,20854099121)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 80248 80504 717028119005 weights = [80340, 80370, 80388, 80430] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 80248≤q) (hi : q<80504) : sumDiv q (wList anchor) 0 ≤ 717028119005 ∨ Ankeny.Checker.checkGen q 255=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=717028119005) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q80340.fallback
    · exact Q80370.fallback
    · exact Q80388.fallback
    · exact Q80430.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 80504 80760 717028119005 weights = [80520, 80580, 80640, 80652, 80682, 80730] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 80504≤q) (hi : q<80760) : sumDiv q (wList anchor) 0 ≤ 717028119005 ∨ Ankeny.Checker.checkGen q 255=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=717028119005) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q80520.fallback
    · exact Q80580.fallback
    · exact Q80640.fallback
    · exact Q80652.fallback
    · exact Q80682.fallback
    · exact Q80730.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 80760 81016 717028119005 weights = [80808, 80850, 80910, 80940] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 80760≤q) (hi : q<81016) : sumDiv q (wList anchor) 0 ≤ 717028119005 ∨ Ankeny.Checker.checkGen q 255=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=717028119005) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q80808.fallback
    · exact Q80850.fallback
    · exact Q80910.fallback
    · exact Q80940.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 81016 81272 717028119005 weights = [81030, 81060, 81090, 81180, 81270] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 81016≤q) (hi : q<81272) : sumDiv q (wList anchor) 0 ≤ 717028119005 ∨ Ankeny.Checker.checkGen q 255=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=717028119005) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q81030.fallback
    · exact Q81060.fallback
    · exact Q81090.fallback
    · exact Q81180.fallback
    · exact Q81270.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 81272 81528 717028119005 weights = [81354, 81396, 81420, 81480, 81510] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 81272≤q) (hi : q<81528) : sumDiv q (wList anchor) 0 ≤ 717028119005 ∨ Ankeny.Checker.checkGen q 255=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=717028119005) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q81354.fallback
    · exact Q81396.fallback
    · exact Q81420.fallback
    · exact Q81480.fallback
    · exact Q81510.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 81528 81784 717028119005 weights = [81690, 81774, 81780] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 81528≤q) (hi : q<81784) : sumDiv q (wList anchor) 0 ≤ 717028119005 ∨ Ankeny.Checker.checkGen q 255=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=717028119005) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q81690.fallback
    · exact Q81774.fallback
    · exact Q81780.fallback
theorem candidates_eq6 : FM06.Chunk0.CRT.budgetMisses 81784 81977 717028119005 weights = [81840, 81900] := by decide +kernel
theorem familyPart6 (q : Nat) (lo : 81784≤q) (hi : q<81977) : sumDiv q (wList anchor) 0 ≤ 717028119005 ∨ Ankeny.Checker.checkGen q 255=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=717028119005) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq6] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q81840.fallback
    · exact Q81900.fallback
theorem family (q : Nat) (lo : 80248≤q) (hi : q<81977) : sumDiv q (wList anchor) 0 ≤ 717028119005 ∨ Ankeny.Checker.checkGen q 255=true := by
  by_cases bound0 : q < 80504
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 80760
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 81016
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 81272
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 81528
          · exact familyPart4 q (by omega) bound4
          · by_cases bound5 : q < 81784
            · exact familyPart5 q (by omega) bound5
            · exact familyPart6 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨80248,80326,16683,16684⟩, ⟨80326,80404,16684,16686⟩, ⟨80404,80482,16686,16687⟩, ⟨80482,80560,16687,16688⟩, ⟨80560,80638,16688,16690⟩, ⟨80638,80716,16690,16691⟩, ⟨80716,80794,16691,16693⟩, ⟨80794,80872,16693,16694⟩, ⟨80872,80950,16694,16696⟩, ⟨80950,81029,16696,16697⟩, ⟨81029,81108,16697,16698⟩, ⟨81108,81187,16698,16700⟩, ⟨81187,81266,16700,16701⟩, ⟨81266,81345,16701,16703⟩, ⟨81345,81424,16703,16704⟩, ⟨81424,81503,16704,16706⟩, ⟨81503,81582,16706,16707⟩, ⟨81582,81661,16707,16708⟩, ⟨81661,81740,16708,16710⟩, ⟨81740,81819,16710,16711⟩, ⟨81819,81898,16711,16713⟩, ⟨81898,81977,16713,16714⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 80248 81977) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After65595.N255
namespace FM06.Chunk0After65595Sum_256
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_32 : terms 256 entries 0 32 = (336753285963593263463552803/119490293465088000000000000 : Rat) := by
  decide +kernel
theorem s_32_32 : terms 256 entries 32 32 = (410871728339687917704168609/799130596531240960000000000 : Rat) := by
  decide +kernel
theorem s_0_64 : terms 256 entries 0 64 = (34681596776881526517241075216105881947/10407404163518504207450112000000000000 : Rat) := by
  rw [terms_split 256 entries 0 32 32, s_0_32, s_32_32]
  decide +kernel
theorem s_64_32 : terms 256 entries 64 32 = (1225102932866092428450576343/4781163916760186880000000000 : Rat) := by
  decide +kernel
theorem s_96_32 : terms 256 entries 96 32 = (117859299778916518401961655821593/608787032203497635840000000000000 : Rat) := by
  decide +kernel
theorem s_64_64 : terms 256 entries 64 64 = (124867573738186525553772646462179395517613559/277586993347443082815623544913920000000000000 : Rat) := by
  rw [terms_split 256 entries 64 32 32, s_64_32, s_96_32]
  decide +kernel
theorem s_0_128 : terms 256 entries 0 128 = (222304432792036377864074700893609922283388771727141919156457816249/58776042283177947377216587944753072080635313271275520000000000000 : Rat) := by
  rw [terms_split 256 entries 0 64 64, s_0_64, s_64_64]
  decide +kernel
theorem s_128_32 : terms 256 entries 128 32 = (4236992340212487042295041/45116925005409280000000000 : Rat) := by
  decide +kernel
theorem s_160_32 : terms 256 entries 160 32 = (1136796584400804356334124653/18656736762226933760000000000 : Rat) := by
  decide +kernel
theorem s_128_64 : terms 256 entries 128 64 = (1018259507810412075068419680133903230363/6576051510523866534867710220697600000000 : Rat) := by
  rw [terms_split 256 entries 128 32 32, s_128_32, s_160_32]
  decide +kernel
theorem s_192_32 : terms 256 entries 192 32 = (24634073800921730969479377/933262578121441280000000000 : Rat) := by
  decide +kernel
theorem s_224_16 : terms 256 entries 224 16 = (67027393160622814901643/7588485060362240000000000 : Rat) := by
  decide +kernel
theorem s_240_17 : terms 256 entries 240 17 = (8532437641474967443/4281485230080000000000 : Rat) := by
  decide +kernel
theorem s_224_33 : terms 256 entries 224 33 = (67086233024363900770511250727/6196973172116025507840000000000 : Rat) := by
  rw [terms_split 256 entries 224 16 17, s_224_16, s_240_17]
  decide +kernel
theorem s_192_65 : terms 256 entries 192 65 = (164234745218667484637959115981252907566467/4412386443449713161245687910236160000000000 : Rat) := by
  rw [terms_split 256 entries 192 32 33, s_192_32, s_224_33]
  decide +kernel
theorem s_128_129 : terms 256 entries 128 129 = (212591956808172616421708273691686004606850243385649005944732489460893/1106875630815983483875421162217027855743966350273009892720640000000000 : Rat) := by
  rw [terms_split 256 entries 128 64 65, s_128_64, s_192_65]
  decide +kernel
theorem s_0_257 : terms 256 entries 0 257 = (210752791316933398683423608168214426724053771212909140535357745097469292709593431627185844509832850791367717434412283/53028994241583660040879912648248002714007658360519111588006446770421664439724864329685573488641501347840000000000000 : Rat) := by
  rw [terms_split 256 entries 0 128 129, s_0_128, s_128_129]
  decide +kernel
theorem cesaro : cesLo 256 = (210752791316933398683423608168214426724053771212909140535357745097469292709593431627185844509832850791367717434412283/53028994241583660040879912648248002714007658360519111588006446770421664439724864329685573488641501347840000000000000 : Rat) := by
  rw [ces_terms_cap 256 700 (by decide), primes_eq, entries_eq]
  exact s_0_257
end FM06.Chunk0After65595Sum_256
namespace FM06.Lower.C0.Chunk0After65595.N256
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨256, (16/1 : Rat), (16777217/1048576 : Rat), (6931471803/1250000000 : Rat), (887336695671/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (210752791316933398683423608168214426724053771212909140535357745097469292709593431627185844509832850791367717434412283/53028994241583660040879912648248002714007658360519111588006446770421664439724864329685573488641501347840000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (453469882189/40000000000 : Rat)
theorem core_eq : coreData 256 = base := by
  unfold coreData; simp only [show 256<NP by decide,ite_true,FM06.Chunk0After65595Sum_256.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((719266928503+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,309299539211), (3,200843844513), (5,126043486264), (7,107591971598), (11,86927168793), (13,80349515683), (17,70842834204), (19,67254241637), (23,61532967513), (29,55278738283), (31,53607501826), (37,49432547631), (41,47170282341), (43,46159646878), (47,44333400673), (53,41985673794), (59,40003796396), (61,39405622760), (67,37779776233), (71,36808248340), (73,36352719398), (79,35088010786), (83,34320953222), (89,33266981481), (97,32012957661), (101,31439724415), (103,31169119872), (107,30641371319), (109,30390507857), (113,29906715693), (127,28387031458), (131,27996328857), (137,27442907537), (139,27267389696), (149,26433145090), (151,26275062127), (157,25823357761), (163,25391681006), (167,25120546523), (173,24723562150), (179,24349922165), (181,24230367387), (191,23650572996), (193,23541530779), (197,23326560010), (199,23220575265), (211,22614719346), (223,22056350395), (227,21880824800), (229,21794084986), (233,21626109997), (239,21377074638), (241,21297614127), (251,20908698569)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 81977 82233 719266928503 weights = [82110, 82170] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 81977≤q) (hi : q<82233) : sumDiv q (wList anchor) 0 ≤ 719266928503 ∨ Ankeny.Checker.checkGen q 256=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=719266928503) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q82110.fallback
    · exact Q82170.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 82233 82489 719266928503 weights = [82236, 82290, 82320, 82410, 82446] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 82233≤q) (hi : q<82489) : sumDiv q (wList anchor) 0 ≤ 719266928503 ∨ Ankeny.Checker.checkGen q 256=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=719266928503) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q82236.fallback
    · exact Q82290.fallback
    · exact Q82320.fallback
    · exact Q82410.fallback
    · exact Q82446.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 82489 82745 719266928503 weights = [82500, 82530, 82650, 82680, 82698, 82740] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 82489≤q) (hi : q<82745) : sumDiv q (wList anchor) 0 ≤ 719266928503 ∨ Ankeny.Checker.checkGen q 256=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=719266928503) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q82500.fallback
    · exact Q82530.fallback
    · exact Q82650.fallback
    · exact Q82680.fallback
    · exact Q82698.fallback
    · exact Q82740.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 82745 83001 719266928503 weights = [82770, 82824, 82830, 82950, 82992] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 82745≤q) (hi : q<83001) : sumDiv q (wList anchor) 0 ≤ 719266928503 ∨ Ankeny.Checker.checkGen q 256=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=719266928503) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q82770.fallback
    · exact Q82824.fallback
    · exact Q82830.fallback
    · exact Q82950.fallback
    · exact Q82992.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 83001 83257 719266928503 weights = [83070, 83076, 83130, 83160, 83190, 83220] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 83001≤q) (hi : q<83257) : sumDiv q (wList anchor) 0 ≤ 719266928503 ∨ Ankeny.Checker.checkGen q 256=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=719266928503) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q83070.fallback
    · exact Q83076.fallback
    · exact Q83130.fallback
    · exact Q83160.fallback
    · exact Q83190.fallback
    · exact Q83220.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 83257 83513 719266928503 weights = [83370, 83460, 83490] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 83257≤q) (hi : q<83513) : sumDiv q (wList anchor) 0 ≤ 719266928503 ∨ Ankeny.Checker.checkGen q 256=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=719266928503) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q83370.fallback
    · exact Q83460.fallback
    · exact Q83490.fallback
theorem candidates_eq6 : FM06.Chunk0.CRT.budgetMisses 83513 83769 719266928503 weights = [83538, 83580, 83622, 83640] := by decide +kernel
theorem familyPart6 (q : Nat) (lo : 83513≤q) (hi : q<83769) : sumDiv q (wList anchor) 0 ≤ 719266928503 ∨ Ankeny.Checker.checkGen q 256=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=719266928503) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq6] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q83538.fallback
    · exact Q83580.fallback
    · exact Q83622.fallback
    · exact Q83640.fallback
theorem candidates_eq7 : FM06.Chunk0.CRT.budgetMisses 83769 83827 719266928503 weights = [83790, 83820] := by decide +kernel
theorem familyPart7 (q : Nat) (lo : 83769≤q) (hi : q<83827) : sumDiv q (wList anchor) 0 ≤ 719266928503 ∨ Ankeny.Checker.checkGen q 256=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=719266928503) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq7] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q83790.fallback
    · exact Q83820.fallback
theorem family (q : Nat) (lo : 81977≤q) (hi : q<83827) : sumDiv q (wList anchor) 0 ≤ 719266928503 ∨ Ankeny.Checker.checkGen q 256=true := by
  by_cases bound0 : q < 82233
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 82489
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 82745
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 83001
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 83257
          · exact familyPart4 q (by omega) bound4
          · by_cases bound5 : q < 83513
            · exact familyPart5 q (by omega) bound5
            · by_cases bound6 : q < 83769
              · exact familyPart6 q (by omega) bound6
              · exact familyPart7 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨81977,82057,16714,16716⟩, ⟨82057,82137,16716,16717⟩, ⟨82137,82217,16717,16719⟩, ⟨82217,82297,16719,16720⟩, ⟨82297,82377,16720,16721⟩, ⟨82377,82457,16721,16723⟩, ⟨82457,82537,16723,16724⟩, ⟨82537,82617,16724,16726⟩, ⟨82617,82697,16726,16727⟩, ⟨82697,82777,16727,16729⟩, ⟨82777,82857,16729,16730⟩, ⟨82857,82937,16730,16731⟩, ⟨82937,83017,16731,16733⟩, ⟨83017,83098,16733,16734⟩, ⟨83098,83179,16734,16736⟩, ⟨83179,83260,16736,16737⟩, ⟨83260,83341,16737,16739⟩, ⟨83341,83422,16739,16740⟩, ⟨83422,83503,16740,16741⟩, ⟨83503,83584,16741,16743⟩, ⟨83584,83665,16743,16744⟩, ⟨83665,83746,16744,16746⟩, ⟨83746,83827,16746,16747⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 81977 83827) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After65595.N256
namespace FM06.Chunk0After65595Sum_257
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_32 : terms 257 entries 0 32 = (84531725997240504323109029/29989263105984000000000000 : Rat) := by
  decide +kernel
theorem s_32_32 : terms 257 entries 32 32 = (51604903408947211541634159/100281525052992640000000000 : Rat) := by
  decide +kernel
theorem s_0_64 : terms 257 entries 0 64 = (8706715036352480069286267301682842171/2612014521508062091127616000000000000 : Rat) := by
  rw [terms_split 257 entries 0 32 32, s_0_32, s_32_32]
  decide +kernel
theorem s_64_32 : terms 257 entries 64 32 = (615959243149395026825026789/2399920169155015680000000000 : Rat) := by
  decide +kernel
theorem s_96_16 : terms 257 entries 96 16 = (2080221854231897327126607/15486158241694720000000000 : Rat) := by
  decide +kernel
theorem s_112_17 : terms 257 entries 112 17 = (812003405687754117903/12982488640000000000000 : Rat) := by
  decide +kernel
theorem s_96_33 : terms 257 entries 96 33 = (60161219942426036124167322544773/305582553274021274240000000000000 : Rat) := by
  rw [terms_split 257 entries 96 16 17, s_96_16, s_112_17]
  decide +kernel
theorem s_64_65 : terms 257 entries 64 65 = (126386385645338728376745981638020819175815423/278671317540206532357872074386240000000000000 : Rat) := by
  rw [terms_split 257 entries 64 32 33, s_64_32, s_96_33]
  decide +kernel
theorem s_0_129 : terms 257 entries 0 129 = (27930800353173797027046247613198900202635068454203996441834711091/7375704524793326404269855030176532971056286870467680000000000000 : Rat) := by
  rw [terms_split 257 entries 0 64 65, s_0_64, s_64_65]
  decide +kernel
theorem s_129_32 : terms 257 entries 129 32 = (1062765034398751806583095141/11595049726390184960000000000 : Rat) := by
  decide +kernel
theorem s_161_32 : terms 257 entries 161 32 = (2301585587200230783449474259/37459229280408765440000000000 : Rat) := by
  decide +kernel
theorem s_129_64 : terms 257 entries 129 64 = (25268025910397153764349725490308345646751/165043480293421259712988430343680000000000 : Rat) := by
  rw [terms_split 257 entries 129 32 32, s_129_32, s_161_32]
  decide +kernel
theorem s_193_32 : terms 257 entries 193 32 = (2510904181409761540549119/93690813506722816000000000 : Rat) := by
  decide +kernel
theorem s_225_16 : terms 257 entries 225 16 = (3490584786261166128249/380906379006464000000000 : Rat) := by
  decide +kernel
theorem s_241_17 : terms 257 entries 241 17 = (4701026441419090861/2149104890880000000000 : Rat) := by
  decide +kernel
theorem s_225_33 : terms 257 entries 225 33 = (70618645090586853352116933311/6221180098569603732480000000000 : Rat) := by
  rw [terms_split 257 entries 225 16 17, s_225_16, s_241_17]
  decide +kernel
theorem s_193_65 : terms 257 entries 193 65 = (21124438980120331986315770241989241570793/553702790999304825410225484829440000000000 : Rat) := by
  rw [terms_split 257 entries 193 32 33, s_193_32, s_225_33]
  decide +kernel
theorem s_129_129 : terms 257 entries 129 129 = (53129339123768008798285076043722341899188309194485614105175017277983/277799840937214604839827381532984530201366554707190959403520000000000 : Rat) := by
  rw [terms_split 257 entries 129 64 65, s_129_64, s_193_65]
  decide +kernel
theorem s_0_258 : terms 257 entries 0 258 = (211779526940516840645528049853387379337313387583625296981885551648523106551960810631026336066917130816863374374489351/53236138750339846212914599807030221474609250775989889367647096953118624066442539580973407760081507212480000000000000 : Rat) := by
  rw [terms_split 257 entries 0 129 129, s_0_129, s_129_129]
  decide +kernel
theorem cesaro : cesLo 257 = (211779526940516840645528049853387379337313387583625296981885551648523106551960810631026336066917130816863374374489351/53236138750339846212914599807030221474609250775989889367647096953118624066442539580973407760081507212480000000000000 : Rat) := by
  rw [ces_terms_cap 257 700 (by decide), primes_eq, entries_eq]
  exact s_0_258
end FM06.Chunk0After65595Sum_257
namespace FM06.Lower.C0.Chunk0After65595.N257
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨257, (525311/32768 : Rat), (16809953/1048576 : Rat), (56817274369191/10240000000000 : Rat), (443939108453/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (211779526940516840645528049853387379337313387583625296981885551648523106551960810631026336066917130816863374374489351/53236138750339846212914599807030221474609250775989889367647096953118624066442539580973407760081507212480000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1817453568907/160000000000 : Rat)
theorem core_eq : coreData 257 = base := by
  unfold coreData; simp only [show 257<NP by decide,ite_true,FM06.Chunk0After65595Sum_257.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((721524016848+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,309727612078), (3,201129408214), (5,126221652630), (7,107746504112), (11,87055474728), (13,80469539439), (17,70950950712), (19,67357884607), (23,61629509024), (29,55367550654), (31,53694257228), (37,49514172125), (41,47249134560), (43,46237260838), (47,44408779632), (53,42058184706), (59,40073886511), (61,39474983940), (67,37847151857), (71,36874438472), (73,36418353287), (79,35152100418), (83,34384105497), (89,33328844688), (97,32073285293), (101,31499349694), (103,31228412187), (107,30700016618), (109,30448844660), (113,29964457603), (127,28442901586), (131,28051716590), (137,27497610629), (139,27321875119), (149,26486595879), (151,26328316653), (157,25876049780), (163,25443835198), (167,25172361597), (173,24774881176), (179,24400772670), (181,24281067615), (191,23700544433), (193,23591364612), (197,23376122539), (199,23270004016), (211,22663381561), (223,22104303130), (227,21928553740), (229,21841703290), (233,21673513571), (239,21424159825), (241,21344597416), (251,20955182649), (257,20731360875)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 83827 84083 721524016848 weights = [83850, 84000, 84042] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 83827≤q) (hi : q<84083) : sumDiv q (wList anchor) 0 ≤ 721524016848 ∨ Ankeny.Checker.checkGen q 257=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=721524016848) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q83850.fallback
    · exact Q84000.fallback
    · exact Q84042.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 84083 84339 721524016848 weights = [84084, 84150, 84180, 84210, 84252] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 84083≤q) (hi : q<84339) : sumDiv q (wList anchor) 0 ≤ 721524016848 ∨ Ankeny.Checker.checkGen q 257=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=721524016848) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q84084.fallback
    · exact Q84150.fallback
    · exact Q84180.fallback
    · exact Q84210.fallback
    · exact Q84252.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 84339 84595 721524016848 weights = [84360, 84390, 84420, 84480, 84546, 84588] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 84339≤q) (hi : q<84595) : sumDiv q (wList anchor) 0 ≤ 721524016848 ∨ Ankeny.Checker.checkGen q 257=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=721524016848) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q84360.fallback
    · exact Q84390.fallback
    · exact Q84420.fallback
    · exact Q84480.fallback
    · exact Q84546.fallback
    · exact Q84588.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 84595 84851 721524016848 weights = [84630, 84660, 84810, 84840] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 84595≤q) (hi : q<84851) : sumDiv q (wList anchor) 0 ≤ 721524016848 ∨ Ankeny.Checker.checkGen q 257=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=721524016848) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q84630.fallback
    · exact Q84660.fallback
    · exact Q84810.fallback
    · exact Q84840.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 84851 85107 721524016848 weights = [84870, 84930, 85008, 85020, 85050] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 84851≤q) (hi : q<85107) : sumDiv q (wList anchor) 0 ≤ 721524016848 ∨ Ankeny.Checker.checkGen q 257=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=721524016848) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q84870.fallback
    · exact Q84930.fallback
    · exact Q85008.fallback
    · exact Q85020.fallback
    · exact Q85050.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 85107 85363 721524016848 weights = [85140, 85170, 85260, 85272] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 85107≤q) (hi : q<85363) : sumDiv q (wList anchor) 0 ≤ 721524016848 ∨ Ankeny.Checker.checkGen q 257=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=721524016848) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q85140.fallback
    · exact Q85170.fallback
    · exact Q85260.fallback
    · exact Q85272.fallback
theorem candidates_eq6 : FM06.Chunk0.CRT.budgetMisses 85363 85619 721524016848 weights = [85410, 85470, 85560] := by decide +kernel
theorem familyPart6 (q : Nat) (lo : 85363≤q) (hi : q<85619) : sumDiv q (wList anchor) 0 ≤ 721524016848 ∨ Ankeny.Checker.checkGen q 257=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=721524016848) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq6] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q85410.fallback
    · exact Q85470.fallback
    · exact Q85560.fallback
theorem candidates_eq7 : FM06.Chunk0.CRT.budgetMisses 85619 85719 721524016848 weights = [85680] := by decide +kernel
theorem familyPart7 (q : Nat) (lo : 85619≤q) (hi : q<85719) : sumDiv q (wList anchor) 0 ≤ 721524016848 ∨ Ankeny.Checker.checkGen q 257=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=721524016848) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq7] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q85680.fallback
theorem family (q : Nat) (lo : 83827≤q) (hi : q<85719) : sumDiv q (wList anchor) 0 ≤ 721524016848 ∨ Ankeny.Checker.checkGen q 257=true := by
  by_cases bound0 : q < 84083
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 84339
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 84595
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 84851
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 85107
          · exact familyPart4 q (by omega) bound4
          · by_cases bound5 : q < 85363
            · exact familyPart5 q (by omega) bound5
            · by_cases bound6 : q < 85619
              · exact familyPart6 q (by omega) bound6
              · exact familyPart7 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨83827,83908,16747,16749⟩, ⟨83908,83989,16749,16750⟩, ⟨83989,84071,16750,16751⟩, ⟨84071,84153,16751,16753⟩, ⟨84153,84235,16753,16754⟩, ⟨84235,84317,16754,16756⟩, ⟨84317,84399,16756,16757⟩, ⟨84399,84481,16757,16759⟩, ⟨84481,84563,16759,16760⟩, ⟨84563,84645,16760,16761⟩, ⟨84645,84727,16761,16763⟩, ⟨84727,84809,16763,16764⟩, ⟨84809,84891,16764,16766⟩, ⟨84891,84973,16766,16767⟩, ⟨84973,85055,16767,16769⟩, ⟨85055,85138,16769,16770⟩, ⟨85138,85221,16770,16772⟩, ⟨85221,85304,16772,16773⟩, ⟨85304,85387,16773,16774⟩, ⟨85387,85470,16774,16776⟩, ⟨85470,85553,16776,16777⟩, ⟨85553,85636,16777,16779⟩, ⟨85636,85719,16779,16780⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 83827 85719) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After65595.N257
