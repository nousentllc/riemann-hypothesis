import FamilyRows
import Chunk0After49169Lift00
namespace FM06.Chunk0After49169Sum_233
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_29 : terms 233 entries 0 29 = (157764737399137997561273/60486561408000000000000 : Rat) := by
  decide +kernel
theorem s_29_29 : terms 233 entries 29 29 = (54415267123842013147679421/90840928395696640000000000 : Rat) := by
  decide +kernel
theorem s_0_58 : terms 233 entries 0 58 = (4220686985040804162274983566370877/1315971651250679160192000000000000 : Rat) := by
  rw [terms_split 233 entries 0 29 29, s_0_29, s_29_29]
  decide +kernel
theorem s_58_29 : terms 233 entries 58 29 = (6944000392374216816335764777/21996391558691623680000000000 : Rat) := by
  decide +kernel
theorem s_87_30 : terms 233 entries 87 30 = (5019571423901440299709728651/28240015852728906752000000000 : Rat) := by
  decide +kernel
theorem s_58_59 : terms 233 entries 58 59 = (5138665833874714439278715213450157617496733/10414069982569134915329679187000320000000000 : Rat) := by
  rw [terms_split 233 entries 58 29 30, s_58_29, s_87_30]
  decide +kernel
theorem s_0_117 : terms 233 entries 0 117 = (7085578197559462474979187217776285284125643692624814167885189/1914652191635600524965811922748448935608115044544000000000000 : Rat) := by
  rw [terms_split 233 entries 0 58 59, s_0_58, s_58_59]
  decide +kernel
theorem s_117_29 : terms 233 entries 117 29 = (41933371648374404499014799/519683543125120000000000000 : Rat) := by
  decide +kernel
theorem s_146_29 : terms 233 entries 146 29 = (1244776400805753159791450181/19385612630710942720000000000 : Rat) := by
  decide +kernel
theorem s_117_58 : terms 233 entries 117 58 = (611836905447077555096557344457231893009/4222431539020143665317449920000000000000 : Rat) := by
  rw [terms_split 233 entries 117 29 29, s_117_29, s_146_29]
  decide +kernel
theorem s_175_29 : terms 233 entries 175 29 = (343922050970376429408394107/11171139171465997312000000000 : Rat) := by
  decide +kernel
theorem s_204_30 : terms 233 entries 204 30 = (6504269872175382425613/1458963893931520000000000 : Rat) := by
  decide +kernel
theorem s_175_59 : terms 233 entries 175 59 = (4815165291740709176490930915866554851/136620579946125314482020029440000000000 : Rat) := by
  rw [terms_split 233 entries 175 29 30, s_175_29, s_204_30]
  decide +kernel
theorem s_117_117 : terms 233 entries 117 117 = (174224146070385387151531184073899409817981535722015325238450027/967125545942433087367699636692531272714293182309760000000000000 : Rat) := by
  rw [terms_split 233 entries 117 58 59, s_117_58, s_175_59]
  decide +kernel
theorem s_0_234 : terms 233 entries 0 234 = (37069898923644357321726640382841756896943145578924544225128221272114235086234278876012631215763072738094963/9551982121396583935025578054096398106439035052727752491859569491703245028655218938033257754240000000000000 : Rat) := by
  rw [terms_split 233 entries 0 117 117, s_0_117, s_117_117]
  decide +kernel
theorem cesaro : cesLo 233 = (37069898923644357321726640382841756896943145578924544225128221272114235086234278876012631215763072738094963/9551982121396583935025578054096398106439035052727752491859569491703245028655218938033257754240000000000000 : Rat) := by
  rw [ces_terms_cap 233 700 (by decide), primes_eq, entries_eq]
  exact s_0_234
end FM06.Chunk0After49169Sum_233
namespace FM06.Lower.C0.Chunk0After49169.N233
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨233, (16005817/1048576 : Rat), (8002909/524288 : Rat), (13953052739439/2560000000000 : Rat), (872174101091/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (37069898923644357321726640382841756896943145578924544225128221272114235086234278876012631215763072738094963/9551982121396583935025578054096398106439035052727752491859569491703245028655218938033257754240000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1730810171307/160000000000 : Rat)
theorem core_eq : coreData 233 = base := by
  unfold coreData; simp only [show 233<NP by decide,ite_true,FM06.Chunk0After49169Sum_233.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((666396586319+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,298543240027), (3,193514410398), (5,121535491304), (7,103656350606), (11,83629130592), (13,77253570011), (17,68038284447), (19,64559484881), (23,59012970436), (29,52949652768), (31,51329389596), (37,47281874885), (41,45088694116), (43,44108959569), (47,42338584657), (53,40062759503), (59,38141732309), (61,37561931807), (67,35986169514), (71,35044619651), (73,34603170117), (79,33377615000), (83,32634364547), (89,31613186869), (97,30398317598), (101,29843032826), (103,29580927881), (107,29069749500), (109,28826783005), (113,28358238431), (127,26886658992), (131,26508383290), (137,25972613723), (139,25802708297), (149,24995206774), (151,24842206383), (157,24405062417), (163,23987338362), (167,23724995127), (173,23340907597), (179,22979447580), (181,22863798735), (191,22302996579), (193,22197538162), (197,21989642087), (199,21887150112), (211,21301329393), (223,20761534948), (227,20591871192), (229,20508032295), (233,20345682798)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 49169 49425 666396586319 weights = [49170, 49266, 49290, 49350] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 49169≤q) (hi : q<49425) : sumDiv q (wList anchor) 0 ≤ 666396586319 ∨ Ankeny.Checker.checkGen q 233=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=666396586319) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q49170.fallback
    · exact Q49266.fallback
    · exact Q49290.fallback
    · exact Q49350.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 49425 49681 666396586319 weights = [49434, 49470, 49476, 49500, 49530, 49560, 49590, 49680] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 49425≤q) (hi : q<49681) : sumDiv q (wList anchor) 0 ≤ 666396586319 ∨ Ankeny.Checker.checkGen q 233=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=666396586319) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q49434.fallback
    · exact Q49470.fallback
    · exact Q49476.fallback
    · exact Q49500.fallback
    · exact Q49530.fallback
    · exact Q49560.fallback
    · exact Q49590.fallback
    · exact Q49680.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 49681 49889 666396586319 weights = [49686, 49764, 49770, 49830] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 49681≤q) (hi : q<49889) : sumDiv q (wList anchor) 0 ≤ 666396586319 ∨ Ankeny.Checker.checkGen q 233=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=666396586319) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q49686.fallback
    · exact Q49764.fallback
    · exact Q49770.fallback
    · exact Q49830.fallback
theorem family (q : Nat) (lo : 49169≤q) (hi : q<49889) : sumDiv q (wList anchor) 0 ≤ 666396586319 ∨ Ankeny.Checker.checkGen q 233=true := by
  by_cases bound0 : q < 49425
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 49681
    · exact familyPart1 q (by omega) bound1
    · exact familyPart2 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨49169,49217,15959,15960⟩, ⟨49217,49265,15960,15962⟩, ⟨49265,49313,15962,15963⟩, ⟨49313,49361,15963,15965⟩, ⟨49361,49409,15965,15966⟩, ⟨49409,49457,15966,15968⟩, ⟨49457,49505,15968,15969⟩, ⟨49505,49553,15969,15971⟩, ⟨49553,49601,15971,15972⟩, ⟨49601,49649,15972,15973⟩, ⟨49649,49697,15973,15975⟩, ⟨49697,49745,15975,15976⟩, ⟨49745,49793,15976,15978⟩, ⟨49793,49841,15978,15979⟩, ⟨49841,49889,15979,15980⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 49169 49889) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After49169.N233
namespace FM06.Chunk0After49169Sum_234
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_29 : terms 234 entries 0 29 = (1354442834654651580637/519197952000000000000 : Rat) := by
  decide +kernel
theorem s_29_29 : terms 234 entries 29 29 = (5609870404240074929966029/9357005499985920000000000 : Rat) := by
  decide +kernel
theorem s_0_58 : terms 234 entries 0 58 = (72480293332156593682371050481851/22591788004303504896000000000000 : Rat) := by
  rw [terms_split 234 entries 0 29 29, s_0_29, s_29_29]
  decide +kernel
theorem s_58_29 : terms 234 entries 58 29 = (1552572418513051454105273387/4909065927261649920000000000 : Rat) := by
  decide +kernel
theorem s_87_30 : terms 234 entries 87 30 = (16859899372549434947286925093/94537392125015224320000000000 : Rat) := by
  decide +kernel
theorem s_58_59 : terms 234 entries 58 59 = (229910361656945205480007194264132688050241/464834024973042931843041474441216000000000 : Rat) := by
  rw [terms_split 234 entries 58 29 30, s_58_29, s_87_30]
  decide +kernel
theorem s_0_117 : terms 234 entries 0 117 = (60855795258913653002816021600821500981901256632042448441341/16434782760820605364513407062218445799211287936000000000000 : Rat) := by
  rw [terms_split 234 entries 0 58 59, s_0_58, s_58_59]
  decide +kernel
theorem s_117_29 : terms 234 entries 117 29 = (14115230355720457362997459/173971314865920000000000000 : Rat) := by
  decide +kernel
theorem s_146_30 : terms 234 entries 146 30 = (16178263201238515145064841/249600162627179520000000000 : Rat) := by
  decide +kernel
theorem s_117_59 : terms 234 entries 117 59 = (10579790187089876739651325977362431917/72488095090474569361672960000000000000 : Rat) := by
  rw [terms_split 234 entries 117 29 30, s_117_29, s_146_30]
  decide +kernel
theorem s_176_29 : terms 234 entries 176 29 = (586457810423043442079272693/18698473291295016960000000000 : Rat) := by
  decide +kernel
theorem s_205_30 : terms 234 entries 205 30 = (751771025181713587039923/151732244968878080000000000 : Rat) := by
  decide +kernel
theorem s_176_59 : terms 234 entries 176 59 = (774049959364113831664643825656594298921/21312810471595549059195124592640000000000 : Rat) := by
  rw [terms_split 234 entries 176 29 30, s_176_29, s_205_30]
  decide +kernel
theorem s_117_118 : terms 234 entries 117 118 = (2115343075013948451365329561476989780190833438422240490920426949/11605506551309197048412395640310375272571518187717120000000000000 : Rat) := by
  rw [terms_split 234 entries 117 59 59, s_117_59, s_176_59]
  decide +kernel
theorem s_0_235 : terms 234 entries 0 235 = (148443015718131823314009950174333453705744584670986613341653274847912131394729962101298045143044091705992477/38207928485586335740102312216385592425756140210911009967438277966812980114620875752133031016960000000000000 : Rat) := by
  rw [terms_split 234 entries 0 117 118, s_0_117, s_117_118]
  decide +kernel
theorem cesaro : cesLo 234 = (148443015718131823314009950174333453705744584670986613341653274847912131394729962101298045143044091705992477/38207928485586335740102312216385592425756140210911009967438277966812980114620875752133031016960000000000000 : Rat) := by
  rw [ces_terms_cap 234 700 (by decide), primes_eq, entries_eq]
  exact s_0_235
end FM06.Chunk0After49169Sum_234
namespace FM06.Lower.C0.Chunk0After49169.N234
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨234, (250627/16384 : Rat), (16040129/1048576 : Rat), (55860731260377/10240000000000 : Rat), (43646611541/8000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (148443015718131823314009950174333453705744584670986613341653274847912131394729962101298045143044091705992477/38207928485586335740102312216385592425756140210911009967438277966812980114620875752133031016960000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (108412551247/10000000000 : Rat)
theorem core_eq : coreData 234 = base := by
  unfold coreData; simp only [show 234<NP by decide,ite_true,FM06.Chunk0After49169Sum_234.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((668641214410+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,299044216215), (3,193860611466), (5,121746423390), (7,103841293009), (11,83785040183), (13,77400251820), (17,68171632136), (19,64687797869), (23,59133253810), (29,53061140799), (31,51438523750), (37,47385114366), (41,45188730558), (43,44207561873), (47,42434590741), (53,40155417699), (59,38231551910), (61,37650892673), (67,36072788289), (71,35129834119), (73,34687724604), (79,33460331996), (83,32715962930), (89,31693242617), (97,30476528621), (101,29920396945), (103,29657891241), (107,29145929835), (109,28902590287), (113,28433324793), (127,26959466753), (131,26580601480), (137,26043993984), (139,25873822126), (149,25065048947), (151,24911806570), (157,24473969584), (163,24055580441), (167,23792818355), (173,23408115177), (179,23046073773), (181,22930238510), (191,22368528332), (193,22262898643), (197,22054664183), (199,21952005011), (211,21365224534), (223,20824539336), (227,20654594385), (229,20570616234), (233,20407996844)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 49889 50145 668641214410 weights = [49896, 49920, 49938, 49980, 50050] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 49889≤q) (hi : q<50145) : sumDiv q (wList anchor) 0 ≤ 668641214410 ∨ Ankeny.Checker.checkGen q 234=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=668641214410) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q49896.fallback
    · exact Q49920.fallback
    · exact Q49938.fallback
    · exact Q49980.fallback
    · exact Q50050.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 50145 50401 668641214410 weights = [50160, 50190, 50232, 50310, 50358, 50370, 50388, 50400] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 50145≤q) (hi : q<50401) : sumDiv q (wList anchor) 0 ≤ 668641214410 ∨ Ankeny.Checker.checkGen q 234=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=668641214410) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q50160.fallback
    · exact Q50190.fallback
    · exact Q50232.fallback
    · exact Q50310.fallback
    · exact Q50358.fallback
    · exact Q50370.fallback
    · exact Q50388.fallback
    · exact Q50400.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 50401 50657 668641214410 weights = [50490, 50610, 50622] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 50401≤q) (hi : q<50657) : sumDiv q (wList anchor) 0 ≤ 668641214410 ∨ Ankeny.Checker.checkGen q 234=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=668641214410) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q50490.fallback
    · exact Q50610.fallback
    · exact Q50622.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 50657 50913 668641214410 weights = [50694, 50700, 50730, 50778, 50820] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 50657≤q) (hi : q<50913) : sumDiv q (wList anchor) 0 ≤ 668641214410 ∨ Ankeny.Checker.checkGen q 234=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=668641214410) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q50694.fallback
    · exact Q50700.fallback
    · exact Q50730.fallback
    · exact Q50778.fallback
    · exact Q50820.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 50913 51059 668641214410 weights = [51000, 51030] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 50913≤q) (hi : q<51059) : sumDiv q (wList anchor) 0 ≤ 668641214410 ∨ Ankeny.Checker.checkGen q 234=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=668641214410) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q51000.fallback
    · exact Q51030.fallback
theorem family (q : Nat) (lo : 49889≤q) (hi : q<51059) : sumDiv q (wList anchor) 0 ≤ 668641214410 ∨ Ankeny.Checker.checkGen q 234=true := by
  by_cases bound0 : q < 50145
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 50401
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 50657
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 50913
        · exact familyPart3 q (by omega) bound3
        · exact familyPart4 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨49889,49937,15980,15982⟩, ⟨49937,49985,15982,15983⟩, ⟨49985,50033,15983,15985⟩, ⟨50033,50081,15985,15986⟩, ⟨50081,50129,15986,15988⟩, ⟨50129,50177,15988,15989⟩, ⟨50177,50226,15989,15990⟩, ⟨50226,50275,15990,15992⟩, ⟨50275,50324,15992,15993⟩, ⟨50324,50373,15993,15995⟩, ⟨50373,50422,15995,15996⟩, ⟨50422,50471,15996,15998⟩, ⟨50471,50520,15998,15999⟩, ⟨50520,50569,15999,16000⟩, ⟨50569,50618,16000,16002⟩, ⟨50618,50667,16002,16003⟩, ⟨50667,50716,16003,16005⟩, ⟨50716,50765,16005,16006⟩, ⟨50765,50814,16006,16008⟩, ⟨50814,50863,16008,16009⟩, ⟨50863,50912,16009,16010⟩, ⟨50912,50961,16010,16012⟩, ⟨50961,51010,16012,16013⟩, ⟨51010,51059,16013,16015⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 49889 51059) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After49169.N234
namespace FM06.Chunk0After49169Sum_235
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_29 : terms 235 entries 0 29 = (31834977182010094461557/12201151872000000000000 : Rat) := by
  decide +kernel
theorem s_29_30 : terms 235 entries 29 30 = (109954411517678895973316289/183241357708057600000000000 : Rat) := by
  decide +kernel
theorem s_0_59 : terms 235 entries 0 59 = (425950733482151729856242934000569/132726754525283091264000000000000 : Rat) := by
  rw [terms_split 235 entries 0 29 30, s_0_29, s_29_30]
  decide +kernel
theorem s_59_29 : terms 235 entries 59 29 = (3514575687121623135305847853/11092600893331612800000000000 : Rat) := by
  decide +kernel
theorem s_88_30 : terms 235 entries 88 30 = (3185230124767637917914016503/17801512138925142400000000000 : Rat) := by
  decide +kernel
theorem s_59_59 : terms 235 entries 59 59 = (325456277542988737957600533027238334047757/656466321326112313600449197678400000000000 : Rat) := by
  rw [terms_split 235 entries 59 29 30, s_59_29, s_88_30]
  decide +kernel
theorem s_0_118 : terms 235 entries 0 118 = (1430935578605266465535952367363189189127850071854623753477721/386217394879284226066065065962133476281465266496000000000000 : Rat) := by
  rw [terms_split 235 entries 0 59 59, s_0_59, s_59_59]
  decide +kernel
theorem s_118_29 : terms 235 entries 118 29 = (8551602097189667935793991/104828869214080000000000000 : Rat) := by
  decide +kernel
theorem s_147_30 : terms 235 entries 147 30 = (255806531717491040567733003/3910402547825812480000000000 : Rat) := by
  decide +kernel
theorem s_118_59 : terms 235 entries 118 59 = (61132670551019338226821073720134047/415886287750525483398270156250000000 : Rat) := by
  rw [terms_split 235 entries 118 29 30, s_118_29, s_147_30]
  decide +kernel
theorem s_177_29 : terms 235 entries 177 29 = (1799136607686378505433665623/56335143890440115200000000000 : Rat) := by
  decide +kernel
theorem s_206_30 : terms 235 entries 206 30 = (3734949466201694073023649/685713030147814400000000000 : Rat) := by
  decide +kernel
theorem s_177_59 : terms 235 entries 177 59 = (7501352281979726605447153584830472603/200661476795871555645466918240000000000 : Rat) := by
  rw [terms_split 235 entries 177 29 30, s_177_29, s_206_30]
  decide +kernel
theorem s_118_118 : terms 235 entries 118 118 = (261900961819651214980881793802400243374080039220236302283361217/1420465645602948597071308841392155306799118111517460000000000000 : Rat) := by
  rw [terms_split 235 entries 118 59 59, s_118_59, s_177_59]
  decide +kernel
theorem s_0_236 : terms 235 entries 0 236 = (873054638981228807177685696119488472658436348661601495651855760080310259809081858774092820846336278162499343/224471579852819722473101084271265355501317323739102183558699883055026258173397645043781557224640000000000000 : Rat) := by
  rw [terms_split 235 entries 0 118 118, s_0_118, s_118_118]
  decide +kernel
theorem cesaro : cesLo 235 = (873054638981228807177685696119488472658436348661601495651855760080310259809081858774092820846336278162499343/224471579852819722473101084271265355501317323739102183558699883055026258173397645043781557224640000000000000 : Rat) := by
  rw [ces_terms_cap 235 700 (by decide), primes_eq, entries_eq]
  exact s_0_236
end FM06.Chunk0After49169Sum_235
namespace FM06.Lower.C0.Chunk0After49169.N235
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨235, (16074365/1048576 : Rat), (8037183/524288 : Rat), (11180464018239/2048000000000 : Rat), (436791028151/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (873054638981228807177685696119488472658436348661601495651855760080310259809081858774092820846336278162499343/224471579852819722473101084271265355501317323739102183558699883055026258173397645043781557224640000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1738174860103/160000000000 : Rat)
theorem core_eq : coreData 235 = base := by
  unfold coreData; simp only [show 235<NP by decide,ite_true,FM06.Chunk0After49169Sum_235.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((671041538449+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,299512659907), (3,194177935653), (5,121942370204), (7,104012039144), (11,83927735563), (13,77534062507), (17,68292639345), (19,64803983657), (23,59241769272), (29,53161283036), (31,51536431749), (37,47477438967), (41,45278030345), (43,44295509055), (47,42520093118), (53,40237775541), (59,38311249890), (61,37729787954), (67,36149495764), (71,35205232701), (73,34762508566), (79,33533407306), (83,32787999641), (89,31763849118), (97,30545428255), (101,29988514477), (103,29725638328), (107,29212955175), (109,28969271628), (113,28499342094), (127,27023390128), (131,26643984172), (137,26106608785), (139,25936192777), (149,25126256764), (151,24972793467), (157,24534323539), (163,24115328124), (167,23852183989), (173,23466920645), (179,23104350202), (181,22988345278), (191,22425810542), (193,22320025243), (197,22111483667), (199,22008672908), (211,21421023069), (223,20879532139), (227,20709332932), (229,20625228980), (233,20462365595)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 51059 51315 671041538449 weights = [51060, 51090, 51150, 51198, 51240, 51282, 51300] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 51059≤q) (hi : q<51315) : sumDiv q (wList anchor) 0 ≤ 671041538449 ∨ Ankeny.Checker.checkGen q 235=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=671041538449) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q51060.fallback
    · exact Q51090.fallback
    · exact Q51150.fallback
    · exact Q51198.fallback
    · exact Q51240.fallback
    · exact Q51282.fallback
    · exact Q51300.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 51315 51571 671041538449 weights = [51324, 51330, 51414, 51450, 51480, 51510] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 51315≤q) (hi : q<51571) : sumDiv q (wList anchor) 0 ≤ 671041538449 ∨ Ankeny.Checker.checkGen q 235=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=671041538449) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q51324.fallback
    · exact Q51330.fallback
    · exact Q51414.fallback
    · exact Q51450.fallback
    · exact Q51480.fallback
    · exact Q51510.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 51571 51827 671041538449 weights = [51612, 51660, 51744, 51750, 51810] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 51571≤q) (hi : q<51827) : sumDiv q (wList anchor) 0 ≤ 671041538449 ∨ Ankeny.Checker.checkGen q 235=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=671041538449) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q51612.fallback
    · exact Q51660.fallback
    · exact Q51744.fallback
    · exact Q51750.fallback
    · exact Q51810.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 51827 52083 671041538449 weights = [51870, 52020, 52026, 52080] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 51827≤q) (hi : q<52083) : sumDiv q (wList anchor) 0 ≤ 671041538449 ∨ Ankeny.Checker.checkGen q 235=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=671041538449) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q51870.fallback
    · exact Q52020.fallback
    · exact Q52026.fallback
    · exact Q52080.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 52083 52206 671041538449 weights = [52122, 52140, 52170] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 52083≤q) (hi : q<52206) : sumDiv q (wList anchor) 0 ≤ 671041538449 ∨ Ankeny.Checker.checkGen q 235=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=671041538449) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q52122.fallback
    · exact Q52140.fallback
    · exact Q52170.fallback
theorem family (q : Nat) (lo : 51059≤q) (hi : q<52206) : sumDiv q (wList anchor) 0 ≤ 671041538449 ∨ Ankeny.Checker.checkGen q 235=true := by
  by_cases bound0 : q < 51315
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 51571
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 51827
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 52083
        · exact familyPart3 q (by omega) bound3
        · exact familyPart4 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨51059,51108,16015,16016⟩, ⟨51108,51157,16016,16018⟩, ⟨51157,51206,16018,16019⟩, ⟨51206,51256,16019,16020⟩, ⟨51256,51306,16020,16022⟩, ⟨51306,51356,16022,16023⟩, ⟨51356,51406,16023,16025⟩, ⟨51406,51456,16025,16026⟩, ⟨51456,51506,16026,16028⟩, ⟨51506,51556,16028,16029⟩, ⟨51556,51606,16029,16030⟩, ⟨51606,51656,16030,16032⟩, ⟨51656,51706,16032,16033⟩, ⟨51706,51756,16033,16035⟩, ⟨51756,51806,16035,16036⟩, ⟨51806,51856,16036,16038⟩, ⟨51856,51906,16038,16039⟩, ⟨51906,51956,16039,16040⟩, ⟨51956,52006,16040,16042⟩, ⟨52006,52056,16042,16043⟩, ⟨52056,52106,16043,16045⟩, ⟨52106,52156,16045,16046⟩, ⟨52156,52206,16046,16048⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 51059 52206) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After49169.N235
