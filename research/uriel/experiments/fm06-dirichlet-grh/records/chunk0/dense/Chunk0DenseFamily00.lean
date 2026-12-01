import FamilyRows
import Chunk0DenseLift00
namespace FM06.Chunk0DenseSum_275
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_17 : terms 275 entries 0 17 = (269584321124321789/128128000000000000 : Rat) := by
  decide +kernel
theorem s_17_17 : terms 275 entries 17 17 = (190287924918089793917/256460966400000000000 : Rat) := by
  decide +kernel
theorem s_0_34 : terms 275 entries 0 34 = (7306177091073164817696427/2567174273664000000000000 : Rat) := by
  rw [terms_split 275 entries 0 17 17, s_0_17, s_17_17]
  decide +kernel
theorem s_34_17 : terms 275 entries 34 17 = (34350896251003974507/102282208000000000000 : Rat) := by
  decide +kernel
theorem s_51_18 : terms 275 entries 51 18 = (2005999288748791956297/8997154496000000000000 : Rat) := by
  decide +kernel
theorem s_34_35 : terms 275 entries 34 35 = (16069948660812686011631909289/28757775861500224000000000000 : Rat) := by
  rw [terms_split 275 entries 34 17 18, s_34_17, s_51_18]
  decide +kernel
theorem s_0_69 : terms 275 entries 0 69 = (51007256893394756416456533398666829173/14980970446314721876739712000000000000 : Rat) := by
  rw [terms_split 275 entries 0 34 35, s_0_34, s_34_35]
  decide +kernel
theorem s_69_17 : terms 275 entries 69 17 = (74875074682236076638629/430657045632000000000000 : Rat) := by
  decide +kernel
theorem s_86_17 : terms 275 entries 86 17 = (10440678963635843331/111607424000000000000 : Rat) := by
  decide +kernel
theorem s_69_34 : terms 275 entries 69 34 = (25103449538991349460025842699/93876022442261664000000000000 : Rat) := by
  rw [terms_split 275 entries 69 17 17, s_69_17, s_86_17]
  decide +kernel
theorem s_103_17 : terms 275 entries 103 17 = (20152320752771195676399/191129885056000000000000 : Rat) := by
  decide +kernel
theorem s_120_18 : terms 275 entries 120 18 = (1268375177110345167807/16046053760000000000000 : Rat) := by
  decide +kernel
theorem s_103_35 : terms 275 entries 103 35 = (200919610794287709145743912927/1089091054954260160000000000000 : Rat) := by
  rw [terms_split 275 entries 103 17 18, s_103_17, s_120_18]
  decide +kernel
theorem s_69_69 : terms 275 entries 69 69 = (131254193844960671909492011319540189906388359/290453228172024312458721767757120000000000000 : Rat) := by
  rw [terms_split 275 entries 69 34 35, s_69_34, s_103_35]
  decide +kernel
theorem s_0_138 : terms 275 entries 0 138 = (7945803799163099751444312500643393996447686978477632812977942341039/2060260997766005120271300984071256610607738217342933120000000000000 : Rat) := by
  rw [terms_split 275 entries 0 69 69, s_0_69, s_69_69]
  decide +kernel
theorem s_138_17 : terms 275 entries 138 17 = (52755056685132831807/1100831072000000000000 : Rat) := by
  decide +kernel
theorem s_155_17 : terms 275 entries 155 17 = (11295332443450843466841/254233687136000000000000 : Rat) := by
  decide +kernel
theorem s_138_34 : terms 275 entries 138 34 = (4589198419469172055598246097/49692532377208006000000000000 : Rat) := by
  rw [terms_split 275 entries 138 17 17, s_138_17, s_155_17]
  decide +kernel
theorem s_172_17 : terms 275 entries 172 17 = (4416484259820381/142555600000000000 : Rat) := by
  decide +kernel
theorem s_189_18 : terms 275 entries 189 18 = (32032542071734916545587/1017378693056000000000000 : Rat) := by
  decide +kernel
theorem s_172_35 : terms 275 entries 172 35 = (2059012554254515641863194653/32962052276321344000000000000 : Rat) := by
  rw [terms_split 275 entries 172 17 18, s_172_17, s_189_18]
  decide +kernel
theorem s_138_69 : terms 275 entries 138 69 = (11526679373923836883685166800350832064263013/74453084089105510991906508430912000000000000 : Rat) := by
  rw [terms_split 275 entries 138 34 35, s_138_34, s_172_35]
  decide +kernel
theorem s_207_17 : terms 275 entries 207 17 = (86850807968261169/8281328000000000000 : Rat) := by
  decide +kernel
theorem s_224_17 : terms 275 entries 224 17 = (59964570944016230252523/4075846467968000000000000 : Rat) := by
  decide +kernel
theorem s_207_34 : terms 275 entries 207 34 = (4832822950365183840681150711/191780803857298304000000000000 : Rat) := by
  rw [terms_split 275 entries 207 17 17, s_207_17, s_224_17]
  decide +kernel
theorem s_241_17 : terms 275 entries 241 17 = (4054758748477437044387/591003844992000000000000 : Rat) := by
  decide +kernel
theorem s_258_18 : terms 275 entries 258 18 = (4120072128416185689/2454071936000000000000 : Rat) := by
  decide +kernel
theorem s_241_35 : terms 275 entries 241 35 = (9676287594865078050970756049/1133098398486688550400000000000 : Rat) := by
  rw [terms_split 275 entries 241 17 18, s_241_17, s_258_18]
  decide +kernel
theorem s_207_69 : terms 275 entries 207 69 = (4733852116816975213243348799070542889686183/140306380237083193630147360559232000000000000 : Rat) := by
  rw [terms_split 275 entries 207 34 35, s_207_34, s_241_35]
  decide +kernel
theorem s_138_138 : terms 275 entries 138 138 = (30776821075429160731055897224553387256961372465075785160613441837766090233/163222542594211978699744640320045697330649338118731245549309056000000000000 : Rat) := by
  rw [terms_split 275 entries 138 69 69, s_138_69, s_207_69]
  decide +kernel
theorem s_0_276 : terms 275 entries 0 276 = (129026763195267722798812723848089625441713973426092025900661635278948176092955804203090664789203503215346576992690322835511/31895828634817169690837304724390596197437280003745852079318243892704961670017293882381845592358556621759950430000000000000 : Rat) := by
  rw [terms_split 275 entries 0 138 138, s_0_138, s_138_138]
  decide +kernel
theorem cesaro : cesLo 275 = (129026763195267722798812723848089625441713973426092025900661635278948176092955804203090664789203503215346576992690322835511/31895828634817169690837304724390596197437280003745852079318243892704961670017293882381845592358556621759950430000000000000 : Rat) := by
  rw [ces_terms_cap 275 700 (by decide), primes_eq, entries_eq]
  exact s_0_276
end FM06.Chunk0DenseSum_275
namespace FM06.Lower.C0.Chunk0Dense.N275
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨275, (17388665/1048576 : Rat), (8694333/524288 : Rat), (57510421549491/10240000000000 : Rat), (449354320803/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (129026763195267722798812723848089625441713973426092025900661635278948176092955804203090664789203503215346576992690322835511/31895828634817169690837304724390596197437280003745852079318243892704961670017293882381845592358556621759950430000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1879836815179/160000000000 : Rat)
theorem core_eq : coreData 275 = base := by
  unfold coreData; simp only [show 275<NP by decide,ite_true,FM06.Chunk0DenseSum_275.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((762233752172+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,317703533500), (3,206543280846), (5,129560193194), (7,110657980751), (11,89491803221), (13,82755437488), (17,73020142631), (19,69345499068), (23,63487384442), (29,57083859748), (31,55372806485), (37,51098384343), (41,48782259360), (43,47747544696), (47,45877787358), (53,43474120375), (59,41444944130), (61,40832502489), (67,39167772071), (71,38172990045), (73,37706543191), (79,36411490371), (83,35625993028), (89,34546634974), (97,33262324660), (101,32675218503), (103,32398041947), (107,31857495224), (109,31600531482), (113,31104965879), (127,29548171384), (131,29147889764), (137,28580865814), (139,28401023076), (149,27546187572), (151,27384193758), (157,26921283972), (163,26478877545), (167,26200980902), (173,25794086062), (179,25411086169), (181,25288529611), (191,24694152224), (193,24582357661), (197,24361955829), (199,24253290878), (211,23632066397), (223,23059457212), (227,22879438324), (229,22790475640), (233,22618188808), (239,22362750268), (241,22281242147), (251,21882282410), (257,21652955787), (263,21431700162), (269,21214642203), (271,21144379187)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 123861 124117 762233752172 weights = [123900, 124020, 124080, 124110] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 123861≤q) (hi : q<124117) : sumDiv q (wList anchor) 0 ≤ 762233752172 ∨ Ankeny.Checker.checkGen q 275=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=762233752172) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q123900.fallback
    · exact Q124020.fallback
    · exact Q124080.fallback
    · exact Q124110.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 124117 124373 762233752172 weights = [124236, 124320] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 124117≤q) (hi : q<124373) : sumDiv q (wList anchor) 0 ≤ 762233752172 ∨ Ankeny.Checker.checkGen q 275=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=762233752172) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q124236.fallback
    · exact Q124320.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 124373 124629 762233752172 weights = [124410, 124440, 124488, 124530] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 124373≤q) (hi : q<124629) : sumDiv q (wList anchor) 0 ≤ 762233752172 ∨ Ankeny.Checker.checkGen q 275=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=762233752172) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q124410.fallback
    · exact Q124440.fallback
    · exact Q124488.fallback
    · exact Q124530.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 124629 124885 762233752172 weights = [124740] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 124629≤q) (hi : q<124885) : sumDiv q (wList anchor) 0 ≤ 762233752172 ∨ Ankeny.Checker.checkGen q 275=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=762233752172) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q124740.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 124885 125141 762233752172 weights = [124950] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 124885≤q) (hi : q<125141) : sumDiv q (wList anchor) 0 ≤ 762233752172 ∨ Ankeny.Checker.checkGen q 275=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=762233752172) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q124950.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 125141 125397 762233752172 weights = [125160, 125190, 125370] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 125141≤q) (hi : q<125397) : sumDiv q (wList anchor) 0 ≤ 762233752172 ∨ Ankeny.Checker.checkGen q 275=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=762233752172) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q125160.fallback
    · exact Q125190.fallback
    · exact Q125370.fallback
theorem candidates_eq6 : FM06.Chunk0.CRT.budgetMisses 125397 125653 762233752172 weights = [125400, 125460, 125580] := by decide +kernel
theorem familyPart6 (q : Nat) (lo : 125397≤q) (hi : q<125653) : sumDiv q (wList anchor) 0 ≤ 762233752172 ∨ Ankeny.Checker.checkGen q 275=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=762233752172) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq6] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q125400.fallback
    · exact Q125460.fallback
    · exact Q125580.fallback
theorem candidates_eq7 : FM06.Chunk0.CRT.budgetMisses 125653 125909 762233752172 weights = [125664, 125730, 125790] := by decide +kernel
theorem familyPart7 (q : Nat) (lo : 125653≤q) (hi : q<125909) : sumDiv q (wList anchor) 0 ≤ 762233752172 ∨ Ankeny.Checker.checkGen q 275=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=762233752172) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq7] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q125664.fallback
    · exact Q125730.fallback
    · exact Q125790.fallback
theorem candidates_eq8 : FM06.Chunk0.CRT.budgetMisses 125909 126165 762233752172 weights = [125970, 126000, 126060, 126126] := by decide +kernel
theorem familyPart8 (q : Nat) (lo : 125909≤q) (hi : q<126165) : sumDiv q (wList anchor) 0 ≤ 762233752172 ∨ Ankeny.Checker.checkGen q 275=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=762233752172) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq8] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q125970.fallback
    · exact Q126000.fallback
    · exact Q126060.fallback
    · exact Q126126.fallback
theorem candidates_eq9 : FM06.Chunk0.CRT.budgetMisses 126165 126421 762233752172 weights = [126210, 126420] := by decide +kernel
theorem familyPart9 (q : Nat) (lo : 126165≤q) (hi : q<126421) : sumDiv q (wList anchor) 0 ≤ 762233752172 ∨ Ankeny.Checker.checkGen q 275=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=762233752172) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq9] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q126210.fallback
    · exact Q126420.fallback
theorem candidates_eq10 : FM06.Chunk0.CRT.budgetMisses 126421 126539 762233752172 weights = [126480] := by decide +kernel
theorem familyPart10 (q : Nat) (lo : 126421≤q) (hi : q<126539) : sumDiv q (wList anchor) 0 ≤ 762233752172 ∨ Ankeny.Checker.checkGen q 275=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=762233752172) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq10] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q126480.fallback
theorem family (q : Nat) (lo : 123861≤q) (hi : q<126539) : sumDiv q (wList anchor) 0 ≤ 762233752172 ∨ Ankeny.Checker.checkGen q 275=true := by
  by_cases bound0 : q < 124117
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 124373
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 124629
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 124885
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 125141
          · exact familyPart4 q (by omega) bound4
          · by_cases bound5 : q < 125397
            · exact familyPart5 q (by omega) bound5
            · by_cases bound6 : q < 125653
              · exact familyPart6 q (by omega) bound6
              · by_cases bound7 : q < 125909
                · exact familyPart7 q (by omega) bound7
                · by_cases bound8 : q < 126165
                  · exact familyPart8 q (by omega) bound8
                  · by_cases bound9 : q < 126421
                    · exact familyPart9 q (by omega) bound9
                    · exact familyPart10 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨123861,123981,17324,17325⟩, ⟨123981,124102,17325,17327⟩, ⟨124102,124223,17327,17328⟩, ⟨124223,124344,17328,17330⟩, ⟨124344,124465,17330,17331⟩, ⟨124465,124586,17331,17333⟩, ⟨124586,124707,17333,17334⟩, ⟨124707,124828,17334,17335⟩, ⟨124828,124949,17335,17337⟩, ⟨124949,125071,17337,17338⟩, ⟨125071,125193,17338,17340⟩, ⟨125193,125315,17340,17341⟩, ⟨125315,125437,17341,17343⟩, ⟨125437,125559,17343,17344⟩, ⟨125559,125681,17344,17345⟩, ⟨125681,125803,17345,17347⟩, ⟨125803,125925,17347,17348⟩, ⟨125925,126047,17348,17350⟩, ⟨126047,126170,17350,17351⟩, ⟨126170,126293,17351,17353⟩, ⟨126293,126416,17353,17354⟩, ⟨126416,126539,17354,17356⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 123861 126539) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Dense.N275
