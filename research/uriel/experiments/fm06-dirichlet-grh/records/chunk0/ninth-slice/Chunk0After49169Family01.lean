import FamilyRows
import Chunk0After49169Lift01
namespace FM06.Chunk0After49169Sum_236
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_29 : terms 236 entries 0 29 = (159879960165506709681041/61265358336000000000000 : Rat) := by
  decide +kernel
theorem s_29_30 : terms 236 entries 29 30 = (8841308012214106464983601/14721688653311180800000000 : Rat) := by
  decide +kernel
theorem s_0_59 : terms 236 entries 0 59 = (8557835019423747733412304453646193/2665830984507813577728000000000000 : Rat) := by
  rw [terms_split 236 entries 0 29 30, s_0_29, s_29_30]
  decide +kernel
theorem s_59_29 : terms 236 entries 59 29 = (239719554751788508398293599/755240911886407680000000000 : Rat) := by
  decide +kernel
theorem s_88_30 : terms 236 entries 88 30 = (51347665874916108531387752817/286036212070558883840000000000 : Rat) := by
  decide +kernel
theorem s_59_59 : terms 236 entries 59 59 = (177681957426927881062476446980631905369417/357564634594648409110031903416320000000000 : Rat) := by
  rw [terms_split 236 entries 59 29 30, s_59_29, s_88_30]
  decide +kernel
theorem s_0_118 : terms 236 entries 0 118 = (121851317639996055153051680446369089430441588010123238426107/32869565521641210729026814124436891598422575872000000000000 : Rat) := by
  rw [terms_split 236 entries 0 59 59, s_0_59, s_59_59]
  decide +kernel
theorem s_118_29 : terms 236 entries 118 29 = (43170329904735307268947533/526374747543040000000000000 : Rat) := by
  decide +kernel
theorem s_147_30 : terms 236 entries 147 30 = (81010049217394139022642027/1227200799583632640000000000 : Rat) := by
  decide +kernel
theorem s_118_59 : terms 236 entries 118 59 = (1266158733880236515231386040225286030831/8553595220675999184677409280000000000000 : Rat) := by
  rw [terms_split 236 entries 118 29 30, s_118_29, s_147_30]
  decide +kernel
theorem s_177_30 : terms 236 entries 177 30 = (1838899784103626684629513167/56574867906995179520000000000 : Rat) := by
  decide +kernel
theorem s_207_30 : terms 236 entries 207 30 = (8173858638171354008735289/1377261915871354880000000000 : Rat) := by
  decide +kernel
theorem s_177_60 : terms 236 entries 177 60 = (2478715582374683532492246817321719569157/64484913734571148435513453895680000000000 : Rat) := by
  rw [terms_split 236 entries 177 30 30, s_177_30, s_207_30]
  decide +kernel
theorem s_118_119 : terms 236 entries 118 119 = (85118235639032787984516495135933554331968721002483854315454527869/456483257684828417237554228518874760721146382050206720000000000000 : Rat) := by
  rw [terms_split 236 entries 118 59 60, s_118_59, s_177_60]
  decide +kernel
theorem s_0_237 : terms 236 entries 0 237 = (297531402037758117955394299565805505470598941355230950255945716034011712189489301442573585629106650794895829/76415856971172671480204624432771184851512280421822019934876555933625960229241751504266062033920000000000000 : Rat) := by
  rw [terms_split 236 entries 0 118 119, s_0_118, s_118_119]
  decide +kernel
theorem cesaro : cesLo 236 = (297531402037758117955394299565805505470598941355230950255945716034011712189489301442573585629106650794895829/76415856971172671480204624432771184851512280421822019934876555933625960229241751504266062033920000000000000 : Rat) := by
  rw [ces_terms_cap 236 700 (by decide), primes_eq, entries_eq]
  exact s_0_237
end FM06.Chunk0After49169Sum_236
namespace FM06.Lower.C0.Chunk0After49169.N236
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨236, (8054265/524288 : Rat), (16108531/1048576 : Rat), (55943908922013/10240000000000 : Rat), (109278985223/20000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (297531402037758117955394299565805505470598941355230950255945716034011712189489301442573585629106650794895829/76415856971172671480204624432771184851512280421822019934876555933625960229241751504266062033920000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1741857204501/160000000000 : Rat)
theorem core_eq : coreData 236 = base := by
  unfold coreData; simp only [show 236<NP by decide,ite_true,FM06.Chunk0After49169Sum_236.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((673359903207+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,299980731799), (3,194495136283), (5,122138187176), (7,104182694371), (11,84070382186), (13,77667837423), (17,68413629081), (19,64920158710), (23,59350284490), (29,53261436139), (31,51634353500), (37,47569784388), (41,45367354670), (43,44383482418), (47,42605624599), (53,40320166148), (59,38390983655), (61,37808719907), (67,36226242312), (71,35280671756), (73,34837333653), (79,33606525521), (83,32860080320), (89,31834501023), (97,30614374968), (101,30056679836), (103,29793433601), (107,29280029373), (109,29036002150), (113,28565409190), (127,27087365174), (131,26707419005), (137,26169276388), (139,25998616441), (149,25187518565), (151,25033834526), (157,24594732175), (163,24175130970), (167,23911605093), (173,23525782015), (179,23162682942), (181,23046508488), (191,22483149811), (193,22377209018), (197,22168360555), (199,22065398318), (211,21476879740), (223,20934583639), (227,20764130354), (229,20679900685), (233,20516793474)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 52206 52462 673359903207 weights = [52206, 52260, 52290, 52338, 52360, 52374, 52416, 52440] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 52206≤q) (hi : q<52462) : sumDiv q (wList anchor) 0 ≤ 673359903207 ∨ Ankeny.Checker.checkGen q 236=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=673359903207) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q52206.fallback
    · exact Q52260.fallback
    · exact Q52290.fallback
    · exact Q52338.fallback
    · exact Q52360.fallback
    · exact Q52374.fallback
    · exact Q52416.fallback
    · exact Q52440.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 52462 52718 673359903207 weights = [52470, 52500, 52530, 52650, 52668, 52710] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 52462≤q) (hi : q<52718) : sumDiv q (wList anchor) 0 ≤ 673359903207 ∨ Ankeny.Checker.checkGen q 236=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=673359903207) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q52470.fallback
    · exact Q52500.fallback
    · exact Q52530.fallback
    · exact Q52650.fallback
    · exact Q52668.fallback
    · exact Q52710.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 52718 52974 673359903207 weights = [52734, 52800, 52836, 52890, 52920, 52962] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 52718≤q) (hi : q<52974) : sumDiv q (wList anchor) 0 ≤ 673359903207 ∨ Ankeny.Checker.checkGen q 236=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=673359903207) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q52734.fallback
    · exact Q52800.fallback
    · exact Q52836.fallback
    · exact Q52890.fallback
    · exact Q52920.fallback
    · exact Q52962.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 52974 53230 673359903207 weights = [53010, 53040, 53070, 53130, 53196] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 52974≤q) (hi : q<53230) : sumDiv q (wList anchor) 0 ≤ 673359903207 ∨ Ankeny.Checker.checkGen q 236=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=673359903207) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q53010.fallback
    · exact Q53040.fallback
    · exact Q53070.fallback
    · exact Q53130.fallback
    · exact Q53196.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 53230 53432 673359903207 weights = [53340, 53382, 53430] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 53230≤q) (hi : q<53432) : sumDiv q (wList anchor) 0 ≤ 673359903207 ∨ Ankeny.Checker.checkGen q 236=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=673359903207) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q53340.fallback
    · exact Q53382.fallback
    · exact Q53430.fallback
theorem family (q : Nat) (lo : 52206≤q) (hi : q<53432) : sumDiv q (wList anchor) 0 ≤ 673359903207 ∨ Ankeny.Checker.checkGen q 236=true := by
  by_cases bound0 : q < 52462
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 52718
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 52974
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 53230
        · exact familyPart3 q (by omega) bound3
        · exact familyPart4 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨52206,52256,16048,16049⟩, ⟨52256,52307,16049,16050⟩, ⟨52307,52358,16050,16052⟩, ⟨52358,52409,16052,16053⟩, ⟨52409,52460,16053,16055⟩, ⟨52460,52511,16055,16056⟩, ⟨52511,52562,16056,16058⟩, ⟨52562,52613,16058,16059⟩, ⟨52613,52664,16059,16060⟩, ⟨52664,52715,16060,16062⟩, ⟨52715,52766,16062,16063⟩, ⟨52766,52817,16063,16065⟩, ⟨52817,52868,16065,16066⟩, ⟨52868,52919,16066,16068⟩, ⟨52919,52970,16068,16069⟩, ⟨52970,53021,16069,16070⟩, ⟨53021,53072,16070,16072⟩, ⟨53072,53123,16072,16073⟩, ⟨53123,53174,16073,16075⟩, ⟨53174,53225,16075,16076⟩, ⟨53225,53276,16076,16078⟩, ⟨53276,53328,16078,16079⟩, ⟨53328,53380,16079,16080⟩, ⟨53380,53432,16080,16082⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 52206 53432) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After49169.N236
namespace FM06.Chunk0After49169Sum_237
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_29 : terms 237 entries 0 29 = (53528344806987649018099/20508319104000000000000 : Rat) := by
  decide +kernel
theorem s_29_30 : terms 237 entries 29 30 = (4628262032819740235469739/7700035776030080000000000 : Rat) := by
  decide +kernel
theorem s_0_59 : terms 237 entries 0 59 = (1432775894867410144949958371213501/446187813084994221696000000000000 : Rat) := by
  rw [terms_split 237 entries 0 29 30, s_0_29, s_29_30]
  decide +kernel
theorem s_59_30 : terms 237 entries 59 30 = (6003630680263523818470571/18881022797160192000000000 : Rat) := by
  decide +kernel
theorem s_89_30 : terms 237 entries 89 30 = (8621941625591668396025206931/47874704986385914880000000000 : Rat) := by
  decide +kernel
theorem s_59_60 : terms 237 entries 59 60 = (22261329314349895254702539423719278784943/44695579324331051138753987927040000000000 : Rat) := by
  rw [terms_split 237 entries 59 30 30, s_59_30, s_89_30]
  decide +kernel
theorem s_0_119 : terms 237 entries 0 119 = (30480074213051485993165976606985681886720915721187440366633/8217391380410302682256703531109222899605643968000000000000 : Rat) := by
  rw [terms_split 237 entries 0 59 60, s_0_59, s_59_60]
  decide +kernel
theorem s_119_29 : terms 237 entries 119 29 = (14527549774507424952975037/176201716338560000000000000 : Rat) := by
  decide +kernel
theorem s_148_30 : terms 237 entries 148 30 = (437762972123052415295293283/6572804282515727360000000000 : Rat) := by
  decide +kernel
theorem s_119_59 : terms 237 entries 119 59 = (213386729145932830596246081777037796517/1431639878036872744893040960000000000000 : Rat) := by
  rw [terms_split 237 entries 119 29 30, s_119_29, s_148_30]
  decide +kernel
theorem s_178_30 : terms 237 entries 178 30 = (626220986840291621275120237/18938197307850081280000000000 : Rat) := by
  decide +kernel
theorem s_208_30 : terms 237 entries 208 30 = (36990909766413832797597/5762907381029504000000000 : Rat) := by
  decide +kernel
theorem s_178_60 : terms 237 entries 178 60 = (426166405752642425206900747916281317559/10793025815743899844079582325760000000000 : Rat) := by
  rw [terms_split 237 entries 178 30 30, s_178_30, s_208_30]
  decide +kernel
theorem s_119_119 : terms 237 entries 119 119 = (14404693915962864529191802709183171797371971575748681983372244383/76402918129452213902048271298709970544429161402471040000000000000 : Rat) := by
  rw [terms_split 237 entries 119 59 60, s_119_59, s_178_60]
  decide +kernel
theorem s_0_238 : terms 237 entries 0 238 = (37231250339305657753550239296150380152662337777816924508785821287778854097422152731522841112463838039130213/9551982121396583935025578054096398106439035052727752491859569491703245028655218938033257754240000000000000 : Rat) := by
  rw [terms_split 237 entries 0 119 119, s_0_119, s_119_119]
  decide +kernel
theorem cesaro : cesLo 237 = (37231250339305657753550239296150380152662337777816924508785821287778854097422152731522841112463838039130213/9551982121396583935025578054096398106439035052727752491859569491703245028655218938033257754240000000000000 : Rat) := by
  rw [ces_terms_cap 237 700 (by decide), primes_eq, entries_eq]
  exact s_0_238
end FM06.Chunk0After49169Sum_237
namespace FM06.Lower.C0.Chunk0After49169.N237
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨237, (8071311/524288 : Rat), (16142623/1048576 : Rat), (27996214612317/5120000000000 : Rat), (874990011513/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (37231250339305657753550239296150380152662337777816924508785821287778854097422152731522841112463838039130213/9551982121396583935025578054096398106439035052727752491859569491703245028655218938033257754240000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1745539548899/160000000000 : Rat)
theorem core_eq : coreData 237 = base := by
  unfold coreData; simp only [show 237<NP by decide,ite_true,FM06.Chunk0After49169Sum_237.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((675642364811+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,300480662916), (3,194841050120), (5,122348768132), (7,104367404540), (11,84226188268), (13,77814455378), (17,68546968799), (19,65048484302), (23,59470612503), (29,53373002738), (31,51743575031), (37,47673132831), (41,45467511435), (43,44482210061), (47,42701764946), (53,40412969788), (59,38480957922), (61,37897838149), (67,36313025794), (71,35366055209), (73,34922059113), (79,33689418926), (83,32941858357), (89,31914740814), (97,30692775145), (101,30134235394), (103,29870589495), (107,29356404300), (109,29112005009), (113,28640693004), (127,27160376114), (131,26779841811), (137,26240863285), (139,26069937547), (149,25257570978), (151,25103645503), (157,24663851713), (163,24243586893), (167,23979643101), (173,23593205696), (179,23229526484), (181,23113166014), (191,22548901196), (193,22442789489), (197,22233603334), (199,22130474237), (211,21540997800), (223,20997812665), (227,20827078722), (229,20742710061), (233,20579333472)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 53432 53688 675642364811 weights = [53460, 53466, 53508, 53550, 53580, 53592] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 53432≤q) (hi : q<53688) : sumDiv q (wList anchor) 0 ≤ 675642364811 ∨ Ankeny.Checker.checkGen q 237=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=675642364811) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q53460.fallback
    · exact Q53466.fallback
    · exact Q53508.fallback
    · exact Q53550.fallback
    · exact Q53580.fallback
    · exact Q53592.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 53688 53944 675642364811 weights = [53760, 53790, 53820, 53922, 53940] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 53688≤q) (hi : q<53944) : sumDiv q (wList anchor) 0 ≤ 675642364811 ∨ Ankeny.Checker.checkGen q 237=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=675642364811) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q53760.fallback
    · exact Q53790.fallback
    · exact Q53820.fallback
    · exact Q53922.fallback
    · exact Q53940.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 53944 54200 675642364811 weights = [53970, 54054, 54060, 54120, 54150, 54180] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 53944≤q) (hi : q<54200) : sumDiv q (wList anchor) 0 ≤ 675642364811 ∨ Ankeny.Checker.checkGen q 237=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=675642364811) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q53970.fallback
    · exact Q54054.fallback
    · exact Q54060.fallback
    · exact Q54120.fallback
    · exact Q54150.fallback
    · exact Q54180.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 54200 54456 675642364811 weights = [54210, 54264, 54366, 54390, 54450] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 54200≤q) (hi : q<54456) : sumDiv q (wList anchor) 0 ≤ 675642364811 ∨ Ankeny.Checker.checkGen q 237=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=675642364811) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q54210.fallback
    · exact Q54264.fallback
    · exact Q54366.fallback
    · exact Q54390.fallback
    · exact Q54450.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 54456 54687 675642364811 weights = [54510, 54516, 54570, 54600] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 54456≤q) (hi : q<54687) : sumDiv q (wList anchor) 0 ≤ 675642364811 ∨ Ankeny.Checker.checkGen q 237=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=675642364811) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q54510.fallback
    · exact Q54516.fallback
    · exact Q54570.fallback
    · exact Q54600.fallback
theorem family (q : Nat) (lo : 53432≤q) (hi : q<54687) : sumDiv q (wList anchor) 0 ≤ 675642364811 ∨ Ankeny.Checker.checkGen q 237=true := by
  by_cases bound0 : q < 53688
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 53944
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 54200
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 54456
        · exact familyPart3 q (by omega) bound3
        · exact familyPart4 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨53432,53484,16082,16083⟩, ⟨53484,53536,16083,16085⟩, ⟨53536,53588,16085,16086⟩, ⟨53588,53640,16086,16088⟩, ⟨53640,53692,16088,16089⟩, ⟨53692,53744,16089,16090⟩, ⟨53744,53796,16090,16092⟩, ⟨53796,53848,16092,16093⟩, ⟨53848,53900,16093,16095⟩, ⟨53900,53952,16095,16096⟩, ⟨53952,54004,16096,16098⟩, ⟨54004,54056,16098,16099⟩, ⟨54056,54108,16099,16100⟩, ⟨54108,54160,16100,16102⟩, ⟨54160,54212,16102,16103⟩, ⟨54212,54264,16103,16105⟩, ⟨54264,54316,16105,16106⟩, ⟨54316,54369,16106,16108⟩, ⟨54369,54422,16108,16109⟩, ⟨54422,54475,16109,16110⟩, ⟨54475,54528,16110,16112⟩, ⟨54528,54581,16112,16113⟩, ⟨54581,54634,16113,16115⟩, ⟨54634,54687,16115,16116⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 53432 54687) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After49169.N237
namespace FM06.Chunk0After49169Sum_238
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_29 : terms 238 entries 0 29 = (1355379064507724238887/519197952000000000000 : Rat) := by
  decide +kernel
theorem s_29_30 : terms 238 entries 29 30 = (31897207835048914425786417/53023031166586880000000000 : Rat) := by
  decide +kernel
theorem s_0_59 : terms 238 entries 0 59 = (72567022848614907613337781520301/22591788004303504896000000000000 : Rat) := by
  rw [terms_split 238 entries 0 29 30, s_0_29, s_29_30]
  decide +kernel
theorem s_59_30 : terms 238 entries 59 30 = (14313755694093580904051184199/44936834257241256960000000000 : Rat) := by
  decide +kernel
theorem s_89_30 : terms 238 entries 89 30 = (10423126726436782444182946071/57692049553214418944000000000 : Rat) := by
  decide +kernel
theorem s_59_60 : terms 238 entries 59 60 = (10620504701814955718771897001828593871330361/21275095758381580342046898253271040000000000 : Rat) := by
  rw [terms_split 238 entries 59 30 30, s_59_30, s_89_30]
  decide +kernel
theorem s_0_119 : terms 238 entries 0 119 = (60994348203585185770845577860297789394198826548282148459191/16434782760820605364513407062218445799211287936000000000000 : Rat) := by
  rw [terms_split 238 entries 0 59 60, s_0_59, s_59_60]
  decide +kernel
theorem s_119_30 : terms 238 entries 119 30 = (43994968742309242448902689/530835550488320000000000000 : Rat) := by
  decide +kernel
theorem s_149_30 : terms 238 entries 149 30 = (665208522630004133704743633/9900806450878120960000000000 : Rat) := by
  decide +kernel
theorem s_119_60 : terms 238 entries 119 60 = (1294482015870957451923566941099167527373/8626083315766473754039082240000000000000 : Rat) := by
  rw [terms_split 238 entries 119 30 30, s_119_30, s_149_30]
  decide +kernel
theorem s_179_30 : terms 238 entries 179 30 = (383685227387624608604241651/11410863188021061632000000000 : Rat) := by
  decide +kernel
theorem s_209_30 : terms 238 entries 209 30 = (9581778049707285734111271/1388933627022807040000000000 : Rat) := by
  decide +kernel
theorem s_179_60 : terms 238 entries 179 60 = (376468755236717938570080308239093748793/9290199436336521384777362001920000000000 : Rat) := by
  rw [terms_split 238 entries 179 30 30, s_179_30, s_209_30]
  decide +kernel
theorem s_119_120 : terms 238 entries 119 120 = (87738091352521586365785137374264507236494937906500329485012404727/460351759868598149587025027065644885812003554779445760000000000000 : Rat) := by
  rw [terms_split 238 entries 119 60 60, s_119_60, s_179_60]
  decide +kernel
theorem s_0_239 : terms 238 entries 0 239 = (149082963037260794882330783011496097159315619104300994699396313737879518194759092473712704390743076169719227/38207928485586335740102312216385592425756140210911009967438277966812980114620875752133031016960000000000000 : Rat) := by
  rw [terms_split 238 entries 0 119 120, s_0_119, s_119_120]
  decide +kernel
theorem cesaro : cesLo 238 = (149082963037260794882330783011496097159315619104300994699396313737879518194759092473712704390743076169719227/38207928485586335740102312216385592425756140210911009967438277966812980114620875752133031016960000000000000 : Rat) := by
  rw [ces_terms_cap 238 700 (by decide), primes_eq, entries_eq]
  exact s_0_239
end FM06.Chunk0After49169Sum_238
namespace FM06.Lower.C0.Chunk0After49169.N238
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨238, (8088321/524288 : Rat), (16176643/1048576 : Rat), (14008504513863/2560000000000 : Rat), (175127967399/32000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (149082963037260794882330783011496097159315619104300994699396313737879518194759092473712704390743076169719227/38207928485586335740102312216385592425756140210911009967438277966812980114620875752133031016960000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1749221893297/160000000000 : Rat)
theorem core_eq : coreData 238 = base := by
  unfold coreData; simp only [show 238<NP by decide,ite_true,FM06.Chunk0After49169Sum_238.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((677938920257+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,300948003208), (3,195158020849), (5,122544332836), (7,104537886217), (11,84368746567), (13,77948168225), (17,68667933466), (19,65164647908), (23,59579137483), (29,53473188068), (31,51841534841), (37,47765530603), (41,45556895633), (43,44570246617), (47,42787365529), (53,40495436898), (59,38560774296), (61,37976854505), (67,36389861600), (71,35441586355), (73,34996977608), (79,33762634147), (83,33014038190), (89,31985494780), (97,30761827302), (101,30202507709), (103,29938492450), (107,29423587542), (109,29178845228), (113,28706871038), (127,27224465890), (131,26843392326), (137,26303647907), (139,26132478654), (149,25318952182), (151,25164806330), (157,24724381165), (163,24303511529), (167,24039186616), (173,23652190351), (179,23287983335), (181,23171453602), (191,22606366087), (193,22500099124), (197,22290606541), (199,22187326190), (211,21596982271), (223,21052993102), (227,20882005437), (229,20797511233), (233,20633891158)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 54687 54943 677938920257 weights = [54720, 54780, 54810, 54834, 54870] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 54687≤q) (hi : q<54943) : sumDiv q (wList anchor) 0 ≤ 677938920257 ∨ Ankeny.Checker.checkGen q 238=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=677938920257) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q54720.fallback
    · exact Q54780.fallback
    · exact Q54810.fallback
    · exact Q54834.fallback
    · exact Q54870.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 54943 55199 677938920257 weights = [54978, 54990, 55020, 55062, 55080, 55110, 55146] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 54943≤q) (hi : q<55199) : sumDiv q (wList anchor) 0 ≤ 677938920257 ∨ Ankeny.Checker.checkGen q 238=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=677938920257) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q54978.fallback
    · exact Q54990.fallback
    · exact Q55020.fallback
    · exact Q55062.fallback
    · exact Q55080.fallback
    · exact Q55110.fallback
    · exact Q55146.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 55199 55455 677938920257 weights = [55200, 55230, 55290, 55380, 55440] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 55199≤q) (hi : q<55455) : sumDiv q (wList anchor) 0 ≤ 677938920257 ∨ Ankeny.Checker.checkGen q 238=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=677938920257) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q55200.fallback
    · exact Q55230.fallback
    · exact Q55290.fallback
    · exact Q55380.fallback
    · exact Q55440.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 55455 55711 677938920257 weights = [55590, 55614, 55650, 55692] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 55455≤q) (hi : q<55711) : sumDiv q (wList anchor) 0 ≤ 677938920257 ∨ Ankeny.Checker.checkGen q 238=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=677938920257) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q55590.fallback
    · exact Q55614.fallback
    · exact Q55650.fallback
    · exact Q55692.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 55711 55967 677938920257 weights = [55770, 55860, 55890, 55902] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 55711≤q) (hi : q<55967) : sumDiv q (wList anchor) 0 ≤ 677938920257 ∨ Ankeny.Checker.checkGen q 238=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=677938920257) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q55770.fallback
    · exact Q55860.fallback
    · exact Q55890.fallback
    · exact Q55902.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 55967 55971 677938920257 weights = [] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 55967≤q) (hi : q<55971) : sumDiv q (wList anchor) 0 ≤ 677938920257 ∨ Ankeny.Checker.checkGen q 238=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=677938920257) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp at bad
theorem family (q : Nat) (lo : 54687≤q) (hi : q<55971) : sumDiv q (wList anchor) 0 ≤ 677938920257 ∨ Ankeny.Checker.checkGen q 238=true := by
  by_cases bound0 : q < 54943
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 55199
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 55455
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 55711
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 55967
          · exact familyPart4 q (by omega) bound4
          · exact familyPart5 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨54687,54740,16116,16118⟩, ⟨54740,54793,16118,16119⟩, ⟨54793,54846,16119,16120⟩, ⟨54846,54899,16120,16122⟩, ⟨54899,54952,16122,16123⟩, ⟨54952,55005,16123,16125⟩, ⟨55005,55058,16125,16126⟩, ⟨55058,55111,16126,16128⟩, ⟨55111,55164,16128,16129⟩, ⟨55164,55217,16129,16130⟩, ⟨55217,55270,16130,16132⟩, ⟨55270,55323,16132,16133⟩, ⟨55323,55377,16133,16135⟩, ⟨55377,55431,16135,16136⟩, ⟨55431,55485,16136,16138⟩, ⟨55485,55539,16138,16139⟩, ⟨55539,55593,16139,16140⟩, ⟨55593,55647,16140,16142⟩, ⟨55647,55701,16142,16143⟩, ⟨55701,55755,16143,16145⟩, ⟨55755,55809,16145,16146⟩, ⟨55809,55863,16146,16148⟩, ⟨55863,55917,16148,16149⟩, ⟨55917,55971,16149,16150⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 54687 55971) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After49169.N238
