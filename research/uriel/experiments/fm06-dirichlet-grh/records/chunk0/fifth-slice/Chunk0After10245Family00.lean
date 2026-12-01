import FamilyRows
import Chunk0After10245Lift00
namespace FM06.Chunk0After10245Sum_170
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_21 : terms 170 entries 0 21 = (710722922877955531/300984320000000000 : Rat) := by
  decide +kernel
theorem s_21_21 : terms 170 entries 21 21 = (455824462617300724149943/819055339008000000000000 : Rat) := by
  decide +kernel
theorem s_0_42 : terms 170 entries 0 42 = (4132108343628183508426768297/1416146681144832000000000000 : Rat) := by
  rw [terms_split 170 entries 0 21 21, s_0_21, s_21_21]
  decide +kernel
theorem s_42_21 : terms 170 entries 42 21 = (102405521595436787338437/349817179801600000000000 : Rat) := by
  decide +kernel
theorem s_63_22 : terms 170 entries 63 22 = (46486355004146214302191/262309291430400000000000 : Rat) := by
  decide +kernel
theorem s_42_43 : terms 170 entries 42 43 = (3369034798052029154592554243160593/7168773169057697722828800000000000 : Rat) := by
  rw [terms_split 170 entries 42 21 22, s_42_21, s_63_22]
  decide +kernel
theorem s_0_85 : terms 170 entries 0 85 = (1881630496835827954842343194854524660934769619/555411542106594575198388673396224000000000000 : Rat) := by
  rw [terms_split 170 entries 0 42 43, s_0_42, s_42_43]
  decide +kernel
theorem s_85_21 : terms 170 entries 85 21 = (12594567963177927332229/156339679539200000000000 : Rat) := by
  decide +kernel
theorem s_106_22 : terms 170 entries 106 22 = (5161500229768944256326447/80126101327360000000000000 : Rat) := by
  decide +kernel
theorem s_85_43 : terms 170 entries 85 43 = (260814125783476069610689465591857/1799013241648226412160000000000000 : Rat) := by
  rw [terms_split 170 entries 85 21 22, s_85_21, s_106_22]
  decide +kernel
theorem s_128_21 : terms 170 entries 128 21 = (101265767133426475833/4342657126400000000000 : Rat) := by
  decide +kernel
theorem s_149_22 : terms 170 entries 149 22 = (346278531302914302510877623/28288018431080345600000000000 : Rat) := by
  decide +kernel
theorem s_128_43 : terms 170 entries 128 43 = (250940763947023478645130033968229/7056822428278125578516480000000000 : Rat) := by
  rw [terms_split 170 entries 128 21 22, s_128_21, s_149_22]
  decide +kernel
theorem s_85_86 : terms 170 entries 85 86 = (26332315368228437168512638957666366025892052475947759/145856123534381197499366738592409722033920000000000000 : Rat) := by
  rw [terms_split 170 entries 85 43 43, s_85_43, s_128_43]
  decide +kernel
theorem s_0_171 : terms 170 entries 0 171 = (5109456343298404397720966922348047657767888896320965603273050015103746227204239171/1431882326391413716896933130572308148674028514889511051375975669742080000000000000 : Rat) := by
  rw [terms_split 170 entries 0 85 86, s_0_85, s_85_86]
  decide +kernel
theorem cesaro : cesLo 170 = (5109456343298404397720966922348047657767888896320965603273050015103746227204239171/1431882326391413716896933130572308148674028514889511051375975669742080000000000000 : Rat) := by
  rw [ces_terms_cap 170 700 (by decide), primes_eq, entries_eq]
  exact s_0_171
end FM06.Chunk0After10245Sum_170
namespace FM06.Lower.C0.Chunk0After10245.N170
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨170, (6835879/524288 : Rat), (13671759/1048576 : Rat), (52589076569361/10240000000000 : Rat), (205453156559/40000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (5109456343298404397720966922348047657767888896320965603273050015103746227204239171/1431882326391413716896933130572308148674028514889511051375975669742080000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (739826311257/80000000000 : Rat)
theorem core_eq : coreData 170 = base := by
  unfold coreData; simp only [show 170<NP by decide,ite_true,FM06.Chunk0After10245Sum_170.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((515885752337+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,265437699276), (3,170825805268), (5,107634709903), (7,91502362908), (11,73425768307), (13,67669978709), (17,59350018027), (19,56209185629), (23,51201546432), (29,45728294155), (31,44265902349), (37,40613654447), (41,38635189965), (43,37751581035), (47,36155195885), (53,34103678238), (59,32372792217), (61,31850499758), (67,30431573299), (71,29584041286), (73,29186773656), (79,28084210032), (83,27415822422), (89,26497870643), (97,25406417874), (101,24907782536), (103,24672486803), (107,24213675435), (109,23995658907), (113,23575324749), (127,22256089125), (131,21917223576), (137,21437461864), (139,21285364900), (149,20562844290), (151,20426012591), (157,20035175748), (163,19661884291), (167,19427524933)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 10245 10375 515885752337 weights = [10248, 10260, 10290, 10296, 10302, 10320, 10332, 10350, 10362, 10374] := by decide +kernel
theorem family (q : Nat) (lo : 10245≤q) (hi : q<10375) :
    sumDiv q (wList anchor) 0 ≤ 515885752337 ∨ Ankeny.Checker.checkGen q 170=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=515885752337) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q10248.fallback
    · exact Q10260.fallback
    · exact Q10290.fallback
    · exact Q10296.fallback
    · exact Q10302.fallback
    · exact Q10320.fallback
    · exact Q10332.fallback
    · exact Q10350.fallback
    · exact Q10362.fallback
    · exact Q10374.fallback
def rowData : List FM06.LowerRows.Row := [⟨10245,10255,13642,13643⟩, ⟨10255,10265,13643,13645⟩, ⟨10265,10275,13645,13646⟩, ⟨10275,10285,13646,13648⟩, ⟨10285,10295,13648,13649⟩, ⟨10295,10305,13649,13651⟩, ⟨10305,10315,13651,13652⟩, ⟨10315,10325,13652,13653⟩, ⟨10325,10335,13653,13655⟩, ⟨10335,10345,13655,13656⟩, ⟨10345,10355,13656,13658⟩, ⟨10355,10365,13658,13659⟩, ⟨10365,10375,13659,13661⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 10245 10375) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After10245.N170
namespace FM06.Chunk0After10245Sum_171
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_21 : terms 171 entries 0 21 = (888652963042386767/376230400000000000 : Rat) := by
  decide +kernel
theorem s_21_22 : terms 171 entries 21 22 = (42508457274580592226463/76284565888000000000000 : Rat) := by
  decide +kernel
theorem s_0_43 : terms 171 entries 0 43 = (344504438300048307194037291/118012223428736000000000000 : Rat) := by
  rw [terms_split 171 entries 0 21 22, s_0_21, s_21_22]
  decide +kernel
theorem s_43_21 : terms 171 entries 43 21 = (17211789618123577467461/58645821319680000000000 : Rat) := by
  decide +kernel
theorem s_64_22 : terms 171 entries 64 22 = (2839173468346643533163/15948404918968320000000 : Rat) := by
  decide +kernel
theorem s_43_43 : terms 171 entries 43 43 = (377780847493629490383917802915157/801215824777036804316160000000000 : Rat) := by
  rw [terms_split 171 entries 43 21 22, s_43_21, s_64_22]
  decide +kernel
theorem s_0_86 : terms 171 entries 0 86 = (235406753299340956463867896378960542743016143/69426442763324321899798584174528000000000000 : Rat) := by
  rw [terms_split 171 entries 0 43 43, s_0_43, s_43_43]
  decide +kernel
theorem s_86_21 : terms 171 entries 86 21 = (85118112317726757373/1048395498086400000000 : Rat) := by
  decide +kernel
theorem s_107_22 : terms 171 entries 107 22 = (2235507238989682112074789/33582263056320000000000000 : Rat) := by
  decide +kernel
theorem s_86_43 : terms 171 entries 86 43 = (297089419088520663958030361135699/2010661858312723637120000000000000 : Rat) := by
  rw [terms_split 171 entries 86 21 22, s_86_21, s_107_22]
  decide +kernel
theorem s_129_21 : terms 171 entries 129 21 = (242338336758581247237/9039751709440000000000 : Rat) := by
  decide +kernel
theorem s_150_22 : terms 171 entries 150 22 = (883118655342297511717/99463152053616000000000 : Rat) := by
  decide +kernel
theorem s_129_43 : terms 171 entries 129 43 = (105549040170092283821750698537393/2957638811851861455701760000000000 : Rat) := by
  rw [terms_split 171 entries 129 21 22, s_129_21, s_150_22]
  decide +kernel
theorem s_86_86 : terms 171 entries 86 86 = (44856357966211104131295960991960574325370748030241007/244523501219403772278350120581392769292160000000000000 : Rat) := by
  rw [terms_split 171 entries 86 43 43, s_86_43, s_129_43]
  decide +kernel
theorem s_0_172 : terms 171 entries 0 172 = (1279451351559539970670715375473214986726245823027979188155381327224411334932218999/357970581597853429224233282643077037168507128722377762843993917435520000000000000 : Rat) := by
  rw [terms_split 171 entries 0 86 86, s_0_86, s_86_86]
  decide +kernel
theorem cesaro : cesLo 171 = (1279451351559539970670715375473214986726245823027979188155381327224411334932218999/357970581597853429224233282643077037168507128722377762843993917435520000000000000 : Rat) := by
  rw [ces_terms_cap 171 700 (by decide), primes_eq, entries_eq]
  exact s_0_172
end FM06.Chunk0After10245Sum_171
namespace FM06.Lower.C0.Chunk0After10245.N171
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨171, (6855955/524288 : Rat), (13711911/1048576 : Rat), (10528905668757/2048000000000 : Rat), (205669765053/40000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1279451351559539970670715375473214986726245823027979188155381327224411334932218999/357970581597853429224233282643077037168507128722377762843993917435520000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (741992396197/80000000000 : Rat)
theorem core_eq : coreData 171 = base := by
  unfold coreData; simp only [show 171<NP by decide,ite_true,FM06.Chunk0After10245Sum_171.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((518362323731+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,265996408239), (3,171206774279), (5,107868943874), (7,91706800958), (11,73596924852), (13,67830558057), (17,59495314469), (19,56348711959), (23,51331870888), (29,45848540128), (31,44383451256), (37,40724449623), (41,38742315598), (43,37857063713), (47,36257704440), (53,34202351852), (59,32468214475), (61,31944938476), (67,30523329580), (71,29674189282), (73,29276165824), (79,28171497942), (83,27501829366), (89,26582111126), (97,25488546085), (101,24988941062), (103,24753186457), (107,24293478588), (109,24075034939), (113,23653875399), (127,22332031158), (131,21992490685), (137,21511769753), (139,21359367791), (149,20635391533), (151,20498282847), (157,20106652736), (163,19732600022), (167,19497761242)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 10375 10631 518362323731 weights = [10380, 10410, 10416, 10428, 10440, 10452, 10458, 10470, 10488, 10494, 10500, 10506, 10530, 10542, 10560, 10584, 10590, 10602, 10608, 10620, 10626] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 10375≤q) (hi : q<10631) : sumDiv q (wList anchor) 0 ≤ 518362323731 ∨ Ankeny.Checker.checkGen q 171=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=518362323731) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q10380.fallback
    · exact Q10410.fallback
    · exact Q10416.fallback
    · exact Q10428.fallback
    · exact Q10440.fallback
    · exact Q10452.fallback
    · exact Q10458.fallback
    · exact Q10470.fallback
    · exact Q10488.fallback
    · exact Q10494.fallback
    · exact Q10500.fallback
    · exact Q10506.fallback
    · exact Q10530.fallback
    · exact Q10542.fallback
    · exact Q10560.fallback
    · exact Q10584.fallback
    · exact Q10590.fallback
    · exact Q10602.fallback
    · exact Q10608.fallback
    · exact Q10620.fallback
    · exact Q10626.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 10631 10665 518362323731 weights = [10640, 10650] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 10631≤q) (hi : q<10665) : sumDiv q (wList anchor) 0 ≤ 518362323731 ∨ Ankeny.Checker.checkGen q 171=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=518362323731) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q10640.fallback
    · exact Q10650.fallback
theorem family (q : Nat) (lo : 10375≤q) (hi : q<10665) : sumDiv q (wList anchor) 0 ≤ 518362323731 ∨ Ankeny.Checker.checkGen q 171=true := by
  by_cases bound0 : q < 10631
  · exact familyPart0 q (by omega) bound0
  · exact familyPart1 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨10375,10385,13661,13662⟩, ⟨10385,10395,13662,13663⟩, ⟨10395,10405,13663,13665⟩, ⟨10405,10415,13665,13666⟩, ⟨10415,10425,13666,13668⟩, ⟨10425,10435,13668,13669⟩, ⟨10435,10445,13669,13670⟩, ⟨10445,10455,13670,13672⟩, ⟨10455,10465,13672,13673⟩, ⟨10465,10475,13673,13675⟩, ⟨10475,10485,13675,13676⟩, ⟨10485,10495,13676,13677⟩, ⟨10495,10505,13677,13679⟩, ⟨10505,10515,13679,13680⟩, ⟨10515,10525,13680,13682⟩, ⟨10525,10535,13682,13683⟩, ⟨10535,10545,13683,13685⟩, ⟨10545,10555,13685,13686⟩, ⟨10555,10565,13686,13687⟩, ⟨10565,10575,13687,13689⟩, ⟨10575,10585,13689,13690⟩, ⟨10585,10595,13690,13692⟩, ⟨10595,10605,13692,13693⟩, ⟨10605,10615,13693,13694⟩, ⟨10615,10625,13694,13696⟩, ⟨10625,10635,13696,13697⟩, ⟨10635,10645,13697,13698⟩, ⟨10645,10655,13698,13700⟩, ⟨10655,10665,13700,13701⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 10375 10665) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After10245.N171
namespace FM06.Chunk0After10245Sum_172
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_21 : terms 172 entries 0 21 = (305781384497861447953/129423257600000000000 : Rat) := by
  decide +kernel
theorem s_21_22 : terms 172 entries 21 22 = (2311791072568200339708289/4143456420864000000000000 : Rat) := by
  decide +kernel
theorem s_0_43 : terms 172 entries 0 43 = (355693898183303528145889215887/121788614578455552000000000000 : Rat) := by
  rw [terms_split 172 entries 0 21 22, s_0_21, s_21_22]
  decide +kernel
theorem s_43_21 : terms 172 entries 43 21 = (484353273590912289633/1646198493184000000000 : Rat) := by
  decide +kernel
theorem s_64_22 : terms 172 entries 64 22 = (1613534081749002688533881/9023439625205760000000000 : Rat) := by
  decide +kernel
theorem s_43_43 : terms 172 entries 43 43 = (79791173414727945867859679286331/168677015742534064066560000000000 : Rat) := by
  rw [terms_split 172 entries 43 21 22, s_43_21, s_64_22]
  decide +kernel
theorem s_0_86 : terms 172 entries 0 86 = (3769717355405884936766793271715893634720713163/1110823084213189150396777346792448000000000000 : Rat) := by
  rw [terms_split 172 entries 0 43 43, s_0_43, s_43_43]
  decide +kernel
theorem s_86_21 : terms 172 entries 86 21 = (12940865732140099879671/158178969886720000000000 : Rat) := by
  decide +kernel
theorem s_107_22 : terms 172 entries 107 22 = (27308678650660716919144701/405343806714880000000000000 : Rat) := by
  decide +kernel
theorem s_86_43 : terms 172 entries 86 43 = (678849929879177757740346214283253/4550445258286690336640000000000000 : Rat) := by
  rw [terms_split 172 entries 86 21 22, s_86_21, s_107_22]
  decide +kernel
theorem s_129_22 : terms 172 entries 129 22 = (17989611000676038313779/654668334325760000000000 : Rat) := by
  decide +kernel
theorem s_151_22 : terms 172 entries 151 22 = (1725326715299980020903/178684680180531200000000 : Rat) := by
  decide +kernel
theorem s_129_44 : terms 172 entries 129 44 = (1325678910858501102461108365162311/35699219343054047044259840000000000 : Rat) := by
  rw [terms_split 172 entries 129 22 22, s_129_22, s_151_22]
  decide +kernel
theorem s_86_87 : terms 172 entries 86 87 = (137476570956124438945212571163431615822764225801707247/737860389644516646173267030526308005583360000000000000 : Rat) := by
  rw [terms_split 172 entries 86 43 44, s_86_43, s_129_44]
  decide +kernel
theorem s_0_173 : terms 172 entries 0 173 = (10252114774101417817034584381955697674662362482880364846978408756690207529797150367/2863764652782827433793866261144616297348057029779022102751951339484160000000000000 : Rat) := by
  rw [terms_split 172 entries 0 86 87, s_0_86, s_86_87]
  decide +kernel
theorem cesaro : cesLo 172 = (10252114774101417817034584381955697674662362482880364846978408756690207529797150367/2863764652782827433793866261144616297348057029779022102751951339484160000000000000 : Rat) := by
  rw [ces_terms_cap 172 700 (by decide), primes_eq, entries_eq]
  exact s_0_173
end FM06.Chunk0After10245Sum_172
namespace FM06.Lower.C0.Chunk0After10245.N172
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨172, (13751945/1048576 : Rat), (6875973/524288 : Rat), (13176727897503/2560000000000 : Rat), (164730759687/32000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (10252114774101417817034584381955697674662362482880364846978408756690207529797150367/2863764652782827433793866261144616297348057029779022102751951339484160000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1488208658027/160000000000 : Rat)
theorem core_eq : coreData 172 = base := by
  unfold coreData; simp only [show 172<NP by decide,ite_true,FM06.Chunk0After10245Sum_172.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((520864602500+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,266585061010), (3,171614627407), (5,108116998309), (7,91924363201), (11,73780323928), (13,68003067778), (17,59652054227), (19,56499484372), (23,51473107123), (29,45979302225), (31,44511403520), (37,40845353714), (41,38859380785), (43,37972408323), (47,36369930472), (53,34310548310), (59,32572988037), (61,32048674575), (67,30624234675), (71,29773394015), (73,29374570919), (79,28267674178), (83,27596647153), (89,26675053452), (97,25579242267), (101,25078604537), (103,24842361601), (107,24381697559), (109,24162798505), (113,23740758163), (127,22416125098), (131,22075861932), (137,21594113318), (139,21441384576), (149,20715846158), (151,20578439849), (157,20185957625), (163,19811085986), (167,19575731712)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 10665 10921 520864602500 weights = [10668, 10680, 10686, 10710, 10716, 10740, 10752, 10758, 10764, 10770, 10780, 10788, 10794, 10800, 10812, 10824, 10830, 10836, 10842, 10860, 10878, 10890, 10914, 10920] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 10665≤q) (hi : q<10921) : sumDiv q (wList anchor) 0 ≤ 520864602500 ∨ Ankeny.Checker.checkGen q 172=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=520864602500) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q10668.fallback
    · exact Q10680.fallback
    · exact Q10686.fallback
    · exact Q10710.fallback
    · exact Q10716.fallback
    · exact Q10740.fallback
    · exact Q10752.fallback
    · exact Q10758.fallback
    · exact Q10764.fallback
    · exact Q10770.fallback
    · exact Q10780.fallback
    · exact Q10788.fallback
    · exact Q10794.fallback
    · exact Q10800.fallback
    · exact Q10812.fallback
    · exact Q10824.fallback
    · exact Q10830.fallback
    · exact Q10836.fallback
    · exact Q10842.fallback
    · exact Q10860.fallback
    · exact Q10878.fallback
    · exact Q10890.fallback
    · exact Q10914.fallback
    · exact Q10920.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 10921 10945 520864602500 weights = [] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 10921≤q) (hi : q<10945) : sumDiv q (wList anchor) 0 ≤ 520864602500 ∨ Ankeny.Checker.checkGen q 172=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=520864602500) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp at bad
theorem family (q : Nat) (lo : 10665≤q) (hi : q<10945) : sumDiv q (wList anchor) 0 ≤ 520864602500 ∨ Ankeny.Checker.checkGen q 172=true := by
  by_cases bound0 : q < 10921
  · exact familyPart0 q (by omega) bound0
  · exact familyPart1 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨10665,10675,13701,13703⟩, ⟨10675,10685,13703,13704⟩, ⟨10685,10695,13704,13705⟩, ⟨10695,10705,13705,13707⟩, ⟨10705,10715,13707,13708⟩, ⟨10715,10725,13708,13710⟩, ⟨10725,10735,13710,13711⟩, ⟨10735,10745,13711,13712⟩, ⟨10745,10755,13712,13714⟩, ⟨10755,10765,13714,13715⟩, ⟨10765,10775,13715,13716⟩, ⟨10775,10785,13716,13718⟩, ⟨10785,10795,13718,13719⟩, ⟨10795,10805,13719,13720⟩, ⟨10805,10815,13720,13722⟩, ⟨10815,10825,13722,13723⟩, ⟨10825,10835,13723,13725⟩, ⟨10835,10845,13725,13726⟩, ⟨10845,10855,13726,13727⟩, ⟨10855,10865,13727,13729⟩, ⟨10865,10875,13729,13730⟩, ⟨10875,10885,13730,13731⟩, ⟨10885,10895,13731,13733⟩, ⟨10895,10905,13733,13734⟩, ⟨10905,10915,13734,13735⟩, ⟨10915,10925,13735,13737⟩, ⟨10925,10935,13737,13738⟩, ⟨10935,10945,13738,13740⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 10665 10945) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After10245.N172
