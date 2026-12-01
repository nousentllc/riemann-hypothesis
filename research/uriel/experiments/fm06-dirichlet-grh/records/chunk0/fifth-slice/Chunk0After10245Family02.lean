import FamilyRows
import Chunk0After10245Lift02
namespace FM06.Chunk0After10245Sum_176
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_22 : terms 176 entries 0 22 = (313229669047322142509/132433100800000000000 : Rat) := by
  decide +kernel
theorem s_22_22 : terms 176 entries 22 22 = (114266159417027638500183491/182312082518016000000000000 : Rat) := by
  decide +kernel
theorem s_0_44 : terms 176 entries 0 44 = (1457543240705512474428083068223/487154458313822208000000000000 : Rat) := by
  rw [terms_split 176 entries 0 22 22, s_0_22, s_22_22]
  decide +kernel
theorem s_44_22 : terms 176 entries 44 22 = (2003633604413579257179/8422410895360000000000 : Rat) := by
  decide +kernel
theorem s_66_22 : terms 176 entries 66 22 = (1615893473962550043257263/9233287058350080000000000 : Rat) := by
  decide +kernel
theorem s_44_44 : terms 176 entries 44 44 = (2850660780375579460577097950141/6903989481554882622259200000000 : Rat) := by
  rw [terms_split 176 entries 44 22 22, s_44_22, s_66_22]
  decide +kernel
theorem s_0_88 : terms 176 entries 0 88 = (166416354385268404519717988926081086520061162797/48876215705380322617458203258867712000000000000 : Rat) := by
  rw [terms_split 176 entries 0 44 44, s_0_44, s_44_44]
  decide +kernel
theorem s_88_22 : terms 176 entries 88 22 = (111126573169780910808905283/943872306217533440000000000 : Rat) := by
  decide +kernel
theorem s_110_22 : terms 176 entries 110 22 = (4924077553138702106259/105880529920000000000000 : Rat) := by
  decide +kernel
theorem s_88_44 : terms 176 entries 88 44 = (36429867035433844084228363034204841/221807750264393091758080000000000000 : Rat) := by
  rw [terms_split 176 entries 88 22 22, s_88_22, s_110_22]
  decide +kernel
theorem s_132_22 : terms 176 entries 132 22 = (19528883692220629447629/772166947143680000000000 : Rat) := by
  decide +kernel
theorem s_154_23 : terms 176 entries 154 23 = (2753994992689685805453/325419119534080000000000 : Rat) := by
  decide +kernel
theorem s_132_45 : terms 176 entries 132 45 = (18824609469460375084671547879881/557701278570700539658240000000000 : Rat) := by
  rw [terms_split 176 entries 132 22 23, s_132_22, s_154_23]
  decide +kernel
theorem s_88_89 : terms 176 entries 88 89 = (27179984574583703743655711164613983196302041013067607/137276351561770538822933401028150326620160000000000000 : Rat) := by
  rw [terms_split 176 entries 88 44 45, s_88_44, s_132_45]
  decide +kernel
theorem s_0_177 : terms 176 entries 0 177 = (20635418452896705234893903210011756082867690874352826265508063666706979041183746609/5727529305565654867587732522289232594696114059558044205503902678968320000000000000 : Rat) := by
  rw [terms_split 176 entries 0 88 89, s_0_88, s_88_89]
  decide +kernel
theorem cesaro : cesLo 176 = (20635418452896705234893903210011756082867690874352826265508063666706979041183746609/5727529305565654867587732522289232594696114059558044205503902678968320000000000000 : Rat) := by
  rw [ces_terms_cap 176 700 (by decide), primes_eq, entries_eq]
  exact s_0_177
end FM06.Chunk0After10245Sum_176
namespace FM06.Lower.C0.Chunk0After10245.N176
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨176, (3477733/262144 : Rat), (13910933/1048576 : Rat), (26471290815657/5120000000000 : Rat), (827336142833/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (20635418452896705234893903210011756082867690874352826265508063666706979041183746609/5727529305565654867587732522289232594696114059558044205503902678968320000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (15054290333/1600000000 : Rat)
theorem core_eq : coreData 176 = base := by
  unfold coreData; simp only [show 176<NP by decide,ite_true,FM06.Chunk0After10245Sum_176.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((530642314945+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,268874019511), (3,173191006368), (5,109079671511), (7,92767160480), (11,74488990056), (13,68669034373), (17,60256244236), (19,57080320655), (23,52016655994), (29,46481945700), (31,45003085081), (37,41309558611), (41,39308635696), (43,38414965715), (47,36800355028), (53,34725309685), (59,32974455226), (61,32446115719), (67,31010692121), (71,30153259365), (73,29751337055), (79,28635806095), (83,27959519350), (89,27030667661), (97,25926169746), (101,25421540688), (103,25183409798), (107,24719052525), (109,24498394222), (113,24072952558), (127,22737558344), (131,22394508408), (137,21908797887), (139,21754809368), (149,21023252781), (151,20884700486), (157,20488936825), (163,20110913492), (167,19873574900), (173,19526226399)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 11870 12126 530642314945 weights = [11880, 11886, 11900, 11910, 11928, 11934, 11940, 11970, 12000, 12006, 12012, 12030, 12036, 12054, 12060, 12078, 12084, 12090, 12096, 12120] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 11870≤q) (hi : q<12126) : sumDiv q (wList anchor) 0 ≤ 530642314945 ∨ Ankeny.Checker.checkGen q 176=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=530642314945) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q11880.fallback
    · exact Q11886.fallback
    · exact Q11900.fallback
    · exact Q11910.fallback
    · exact Q11928.fallback
    · exact Q11934.fallback
    · exact Q11940.fallback
    · exact Q11970.fallback
    · exact Q12000.fallback
    · exact Q12006.fallback
    · exact Q12012.fallback
    · exact Q12030.fallback
    · exact Q12036.fallback
    · exact Q12054.fallback
    · exact Q12060.fallback
    · exact Q12078.fallback
    · exact Q12084.fallback
    · exact Q12090.fallback
    · exact Q12096.fallback
    · exact Q12120.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 12126 12189 530642314945 weights = [12138, 12144, 12150, 12180] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 12126≤q) (hi : q<12189) : sumDiv q (wList anchor) 0 ≤ 530642314945 ∨ Ankeny.Checker.checkGen q 176=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=530642314945) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q12138.fallback
    · exact Q12144.fallback
    · exact Q12150.fallback
    · exact Q12180.fallback
theorem family (q : Nat) (lo : 11870≤q) (hi : q<12189) : sumDiv q (wList anchor) 0 ≤ 530642314945 ∨ Ankeny.Checker.checkGen q 176=true := by
  by_cases bound0 : q < 12126
  · exact familyPart0 q (by omega) bound0
  · exact familyPart1 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨11870,11881,13859,13861⟩, ⟨11881,11892,13861,13862⟩, ⟨11892,11903,13862,13863⟩, ⟨11903,11914,13863,13865⟩, ⟨11914,11925,13865,13866⟩, ⟨11925,11936,13866,13868⟩, ⟨11936,11947,13868,13869⟩, ⟨11947,11958,13869,13870⟩, ⟨11958,11969,13870,13872⟩, ⟨11969,11980,13872,13873⟩, ⟨11980,11991,13873,13874⟩, ⟨11991,12002,13874,13876⟩, ⟨12002,12013,13876,13877⟩, ⟨12013,12024,13877,13878⟩, ⟨12024,12035,13878,13880⟩, ⟨12035,12046,13880,13881⟩, ⟨12046,12057,13881,13882⟩, ⟨12057,12068,13882,13884⟩, ⟨12068,12079,13884,13885⟩, ⟨12079,12090,13885,13887⟩, ⟨12090,12101,13887,13888⟩, ⟨12101,12112,13888,13889⟩, ⟨12112,12123,13889,13891⟩, ⟨12123,12134,13891,13892⟩, ⟨12134,12145,13892,13893⟩, ⟨12145,12156,13893,13895⟩, ⟨12156,12167,13895,13896⟩, ⟨12167,12178,13896,13897⟩, ⟨12178,12189,13897,13899⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 11870 12189) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After10245.N176
namespace FM06.Chunk0After10245Sum_177
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_22 : terms 177 entries 0 22 = (26257645015390609679/11098796800000000000 : Rat) := by
  decide +kernel
theorem s_22_22 : terms 177 entries 22 22 = (9588261372295586963940311/15278995551936000000000000 : Rat) := by
  decide +kernel
theorem s_0_44 : terms 177 entries 0 44 = (1344302452412249673719614904413/449095516258054848000000000000 : Rat) := by
  rw [terms_split 177 entries 0 22 22, s_0_22, s_22_22]
  decide +kernel
theorem s_44_22 : terms 177 entries 44 22 = (142661563316938539/598182592000000000 : Rat) := by
  decide +kernel
theorem s_66_23 : terms 177 entries 66 23 = (1087882863707457428104427/6190499277757440000000000 : Rat) := by
  decide +kernel
theorem s_44_45 : terms 177 entries 44 45 = (406223224545064866558495238219/980680324084500372480000000000 : Rat) := by
  rw [terms_split 177 entries 44 22 23, s_44_22, s_66_23]
  decide +kernel
theorem s_0_89 : terms 177 entries 0 89 = (473152489861503510111312029623320625923245161/138852885526648643799597168349056000000000000 : Rat) := by
  rw [terms_split 177 entries 0 44 45, s_0_44, s_44_45]
  decide +kernel
theorem s_89_22 : terms 177 entries 89 22 = (37533761893635925277766713/316411739016104960000000000 : Rat) := by
  decide +kernel
theorem s_111_22 : terms 177 entries 111 22 = (9198745137749793439083/195217227040000000000000 : Rat) := by
  decide +kernel
theorem s_89_44 : terms 177 entries 89 44 = (135564457932422892842888731257378359/817916079099949525857920000000000000 : Rat) := by
  rw [terms_split 177 entries 89 22 22, s_89_22, s_111_22]
  decide +kernel
theorem s_133_22 : terms 177 entries 133 22 = (3355878860879063349069/129425709890560000000000 : Rat) := by
  decide +kernel
theorem s_155_23 : terms 177 entries 155 23 = (2007407192250904850633/218178727869440000000000 : Rat) := by
  decide +kernel
theorem s_133_45 : terms 177 entries 133 45 = (1641935053043943118661620830499/46739169652942232727040000000000 : Rat) := by
  rw [terms_split 177 entries 133 22 23, s_133_22, s_155_23]
  decide +kernel
theorem s_89_89 : terms 177 entries 89 89 = (50841732514136212984876487363391791294358743863866209/253103273192014430954783458145652164705920000000000000 : Rat) := by
  rw [terms_split 177 entries 89 44 45, s_89_44, s_133_45]
  decide +kernel
theorem s_0_178 : terms 177 entries 0 178 = (5473392525757089271821131715202703807701210120379305981972401223728833447478509/1516824498295989106882344417979139988002148850518549842559296260320000000000000 : Rat) := by
  rw [terms_split 177 entries 0 89 89, s_0_89, s_89_89]
  decide +kernel
theorem cesaro : cesLo 177 = (5473392525757089271821131715202703807701210120379305981972401223728833447478509/1516824498295989106882344417979139988002148850518549842559296260320000000000000 : Rat) := by
  rw [ces_terms_cap 177 700 (by decide), primes_eq, entries_eq]
  exact s_0_178
end FM06.Chunk0After10245Sum_177
namespace FM06.Lower.C0.Chunk0After10245.N177
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨177, (3487599/262144 : Rat), (13950397/1048576 : Rat), (26499016702869/5120000000000 : Rat), (828202576809/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (5473392525757089271821131715202703807701210120379305981972401223728833447478509/1516824498295989106882344417979139988002148850518549842559296260320000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1509652898933/160000000000 : Rat)
theorem core_eq : coreData 177 = base := by
  unfold coreData; simp only [show 177<NP by decide,ite_true,FM06.Chunk0After10245Sum_177.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((533111412004+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,269429780423), (3,173571259736), (5,109312917311), (7,92970957832), (11,74659882096), (13,68829465108), (17,60401555381), (19,57219921818), (23,52147148907), (29,46602459287), (31,45120927347), (37,41420710229), (41,39416150972), (43,38520852693), (47,36903293966), (53,34824446354), (59,33070367490), (61,32541052362), (67,31102967755), (71,30243939217), (73,29841266892), (79,28723647558), (83,28046089330), (89,27115484009), (97,26008888758), (101,25503296691), (103,25264710131), (107,24799462368), (109,24578379825), (113,24152118258), (127,22814132165), (131,22470411504), (137,21983747666), (139,21829456024), (149,21096452445), (151,20957624769), (157,20561072466), (163,20182292178), (167,19944476900), (173,19596427623)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 12189 12445 533111412004 weights = [12210, 12222, 12240, 12264, 12270, 12276, 12300, 12306, 12320, 12324, 12330, 12342, 12348, 12360, 12390, 12402, 12408, 12420, 12432, 12444] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 12189≤q) (hi : q<12445) : sumDiv q (wList anchor) 0 ≤ 533111412004 ∨ Ankeny.Checker.checkGen q 177=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=533111412004) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q12210.fallback
    · exact Q12222.fallback
    · exact Q12240.fallback
    · exact Q12264.fallback
    · exact Q12270.fallback
    · exact Q12276.fallback
    · exact Q12300.fallback
    · exact Q12306.fallback
    · exact Q12320.fallback
    · exact Q12324.fallback
    · exact Q12330.fallback
    · exact Q12342.fallback
    · exact Q12348.fallback
    · exact Q12360.fallback
    · exact Q12390.fallback
    · exact Q12402.fallback
    · exact Q12408.fallback
    · exact Q12420.fallback
    · exact Q12432.fallback
    · exact Q12444.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 12445 12516 533111412004 weights = [12450, 12474, 12480, 12510] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 12445≤q) (hi : q<12516) : sumDiv q (wList anchor) 0 ≤ 533111412004 ∨ Ankeny.Checker.checkGen q 177=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=533111412004) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q12450.fallback
    · exact Q12474.fallback
    · exact Q12480.fallback
    · exact Q12510.fallback
theorem family (q : Nat) (lo : 12189≤q) (hi : q<12516) : sumDiv q (wList anchor) 0 ≤ 533111412004 ∨ Ankeny.Checker.checkGen q 177=true := by
  by_cases bound0 : q < 12445
  · exact familyPart0 q (by omega) bound0
  · exact familyPart1 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨12189,12200,13899,13900⟩, ⟨12200,12211,13900,13901⟩, ⟨12211,12222,13901,13903⟩, ⟨12222,12233,13903,13904⟩, ⟨12233,12244,13904,13905⟩, ⟨12244,12255,13905,13907⟩, ⟨12255,12266,13907,13908⟩, ⟨12266,12277,13908,13909⟩, ⟨12277,12288,13909,13911⟩, ⟨12288,12300,13911,13912⟩, ⟨12300,12312,13912,13913⟩, ⟨12312,12324,13913,13915⟩, ⟨12324,12336,13915,13916⟩, ⟨12336,12348,13916,13918⟩, ⟨12348,12360,13918,13919⟩, ⟨12360,12372,13919,13921⟩, ⟨12372,12384,13921,13922⟩, ⟨12384,12396,13922,13923⟩, ⟨12396,12408,13923,13925⟩, ⟨12408,12420,13925,13926⟩, ⟨12420,12432,13926,13928⟩, ⟨12432,12444,13928,13929⟩, ⟨12444,12456,13929,13931⟩, ⟨12456,12468,13931,13932⟩, ⟨12468,12480,13932,13933⟩, ⟨12480,12492,13933,13935⟩, ⟨12492,12504,13935,13936⟩, ⟨12504,12516,13936,13938⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 12189 12516) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After10245.N177
namespace FM06.Chunk0After10245Sum_178
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_22 : terms 178 entries 0 22 = (316953811322052489787/133938022400000000000 : Rat) := by
  decide +kernel
theorem s_22_22 : terms 178 entries 22 22 = (115852113518066448634383973/184383810728448000000000000 : Rat) := by
  decide +kernel
theorem s_0_44 : terms 178 entries 0 44 = (16230283210133354950561843955459/5419593348741272064000000000000 : Rat) := by
  rw [terms_split 178 entries 0 22 22, s_0_22, s_22_22]
  decide +kernel
theorem s_44_22 : terms 178 entries 44 22 = (2036541868722120167301/8518120110080000000000 : Rat) := by
  decide +kernel
theorem s_66_23 : terms 178 entries 66 23 = (823877558579911120528009/4669105387461120000000000 : Rat) := by
  decide +kernel
theorem s_44_45 : terms 178 entries 44 45 = (72536501979563476247279865576001/174561097687041066301440000000000 : Rat) := by
  rw [terms_split 178 entries 44 22 23, s_44_22, s_66_23]
  decide +kernel
theorem s_0_89 : terms 178 entries 0 89 = (168575608436676080639090928047229916633596411191/49431627247486917192656591932263936000000000000 : Rat) := by
  rw [terms_split 178 entries 0 44 45, s_0_44, s_44_45]
  decide +kernel
theorem s_89_22 : terms 178 entries 89 22 = (256350557734909305298191/2145164332312576000000000 : Rat) := by
  decide +kernel
theorem s_111_23 : terms 178 entries 111 23 = (56220088568471798100147/1177920895360000000000000 : Rat) := by
  decide +kernel
theorem s_89_45 : terms 178 entries 89 45 = (4636609103424326653155285327730527/27725968783049136469760000000000000 : Rat) := by
  rw [terms_split 178 entries 89 22 23, s_89_22, s_111_23]
  decide +kernel
theorem s_134_22 : terms 178 entries 134 22 = (20741662638328130741199/780941571543040000000000 : Rat) := by
  decide +kernel
theorem s_156_23 : terms 178 entries 156 23 = (1634113292031514373223/164558532037120000000000 : Rat) := by
  decide +kernel
theorem s_134_45 : terms 178 entries 134 45 = (4116366360718851952641470410419/112807758619982609158144000000000 : Rat) := by
  rw [terms_split 178 entries 134 22 23, s_134_22, s_156_23]
  decide +kernel
theorem s_89_90 : terms 178 entries 89 90 = (3495741121901278816160730624156715509808791856434279/17159543945221317352866675128518790827520000000000000 : Rat) := by
  rw [terms_split 178 entries 89 45 45, s_89_45, s_134_45]
  decide +kernel
theorem s_0_179 : terms 178 entries 0 179 = (2587410136966140545406648232637813146056688749203232022891163904510392045877790373/715941163195706858448466565286154074337014257444755525687987834871040000000000000 : Rat) := by
  rw [terms_split 178 entries 0 89 90, s_0_89, s_89_90]
  decide +kernel
theorem cesaro : cesLo 178 = (2587410136966140545406648232637813146056688749203232022891163904510392045877790373/715941163195706858448466565286154074337014257444755525687987834871040000000000000 : Rat) := by
  rw [ces_terms_cap 178 700 (by decide), primes_eq, entries_eq]
  exact s_0_179
end FM06.Chunk0After10245Sum_178
namespace FM06.Lower.C0.Chunk0After10245.N178
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨178, (3497437/262144 : Rat), (13989749/1048576 : Rat), (10612083330393/2048000000000 : Rat), (103647164379/20000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (2587410136966140545406648232637813146056688749203232022891163904510392045877790373/715941163195706858448466565286154074337014257444755525687987834871040000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (756938382283/80000000000 : Rat)
theorem core_eq : coreData 178 = base := by
  unfold coreData; simp only [show 178<NP by decide,ite_true,FM06.Chunk0After10245Sum_178.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((535542724407+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,270015698770), (3,173978603107), (5,109560089532), (7,93187984248), (11,74843120365), (13,69001929550), (17,60558412667), (19,57370871702), (23,52288655945), (29,46733591034), (31,45249274925), (37,41542072522), (41,39533707455), (43,38636703212), (47,37016051909), (53,34933207292), (59,33175732399), (61,32645387704), (67,31204493452), (71,30343777015), (73,29940310848), (79,28820478491), (83,28141571266), (89,27209103273), (97,26100276767), (101,25593658650), (103,25354586950), (107,24888389006), (109,24666853930), (113,24239717024), (127,22898958791), (131,22554519625), (137,22066833988), (139,21912217436), (149,21177660327), (151,21038536628), (157,20641136823), (163,20261541898), (167,20023213855), (173,19674409338)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 12516 12772 535542724407 weights = [12516, 12540, 12546, 12558, 12570, 12600, 12630, 12642, 12648, 12654, 12660, 12684, 12690, 12720, 12726, 12740, 12750, 12768] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 12516≤q) (hi : q<12772) : sumDiv q (wList anchor) 0 ≤ 535542724407 ∨ Ankeny.Checker.checkGen q 178=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=535542724407) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q12516.fallback
    · exact Q12540.fallback
    · exact Q12546.fallback
    · exact Q12558.fallback
    · exact Q12570.fallback
    · exact Q12600.fallback
    · exact Q12630.fallback
    · exact Q12642.fallback
    · exact Q12648.fallback
    · exact Q12654.fallback
    · exact Q12660.fallback
    · exact Q12684.fallback
    · exact Q12690.fallback
    · exact Q12720.fallback
    · exact Q12726.fallback
    · exact Q12740.fallback
    · exact Q12750.fallback
    · exact Q12768.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 12772 12852 535542724407 weights = [12780, 12792, 12804, 12810, 12834, 12840] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 12772≤q) (hi : q<12852) : sumDiv q (wList anchor) 0 ≤ 535542724407 ∨ Ankeny.Checker.checkGen q 178=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=535542724407) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q12780.fallback
    · exact Q12792.fallback
    · exact Q12804.fallback
    · exact Q12810.fallback
    · exact Q12834.fallback
    · exact Q12840.fallback
theorem family (q : Nat) (lo : 12516≤q) (hi : q<12852) : sumDiv q (wList anchor) 0 ≤ 535542724407 ∨ Ankeny.Checker.checkGen q 178=true := by
  by_cases bound0 : q < 12772
  · exact familyPart0 q (by omega) bound0
  · exact familyPart1 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨12516,12528,13938,13939⟩, ⟨12528,12540,13939,13940⟩, ⟨12540,12552,13940,13942⟩, ⟨12552,12564,13942,13943⟩, ⟨12564,12576,13943,13945⟩, ⟨12576,12588,13945,13946⟩, ⟨12588,12600,13946,13948⟩, ⟨12600,12612,13948,13949⟩, ⟨12612,12624,13949,13950⟩, ⟨12624,12636,13950,13952⟩, ⟨12636,12648,13952,13953⟩, ⟨12648,12660,13953,13955⟩, ⟨12660,12672,13955,13956⟩, ⟨12672,12684,13956,13957⟩, ⟨12684,12696,13957,13959⟩, ⟨12696,12708,13959,13960⟩, ⟨12708,12720,13960,13962⟩, ⟨12720,12732,13962,13963⟩, ⟨12732,12744,13963,13964⟩, ⟨12744,12756,13964,13966⟩, ⟨12756,12768,13966,13967⟩, ⟨12768,12780,13967,13968⟩, ⟨12780,12792,13968,13970⟩, ⟨12792,12804,13970,13971⟩, ⟨12804,12816,13971,13973⟩, ⟨12816,12828,13973,13974⟩, ⟨12828,12840,13974,13975⟩, ⟨12840,12852,13975,13977⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 12516 12852) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After10245.N178
