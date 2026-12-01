import FamilyRows
import Chunk0After10245Lift01
namespace FM06.Chunk0After10245Sum_173
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_21 : terms 173 entries 0 21 = (222285733840481663/94057600000000000 : Rat) := by
  decide +kernel
theorem s_21_22 : terms 173 entries 21 22 = (1682171569587462932939/3011232864000000000000 : Rat) := by
  decide +kernel
theorem s_0_43 : terms 173 entries 0 43 = (258617227363264084617555037/88509167571552000000000000 : Rat) := by
  rw [terms_split 173 entries 0 21 22, s_0_21, s_21_22]
  decide +kernel
theorem s_43_22 : terms 173 entries 43 22 = (77623103403578610357/257218514560000000000 : Rat) := by
  decide +kernel
theorem s_65_22 : terms 173 entries 65 22 = (18128335366088343890857/104923716572160000000000 : Rat) := by
  decide +kernel
theorem s_43_44 : terms 173 entries 43 44 = (20011637492623918677344925967561/42169253935633516016640000000000 : Rat) := by
  rw [terms_split 173 entries 43 22 22, s_43_22, s_65_22]
  decide +kernel
theorem s_0_87 : terms 173 entries 0 87 = (471611194532245347805371619203346362282538411/138852885526648643799597168349056000000000000 : Rat) := by
  rw [terms_split 173 entries 0 43 44, s_0_43, s_43_44]
  decide +kernel
theorem s_87_21 : terms 173 entries 87 21 = (195007344220389899211/1968040671846400000000 : Rat) := by
  decide +kernel
theorem s_108_22 : terms 173 entries 108 22 = (283600868893397498061/5506191680000000000000 : Rat) := by
  decide +kernel
theorem s_87_43 : terms 173 entries 87 43 = (15936385359749919573991309040721/105824308332248612480000000000000 : Rat) := by
  rw [terms_split 173 entries 87 21 22, s_87_21, s_108_22]
  decide +kernel
theorem s_130_22 : terms 173 entries 130 22 = (9301396387091161820673/287368949079040000000000 : Rat) := by
  decide +kernel
theorem s_152_22 : terms 173 entries 152 22 = (22920781567973079699/3697944540160000000000 : Rat) := by
  decide +kernel
theorem s_130_44 : terms 173 entries 130 44 = (4002223525074840459714474993861/103776800415854787919360000000000 : Rat) := by
  rw [terms_split 173 entries 130 22 22, s_130_22, s_152_22]
  decide +kernel
theorem s_87_87 : terms 173 entries 87 87 = (811468601234772054893278955786020281326105245738101/4289885986305329338216668782129697706880000000000000 : Rat) := by
  rw [terms_split 173 entries 87 43 44, s_87_43, s_130_44]
  decide +kernel
theorem s_0_174 : terms 173 entries 0 174 = (160444186538785860655921097700993668555125398140224889628252434669295220742679203/44746322699731678653029160330384629646063391090297220355499239679440000000000000 : Rat) := by
  rw [terms_split 173 entries 0 87 87, s_0_87, s_87_87]
  decide +kernel
theorem cesaro : cesLo 173 = (160444186538785860655921097700993668555125398140224889628252434669295220742679203/44746322699731678653029160330384629646063391090297220355499239679440000000000000 : Rat) := by
  rw [ces_terms_cap 173 700 (by decide), primes_eq, entries_eq]
  exact s_0_174
end FM06.Chunk0After10245Sum_173
namespace FM06.Lower.C0.Chunk0After10245.N173
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨173, (13791863/1048576 : Rat), (1723983/131072 : Rat), (52769294836239/10240000000000 : Rat), (412314268329/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (160444186538785860655921097700993668555125398140224889628252434669295220742679203/44746322699731678653029160330384629646063391090297220355499239679440000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (746324566077/80000000000 : Rat)
theorem core_eq : coreData 173 = base := by
  unfold coreData; simp only [show 173<NP by decide,ite_true,FM06.Chunk0After10245Sum_173.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((523221791391+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,267173256843), (3,172022403836), (5,108364907056), (7,92141838943), (11,73963700585), (13,68175574819), (17,59808819124), (19,56650292167), (23,51614394689), (29,46110132542), (31,44639428389), (37,40966341157), (41,38976534977), (43,38087844437), (47,36482252449), (53,34418846280), (59,32677867700), (61,32152518125), (67,30725250870), (71,29872711978), (73,29473090234), (79,28363967342), (83,27691583481), (89,26768116505), (97,25670061720), (101,25168392421), (103,24931661699), (107,24470042508), (109,24250688538), (113,23827768329), (127,22500349290), (131,22159364148), (137,21676588857), (139,21523533655), (149,20796434551), (151,20658730892), (157,20265397343), (163,19889707513), (167,19653838210), (173,19308650945)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 10945 11201 523221791391 weights = [10950, 10956, 10962, 10980, 10998, 11004, 11010, 11022, 11040, 11046, 11070, 11076, 11088, 11100, 11118, 11130, 11154, 11160, 11172, 11190] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 10945≤q) (hi : q<11201) : sumDiv q (wList anchor) 0 ≤ 523221791391 ∨ Ankeny.Checker.checkGen q 173=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=523221791391) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q10950.fallback
    · exact Q10956.fallback
    · exact Q10962.fallback
    · exact Q10980.fallback
    · exact Q10998.fallback
    · exact Q11004.fallback
    · exact Q11010.fallback
    · exact Q11022.fallback
    · exact Q11040.fallback
    · exact Q11046.fallback
    · exact Q11070.fallback
    · exact Q11076.fallback
    · exact Q11088.fallback
    · exact Q11100.fallback
    · exact Q11118.fallback
    · exact Q11130.fallback
    · exact Q11154.fallback
    · exact Q11160.fallback
    · exact Q11172.fallback
    · exact Q11190.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 11201 11255 523221791391 weights = [11214, 11220, 11250] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 11201≤q) (hi : q<11255) : sumDiv q (wList anchor) 0 ≤ 523221791391 ∨ Ankeny.Checker.checkGen q 173=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=523221791391) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q11214.fallback
    · exact Q11220.fallback
    · exact Q11250.fallback
theorem family (q : Nat) (lo : 10945≤q) (hi : q<11255) : sumDiv q (wList anchor) 0 ≤ 523221791391 ∨ Ankeny.Checker.checkGen q 173=true := by
  by_cases bound0 : q < 11201
  · exact familyPart0 q (by omega) bound0
  · exact familyPart1 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨10945,10955,13740,13741⟩, ⟨10955,10965,13741,13742⟩, ⟨10965,10975,13742,13744⟩, ⟨10975,10985,13744,13745⟩, ⟨10985,10995,13745,13746⟩, ⟨10995,11005,13746,13748⟩, ⟨11005,11015,13748,13749⟩, ⟨11015,11025,13749,13750⟩, ⟨11025,11035,13750,13752⟩, ⟨11035,11045,13752,13753⟩, ⟨11045,11055,13753,13754⟩, ⟨11055,11065,13754,13756⟩, ⟨11065,11075,13756,13757⟩, ⟨11075,11085,13757,13758⟩, ⟨11085,11095,13758,13760⟩, ⟨11095,11105,13760,13761⟩, ⟨11105,11115,13761,13762⟩, ⟨11115,11125,13762,13764⟩, ⟨11125,11135,13764,13765⟩, ⟨11135,11145,13765,13766⟩, ⟨11145,11155,13766,13768⟩, ⟨11155,11165,13768,13769⟩, ⟨11165,11175,13769,13770⟩, ⟨11175,11185,13770,13772⟩, ⟨11185,11195,13772,13773⟩, ⟨11195,11205,13773,13774⟩, ⟨11205,11215,13774,13776⟩, ⟨11215,11225,13776,13777⟩, ⟨11225,11235,13777,13778⟩, ⟨11235,11245,13778,13779⟩, ⟨11245,11255,13779,13781⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 10945 11255) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After10245.N173
namespace FM06.Chunk0After10245Sum_174
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_21 : terms 174 entries 0 21 = (103168508924197265077/43642726400000000000 : Rat) := by
  decide +kernel
theorem s_21_22 : terms 174 entries 21 22 = (26947814161493069639849/48179725824000000000000 : Rat) := by
  decide +kernel
theorem s_0_43 : terms 174 entries 0 43 = (4139753875381740897419576167/1416146681144832000000000000 : Rat) := by
  rw [terms_split 174 entries 0 21 22, s_0_21, s_21_22]
  decide +kernel
theorem s_43_22 : terms 174 entries 43 22 = (36105959169956167170771/119349390755840000000000 : Rat) := by
  decide +kernel
theorem s_65_22 : terms 174 entries 65 22 = (132002652563773153788209/760696945148160000000000 : Rat) := by
  decide +kernel
theorem s_43_44 : terms 174 entries 43 44 = (1164335371871524730014459391821291/2445816728266743928965120000000000 : Rat) := by
  rw [terms_split 174 entries 43 22 22, s_43_22, s_65_22]
  decide +kernel
theorem s_0_87 : terms 174 entries 0 87 = (1888012647515640556325805170171635131109493269/555411542106594575198388673396224000000000000 : Rat) := by
  rw [terms_split 174 entries 0 43 44, s_0_43, s_43_44]
  decide +kernel
theorem s_87_22 : terms 174 entries 87 22 = (35617450821071316424981/356707371772160000000000 : Rat) := by
  decide +kernel
theorem s_109_22 : terms 174 entries 109 22 = (16650015937001986767413/319359117440000000000000 : Rat) := by
  decide +kernel
theorem s_87_44 : terms 174 entries 87 44 = (466431602492793523606601345159409/3068904941635209761920000000000000 : Rat) := by
  rw [terms_split 174 entries 87 22 22, s_87_22, s_109_22]
  decide +kernel
theorem s_131_22 : terms 174 entries 131 22 = (221273900995417878052589/6666959618633728000000000 : Rat) := by
  decide +kernel
theorem s_153_22 : terms 174 entries 153 22 = (37329390021939047741/5362019583232000000000 : Rat) := by
  decide +kernel
theorem s_131_44 : terms 174 entries 131 44 = (193338971748392489957390838004229/4815243539295662159458304000000000 : Rat) := by
  rw [terms_split 174 entries 131 22 22, s_131_22, s_153_22]
  decide +kernel
theorem s_87_88 : terms 174 entries 87 88 = (95612900263875889240706873357186649981887475688278841/497626774411418203233133578727044933998080000000000000 : Rat) := by
  rw [terms_split 174 entries 87 44 44, s_87_44, s_131_44]
  decide +kernel
theorem s_0_175 : terms 174 entries 0 175 = (2571260962916563294557174458798773147402803454674419859814526588116421227849644623/715941163195706858448466565286154074337014257444755525687987834871040000000000000 : Rat) := by
  rw [terms_split 174 entries 0 87 88, s_0_87, s_87_88]
  decide +kernel
theorem cesaro : cesLo 174 = (2571260962916563294557174458798773147402803454674419859814526588116421227849644623/715941163195706858448466565286154074337014257444755525687987834871040000000000000 : Rat) := by
  rw [ces_terms_cap 174 700 (by decide), primes_eq, entries_eq]
  exact s_0_175
end FM06.Chunk0After10245Sum_174
namespace FM06.Lower.C0.Chunk0After10245.N174
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨174, (13831667/1048576 : Rat), (3457917/262144 : Rat), (52824746610663/10240000000000 : Rat), (412747485317/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (2571260962916563294557174458798773147402803454674419859814526588116421227849644623/715941163195706858448466565286154074337014257444755525687987834871040000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (748490651017/80000000000 : Rat)
theorem core_eq : coreData 174 = base := by
  unfold coreData; simp only [show 174<NP by decide,ite_true,FM06.Chunk0After10245Sum_174.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((525676276344+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,267730487503), (3,172403021221), (5,108598646698), (7,92345957975), (11,74134727912), (13,68336083421), (17,59954127218), (19,56789860486), (23,51744808369), (29,46230517769), (31,44757129538), (37,41077320403), (41,39083861431), (43,38193535330), (47,36584982380), (53,34517757753), (59,32773541416), (61,32247212295), (67,30817273414), (71,29963132545), (73,29562757907), (79,28451538770), (83,27777878728), (89,26852651763), (97,25752492242), (101,25249856626), (103,25012668647), (107,24550155989), (109,24330376351), (113,23906633525), (127,22576614314), (131,22234956365), (137,21751224833), (139,21597865579), (149,20869315195), (151,20731335358), (157,20337210876), (163,19960761959), (167,19724414614), (173,19378524661)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 11255 11511 525676276344 weights = [11256, 11280, 11286, 11298, 11310, 11316, 11322, 11340, 11352, 11370, 11382, 11388, 11400, 11418, 11424, 11430, 11460, 11466, 11484, 11490, 11508] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 11255≤q) (hi : q<11511) : sumDiv q (wList anchor) 0 ≤ 525676276344 ∨ Ankeny.Checker.checkGen q 174=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=525676276344) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q11256.fallback
    · exact Q11280.fallback
    · exact Q11286.fallback
    · exact Q11298.fallback
    · exact Q11310.fallback
    · exact Q11316.fallback
    · exact Q11322.fallback
    · exact Q11340.fallback
    · exact Q11352.fallback
    · exact Q11370.fallback
    · exact Q11382.fallback
    · exact Q11388.fallback
    · exact Q11400.fallback
    · exact Q11418.fallback
    · exact Q11424.fallback
    · exact Q11430.fallback
    · exact Q11460.fallback
    · exact Q11466.fallback
    · exact Q11484.fallback
    · exact Q11490.fallback
    · exact Q11508.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 11511 11562 525676276344 weights = [11520, 11544, 11550] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 11511≤q) (hi : q<11562) : sumDiv q (wList anchor) 0 ≤ 525676276344 ∨ Ankeny.Checker.checkGen q 174=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=525676276344) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q11520.fallback
    · exact Q11544.fallback
    · exact Q11550.fallback
theorem family (q : Nat) (lo : 11255≤q) (hi : q<11562) : sumDiv q (wList anchor) 0 ≤ 525676276344 ∨ Ankeny.Checker.checkGen q 174=true := by
  by_cases bound0 : q < 11511
  · exact familyPart0 q (by omega) bound0
  · exact familyPart1 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨11255,11265,13781,13782⟩, ⟨11265,11276,13782,13784⟩, ⟨11276,11287,13784,13785⟩, ⟨11287,11298,13785,13786⟩, ⟨11298,11309,13786,13788⟩, ⟨11309,11320,13788,13789⟩, ⟨11320,11331,13789,13791⟩, ⟨11331,11342,13791,13792⟩, ⟨11342,11353,13792,13794⟩, ⟨11353,11364,13794,13795⟩, ⟨11364,11375,13795,13796⟩, ⟨11375,11386,13796,13798⟩, ⟨11386,11397,13798,13799⟩, ⟨11397,11408,13799,13801⟩, ⟨11408,11419,13801,13802⟩, ⟨11419,11430,13802,13804⟩, ⟨11430,11441,13804,13805⟩, ⟨11441,11452,13805,13806⟩, ⟨11452,11463,13806,13808⟩, ⟨11463,11474,13808,13809⟩, ⟨11474,11485,13809,13811⟩, ⟨11485,11496,13811,13812⟩, ⟨11496,11507,13812,13813⟩, ⟨11507,11518,13813,13815⟩, ⟨11518,11529,13815,13816⟩, ⟨11529,11540,13816,13818⟩, ⟨11540,11551,13818,13819⟩, ⟨11551,11562,13819,13821⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 11255 11562) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After10245.N174
namespace FM06.Chunk0After10245Sum_175
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_22 : terms 175 entries 0 22 = (4448108541570813841/1881152000000000000 : Rat) := by
  decide +kernel
theorem s_22_22 : terms 175 entries 22 22 = (453892729466032933732333/725104873651200000000000 : Rat) := by
  decide +kernel
theorem s_0_44 : terms 175 entries 0 44 = (45526633904497938150806996137/15223576822306944000000000000 : Rat) := by
  rw [terms_split 175 entries 0 22 22, s_0_22, s_22_22]
  decide +kernel
theorem s_44_22 : terms 175 entries 44 22 = (141941390875664914437/598182592000000000000 : Rat) := by
  decide +kernel
theorem s_66_22 : terms 175 entries 66 22 = (3199925304727827888715771/18361650400128000000000000 : Rat) := by
  decide +kernel
theorem s_44_44 : terms 175 entries 44 44 = (10090218324900355949714462906041/24517008102112509312000000000000 : Rat) := by
  rw [terms_split 175 entries 44 22 22, s_44_22, s_66_22]
  decide +kernel
theorem s_0_88 : terms 175 entries 0 88 = (118097662399688976042879656689647622473781099/34713221381662160949899292087264000000000000 : Rat) := by
  rw [terms_split 175 entries 0 44 44, s_0_44, s_44_44]
  decide +kernel
theorem s_88_22 : terms 175 entries 88 22 = (109651860658654045784510427/938509395386752000000000000 : Rat) := by
  decide +kernel
theorem s_110_22 : terms 175 entries 110 22 = (66421544178190857129/1447585370000000000000 : Rat) := by
  decide +kernel
theorem s_88_44 : terms 175 entries 88 44 = (15790548039291035652974311719214857/97040890740671977644160000000000000 : Rat) := by
  rw [terms_split 175 entries 88 22 22, s_88_22, s_110_22]
  decide +kernel
theorem s_132_22 : terms 175 entries 132 22 = (4730623554791719700211/191944908736000000000000 : Rat) := by
  decide +kernel
theorem s_154_22 : terms 175 entries 154 22 = (4993758394006028669913/647140294528000000000000 : Rat) := by
  decide +kernel
theorem s_132_44 : terms 175 entries 132 44 = (8972999151196716372701822896887/277266260653047143296000000000000 : Rat) := by
  rw [terms_split 175 entries 132 22 22, s_132_22, s_154_22]
  decide +kernel
theorem s_88_88 : terms 175 entries 88 88 = (2929092655560242044511667214411568825524924391042901/15014600952068652683758340737453941974080000000000000 : Rat) := by
  rw [terms_split 175 entries 88 44 44, s_88_44, s_132_44]
  decide +kernel
theorem s_0_176 : terms 175 entries 0 176 = (643841866793721091729010161750889401050840714535079452463503590714150594679914707/178985290798926714612116641321538518584253564361188881421996958717760000000000000 : Rat) := by
  rw [terms_split 175 entries 0 88 88, s_0_88, s_88_88]
  decide +kernel
theorem cesaro : cesLo 175 = (643841866793721091729010161750889401050840714535079452463503590714150594679914707/178985290798926714612116641321538518584253564361188881421996958717760000000000000 : Rat) := by
  rw [ces_terms_cap 175 700 (by decide), primes_eq, entries_eq]
  exact s_0_176
end FM06.Chunk0After10245Sum_175
namespace FM06.Lower.C0.Chunk0After10245.N175
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨175, (3467839/262144 : Rat), (13871357/1048576 : Rat), (5288712985689/1024000000000 : Rat), (826469708857/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (643841866793721091729010161750889401050840714535079452463503590714150594679914707/178985290798926714612116641321538518584253564361188881421996958717760000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (75054843171/8000000000 : Rat)
theorem core_eq : coreData 175 = base := by
  unfold coreData; simp only [show 175<NP by decide,ite_true,FM06.Chunk0After10245Sum_175.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((528221249020+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,268317766549), (3,172810625379), (5,108846259154), (7,92563253319), (11,74318049644), (13,68508574191), (17,60110930315), (19,56940726536), (23,51886185416), (29,46361470640), (31,44885285547), (37,41198460026), (41,39201178876), (43,38309139586), (47,36697481199), (53,34626243461), (59,32878617807), (61,32351255215), (67,30918496126), (71,30062661194), (73,29661489847), (79,28548049856), (83,27873036143), (89,26945940181), (97,25843542042), (101,25339877083), (103,25102202386), (107,24638736584), (109,24418502992), (113,23993882125), (127,22661082523), (131,22318703998), (137,21833947758), (139,21680262669), (149,20950154487), (151,20811877836), (157,20416903572), (163,20039637897), (167,19802776437), (173,19456129342)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 11562 11818 528221249020 weights = [11580, 11592, 11610, 11622, 11628, 11634, 11640, 11670, 11676, 11682, 11700, 11718, 11730, 11748, 11760, 11778, 11790, 11802] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 11562≤q) (hi : q<11818) : sumDiv q (wList anchor) 0 ≤ 528221249020 ∨ Ankeny.Checker.checkGen q 175=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=528221249020) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q11580.fallback
    · exact Q11592.fallback
    · exact Q11610.fallback
    · exact Q11622.fallback
    · exact Q11628.fallback
    · exact Q11634.fallback
    · exact Q11640.fallback
    · exact Q11670.fallback
    · exact Q11676.fallback
    · exact Q11682.fallback
    · exact Q11700.fallback
    · exact Q11718.fallback
    · exact Q11730.fallback
    · exact Q11748.fallback
    · exact Q11760.fallback
    · exact Q11778.fallback
    · exact Q11790.fallback
    · exact Q11802.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 11818 11870 528221249020 weights = [11820, 11830, 11832, 11844, 11850, 11856, 11868] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 11818≤q) (hi : q<11870) : sumDiv q (wList anchor) 0 ≤ 528221249020 ∨ Ankeny.Checker.checkGen q 175=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=528221249020) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q11820.fallback
    · exact Q11830.fallback
    · exact Q11832.fallback
    · exact Q11844.fallback
    · exact Q11850.fallback
    · exact Q11856.fallback
    · exact Q11868.fallback
theorem family (q : Nat) (lo : 11562≤q) (hi : q<11870) : sumDiv q (wList anchor) 0 ≤ 528221249020 ∨ Ankeny.Checker.checkGen q 175=true := by
  by_cases bound0 : q < 11818
  · exact familyPart0 q (by omega) bound0
  · exact familyPart1 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨11562,11573,13821,13822⟩, ⟨11573,11584,13822,13823⟩, ⟨11584,11595,13823,13825⟩, ⟨11595,11606,13825,13826⟩, ⟨11606,11617,13826,13828⟩, ⟨11617,11628,13828,13829⟩, ⟨11628,11639,13829,13830⟩, ⟨11639,11650,13830,13832⟩, ⟨11650,11661,13832,13833⟩, ⟨11661,11672,13833,13835⟩, ⟨11672,11683,13835,13836⟩, ⟨11683,11694,13836,13837⟩, ⟨11694,11705,13837,13839⟩, ⟨11705,11716,13839,13840⟩, ⟨11716,11727,13840,13841⟩, ⟨11727,11738,13841,13843⟩, ⟨11738,11749,13843,13844⟩, ⟨11749,11760,13844,13846⟩, ⟨11760,11771,13846,13847⟩, ⟨11771,11782,13847,13848⟩, ⟨11782,11793,13848,13850⟩, ⟨11793,11804,13850,13851⟩, ⟨11804,11815,13851,13853⟩, ⟨11815,11826,13853,13854⟩, ⟨11826,11837,13854,13855⟩, ⟨11837,11848,13855,13857⟩, ⟨11848,11859,13857,13858⟩, ⟨11859,11870,13858,13859⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 11562 11870) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After10245.N175
