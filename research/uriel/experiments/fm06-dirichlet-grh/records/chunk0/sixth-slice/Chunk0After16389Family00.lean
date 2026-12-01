import FamilyRows
import Chunk0After16389Lift00
namespace FM06.Chunk0After16389Sum_188
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_23 : terms 188 entries 0 23 = (335574522695704226177/141462630400000000000 : Rat) := by
  decide +kernel
theorem s_23_24 : terms 188 entries 23 24 = (123781884023260499305386383/194742451780608000000000000 : Rat) := by
  decide +kernel
theorem s_0_47 : terms 188 entries 0 47 = (17216821021996943609826494980489/5724064885187410944000000000000 : Rat) := by
  rw [terms_split 188 entries 0 23 24, s_0_23, s_23_24]
  decide +kernel
theorem s_47_23 : terms 188 entries 47 23 = (343633620786630020155053/1205553268613120000000000 : Rat) := by
  decide +kernel
theorem s_70_24 : terms 188 entries 70 24 = (554812001612315180115383/3275342585233920000000000 : Rat) := by
  decide +kernel
theorem s_47_47 : terms 188 entries 47 47 = (14913341538315221485125608079294071/32817486365163720464670720000000000 : Rat) := by
  rw [terms_split 188 entries 47 23 24, s_47_23, s_70_24]
  decide +kernel
theorem s_0_94 : terms 188 entries 0 94 = (8043749947574397003636680532187617207742133581777/2323286480631885108054859820816404992000000000000 : Rat) := by
  rw [terms_split 188 entries 0 47 47, s_0_47, s_47_47]
  decide +kernel
theorem s_94_23 : terms 188 entries 94 23 = (150926964324749559827645259/1280108738080010240000000000 : Rat) := by
  decide +kernel
theorem s_117_24 : terms 188 entries 117 24 = (23378997802960862950023789/419315476856320000000000000 : Rat) := by
  decide +kernel
theorem s_94_47 : terms 188 entries 94 47 = (24209834034094685139110646029947293039/139411934304345062765736320000000000000 : Rat) := by
  rw [terms_split 188 entries 94 23 24, s_94_23, s_117_24]
  decide +kernel
theorem s_141_24 : terms 188 entries 141 24 = (270871331367890821389/11791808696320000000000 : Rat) := by
  decide +kernel
theorem s_165_24 : terms 188 entries 165 24 = (430832866229912126883/44008097709056000000000 : Rat) := by
  decide +kernel
theorem s_141_48 : terms 188 entries 141 48 = (16602373785244700935328484022431/506772528588033994158080000000000 : Rat) := by
  rw [terms_split 188 entries 141 24 24, s_141_24, s_165_24]
  decide +kernel
theorem s_94_95 : terms 188 entries 94 95 = (60602758700130992755403594085396767641611358393711549383/293592663159748277112694248898622183022231040000000000000 : Rat) := by
  rw [terms_split 188 entries 94 47 48, s_94_47, s_141_48]
  decide +kernel
theorem s_0_189 : terms 188 entries 0 189 = (3999564524851139737933635812156437226554571736656121110428781248542707711633816460459869/1090201554079752205822977807689186975158911471566773811007960539513380773120000000000000 : Rat) := by
  rw [terms_split 188 entries 0 94 95, s_0_94, s_94_95]
  decide +kernel
theorem cesaro : cesLo 188 = (3999564524851139737933635812156437226554571736656121110428781248542707711633816460459869/1090201554079752205822977807689186975158911471566773811007960539513380773120000000000000 : Rat) := by
  rw [ces_terms_cap 188 700 (by decide), primes_eq, entries_eq]
  exact s_0_189
end FM06.Chunk0After16389Sum_188
namespace FM06.Lower.C0.Chunk0After16389.N188
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨188, (14377349/1048576 : Rat), (7188675/524288 : Rat), (10722986879241/2048000000000 : Rat), (104730206849/20000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (3999564524851139737933635812156437226554571736656121110428781248542707711633816460459869/1090201554079752205822977807689186975158911471566773811007960539513380773120000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1555573899661/160000000000 : Rat)
theorem core_eq : coreData 188 = base := by
  unfold coreData; simp only [show 188<NP by decide,ite_true,FM06.Chunk0After16389Sum_188.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((559963289892+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,275542826005), (3,177773723705), (5,111882359247), (7,95219364758), (11,76549340222), (13,70604735478), (17,62011712533), (19,58767693911), (23,53595364367), (29,47941532183), (31,46430769240), (37,42657313088), (41,40612928101), (43,39699792559), (47,38049930730), (53,35929401475), (59,34139961400), (61,33599942441), (67,32132659796), (71,31256114900), (73,30845208749), (79,29704657001), (83,29013133057), (89,28063261491), (97,26933616156), (101,26417437036), (103,26173841759), (107,25698801122), (109,25473053450), (113,25037774213), (127,23671270378), (131,23320167411), (137,22823009674), (139,22665381296), (149,21916443845), (151,21774582935), (157,21369344572), (163,20982224604), (167,20739158031), (173,20383385678), (179,20048665755), (181,19941591305)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 16389 16645 559963289892 weights = [16410, 16422, 16440, 16470, 16500, 16506, 16530, 16560, 16590, 16620, 16632] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 16389≤q) (hi : q<16645) : sumDiv q (wList anchor) 0 ≤ 559963289892 ∨ Ankeny.Checker.checkGen q 188=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=559963289892) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q16410.fallback
    · exact Q16422.fallback
    · exact Q16440.fallback
    · exact Q16470.fallback
    · exact Q16500.fallback
    · exact Q16506.fallback
    · exact Q16530.fallback
    · exact Q16560.fallback
    · exact Q16590.fallback
    · exact Q16620.fallback
    · exact Q16632.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 16645 16677 559963289892 weights = [16650] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 16645≤q) (hi : q<16677) : sumDiv q (wList anchor) 0 ≤ 559963289892 ∨ Ankeny.Checker.checkGen q 188=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=559963289892) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q16650.fallback
theorem family (q : Nat) (lo : 16389≤q) (hi : q<16677) : sumDiv q (wList anchor) 0 ≤ 559963289892 ∨ Ankeny.Checker.checkGen q 188=true := by
  by_cases bound0 : q < 16645
  · exact familyPart0 q (by omega) bound0
  · exact familyPart1 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨16389,16405,14336,14337⟩, ⟨16405,16421,14337,14339⟩, ⟨16421,16437,14339,14340⟩, ⟨16437,16453,14340,14342⟩, ⟨16453,16469,14342,14343⟩, ⟨16469,16485,14343,14345⟩, ⟨16485,16501,14345,14346⟩, ⟨16501,16517,14346,14347⟩, ⟨16517,16533,14347,14349⟩, ⟨16533,16549,14349,14350⟩, ⟨16549,16565,14350,14352⟩, ⟨16565,16581,14352,14353⟩, ⟨16581,16597,14353,14355⟩, ⟨16597,16613,14355,14356⟩, ⟨16613,16629,14356,14357⟩, ⟨16629,16645,14357,14359⟩, ⟨16645,16661,14359,14360⟩, ⟨16661,16677,14360,14362⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 16389 16677) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After16389.N188
namespace FM06.Chunk0After16389Sum_189
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_23 : terms 189 entries 0 23 = (31881764345528099/13436800000000000 : Rat) := by
  decide +kernel
theorem s_23_24 : terms 189 entries 23 24 = (432551600950624667960023/679785819048000000000000 : Rat) := by
  decide +kernel
theorem s_0_47 : terms 189 entries 0 47 = (17178050399983434995786666749/5708841308365104000000000000 : Rat) := by
  rw [terms_split 189 entries 0 23 24, s_0_23, s_23_24]
  decide +kernel
theorem s_47_24 : terms 189 entries 47 24 = (8243829966002108836103/28856328238080000000000 : Rat) := by
  decide +kernel
theorem s_71_24 : terms 189 entries 71 24 = (5184147009550940535617/30488561298720000000000 : Rat) := by
  decide +kernel
theorem s_47_48 : terms 189 entries 47 48 = (39775591567137192625045935158669/87280548843520533150720000000000 : Rat) := by
  rw [terms_split 189 entries 47 24 24, s_47_24, s_71_24]
  decide +kernel
theorem s_0_95 : terms 189 entries 0 95 = (4757446558574027550107879320039400235846688481/1373100756874636588684905331451776000000000000 : Rat) := by
  rw [terms_split 189 entries 0 47 48, s_0_47, s_47_48]
  decide +kernel
theorem s_95_23 : terms 189 entries 95 23 = (5657065724378217521828629/47663623226383360000000000 : Rat) := by
  decide +kernel
theorem s_118_24 : terms 189 entries 118 24 = (7930439073915943513333789/140515292776320000000000000 : Rat) := by
  decide +kernel
theorem s_95_47 : terms 189 entries 95 47 = (16362970236534711576531540828919143703/93435658097592967598312640000000000000 : Rat) := by
  rw [terms_split 189 entries 95 23 24, s_95_23, s_118_24]
  decide +kernel
theorem s_142_24 : terms 189 entries 142 24 = (874330195816275675223/37144197393408000000000 : Rat) := by
  decide +kernel
theorem s_166_24 : terms 189 entries 166 24 = (3080247543936567465343/294947888901120000000000 : Rat) := by
  decide +kernel
theorem s_142_48 : terms 189 entries 142 48 = (2885472224168010724270277727071/84911354524058887319040000000000 : Rat) := by
  rw [terms_split 189 entries 142 24 24, s_142_24, s_166_24]
  decide +kernel
theorem s_95_95 : terms 189 entries 95 95 = (1714417951190978407333030766210512512318832217385552709/8198731285046161993838536205945566281205920000000000000 : Rat) := by
  rw [terms_split 189 entries 95 47 48, s_95_47, s_142_48]
  decide +kernel
theorem s_0_190 : terms 189 entries 0 190 = (14202985756557649073538439978609403686134668451338806622551505041819618675593209612867/3865962957729617751145311374784350975740820821158772379460852976997804160000000000000 : Rat) := by
  rw [terms_split 189 entries 0 95 95, s_0_95, s_95_95]
  decide +kernel
theorem cesaro : cesLo 189 = (14202985756557649073538439978609403686134668451338806622551505041819618675593209612867/3865962957729617751145311374784350975740820821158772379460852976997804160000000000000 : Rat) := by
  rw [ces_terms_cap 189 700 (by decide), primes_eq, entries_eq]
  exact s_0_190
end FM06.Chunk0After16389Sum_189
namespace FM06.Lower.C0.Chunk0After16389.N189
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨189, (900971/65536 : Rat), (14415537/1048576 : Rat), (53670386170629/10240000000000 : Rat), (13104813887/2500000000 : Rat), (0/1 : Rat), (0/1 : Rat), (14202985756557649073538439978609403686134668451338806622551505041819618675593209612867/3865962957729617751145311374784350975740820821158772379460852976997804160000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (779898882647/80000000000 : Rat)
theorem core_eq : coreData 189 = base := by
  unfold coreData; simp only [show 189<NP by decide,ite_true,FM06.Chunk0After16389Sum_189.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((562298337017+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,276093054017), (3,178152641070), (5,112113759404), (7,95421970783), (11,76719749338), (13,70764901521), (17,62157066526), (19,58907451151), (23,53726189657), (29,48062564868), (31,46549179084), (37,42769151077), (41,40721192263), (43,39806456026), (47,38153695273), (53,36029425273), (59,34236811545), (61,33695831878), (67,32225928572), (71,31347811437), (73,30936166220), (79,29793556009), (83,29100778438), (89,28149177398), (97,27017462852), (101,26500333296), (103,26256288377), (107,25780368571), (109,25554202084), (113,25118113262), (127,23749049067), (131,23397283282), (137,22899183342), (139,22741255373), (149,21990887232), (151,21848753963), (157,21442735669), (163,21054866846), (167,20811328742), (173,20454862879), (179,20119488052), (181,20012203621)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 16677 16933 562298337017 weights = [16680, 16698, 16710, 16740, 16758, 16770, 16800, 16830, 16860, 16884, 16890, 16920, 16926] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 16677≤q) (hi : q<16933) : sumDiv q (wList anchor) 0 ≤ 562298337017 ∨ Ankeny.Checker.checkGen q 189=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=562298337017) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q16680.fallback
    · exact Q16698.fallback
    · exact Q16710.fallback
    · exact Q16740.fallback
    · exact Q16758.fallback
    · exact Q16770.fallback
    · exact Q16800.fallback
    · exact Q16830.fallback
    · exact Q16860.fallback
    · exact Q16884.fallback
    · exact Q16890.fallback
    · exact Q16920.fallback
    · exact Q16926.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 16933 17125 562298337017 weights = [16950, 16968, 16980, 17010, 17028, 17040, 17052, 17070, 17094, 17100] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 16933≤q) (hi : q<17125) : sumDiv q (wList anchor) 0 ≤ 562298337017 ∨ Ankeny.Checker.checkGen q 189=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=562298337017) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q16950.fallback
    · exact Q16968.fallback
    · exact Q16980.fallback
    · exact Q17010.fallback
    · exact Q17028.fallback
    · exact Q17040.fallback
    · exact Q17052.fallback
    · exact Q17070.fallback
    · exact Q17094.fallback
    · exact Q17100.fallback
theorem family (q : Nat) (lo : 16677≤q) (hi : q<17125) : sumDiv q (wList anchor) 0 ≤ 562298337017 ∨ Ankeny.Checker.checkGen q 189=true := by
  by_cases bound0 : q < 16933
  · exact familyPart0 q (by omega) bound0
  · exact familyPart1 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨16677,16693,14362,14363⟩, ⟨16693,16709,14363,14365⟩, ⟨16709,16725,14365,14366⟩, ⟨16725,16741,14366,14367⟩, ⟨16741,16757,14367,14369⟩, ⟨16757,16773,14369,14370⟩, ⟨16773,16789,14370,14372⟩, ⟨16789,16805,14372,14373⟩, ⟨16805,16821,14373,14374⟩, ⟨16821,16837,14374,14376⟩, ⟨16837,16853,14376,14377⟩, ⟨16853,16869,14377,14379⟩, ⟨16869,16885,14379,14380⟩, ⟨16885,16901,14380,14381⟩, ⟨16901,16917,14381,14383⟩, ⟨16917,16933,14383,14384⟩, ⟨16933,16949,14384,14386⟩, ⟨16949,16965,14386,14387⟩, ⟨16965,16981,14387,14388⟩, ⟨16981,16997,14388,14390⟩, ⟨16997,17013,14390,14391⟩, ⟨17013,17029,14391,14393⟩, ⟨17029,17045,14393,14394⟩, ⟨17045,17061,14394,14395⟩, ⟨17061,17077,14395,14397⟩, ⟨17077,17093,14397,14398⟩, ⟨17093,17109,14398,14399⟩, ⟨17109,17125,14399,14401⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 16677 17125) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After16389.N189
namespace FM06.Chunk0After16389Sum_190
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_23 : terms 190 entries 0 23 = (3571564894425627089/1504921600000000000 : Rat) := by
  decide +kernel
theorem s_23_24 : terms 190 entries 23 24 = (25073567624859861887917373/39362835998208000000000000 : Rat) := by
  decide +kernel
theorem s_0_47 : terms 190 entries 0 47 = (183306616677575382543993949321/60894307289227776000000000000 : Rat) := by
  rw [terms_split 190 entries 0 23 24, s_0_23, s_23_24]
  decide +kernel
theorem s_47_24 : terms 190 entries 47 24 = (348848096357547122077599/1218378303385600000000000 : Rat) := by
  decide +kernel
theorem s_71_24 : terms 190 entries 71 24 = (564963752450687975577889/3310186655289600000000000 : Rat) := by
  decide +kernel
theorem s_47_48 : terms 190 entries 47 48 = (15157005686440496139409118900659693/33166608560537802597273600000000000 : Rat) := by
  rw [terms_split 190 entries 47 24 24, s_47_24, s_71_24]
  decide +kernel
theorem s_0_95 : terms 190 entries 0 95 = (85695613102046786545582367521962340995876848743/24715813623743458596328295966131968000000000000 : Rat) := by
  rw [terms_split 190 entries 0 47 48, s_0_47, s_47_48]
  decide +kernel
theorem s_95_24 : terms 190 entries 95 24 = (154554584791674186351100707/1293726916144691200000000000 : Rat) := by
  decide +kernel
theorem s_119_24 : terms 190 entries 119 24 = (4840727328106959625995789/84755255960320000000000000 : Rat) := by
  decide +kernel
theorem s_95_48 : terms 190 entries 95 48 = (2487907667550944959048397645681013807/14089503998843384002920160000000000000 : Rat) := by
  rw [terms_split 190 entries 95 24 24, s_95_24, s_119_24]
  decide +kernel
theorem s_143_24 : terms 190 entries 143 24 = (13498953300197401651407/560110913075200000000000 : Rat) := by
  decide +kernel
theorem s_167_24 : terms 190 entries 167 24 = (4932413969510581127199/444762689612800000000000 : Rat) := by
  decide +kernel
theorem s_143_48 : terms 190 entries 143 48 = (18023292904771427755914848702421/512163725700672653670400000000000 : Rat) := by
  rw [terms_split 190 entries 143 24 24, s_143_24, s_167_24]
  decide +kernel
theorem s_95_96 : terms 190 entries 95 96 = (12567066757123890514514924216352026649068912251609649133/59343197872715077288736071585891717844919040000000000000 : Rat) := by
  rw [terms_split 190 entries 95 48 48, s_95_48, s_143_48]
  decide +kernel
theorem s_0_191 : terms 190 entries 0 191 = (5333589998838220114161394283835650873004980625332871374418318566011863259773070250047/1449736109148606656679491765544131615902807807934539642297819866374176560000000000000 : Rat) := by
  rw [terms_split 190 entries 0 95 96, s_0_95, s_95_96]
  decide +kernel
theorem cesaro : cesLo 190 = (5333589998838220114161394283835650873004980625332871374418318566011863259773070250047/1449736109148606656679491765544131615902807807934539642297819866374176560000000000000 : Rat) := by
  rw [ces_terms_cap 190 700 (by decide), primes_eq, entries_eq]
  exact s_0_191
end FM06.Chunk0After16389Sum_190
namespace FM06.Lower.C0.Chunk0After16389.N190
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨190, (7226811/524288 : Rat), (14453623/1048576 : Rat), (53725837945053/10240000000000 : Rat), (104946815343/20000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (5333589998838220114161394283835650873004980625332871374418318566011863259773070250047/1449736109148606656679491765544131615902807807934539642297819866374176560000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (781848359093/80000000000 : Rat)
theorem core_eq : coreData 190 = base := by
  unfold coreData; simp only [show 190<NP by decide,ite_true,FM06.Chunk0After16389Sum_190.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((564816760474+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,276642847122), (3,178531458508), (5,112345016006), (7,95624485537), (11,76890123789), (13,70925050337), (17,62302427865), (19,59047224785), (23,53857045428), (29,48183642956), (31,46667638203), (37,42881047833), (41,40829520187), (43,39913185463), (47,38257529709), (53,36129523880), (59,34333740554), (61,33791801371), (67,32319280628), (71,31439593135), (73,31027209727), (79,29882543444), (83,29188513672), (89,28235185089), (97,27101403578), (101,26583324591), (103,26338830512), (107,25862032441), (109,25635447572), (113,25198549990), (127,23826927954), (131,23474499983), (137,22975458729), (139,22817231451), (149,22065433922), (151,21923028535), (157,21516231006), (163,21127613975), (167,20883604752), (173,20526445960), (179,20190416779), (181,20082922544)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 17125 17381 564816760474 weights = [17130, 17136, 17160, 17190, 17220, 17226, 17238, 17250, 17262, 17280, 17290, 17304, 17310, 17316, 17340, 17346, 17370] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 17125≤q) (hi : q<17381) : sumDiv q (wList anchor) 0 ≤ 564816760474 ∨ Ankeny.Checker.checkGen q 190=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=564816760474) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q17130.fallback
    · exact Q17136.fallback
    · exact Q17160.fallback
    · exact Q17190.fallback
    · exact Q17220.fallback
    · exact Q17226.fallback
    · exact Q17238.fallback
    · exact Q17250.fallback
    · exact Q17262.fallback
    · exact Q17280.fallback
    · exact Q17290.fallback
    · exact Q17304.fallback
    · exact Q17310.fallback
    · exact Q17316.fallback
    · exact Q17340.fallback
    · exact Q17346.fallback
    · exact Q17370.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 17381 17549 564816760474 weights = [17388, 17400, 17430, 17442, 17460, 17472, 17490, 17514, 17520] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 17381≤q) (hi : q<17549) : sumDiv q (wList anchor) 0 ≤ 564816760474 ∨ Ankeny.Checker.checkGen q 190=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=564816760474) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q17388.fallback
    · exact Q17400.fallback
    · exact Q17430.fallback
    · exact Q17442.fallback
    · exact Q17460.fallback
    · exact Q17472.fallback
    · exact Q17490.fallback
    · exact Q17514.fallback
    · exact Q17520.fallback
theorem family (q : Nat) (lo : 17125≤q) (hi : q<17549) : sumDiv q (wList anchor) 0 ≤ 564816760474 ∨ Ankeny.Checker.checkGen q 190=true := by
  by_cases bound0 : q < 17381
  · exact familyPart0 q (by omega) bound0
  · exact familyPart1 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨17125,17141,14401,14402⟩, ⟨17141,17157,14402,14404⟩, ⟨17157,17173,14404,14405⟩, ⟨17173,17189,14405,14406⟩, ⟨17189,17205,14406,14408⟩, ⟨17205,17221,14408,14409⟩, ⟨17221,17237,14409,14410⟩, ⟨17237,17253,14410,14412⟩, ⟨17253,17269,14412,14413⟩, ⟨17269,17285,14413,14415⟩, ⟨17285,17301,14415,14416⟩, ⟨17301,17317,14416,14417⟩, ⟨17317,17333,14417,14419⟩, ⟨17333,17349,14419,14420⟩, ⟨17349,17365,14420,14421⟩, ⟨17365,17381,14421,14423⟩, ⟨17381,17397,14423,14424⟩, ⟨17397,17413,14424,14425⟩, ⟨17413,17430,14425,14427⟩, ⟨17430,17447,14427,14428⟩, ⟨17447,17464,14428,14430⟩, ⟨17464,17481,14430,14431⟩, ⟨17481,17498,14431,14433⟩, ⟨17498,17515,14433,14434⟩, ⟨17515,17532,14434,14436⟩, ⟨17532,17549,14436,14437⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 17125 17549) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After16389.N190
