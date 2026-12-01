import FamilyRows
import Chunk0After4098Lift07
namespace FM06.Chunk0After4098Sum_159
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_20 : terms 159 entries 0 20 = (46929076618685698441/19940211200000000000 : Rat) := by
  decide +kernel
theorem s_20_20 : terms 159 entries 20 20 = (7487730698121646808723/15570277248000000000000 : Rat) := by
  decide +kernel
theorem s_0_40 : terms 159 entries 0 40 = (1297178162551355811846453409/457657159150464000000000000 : Rat) := by
  rw [terms_split 159 entries 0 20 20, s_0_20, s_20_20]
  decide +kernel
theorem s_40_20 : terms 159 entries 40 20 = (428179521707997917643/1383076602880000000000 : Rat) := by
  decide +kernel
theorem s_60_20 : terms 159 entries 60 20 = (80448724777728872523259/454107597962240000000000 : Rat) := by
  decide +kernel
theorem s_40_40 : terms 159 entries 40 40 = (140821382605694034272429697473/289313823855584698240000000000 : Rat) := by
  rw [terms_split 159 entries 40 20 20, s_40_20, s_60_20]
  decide +kernel
theorem s_0_80 : terms 159 entries 0 80 = (1852002562081605744564258381385529756406089/557642110548789734134928386944000000000000 : Rat) := by
  rw [terms_split 159 entries 0 40 40, s_0_40, s_40_40]
  decide +kernel
theorem s_80_20 : terms 159 entries 80 20 = (15901359481992559543/218745025920000000000 : Rat) := by
  decide +kernel
theorem s_100_20 : terms 159 entries 100 20 = (53895065467912811761031/744086017967104000000000 : Rat) := by
  decide +kernel
theorem s_80_40 : terms 159 entries 80 40 = (3481906950170692828924815665713/23992499305265882987520000000000 : Rat) := by
  rw [terms_split 159 entries 80 20 20, s_80_20, s_100_20]
  decide +kernel
theorem s_120_20 : terms 159 entries 120 20 = (3807244886046267613558009/118211278049920000000000000 : Rat) := by
  decide +kernel
theorem s_140_20 : terms 159 entries 140 20 = (803039388133602083/191707319296000000000 : Rat) := by
  decide +kernel
theorem s_120_40 : terms 159 entries 120 40 = (7598808072330426588774604399731/208781390270344281280000000000000 : Rat) := by
  rw [terms_split 159 entries 120 20 20, s_120_20, s_140_20]
  decide +kernel
theorem s_80_80 : terms 159 entries 80 80 = (6701590295141864397605236359587854962959370123209/36919128545206960130489259348213985920000000000000 : Rat) := by
  rw [terms_split 159 entries 80 40 40, s_80_40, s_120_40]
  decide +kernel
theorem s_0_160 : terms 159 entries 0 160 = (885802496213635415731374372678393365794880945648346505243495140560175434297/252894810848703792903268462586208213941517951865766647105030560000000000000 : Rat) := by
  rw [terms_split 159 entries 0 80 80, s_0_80, s_80_80]
  decide +kernel
theorem cesaro : cesLo 159 = (885802496213635415731374372678393365794880945648346505243495140560175434297/252894810848703792903268462586208213941517951865766647105030560000000000000 : Rat) := by
  rw [ces_terms_cap 159 700 (by decide), primes_eq, entries_eq]
  exact s_0_160
end FM06.Chunk0After4098Sum_159
namespace FM06.Lower.C0.Chunk0After4098.N159
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨159, (1652755/131072 : Rat), (13222041/1048576 : Rat), (810982200951/160000000000 : Rat), (811090505783/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (885802496213635415731374372678393365794880945648346505243495140560175434297/252894810848703792903268462586208213941517951865766647105030560000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (286248124821/32000000000 : Rat)
theorem core_eq : coreData 159 = base := by
  unfold coreData; simp only [show 159<NP by decide,ite_true,FM06.Chunk0After4098Sum_159.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((488667716031+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,258925513126), (3,166332464190), (5,104894110058), (7,89101848762), (11,71406106716), (13,65771658124), (17,57627362751), (19,54552979559), (23,49651497036), (29,44294793396), (31,42863655886), (37,39289786003), (41,37353995825), (43,36489510309), (47,34927780189), (53,32921027108), (59,31228155290), (61,30717381397), (67,29329884062), (71,28501224120), (73,28112830674), (79,27034998045), (83,26381680862), (89,25484531643), (97,24417987253), (101,23930801456), (103,23700920408), (107,23252707763), (109,23039739429), (113,22629167751), (127,21340834231), (131,21009974753), (137,20541596900), (139,20393119727), (149,19687899264), (151,19554362996), (157,19172961585)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 7460 7670 488667716031 weights = [7470, 7476, 7480, 7482, 7488, 7500, 7518, 7524, 7530, 7548, 7560, 7566, 7590, 7602, 7620, 7626, 7638, 7644, 7650, 7656] := by decide +kernel
theorem family (q : Nat) (lo : 7460≤q) (hi : q<7670) :
    sumDiv q (wList anchor) 0 ≤ 488667716031 ∨ Ankeny.Checker.checkGen q 159=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=488667716031) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q7470.fallback
    · exact Q7476.fallback
    · exact Q7480.fallback
    · exact Q7482.fallback
    · exact Q7488.fallback
    · exact Q7500.fallback
    · exact Q7518.fallback
    · exact Q7524.fallback
    · exact Q7530.fallback
    · exact Q7548.fallback
    · exact Q7560.fallback
    · exact Q7566.fallback
    · exact Q7590.fallback
    · exact Q7602.fallback
    · exact Q7620.fallback
    · exact Q7626.fallback
    · exact Q7638.fallback
    · exact Q7644.fallback
    · exact Q7650.fallback
    · exact Q7656.fallback
def rowData : List FM06.LowerRows.Row := [⟨7460,7467,13173,13175⟩, ⟨7467,7474,13175,13176⟩, ⟨7474,7481,13176,13177⟩, ⟨7481,7488,13177,13179⟩, ⟨7488,7495,13179,13180⟩, ⟨7495,7502,13180,13182⟩, ⟨7502,7509,13182,13183⟩, ⟨7509,7516,13183,13184⟩, ⟨7516,7523,13184,13186⟩, ⟨7523,7530,13186,13187⟩, ⟨7530,7537,13187,13188⟩, ⟨7537,7544,13188,13190⟩, ⟨7544,7551,13190,13191⟩, ⟨7551,7558,13191,13192⟩, ⟨7558,7565,13192,13194⟩, ⟨7565,7572,13194,13195⟩, ⟨7572,7579,13195,13197⟩, ⟨7579,7586,13197,13198⟩, ⟨7586,7593,13198,13199⟩, ⟨7593,7600,13199,13201⟩, ⟨7600,7607,13201,13202⟩, ⟨7607,7614,13202,13203⟩, ⟨7614,7621,13203,13205⟩, ⟨7621,7628,13205,13206⟩, ⟨7628,7635,13206,13207⟩, ⟨7635,7642,13207,13209⟩, ⟨7642,7649,13209,13210⟩, ⟨7649,7656,13210,13212⟩, ⟨7656,7663,13212,13213⟩, ⟨7663,7670,13213,13214⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 7460 7670) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After4098.N159
namespace FM06.Chunk0After4098Sum_160
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_20 : terms 160 entries 0 20 = (56687306169895872857/24078745600000000000 : Rat) := by
  decide +kernel
theorem s_20_20 : terms 160 entries 20 20 = (9054313399350807086839/18801844224000000000000 : Rat) := by
  decide +kernel
theorem s_0_40 : terms 160 entries 0 40 = (1567190440686298301704708517/552642607276032000000000000 : Rat) := by
  rw [terms_split 160 entries 0 20 20, s_0_20, s_20_20]
  decide +kernel
theorem s_40_20 : terms 160 entries 40 20 = (137388290780249710285563/442584512921600000000000 : Rat) := by
  decide +kernel
theorem s_60_20 : terms 160 entries 60 20 = (244045835328166866409077/1370890861772800000000000 : Rat) := by
  decide +kernel
theorem s_40_40 : terms 160 entries 40 40 = (361761791387317251594265275325263/740643389070296827494400000000000 : Rat) := by
  rw [terms_split 160 entries 40 20 20, s_40_20, s_60_20]
  decide +kernel
theorem s_0_80 : terms 160 entries 0 80 = (14829954081002447504933720656760886522859927/4461136884390317873079427095552000000000000 : Rat) := by
  rw [terms_split 160 entries 0 40 40, s_0_40, s_40_40]
  decide +kernel
theorem s_80_20 : terms 160 entries 80 20 = (38706062718089599627/528289873920000000000 : Rat) := by
  decide +kernel
theorem s_100_20 : terms 160 entries 100 20 = (20595364744914153795579/280787176591360000000000 : Rat) := by
  decide +kernel
theorem s_80_40 : terms 160 entries 80 40 = (212387585078199133916946956551/1448603731638694821888000000000 : Rat) := by
  rw [terms_split 160 entries 80 20 20, s_80_20, s_100_20]
  decide +kernel
theorem s_120_20 : terms 160 entries 120 20 = (2366810815385154086130321/71372847124480000000000000 : Rat) := by
  decide +kernel
theorem s_140_21 : terms 160 entries 140 21 = (27672507400058824563/5787390771200000000000 : Rat) := by
  decide +kernel
theorem s_120_41 : terms 160 entries 120 41 = (19131744031191195958562930930781/504226753860454113280000000000000 : Rat) := by
  rw [terms_split 160 entries 120 20 21, s_120_20, s_140_21]
  decide +kernel
theorem s_80_81 : terms 160 entries 80 81 = (8227894188267899429860326048130254608768970272767/44581589186665008459458728269541416960000000000000 : Rat) := by
  rw [terms_split 160 entries 80 40 41, s_80_40, s_120_41]
  decide +kernel
theorem s_0_161 : terms 160 entries 0 161 = (227164284746256506192049719316647586327358276072493133898170431482365516664907/64741071577268170983236726422069302769028595677636261658887823360000000000000 : Rat) := by
  rw [terms_split 160 entries 0 80 81, s_0_80, s_80_81]
  decide +kernel
theorem cesaro : cesLo 160 = (227164284746256506192049719316647586327358276072493133898170431482365516664907/64741071577268170983236726422069302769028595677636261658887823360000000000000 : Rat) := by
  rw [ces_terms_cap 160 700 (by decide), primes_eq, entries_eq]
  exact s_0_161
end FM06.Chunk0After4098Sum_160
namespace FM06.Lower.C0.Chunk0After4098.N160
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨160, (13263553/1048576 : Rat), (6631777/524288 : Rat), (51965244107091/10240000000000 : Rat), (406032622003/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (227164284746256506192049719316647586327358276072493133898170431482365516664907/64741071577268170983236726422069302769028595677636261658887823360000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (179460137279/20000000000 : Rat)
theorem core_eq : coreData 160 = base := by
  unfold coreData; simp only [show 160<NP by decide,ite_true,FM06.Chunk0After4098Sum_160.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((491180444444+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,259520023381), (3,166741431328), (5,105144069024), (7,89320578401), (11,71589875123), (13,65944291322), (17,57783879522), (19,54703401424), (23,49792184108), (29,44424795975), (31,42990794017), (37,39409742135), (41,37470042622), (43,36603805432), (47,35038901402), (53,33028049437), (59,31331697548), (61,30819869391), (67,29429495595), (71,28599108768), (73,28209903351), (79,27129808166), (83,26475112419), (89,25576060521), (97,24507238303), (101,24019005635), (103,23788629464), (107,23339447893), (109,23126018043), (113,22714553939), (127,21423396087), (131,21091805008), (137,20622386951), (139,20473579020), (149,19766778033), (151,19632940736), (157,19250677399)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 7670 7887 491180444444 weights = [7680, 7686, 7700, 7710, 7722, 7728, 7740, 7752, 7770, 7788, 7800, 7812, 7830, 7854, 7860, 7866, 7878] := by decide +kernel
theorem family (q : Nat) (lo : 7670≤q) (hi : q<7887) :
    sumDiv q (wList anchor) 0 ≤ 491180444444 ∨ Ankeny.Checker.checkGen q 160=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=491180444444) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q7680.fallback
    · exact Q7686.fallback
    · exact Q7700.fallback
    · exact Q7710.fallback
    · exact Q7722.fallback
    · exact Q7728.fallback
    · exact Q7740.fallback
    · exact Q7752.fallback
    · exact Q7770.fallback
    · exact Q7788.fallback
    · exact Q7800.fallback
    · exact Q7812.fallback
    · exact Q7830.fallback
    · exact Q7854.fallback
    · exact Q7860.fallback
    · exact Q7866.fallback
    · exact Q7878.fallback
def rowData : List FM06.LowerRows.Row := [⟨7670,7677,13214,13216⟩, ⟨7677,7684,13216,13217⟩, ⟨7684,7691,13217,13218⟩, ⟨7691,7698,13218,13220⟩, ⟨7698,7705,13220,13221⟩, ⟨7705,7712,13221,13222⟩, ⟨7712,7719,13222,13224⟩, ⟨7719,7726,13224,13225⟩, ⟨7726,7733,13225,13226⟩, ⟨7733,7740,13226,13228⟩, ⟨7740,7747,13228,13229⟩, ⟨7747,7754,13229,13230⟩, ⟨7754,7761,13230,13232⟩, ⟨7761,7768,13232,13233⟩, ⟨7768,7775,13233,13234⟩, ⟨7775,7782,13234,13236⟩, ⟨7782,7789,13236,13237⟩, ⟨7789,7796,13237,13238⟩, ⟨7796,7803,13238,13240⟩, ⟨7803,7810,13240,13241⟩, ⟨7810,7817,13241,13242⟩, ⟨7817,7824,13242,13244⟩, ⟨7824,7831,13244,13245⟩, ⟨7831,7838,13245,13246⟩, ⟨7838,7845,13246,13248⟩, ⟨7845,7852,13248,13249⟩, ⟨7852,7859,13249,13250⟩, ⟨7859,7866,13250,13252⟩, ⟨7866,7873,13252,13253⟩, ⟨7873,7880,13253,13254⟩, ⟨7880,7887,13254,13255⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 7670 7887) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After4098.N160
namespace FM06.Chunk0After4098Sum_161
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_20 : terms 161 entries 0 20 = (10189235785244447783/4326649600000000000 : Rat) := by
  decide +kernel
theorem s_20_20 : terms 161 entries 20 20 = (495834237008458587131/1028225856000000000000 : Rat) := by
  decide +kernel
theorem s_0_40 : terms 161 entries 0 40 = (1749963494133728515077277/616788624192000000000000 : Rat) := by
  rw [terms_split 161 entries 0 20 20, s_0_20, s_20_20]
  decide +kernel
theorem s_40_20 : terms 161 entries 40 20 = (4950553344905574384309/15905380933120000000000 : Rat) := by
  decide +kernel
theorem s_60_21 : terms 161 entries 60 21 = (246745496323147115248377/1379458929658880000000000 : Rat) := by
  decide +kernel
theorem s_40_41 : terms 161 entries 40 41 = (26090998958982062857104957162801/53233743589427584476160000000000 : Rat) := by
  rw [terms_split 161 entries 40 20 21, s_40_20, s_60_21]
  decide +kernel
theorem s_0_81 : terms 161 entries 0 81 = (1855464322168463272121936295839355463638689/557642110548789734134928386944000000000000 : Rat) := by
  rw [terms_split 161 entries 0 40 41, s_0_40, s_40_41]
  decide +kernel
theorem s_81_20 : terms 161 entries 81 20 = (98122156698492640877/1328979214080000000000 : Rat) := by
  decide +kernel
theorem s_101_20 : terms 161 entries 101 20 = (167840639514888025446171/2260336771560448000000000 : Rat) := by
  decide +kernel
theorem s_81_40 : terms 161 entries 81 40 = (10793037657307834904920248657961/72882875248071833226240000000000 : Rat) := by
  rw [terms_split 161 entries 81 20 20, s_81_20, s_101_20]
  decide +kernel
theorem s_121_20 : terms 161 entries 121 20 = (12246373495712738020629183/359094637095040000000000000 : Rat) := by
  decide +kernel
theorem s_141_21 : terms 161 entries 141 21 = (7813458289027396659/1455890490880000000000 : Rat) := by
  decide +kernel
theorem s_121_41 : terms 161 entries 121 41 = (50065871721973420260167028255519/1268445427680204878720000000000000 : Rat) := by
  rw [terms_split 161 entries 121 20 21, s_121_20, s_141_21]
  decide +kernel
theorem s_81_81 : terms 161 entries 81 81 = (657334376747309498640185036308990879842710656069/3504705009303255059557058228220785220000000000000 : Rat) := by
  rw [terms_split 161 entries 81 40 41, s_81_40, s_121_41]
  decide +kernel
theorem s_0_162 : terms 161 entries 0 162 = (154591152076535351486657978817115784766742397766707343277339791524589793981/43981706234557181374481471754123167642003122063611590800874880000000000000 : Rat) := by
  rw [terms_split 161 entries 0 81 81, s_0_81, s_81_81]
  decide +kernel
theorem cesaro : cesLo 161 = (154591152076535351486657978817115784766742397766707343277339791524589793981/43981706234557181374481471754123167642003122063611590800874880000000000000 : Rat) := by
  rw [ces_terms_cap 161 700 (by decide), primes_eq, entries_eq]
  exact s_0_162
end FM06.Chunk0After4098Sum_161
namespace FM06.Lower.C0.Chunk0After4098.N161
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨161, (13304937/1048576 : Rat), (6652469/524288 : Rat), (26013813676659/5120000000000 : Rat), (813039982229/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (154591152076535351486657978817115784766742397766707343277339791524589793981/43981706234557181374481471754123167642003122063611590800874880000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1440121572359/160000000000 : Rat)
theorem core_eq : coreData 161 = base := by
  unfold coreData; simp only [show 161<NP by decide,ite_true,FM06.Chunk0After4098Sum_161.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((493674523330+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,260114021175), (3,167150295765), (5,105393859622), (7,89539203259), (11,71773607594), (13,66116909792), (17,57940411451), (19,54853849452), (23,49932914477), (29,44554859997), (31,43117998300), (37,39529775963), (41,37586173192), (43,36718187012), (47,35150113844), (53,33135168973), (59,31435341945), (61,30922460974), (67,29529214639), (71,28697103215), (73,28307086890), (79,27224732056), (83,26568659479), (89,25667707252), (97,24596609939), (101,24107331621), (103,23876460914), (107,23426311517), (109,23212420677), (113,22800065150), (127,21506086028), (131,21173764118), (137,20703306937), (139,20554168591), (149,19845788663), (151,19711650632), (157,19328526216)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 7887 8104 493674523330 weights = [7890, 7896, 7920, 7938, 7950, 7956, 7980, 7986, 7998, 8004, 8010, 8022, 8034, 8040, 8050, 8052, 8058, 8064, 8070, 8094, 8100] := by decide +kernel
theorem family (q : Nat) (lo : 7887≤q) (hi : q<8104) :
    sumDiv q (wList anchor) 0 ≤ 493674523330 ∨ Ankeny.Checker.checkGen q 161=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=493674523330) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q7890.fallback
    · exact Q7896.fallback
    · exact Q7920.fallback
    · exact Q7938.fallback
    · exact Q7950.fallback
    · exact Q7956.fallback
    · exact Q7980.fallback
    · exact Q7986.fallback
    · exact Q7998.fallback
    · exact Q8004.fallback
    · exact Q8010.fallback
    · exact Q8022.fallback
    · exact Q8034.fallback
    · exact Q8040.fallback
    · exact Q8050.fallback
    · exact Q8052.fallback
    · exact Q8058.fallback
    · exact Q8064.fallback
    · exact Q8070.fallback
    · exact Q8094.fallback
    · exact Q8100.fallback
def rowData : List FM06.LowerRows.Row := [⟨7887,7894,13255,13257⟩, ⟨7894,7901,13257,13258⟩, ⟨7901,7908,13258,13259⟩, ⟨7908,7915,13259,13261⟩, ⟨7915,7922,13261,13262⟩, ⟨7922,7929,13262,13263⟩, ⟨7929,7936,13263,13265⟩, ⟨7936,7943,13265,13266⟩, ⟨7943,7950,13266,13267⟩, ⟨7950,7957,13267,13269⟩, ⟨7957,7964,13269,13270⟩, ⟨7964,7971,13270,13271⟩, ⟨7971,7978,13271,13272⟩, ⟨7978,7985,13272,13274⟩, ⟨7985,7992,13274,13275⟩, ⟨7992,7999,13275,13276⟩, ⟨7999,8006,13276,13278⟩, ⟨8006,8013,13278,13279⟩, ⟨8013,8020,13279,13280⟩, ⟨8020,8027,13280,13281⟩, ⟨8027,8034,13281,13283⟩, ⟨8034,8041,13283,13284⟩, ⟨8041,8048,13284,13285⟩, ⟨8048,8055,13285,13287⟩, ⟨8055,8062,13287,13288⟩, ⟨8062,8069,13288,13289⟩, ⟨8069,8076,13289,13290⟩, ⟨8076,8083,13290,13292⟩, ⟨8083,8090,13292,13293⟩, ⟨8090,8097,13293,13294⟩, ⟨8097,8104,13294,13296⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 7887 8104) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After4098.N161
