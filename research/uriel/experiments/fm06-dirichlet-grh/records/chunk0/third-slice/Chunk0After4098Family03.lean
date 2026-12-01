import FamilyRows
import Chunk0After4098Lift03
namespace FM06.Chunk0After4098Sum_147
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_18 : terms 147 entries 0 18 = (306148671282744351/138611200000000000 : Rat) := by
  decide +kernel
theorem s_18_19 : terms 147 entries 18 19 = (564006602940933460219/1056015744000000000000 : Rat) := by
  decide +kernel
theorem s_0_37 : terms 147 entries 0 37 = (4480752778134207881966183/1633656355968000000000000 : Rat) := by
  rw [terms_split 147 entries 0 18 19, s_0_18, s_18_19]
  decide +kernel
theorem s_37_18 : terms 147 entries 37 18 = (286483015588423345613/867353123840000000000 : Rat) := by
  decide +kernel
theorem s_55_19 : terms 147 entries 55 19 = (56965477182164837141621/313547902008320000000000 : Rat) := by
  decide +kernel
theorem s_37_37 : terms 147 entries 37 37 = (55498777536572818248988586971/108401128938295026176000000000 : Rat) := by
  rw [terms_split 147 entries 37 18 19, s_37_18, s_55_19]
  decide +kernel
theorem s_0_74 : terms 147 entries 0 74 = (22974513325662713693692963392760463138741/7058760893022654862467447936000000000000 : Rat) := by
  rw [terms_split 147 entries 0 37 37, s_0_37, s_37_37]
  decide +kernel
theorem s_74_18 : terms 147 entries 74 18 = (24624479752459345051/329415287040000000000 : Rat) := by
  decide +kernel
theorem s_92_19 : terms 147 entries 92 19 = (98638192535411716472137/1476306914091520000000000 : Rat) := by
  decide +kernel
theorem s_74_37 : terms 147 entries 74 37 = (43907026927054724448913372379/310151827719767016345600000000 : Rat) := by
  rw [terms_split 147 entries 74 18 19, s_74_18, s_92_19]
  decide +kernel
theorem s_111_18 : terms 147 entries 111 18 = (12992170295916771299/618815120000000000000 : Rat) := by
  decide +kernel
theorem s_129_19 : terms 147 entries 129 19 = (65911344580311591/7823169088000000000 : Rat) := by
  decide +kernel
theorem s_111_37 : terms 147 entries 111 37 = (45416735220304453019502017/1543716619250960000000000000 : Rat) := by
  rw [terms_split 147 entries 111 18 19, s_111_18, s_129_19]
  decide +kernel
theorem s_74_74 : terms 147 entries 74 74 = (65263146210806702753330454987825734278415983/381685691120906346161750715839040000000000000 : Rat) := by
  rw [terms_split 147 entries 74 37 37, s_74_37, s_111_37]
  decide +kernel
theorem s_0_148 : terms 147 entries 0 148 = (981050163807451890427484588112052433003681715560641915301852602928041/286376278689474711717710836785904668874475612210667703680000000000000 : Rat) := by
  rw [terms_split 147 entries 0 74 74, s_0_74, s_74_74]
  decide +kernel
theorem cesaro : cesLo 147 = (981050163807451890427484588112052433003681715560641915301852602928041/286376278689474711717710836785904668874475612210667703680000000000000 : Rat) := by
  rw [ces_terms_cap 147 700 (by decide), primes_eq, entries_eq]
  exact s_0_148
end FM06.Chunk0After4098Sum_147
namespace FM06.Lower.C0.Chunk0After4098.N147
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨147, (3178327/262144 : Rat), (12713309/1048576 : Rat), (12774702532929/2560000000000 : Rat), (798527213131/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (981050163807451890427484588112052433003681715560641915301852602928041/286376278689474711717710836785904668874475612210667703680000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (137654697937/16000000000 : Rat)
theorem core_eq : coreData 147 = base := by
  unfold coreData; simp only [show 147<NP by decide,ite_true,FM06.Chunk0After4098Sum_147.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((458504818099+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,251511947135), (3,161206377642), (5,101771893625), (7,86365612992), (11,69102585301), (13,63606143778), (17,55661801594), (19,52663114343), (23,47882648413), (29,42658938698), (31,41263495973), (37,37779192921), (41,35892210311), (43,35049604546), (47,33527541755), (53,31572064406), (59,29922764665), (61,29425202284), (67,28073759949), (71,27266762848), (73,26888558227), (79,25839131728), (83,25203131621), (89,24329895462), (97,23291999204), (101,22817988761), (103,22594336999), (107,22158326736), (109,21951169800), (113,21551839807), (127,20299112521), (131,19977482779), (137,19522231190), (139,19377927908)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 5292 5447 458504818099 weights = [5292, 5304, 5310, 5320, 5334, 5340, 5346, 5358, 5370, 5376, 5382, 5390, 5394, 5400, 5406, 5412, 5418, 5430] := by decide +kernel
theorem family (q : Nat) (lo : 5292≤q) (hi : q<5447) :
    sumDiv q (wList anchor) 0 ≤ 458504818099 ∨ Ankeny.Checker.checkGen q 147=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=458504818099) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q5292.fallback
    · exact Q5304.fallback
    · exact Q5310.fallback
    · exact Q5320.fallback
    · exact Q5334.fallback
    · exact Q5340.fallback
    · exact Q5346.fallback
    · exact Q5358.fallback
    · exact Q5370.fallback
    · exact Q5376.fallback
    · exact Q5382.fallback
    · exact Q5390.fallback
    · exact Q5394.fallback
    · exact Q5400.fallback
    · exact Q5406.fallback
    · exact Q5412.fallback
    · exact Q5418.fallback
    · exact Q5430.fallback
def rowData : List FM06.LowerRows.Row := [⟨5292,5297,12666,12667⟩, ⟨5297,5302,12667,12669⟩, ⟨5302,5307,12669,12670⟩, ⟨5307,5312,12670,12672⟩, ⟨5312,5317,12672,12673⟩, ⟨5317,5322,12673,12674⟩, ⟨5322,5327,12674,12676⟩, ⟨5327,5332,12676,12677⟩, ⟨5332,5337,12677,12678⟩, ⟨5337,5342,12678,12680⟩, ⟨5342,5347,12680,12681⟩, ⟨5347,5352,12681,12683⟩, ⟨5352,5357,12683,12684⟩, ⟨5357,5362,12684,12685⟩, ⟨5362,5367,12685,12687⟩, ⟨5367,5372,12687,12688⟩, ⟨5372,5377,12688,12690⟩, ⟨5377,5382,12690,12691⟩, ⟨5382,5387,12691,12692⟩, ⟨5387,5392,12692,12694⟩, ⟨5392,5397,12694,12695⟩, ⟨5397,5402,12695,12696⟩, ⟨5402,5407,12696,12698⟩, ⟨5407,5412,12698,12699⟩, ⟨5412,5417,12699,12700⟩, ⟨5417,5422,12700,12702⟩, ⟨5422,5427,12702,12703⟩, ⟨5427,5432,12703,12705⟩, ⟨5432,5437,12705,12706⟩, ⟨5437,5442,12706,12707⟩, ⟨5442,5447,12707,12709⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 5292 5447) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After4098.N147
namespace FM06.Chunk0After4098Sum_148
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_18 : terms 148 entries 0 18 = (25900223699594801891/11722547200000000000 : Rat) := by
  decide +kernel
theorem s_18_19 : terms 148 entries 18 19 = (5970709656286879324283/11163595008000000000000 : Rat) := by
  decide +kernel
theorem s_0_37 : terms 148 entries 0 37 = (189575345102511899088222199/69080325909504000000000000 : Rat) := by
  rw [terms_split 148 entries 0 18 19, s_0_18, s_18_19]
  decide +kernel
theorem s_37_18 : terms 148 entries 37 18 = (1149256983185133969891/3469412495360000000000 : Rat) := by
  decide +kernel
theorem s_55_19 : terms 148 entries 55 19 = (34600178238494224271781/189408528560128000000000 : Rat) := by
  decide +kernel
theorem s_37_37 : terms 148 entries 37 37 = (139276191028847775036406872219/271002822345737565440000000000 : Rat) := by
  rw [terms_split 148 entries 37 18 19, s_37_18, s_55_19]
  decide +kernel
theorem s_0_74 : terms 148 entries 0 74 = (183991005784432504057736409457265516245453/56470087144181238899739583488000000000000 : Rat) := by
  rw [terms_split 148 entries 0 37 37, s_0_37, s_37_37]
  decide +kernel
theorem s_74_18 : terms 148 entries 74 18 = (600267271082423508857/7959748976640000000000 : Rat) := by
  decide +kernel
theorem s_92_19 : terms 148 entries 92 19 = (1210719995861657452725531/17836197819228160000000000 : Rat) := by
  decide +kernel
theorem s_74_37 : terms 148 entries 74 37 = (3355863505511602268994469041437/23419627807410978785280000000000 : Rat) := by
  rw [terms_split 148 entries 74 18 19, s_74_18, s_92_19]
  decide +kernel
theorem s_111_19 : terms 148 entries 111 19 = (323741130049943472309/14952593920000000000000 : Rat) := by
  decide +kernel
theorem s_130_19 : terms 148 entries 130 19 = (34412157791012038623/3780666204160000000000 : Rat) := by
  decide +kernel
theorem s_111_38 : terms 148 entries 111 38 = (2294272818090630196946410569/74602468456862720000000000000 : Rat) := by
  rw [terms_split 148 entries 111 19 19, s_111_19, s_130_19]
  decide +kernel
theorem s_74_75 : terms 148 entries 74 75 = (802593741564106139254098200141630787865826389/4611386309052582794444008648504320000000000000 : Rat) := by
  rw [terms_split 148 entries 74 37 38, s_74_37, s_111_38]
  decide +kernel
theorem s_0_149 : terms 148 entries 0 149 = (3931658852365947729870254097250153033916565729415317196037889171145789/1145505114757898846870843347143618675497902448842670814720000000000000 : Rat) := by
  rw [terms_split 148 entries 0 74 75, s_0_74, s_74_75]
  decide +kernel
theorem cesaro : cesLo 148 = (3931658852365947729870254097250153033916565729415317196037889171145789/1145505114757898846870843347143618675497902448842670814720000000000000 : Rat) := by
  rw [ces_terms_cap 148 700 (by decide), primes_eq, entries_eq]
  exact s_0_149
end FM06.Chunk0After4098Sum_148
namespace FM06.Lower.C0.Chunk0After4098.N148
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨148, (12756477/1048576 : Rat), (6378239/524288 : Rat), (25584062424873/5120000000000 : Rat), (799610255601/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (3931658852365947729870254097250153033916565729415317196037889171145789/1145505114757898846870843347143618675497902448842670814720000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (690656183119/80000000000 : Rat)
theorem core_eq : coreData 148 = base := by
  unfold coreData; simp only [show 148<NP by decide,ite_true,FM06.Chunk0After4098Sum_148.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((460946746345+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,252142498133), (3,161642728564), (5,102037528008), (7,86598454146), (11,69298644216), (13,63790465947), (17,55829112480), (19,52823982948), (23,48033214145), (29,42798176689), (31,41399692463), (37,37907755452), (41,36016611246), (43,35172139587), (47,33646693301), (53,31686840855), (59,30033822205), (61,29535131863), (67,28180610997), (71,27371763716), (73,26992688796), (79,25940835480), (83,25303355646), (89,24428075775), (97,23387730523), (101,22912593516), (103,22688409178), (107,22251355306), (109,22043701375), (113,21643409856), (127,20387636235), (131,20065216639), (137,19608841646), (139,19464181141)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 5447 5612 460946746345 weights = [5460, 5472, 5478, 5490, 5502, 5508, 5520, 5530, 5538, 5544, 5550, 5580, 5586, 5610] := by decide +kernel
theorem family (q : Nat) (lo : 5447≤q) (hi : q<5612) :
    sumDiv q (wList anchor) 0 ≤ 460946746345 ∨ Ankeny.Checker.checkGen q 148=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=460946746345) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q5460.fallback
    · exact Q5472.fallback
    · exact Q5478.fallback
    · exact Q5490.fallback
    · exact Q5502.fallback
    · exact Q5508.fallback
    · exact Q5520.fallback
    · exact Q5530.fallback
    · exact Q5538.fallback
    · exact Q5544.fallback
    · exact Q5550.fallback
    · exact Q5580.fallback
    · exact Q5586.fallback
    · exact Q5610.fallback
def rowData : List FM06.LowerRows.Row := [⟨5447,5452,12709,12710⟩, ⟨5452,5457,12710,12711⟩, ⟨5457,5462,12711,12713⟩, ⟨5462,5467,12713,12714⟩, ⟨5467,5472,12714,12715⟩, ⟨5472,5477,12715,12717⟩, ⟨5477,5482,12717,12718⟩, ⟨5482,5487,12718,12719⟩, ⟨5487,5492,12719,12721⟩, ⟨5492,5497,12721,12722⟩, ⟨5497,5502,12722,12723⟩, ⟨5502,5507,12723,12725⟩, ⟨5507,5512,12725,12726⟩, ⟨5512,5517,12726,12727⟩, ⟨5517,5522,12727,12729⟩, ⟨5522,5527,12729,12730⟩, ⟨5527,5532,12730,12731⟩, ⟨5532,5537,12731,12733⟩, ⟨5537,5542,12733,12734⟩, ⟨5542,5547,12734,12735⟩, ⟨5547,5552,12735,12737⟩, ⟨5552,5557,12737,12738⟩, ⟨5557,5562,12738,12739⟩, ⟨5562,5567,12739,12741⟩, ⟨5567,5572,12741,12742⟩, ⟨5572,5577,12742,12743⟩, ⟨5577,5582,12743,12745⟩, ⟨5582,5587,12745,12746⟩, ⟨5587,5592,12746,12747⟩, ⟨5592,5597,12747,12749⟩, ⟨5597,5602,12749,12750⟩, ⟨5602,5607,12750,12751⟩, ⟨5607,5612,12751,12753⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 5447 5612) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After4098.N148
namespace FM06.Chunk0After4098Sum_149
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_18 : terms 149 entries 0 18 = (13041979505719539149/5900876800000000000 : Rat) := by
  decide +kernel
theorem s_18_19 : terms 149 entries 18 19 = (12038699963387914632533/22478049408000000000000 : Rat) := by
  decide +kernel
theorem s_0_37 : terms 149 entries 0 37 = (23869884190423383391733089/8693385608544000000000000 : Rat) := by
  rw [terms_split 149 entries 0 18 19, s_0_18, s_18_19]
  decide +kernel
theorem s_37_19 : terms 149 entries 37 19 = (42932013464201681966823/129235615452160000000000 : Rat) := by
  decide +kernel
theorem s_56_19 : terms 149 entries 56 19 = (175105350838447731292947/953441579576320000000000 : Rat) := by
  decide +kernel
theorem s_37_38 : terms 149 entries 37 38 = (41659903599696861408546256929963/80758841059029794501120000000000 : Rat) := by
  rw [terms_split 149 entries 37 19 19, s_37_19, s_56_19]
  decide +kernel
theorem s_0_75 : terms 149 entries 0 75 = (1715206877575791868581690765591518009843417/525877686530187787253824871232000000000000 : Rat) := by
  rw [terms_split 149 entries 0 37 38, s_0_37, s_37_38]
  decide +kernel
theorem s_75_18 : terms 149 entries 75 18 = (60954702810582273649/801353106432000000000 : Rat) := by
  decide +kernel
theorem s_93_19 : terms 149 entries 93 19 = (618890840649187153892709/8978356334679040000000000 : Rat) := by
  decide +kernel
theorem s_75_37 : terms 149 entries 75 37 = (3418699991494100204320435154449/23577868535839431344640000000000 : Rat) := by
  rw [terms_split 149 entries 75 18 19, s_75_18, s_93_19]
  decide +kernel
theorem s_112_19 : terms 149 entries 112 19 = (167835086498942216721/7526812480000000000000 : Rat) := by
  decide +kernel
theorem s_131_19 : terms 149 entries 131 19 = (18593435091737256783/1903105623040000000000 : Rat) := by
  decide +kernel
theorem s_112_38 : terms 149 entries 112 38 = (1204271172803323324478362161/37553269594839680000000000000 : Rat) := by
  rw [terms_split 149 entries 112 19 19, s_112_19, s_131_19]
  decide +kernel
theorem s_75_75 : terms 149 entries 75 75 = (411014864299265922734115470214676382195330491/2321272162327144717473504353470080000000000000 : Rat) := by
  rw [terms_split 149 entries 75 37 38, s_75_37, s_112_38]
  decide +kernel
theorem s_0_150 : terms 149 entries 0 150 = (146728380995384704117558568744039616858284651789319110957431466034366359/42670065524731732045938914681099795662296866219389487848320000000000000 : Rat) := by
  rw [terms_split 149 entries 0 75 75, s_0_75, s_75_75]
  decide +kernel
theorem cesaro : cesLo 149 = (146728380995384704117558568744039616858284651789319110957431466034366359/42670065524731732045938914681099795662296866219389487848320000000000000 : Rat) := by
  rw [ces_terms_cap 149 700 (by decide), primes_eq, entries_eq]
  exact s_0_150
end FM06.Chunk0After4098Sum_149
namespace FM06.Lower.C0.Chunk0After4098.N149
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨149, (12799501/1048576 : Rat), (6399751/524288 : Rat), (1601169986493/320000000000 : Rat), (800693298071/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (146728380995384704117558568744039616858284651789319110957431466034366359/42670065524731732045938914681099795662296866219389487848320000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (277150568073/32000000000 : Rat)
theorem core_eq : coreData 149 = base := by
  unfold coreData; simp only [show 149<NP by decide,ite_true,FM06.Chunk0After4098Sum_149.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((463550940323+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,252772533647), (3,162079014779), (5,102302999761), (7,86831202399), (11,69494685721), (13,63974793962), (17,55996461986), (19,52984902238), (23,48183849352), (29,42937504053), (31,41535983491), (37,38036425181), (41,36141126042), (43,35294791429), (47,33765966883), (53,31801745895), (59,30145013746), (61,29645197032), (67,28287601936), (71,27476906983), (73,27096962930), (79,26042685984), (83,25403728327), (89,24526407317), (97,23483616070), (101,23007353838), (103,22782637566), (107,22344541293), (109,22136390944), (113,21735138999), (127,20476322402), (131,20153113795), (137,19695616582), (139,19550599231), (149,18861922569)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 5612 5772 463550940323 weights = [5616, 5628, 5640, 5658, 5670, 5676, 5694, 5700, 5712, 5720, 5730, 5740, 5742, 5754, 5760] := by decide +kernel
theorem family (q : Nat) (lo : 5612≤q) (hi : q<5772) :
    sumDiv q (wList anchor) 0 ≤ 463550940323 ∨ Ankeny.Checker.checkGen q 149=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=463550940323) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q5616.fallback
    · exact Q5628.fallback
    · exact Q5640.fallback
    · exact Q5658.fallback
    · exact Q5670.fallback
    · exact Q5676.fallback
    · exact Q5694.fallback
    · exact Q5700.fallback
    · exact Q5712.fallback
    · exact Q5720.fallback
    · exact Q5730.fallback
    · exact Q5740.fallback
    · exact Q5742.fallback
    · exact Q5754.fallback
    · exact Q5760.fallback
def rowData : List FM06.LowerRows.Row := [⟨5612,5617,12753,12754⟩, ⟨5617,5622,12754,12755⟩, ⟨5622,5627,12755,12757⟩, ⟨5627,5632,12757,12758⟩, ⟨5632,5637,12758,12759⟩, ⟨5637,5642,12759,12761⟩, ⟨5642,5647,12761,12762⟩, ⟨5647,5652,12762,12763⟩, ⟨5652,5657,12763,12765⟩, ⟨5657,5662,12765,12766⟩, ⟨5662,5667,12766,12767⟩, ⟨5667,5672,12767,12768⟩, ⟨5672,5677,12768,12770⟩, ⟨5677,5682,12770,12771⟩, ⟨5682,5687,12771,12772⟩, ⟨5687,5692,12772,12774⟩, ⟨5692,5697,12774,12775⟩, ⟨5697,5702,12775,12776⟩, ⟨5702,5707,12776,12778⟩, ⟨5707,5712,12778,12779⟩, ⟨5712,5717,12779,12780⟩, ⟨5717,5722,12780,12781⟩, ⟨5722,5727,12781,12783⟩, ⟨5727,5732,12783,12784⟩, ⟨5732,5737,12784,12785⟩, ⟨5737,5742,12785,12787⟩, ⟨5742,5747,12787,12788⟩, ⟨5747,5752,12788,12789⟩, ⟨5752,5757,12789,12790⟩, ⟨5757,5762,12790,12792⟩, ⟨5762,5767,12792,12793⟩, ⟨5767,5772,12793,12794⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 5612 5772) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After4098.N149
