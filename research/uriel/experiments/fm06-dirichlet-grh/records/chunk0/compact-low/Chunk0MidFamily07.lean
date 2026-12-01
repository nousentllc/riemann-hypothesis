import FamilyRows
import Chunk0MidLift07
namespace FM06.Chunk0MidSum_85
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_21 : terms 85 entries 0 21 = (105721467314037751/47028800000000000 : Rat) := by
  decide +kernel
theorem s_21_22 : terms 85 entries 21 22 = (11133750438929913312629/25595479344000000000000 : Rat) := by
  decide +kernel
theorem s_0_43 : terms 85 entries 0 43 = (118735241010888658976238311/44254583785776000000000000 : Rat) := by
  rw [terms_split 85 entries 0 21 22, s_0_21, s_21_22]
  decide +kernel
theorem s_43_21 : terms 85 entries 43 21 = (3607768995567400337559/21863573737600000000000 : Rat) := by
  decide +kernel
theorem s_64_22 : terms 85 entries 64 22 = (20955361976427845911829/524618582860800000000000 : Rat) := by
  decide +kernel
theorem s_43_43 : terms 85 entries 43 43 = (734644299847947151262545681715893/3584386584528848861414400000000000 : Rat) := by
  rw [terms_split 85 entries 43 21 22, s_43_21, s_64_22]
  decide +kernel
theorem s_0_86 : terms 85 entries 0 86 = (401001735565994947577936817140054802083572711/138852885526648643799597168349056000000000000 : Rat) := by
  rw [terms_split 85 entries 0 43 43, s_0_43, s_43_43]
  decide +kernel
theorem cesaro : cesLo 85 = (401001735565994947577936817140054802083572711/138852885526648643799597168349056000000000000 : Rat) := by
  rw [ces_terms_cap 85 700 (by decide), primes_eq, entries_eq]
  exact s_0_86
end FM06.Chunk0MidSum_85
namespace FM06.Lower.C0.Chunk0Mid.N85
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨85, (9667393/1048576 : Rat), (4833697/524288 : Rat), (45491249443089/10240000000000 : Rat), (177727269327/40000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (401001735565994947577936817140054802083572711/138852885526648643799597168349056000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1049359849183/160000000000 : Rat)
theorem core_eq : coreData 85 = base := by
  unfold coreData; simp only [show 85<NP by decide,ite_true,FM06.Chunk0MidSum_85.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((291893925485+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,205992210122), (3,129458652544), (5,82539389170), (7,69474638341), (11,54850107882), (13,50199294994), (17,43484783158), (19,40953381630), (23,36922502062), (29,32526331239), (31,31353870654), (37,28430612152), (41,26850546055), (43,26145752655), (47,24874036511), (53,23243220483), (59,21870623944), (61,21457215063), (67,20335620501), (71,19667097083), (73,19354088614), (79,18486754107), (83,17961965056)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 679 705 291893925485 weights = [680, 682, 684, 690, 696, 700, 702] := by decide +kernel
theorem family (q : Nat) (lo : 679≤q) (hi : q<705) :
    sumDiv q (wList anchor) 0 ≤ 291893925485 ∨ Ankeny.Checker.checkGen q 85=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=291893925485) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q680.fallback
    · exact Q682.fallback
    · exact Q684.fallback
    · exact Q690.fallback
    · exact Q696.fallback
    · exact Q700.fallback
    · exact Q702.fallback
def rowData : List FM06.LowerRows.Row := [⟨679,680,9633,9635⟩, ⟨680,681,9635,9637⟩, ⟨681,682,9637,9639⟩, ⟨682,683,9639,9641⟩, ⟨683,684,9641,9643⟩, ⟨684,685,9643,9646⟩, ⟨685,686,9646,9648⟩, ⟨686,687,9648,9650⟩, ⟨687,688,9650,9652⟩, ⟨688,689,9652,9654⟩, ⟨689,690,9654,9656⟩, ⟨690,691,9656,9658⟩, ⟨691,692,9658,9661⟩, ⟨692,693,9661,9663⟩, ⟨693,694,9663,9665⟩, ⟨694,695,9665,9667⟩, ⟨695,696,9667,9669⟩, ⟨696,697,9669,9671⟩, ⟨697,698,9671,9673⟩, ⟨698,699,9673,9675⟩, ⟨699,700,9675,9678⟩, ⟨700,701,9678,9680⟩, ⟨701,702,9680,9682⟩, ⟨702,703,9682,9684⟩, ⟨703,704,9684,9686⟩, ⟨704,705,9686,9688⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 679 705) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Mid.N85
namespace FM06.Chunk0MidSum_86
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_21 : terms 86 entries 0 21 = (145643266684456514999/64711628800000000000 : Rat) := by
  decide +kernel
theorem s_21_22 : terms 86 entries 21 22 = (907034414855241424489607/2071728210432000000000000 : Rat) := by
  decide +kernel
theorem s_0_43 : terms 86 entries 0 43 = (163712272262262541172491058281/60894307289227776000000000000 : Rat) := by
  rw [terms_split 86 entries 0 21 22, s_0_21, s_21_22]
  decide +kernel
theorem s_43_22 : terms 86 entries 43 22 = (702736427211313512291/4115496232960000000000 : Rat) := by
  decide +kernel
theorem s_65_22 : terms 86 entries 65 22 = (22764941260662642789161/563964976575360000000000 : Rat) := by
  decide +kernel
theorem s_43_44 : terms 86 entries 43 44 = (17805514633455428142447713134691/84338507871267032033280000000000 : Rat) := by
  rw [terms_split 86 entries 43 22 22, s_43_22, s_65_22]
  decide +kernel
theorem s_0_87 : terms 86 entries 0 87 = (37452634976702530637066375594582872585708483/12916547490851036632520666823168000000000000 : Rat) := by
  rw [terms_split 86 entries 0 43 44, s_0_43, s_43_44]
  decide +kernel
theorem cesaro : cesLo 86 = (37452634976702530637066375594582872585708483/12916547490851036632520666823168000000000000 : Rat) := by
  rw [ces_terms_cap 86 700 (by decide), primes_eq, entries_eq]
  exact s_0_87
end FM06.Chunk0MidSum_86
namespace FM06.Lower.C0.Chunk0Mid.N86
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨86, (9724093/1048576 : Rat), (4862047/524288 : Rat), (2280454223187/512000000000 : Rat), (712750249507/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (37452634976702530637066375594582872585708483/12916547490851036632520666823168000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (211084977403/32000000000 : Rat)
theorem core_eq : coreData 86 = base := by
  unfold coreData; simp only [show 86<NP by decide,ite_true,FM06.Chunk0MidSum_86.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((294810811036+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,206849826661), (3,130060062609), (5,82902646054), (7,69794053256), (11,55119883692), (13,50453089470), (17,43715254691), (19,41174961697), (23,37129775376), (29,32717745121), (31,31540996158), (37,28606921568), (41,27020918359), (43,26313455228), (47,25036880892), (53,23399746735), (59,22021751560), (61,21606696525), (67,20480602686), (71,19809362367), (73,19495073610), (79,18624157817), (83,18097178142)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 705 732 294810811036 weights = [708, 710, 714, 720, 726, 728, 730] := by decide +kernel
theorem family (q : Nat) (lo : 705≤q) (hi : q<732) :
    sumDiv q (wList anchor) 0 ≤ 294810811036 ∨ Ankeny.Checker.checkGen q 86=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=294810811036) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q708.fallback
    · exact Q710.fallback
    · exact Q714.fallback
    · exact Q720.fallback
    · exact Q726.fallback
    · exact Q728.fallback
    · exact Q730.fallback
def rowData : List FM06.LowerRows.Row := [⟨705,706,9688,9690⟩, ⟨706,707,9690,9692⟩, ⟨707,708,9692,9694⟩, ⟨708,709,9694,9696⟩, ⟨709,710,9696,9698⟩, ⟨710,711,9698,9701⟩, ⟨711,712,9701,9703⟩, ⟨712,713,9703,9705⟩, ⟨713,714,9705,9707⟩, ⟨714,715,9707,9709⟩, ⟨715,716,9709,9711⟩, ⟨716,717,9711,9713⟩, ⟨717,718,9713,9715⟩, ⟨718,719,9715,9717⟩, ⟨719,720,9717,9719⟩, ⟨720,721,9719,9721⟩, ⟨721,722,9721,9723⟩, ⟨722,723,9723,9725⟩, ⟨723,724,9725,9727⟩, ⟨724,725,9727,9729⟩, ⟨725,726,9729,9731⟩, ⟨726,727,9731,9733⟩, ⟨727,728,9733,9735⟩, ⟨728,729,9735,9738⟩, ⟨729,730,9738,9740⟩, ⟨730,731,9740,9742⟩, ⟨731,732,9742,9744⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 705 732) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Mid.N86
namespace FM06.Chunk0MidSum_87
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_22 : terms 87 entries 0 22 = (24584222970303614773/10910681600000000000 : Rat) := by
  decide +kernel
theorem s_22_22 : terms 87 entries 22 22 = (251098861613796480047483/517932052608000000000000 : Rat) := by
  decide +kernel
theorem s_0_44 : terms 87 entries 0 44 = (41682696104452288225594940389/15223576822306944000000000000 : Rat) := by
  rw [terms_split 87 entries 0 22 22, s_0_22, s_22_22]
  decide +kernel
theorem s_44_22 : terms 87 entries 44 22 = (718954456911345009/5551134453760000000 : Rat) := by
  decide +kernel
theorem s_66_22 : terms 87 entries 66 22 = (132033567789291494141777/3042787780592640000000000 : Rat) := by
  decide +kernel
theorem s_44_44 : terms 87 entries 44 44 = (4917433195548981134164966717781/28439729398450510801920000000000 : Rat) := by
  rw [terms_split 87 entries 44 22 22, s_44_22, s_66_22]
  decide +kernel
theorem s_0_88 : terms 87 entries 0 88 = (50524101363237656039958475599826254646366817/17356610690831080474949646043632000000000000 : Rat) := by
  rw [terms_split 87 entries 0 44 44, s_0_44, s_44_44]
  decide +kernel
theorem cesaro : cesLo 87 = (50524101363237656039958475599826254646366817/17356610690831080474949646043632000000000000 : Rat) := by
  rw [ces_terms_cap 87 700 (by decide), primes_eq, entries_eq]
  exact s_0_88
end FM06.Chunk0MidSum_87
namespace FM06.Lower.C0.Chunk0Mid.N87
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨87, (9780465/1048576 : Rat), (4890233/524288 : Rat), (45726919484391/10240000000000 : Rat), (357295710853/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (50524101363237656039958475599826254646366817/17356610690831080474949646043632000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (530799114547/80000000000 : Rat)
theorem core_eq : coreData 87 = base := by
  unfold coreData; simp only [show 87<NP by decide,ite_true,FM06.Chunk0MidSum_87.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((297629401895+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,207707136762), (3,130661951443), (5,83265875464), (7,70113556363), (11,55389872919), (13,50707135940), (17,43946032580), (19,41396868137), (23,37337406227), (29,32909549547), (31,31728520777), (37,28783651097), (41,27191721828), (43,26481593845), (47,25200169999), (53,23556728590), (59,22173343750), (61,21756645196), (67,20626059213), (71,19952106155), (73,19636539044), (79,18762047253), (83,18232880112)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 732 761 297629401895 weights = [732, 738, 740, 742, 744, 748, 750, 756, 760] := by decide +kernel
theorem family (q : Nat) (lo : 732≤q) (hi : q<761) :
    sumDiv q (wList anchor) 0 ≤ 297629401895 ∨ Ankeny.Checker.checkGen q 87=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=297629401895) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q732.fallback
    · exact Q738.fallback
    · exact Q740.fallback
    · exact Q742.fallback
    · exact Q744.fallback
    · exact Q748.fallback
    · exact Q750.fallback
    · exact Q756.fallback
    · exact Q760.fallback
def rowData : List FM06.LowerRows.Row := [⟨732,733,9744,9746⟩, ⟨733,734,9746,9748⟩, ⟨734,735,9748,9750⟩, ⟨735,736,9750,9752⟩, ⟨736,737,9752,9754⟩, ⟨737,738,9754,9756⟩, ⟨738,739,9756,9758⟩, ⟨739,740,9758,9760⟩, ⟨740,741,9760,9762⟩, ⟨741,742,9762,9764⟩, ⟨742,743,9764,9766⟩, ⟨743,744,9766,9768⟩, ⟨744,745,9768,9770⟩, ⟨745,746,9770,9772⟩, ⟨746,747,9772,9774⟩, ⟨747,748,9774,9776⟩, ⟨748,749,9776,9777⟩, ⟨749,750,9777,9779⟩, ⟨750,751,9779,9781⟩, ⟨751,752,9781,9783⟩, ⟨752,753,9783,9785⟩, ⟨753,754,9785,9787⟩, ⟨754,755,9787,9789⟩, ⟨755,756,9789,9791⟩, ⟨756,757,9791,9793⟩, ⟨757,758,9793,9795⟩, ⟨758,759,9795,9797⟩, ⟨759,760,9797,9799⟩, ⟨760,761,9799,9801⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 732 761) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Mid.N87
