import FamilyRows
import Chunk0MidLift08
namespace FM06.Chunk0MidSum_88
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_22 : terms 88 entries 0 22 = (149367408959186862277/66216550400000000000 : Rat) := by
  decide +kernel
theorem s_22_22 : terms 88 entries 22 22 = (44484178971319992595362283/91156041259008000000000000 : Rat) := by
  decide +kernel
theorem s_0_44 : terms 88 entries 0 44 = (668312991214641547016362248199/243577229156911104000000000000 : Rat) := by
  rw [terms_split 88 entries 0 22 22, s_0_22, s_22_22]
  decide +kernel
theorem s_44_22 : terms 88 entries 44 22 = (555669974837779211811/4211205447680000000000 : Rat) := by
  decide +kernel
theorem s_66_23 : terms 88 entries 66 23 = (213981173282573340112043/4616643529175040000000000 : Rat) := by
  decide +kernel
theorem s_44_45 : terms 88 entries 44 45 = (15387290821733938268921108564581/86299868519436032778240000000000 : Rat) := by
  rw [terms_split 88 entries 44 22 23, s_44_22, s_66_23]
  decide +kernel
theorem s_0_89 : terms 88 entries 0 89 = (71409176123330655267308667595532561524510233461/24438107852690161308729101629433856000000000000 : Rat) := by
  rw [terms_split 88 entries 0 44 45, s_0_44, s_44_45]
  decide +kernel
theorem cesaro : cesLo 88 = (71409176123330655267308667595532561524510233461/24438107852690161308729101629433856000000000000 : Rat) := by
  rw [ces_terms_cap 88 700 (by decide), primes_eq, entries_eq]
  exact s_0_89
end FM06.Chunk0MidSum_88
namespace FM06.Lower.C0.Chunk0Mid.N88
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨88, (4918257/524288 : Rat), (9836515/1048576 : Rat), (22922377252521/5120000000000 : Rat), (143286518781/32000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (71409176123330655267308667595532561524510233461/24438107852690161308729101629433856000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1067554962679/160000000000 : Rat)
theorem core_eq : coreData 88 = base := by
  unfold coreData; simp only [show 88<NP by decide,ite_true,FM06.Chunk0MidSum_88.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((300505986640+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,208564141353), (3,131264316005), (5,83629079052), (7,70433148991), (11,55660076546), (13,50961435279), (17,44177117553), (19,41619101621), (23,37545395201), (29,33101745012), (31,31916444979), (37,28960801152), (41,27362956842), (43,26650168874), (47,25363904176), (53,23714166359), (59,22325400801), (61,21907061358), (67,20771990344), (71,20095328696), (73,19778485162), (79,18900422646), (83,18369071186)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 761 790 300505986640 weights = [762, 768, 770, 774, 780, 786] := by decide +kernel
theorem family (q : Nat) (lo : 761≤q) (hi : q<790) :
    sumDiv q (wList anchor) 0 ≤ 300505986640 ∨ Ankeny.Checker.checkGen q 88=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=300505986640) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q762.fallback
    · exact Q768.fallback
    · exact Q770.fallback
    · exact Q774.fallback
    · exact Q780.fallback
    · exact Q786.fallback
def rowData : List FM06.LowerRows.Row := [⟨761,762,9801,9803⟩, ⟨762,763,9803,9805⟩, ⟨763,764,9805,9807⟩, ⟨764,765,9807,9809⟩, ⟨765,766,9809,9811⟩, ⟨766,767,9811,9813⟩, ⟨767,768,9813,9815⟩, ⟨768,769,9815,9816⟩, ⟨769,770,9816,9818⟩, ⟨770,771,9818,9820⟩, ⟨771,772,9820,9822⟩, ⟨772,773,9822,9824⟩, ⟨773,774,9824,9826⟩, ⟨774,775,9826,9828⟩, ⟨775,776,9828,9830⟩, ⟨776,777,9830,9832⟩, ⟨777,778,9832,9834⟩, ⟨778,779,9834,9836⟩, ⟨779,780,9836,9837⟩, ⟨780,781,9837,9839⟩, ⟨781,782,9839,9841⟩, ⟨782,783,9841,9843⟩, ⟨783,784,9843,9845⟩, ⟨784,785,9845,9847⟩, ⟨785,786,9847,9849⟩, ⟨786,787,9849,9851⟩, ⟨787,788,9851,9852⟩, ⟨788,789,9852,9854⟩, ⟨789,790,9854,9856⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 761 790) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Mid.N88
namespace FM06.Chunk0MidSum_89
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_22 : terms 89 entries 0 22 = (37807370024138008979/16742252800000000000 : Rat) := by
  decide +kernel
theorem s_22_23 : terms 89 entries 22 23 = (11319289005459849415615631/23047976341056000000000000 : Rat) := by
  decide +kernel
theorem s_0_45 : terms 89 entries 0 45 = (1862524171136853970776612458173/677449168592659008000000000000 : Rat) := by
  rw [terms_split 89 entries 0 22 23, s_0_22, s_22_23]
  decide +kernel
theorem s_45_22 : terms 89 entries 45 22 = (71515513374006208359/532382506880000000000 : Rat) := by
  decide +kernel
theorem s_67_23 : terms 89 entries 67 23 = (459823989762418878022841/9338210774922240000000000 : Rat) := by
  decide +kernel
theorem s_45_45 : terms 89 entries 45 45 = (16022282056820933135347316975819/87280548843520533150720000000000 : Rat) := by
  rw [terms_split 89 entries 45 22 23, s_45_22, s_67_23]
  decide +kernel
theorem s_0_90 : terms 89 entries 0 90 = (36244401574517246663497568578053488290638928829/12357906811871729298164147983065984000000000000 : Rat) := by
  rw [terms_split 89 entries 0 45 45, s_0_45, s_45_45]
  decide +kernel
theorem cesaro : cesLo 89 = (36244401574517246663497568578053488290638928829/12357906811871729298164147983065984000000000000 : Rat) := by
  rw [ces_terms_cap 89 700 (by decide), primes_eq, entries_eq]
  exact s_0_90
end FM06.Chunk0MidSum_89
namespace FM06.Lower.C0.Chunk0Mid.N89
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨89, (4946123/524288 : Rat), (9892247/1048576 : Rat), (45962589525693/10240000000000 : Rat), (89784220763/20000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (36244401574517246663497568578053488290638928829/12357906811871729298164147983065984000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (134188962033/20000000000 : Rat)
theorem core_eq : coreData 89 = base := by
  unfold coreData; simp only [show 89<NP by decide,ite_true,FM06.Chunk0MidSum_89.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((303338268609+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,209420849772), (3,131867157887), (5,83992261649), (7,70752835035), (11,55930497452), (13,51215990056), (17,44408511737), (19,41841664113), (23,37753744009), (29,33294332958), (31,32104770140), (37,29138372935), (41,27534624517), (43,26819181389), (47,25528084427), (53,23872060960), (59,22477923558), (61,22057945834), (67,20918396843), (71,20239030722), (73,19920912679), (79,19039284668), (83,18505752010), (89,17774239931)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 790 820 303338268609 weights = [790, 792, 798, 804, 810, 812, 816] := by decide +kernel
theorem family (q : Nat) (lo : 790≤q) (hi : q<820) :
    sumDiv q (wList anchor) 0 ≤ 303338268609 ∨ Ankeny.Checker.checkGen q 89=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=303338268609) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q790.fallback
    · exact Q792.fallback
    · exact Q798.fallback
    · exact Q804.fallback
    · exact Q810.fallback
    · exact Q812.fallback
    · exact Q816.fallback
def rowData : List FM06.LowerRows.Row := [⟨790,791,9856,9858⟩, ⟨791,792,9858,9860⟩, ⟨792,793,9860,9862⟩, ⟨793,794,9862,9864⟩, ⟨794,795,9864,9866⟩, ⟨795,796,9866,9867⟩, ⟨796,797,9867,9869⟩, ⟨797,798,9869,9871⟩, ⟨798,799,9871,9873⟩, ⟨799,800,9873,9875⟩, ⟨800,801,9875,9877⟩, ⟨801,802,9877,9878⟩, ⟨802,803,9878,9880⟩, ⟨803,804,9880,9882⟩, ⟨804,805,9882,9884⟩, ⟨805,806,9884,9886⟩, ⟨806,807,9886,9888⟩, ⟨807,808,9888,9890⟩, ⟨808,809,9890,9891⟩, ⟨809,810,9891,9893⟩, ⟨810,811,9893,9895⟩, ⟨811,812,9895,9897⟩, ⟨812,813,9897,9899⟩, ⟨813,814,9899,9900⟩, ⟨814,815,9900,9902⟩, ⟨815,816,9902,9904⟩, ⟨816,817,9904,9906⟩, ⟨817,818,9906,9908⟩, ⟨818,819,9908,9909⟩, ⟨819,820,9909,9911⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 790 820) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Mid.N89
namespace FM06.Chunk0MidSum_90
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_22 : terms 90 entries 0 22 = (3402034471864826879/1504921600000000000 : Rat) := by
  decide +kernel
theorem s_22_23 : terms 90 entries 22 23 = (341260244980435575774539/690576070144000000000000 : Rat) := by
  decide +kernel
theorem s_0_45 : terms 90 entries 0 45 = (55916670116546479622466036557/20298102429742592000000000000 : Rat) := by
  rw [terms_split 90 entries 0 22 23, s_0_22, s_22_23]
  decide +kernel
theorem s_45_23 : terms 90 entries 45 23 = (29374772603897341983433/192375521587200000000000 : Rat) := by
  decide +kernel
theorem s_68_23 : terms 90 entries 68 23 = (6375134503560911383621/174220350278400000000000 : Rat) := by
  decide +kernel
theorem s_45_46 : terms 90 entries 45 46 = (330422031130751491692619759153177/1745610976870410663014400000000000 : Rat) := by
  rw [terms_split 90 entries 45 23 23, s_45_23, s_68_23]
  decide +kernel
theorem s_0_91 : terms 90 entries 0 91 = (72764853082045751381069017658803623362221070893/24715813623743458596328295966131968000000000000 : Rat) := by
  rw [terms_split 90 entries 0 45 46, s_0_45, s_45_46]
  decide +kernel
theorem cesaro : cesLo 90 = (72764853082045751381069017658803623362221070893/24715813623743458596328295966131968000000000000 : Rat) := by
  rw [ces_terms_cap 90 700 (by decide), primes_eq, entries_eq]
  exact s_0_91
end FM06.Chunk0MidSum_90
namespace FM06.Lower.C0.Chunk0Mid.N90
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨90, (9947665/1048576 : Rat), (4973833/524288 : Rat), (46073493074541/10240000000000 : Rat), (90000829257/20000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (72764853082045751381069017658803623362221070893/24715813623743458596328295966131968000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1079468429849/160000000000 : Rat)
theorem core_eq : coreData 90 = base := by
  unfold coreData; simp only [show 90<NP by decide,ite_true,FM06.Chunk0MidSum_90.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((306219403052+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,210250318214), (3,132447075464), (5,84343216482), (7,71061180353), (11,56190665827), (13,51460668087), (17,44630605893), (19,42055156824), (23,37953408739), (29,33478686921), (31,32284988219), (37,29308166711), (41,27698701773), (43,26980689154), (47,25684918703), (53,24022822157), (59,22623499248), (61,22201941512), (67,21058074875), (71,20376103223), (73,20056757673), (79,19171697486), (83,18636066322), (89,17901648339)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 820 851 306219403052 weights = [820, 822, 828, 830, 834, 836, 840, 846, 850] := by decide +kernel
theorem family (q : Nat) (lo : 820≤q) (hi : q<851) :
    sumDiv q (wList anchor) 0 ≤ 306219403052 ∨ Ankeny.Checker.checkGen q 90=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=306219403052) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q820.fallback
    · exact Q822.fallback
    · exact Q828.fallback
    · exact Q830.fallback
    · exact Q834.fallback
    · exact Q836.fallback
    · exact Q840.fallback
    · exact Q846.fallback
    · exact Q850.fallback
def rowData : List FM06.LowerRows.Row := [⟨820,821,9911,9913⟩, ⟨821,822,9913,9915⟩, ⟨822,823,9915,9917⟩, ⟨823,824,9917,9918⟩, ⟨824,825,9918,9920⟩, ⟨825,826,9920,9922⟩, ⟨826,827,9922,9924⟩, ⟨827,828,9924,9926⟩, ⟨828,829,9926,9927⟩, ⟨829,830,9927,9929⟩, ⟨830,831,9929,9931⟩, ⟨831,832,9931,9933⟩, ⟨832,833,9933,9935⟩, ⟨833,834,9935,9936⟩, ⟨834,835,9936,9938⟩, ⟨835,836,9938,9940⟩, ⟨836,837,9940,9942⟩, ⟨837,838,9942,9943⟩, ⟨838,839,9943,9945⟩, ⟨839,840,9945,9947⟩, ⟨840,841,9947,9949⟩, ⟨841,842,9949,9950⟩, ⟨842,843,9950,9952⟩, ⟨843,844,9952,9954⟩, ⟨844,845,9954,9956⟩, ⟨845,846,9956,9957⟩, ⟨846,847,9957,9959⟩, ⟨847,848,9959,9961⟩, ⟨848,849,9961,9963⟩, ⟨849,850,9963,9964⟩, ⟨850,851,9964,9966⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 820 851) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Mid.N90
