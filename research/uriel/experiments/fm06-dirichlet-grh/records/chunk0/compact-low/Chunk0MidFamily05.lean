import FamilyRows
import Chunk0MidLift05
namespace FM06.Chunk0MidSum_79
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_20 : terms 79 entries 0 20 = (66304384361450149763/29722201600000000000 : Rat) := by
  decide +kernel
theorem s_20_20 : terms 79 entries 20 20 = (8655879773398757151889/23208526464000000000000 : Rat) := by
  decide +kernel
theorem s_0_40 : terms 79 entries 0 40 = (1776205362719801937746474987/682168218356352000000000000 : Rat) := by
  rw [terms_split 79 entries 0 20 20, s_0_20, s_20_20]
  decide +kernel
theorem s_40_20 : terms 79 entries 40 20 = (18992428867316769901677/109263051627520000000000 : Rat) := by
  decide +kernel
theorem s_60_20 : terms 79 entries 60 20 = (321180946009705195263/8568067886080000000000 : Rat) := by
  decide +kernel
theorem s_40_40 : terms 79 entries 40 40 = (15283638108060789314226889647/72328455963896174560000000000 : Rat) := by
  rw [terms_split 79 entries 40 20 20, s_40_20, s_60_20]
  decide +kernel
theorem s_0_80 : terms 79 entries 0 80 = (1569803385380814890495324595529358179470089/557642110548789734134928386944000000000000 : Rat) := by
  rw [terms_split 79 entries 0 40 40, s_0_40, s_40_40]
  decide +kernel
theorem cesaro : cesLo 79 = (1569803385380814890495324595529358179470089/557642110548789734134928386944000000000000 : Rat) := by
  rw [ces_terms_cap 79 700 (by decide), primes_eq, entries_eq]
  exact s_0_80
end FM06.Chunk0MidSum_79
namespace FM06.Lower.C0.Chunk0Mid.N79
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨79, (9319947/1048576 : Rat), (2329987/262144 : Rat), (8948530097673/2048000000000 : Rat), (87401527329/20000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1569803385380814890495324595529358179470089/557642110548789734134928386944000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (506105746231/80000000000 : Rat)
theorem core_eq : coreData 79 = base := by
  unfold coreData; simp only [show 79<NP by decide,ite_true,FM06.Chunk0MidSum_79.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((274198853932+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,200682167791), (3,125724155489), (5,80287907427), (7,67493343063), (11,53175138647), (13,48623072970), (17,42052810984), (19,39576453358), (23,35634216876), (29,31336420419), (31,30190585796), (37,27334527315), (41,25791382598), (43,25103198053), (47,23861719763), (53,22270258340), (59,20931312220), (61,20528171195), (67,19434646044), (71,18783082898), (73,18478068499), (79,17633104472)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 537 559 274198853932 weights = [540, 546, 550, 552, 558] := by decide +kernel
theorem family (q : Nat) (lo : 537≤q) (hi : q<559) :
    sumDiv q (wList anchor) 0 ≤ 274198853932 ∨ Ankeny.Checker.checkGen q 79=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=274198853932) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q540.fallback
    · exact Q546.fallback
    · exact Q550.fallback
    · exact Q552.fallback
    · exact Q558.fallback
def rowData : List FM06.LowerRows.Row := [⟨537,538,9286,9289⟩, ⟨538,539,9289,9291⟩, ⟨539,540,9291,9294⟩, ⟨540,541,9294,9297⟩, ⟨541,542,9297,9300⟩, ⟨542,543,9300,9302⟩, ⟨543,544,9302,9305⟩, ⟨544,545,9305,9308⟩, ⟨545,546,9308,9310⟩, ⟨546,547,9310,9313⟩, ⟨547,548,9313,9316⟩, ⟨548,549,9316,9319⟩, ⟨549,550,9319,9321⟩, ⟨550,551,9321,9324⟩, ⟨551,552,9324,9327⟩, ⟨552,553,9327,9329⟩, ⟨553,554,9329,9332⟩, ⟨554,555,9332,9335⟩, ⟨555,556,9335,9337⟩, ⟨556,557,9337,9340⟩, ⟨557,558,9340,9343⟩, ⟨558,559,9343,9345⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 537 559) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Mid.N79
namespace FM06.Chunk0MidSum_80
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_20 : terms 80 entries 0 20 = (26894167972053094633/12039372800000000000 : Rat) := by
  decide +kernel
theorem s_20_20 : terms 80 entries 20 20 = (3531388470964333777127/9400922112000000000000 : Rat) := by
  decide +kernel
theorem s_0_40 : terms 80 entries 0 40 = (721058790712592102587554421/276321303638016000000000000 : Rat) := by
  rw [terms_split 80 entries 0 20 20, s_0_20, s_20_20]
  decide +kernel
theorem s_40_20 : terms 80 entries 40 20 = (39212060611739912278443/221292256460800000000000 : Rat) := by
  decide +kernel
theorem s_60_21 : terms 80 entries 60 21 = (28072955729746959265077/685445430886400000000000 : Rat) := by
  decide +kernel
theorem s_40_41 : terms 80 entries 40 41 = (80786268312786979177935279009183/370321694535148413747200000000000 : Rat) := by
  rw [terms_split 80 entries 40 20 21, s_40_20, s_60_21]
  decide +kernel
theorem s_0_81 : terms 80 entries 0 81 = (6307257084707900653104398677086889768338371/2230568442195158936539713547776000000000000 : Rat) := by
  rw [terms_split 80 entries 0 40 41, s_0_40, s_40_41]
  decide +kernel
theorem cesaro : cesLo 80 = (6307257084707900653104398677086889768338371/2230568442195158936539713547776000000000000 : Rat) := by
  rw [ces_terms_cap 80 700 (by decide), primes_eq, entries_eq]
  exact s_0_81
end FM06.Chunk0MidSum_80
namespace FM06.Lower.C0.Chunk0Mid.N80
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨80, (2344687/262144 : Rat), (9378749/1048576 : Rat), (44867416980819/10240000000000 : Rat), (350580847539/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (6307257084707900653104398677086889768338371/2230568442195158936539713547776000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1018384834541/160000000000 : Rat)
theorem core_eq : coreData 80 = base := by
  unfold coreData; simp only [show 80<NP by decide,ite_true,FM06.Chunk0MidSum_80.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((277239569123+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,201567677763), (3,126345027055), (5,80663099164), (7,67823205193), (11,53453623231), (13,48885000118), (17,42290556177), (19,39804972907), (23,35847882140), (29,31533604765), (31,30383310364), (37,27515997681), (41,25966670877), (43,25275705596), (47,24029165256), (53,22431116661), (59,21086538983), (61,20681679845), (67,19583458049), (71,18929057450), (73,18622705711), (79,17773999624)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 559 581 277239569123 weights = [560, 564, 570, 572, 574, 576, 580] := by decide +kernel
theorem family (q : Nat) (lo : 559≤q) (hi : q<581) :
    sumDiv q (wList anchor) 0 ≤ 277239569123 ∨ Ankeny.Checker.checkGen q 80=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=277239569123) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q560.fallback
    · exact Q564.fallback
    · exact Q570.fallback
    · exact Q572.fallback
    · exact Q574.fallback
    · exact Q576.fallback
    · exact Q580.fallback
def rowData : List FM06.LowerRows.Row := [⟨559,560,9345,9348⟩, ⟨560,561,9348,9351⟩, ⟨561,562,9351,9353⟩, ⟨562,563,9353,9356⟩, ⟨563,564,9356,9358⟩, ⟨564,565,9358,9361⟩, ⟨565,566,9361,9364⟩, ⟨566,567,9364,9366⟩, ⟨567,568,9366,9369⟩, ⟨568,569,9369,9371⟩, ⟨569,570,9371,9374⟩, ⟨570,571,9374,9377⟩, ⟨571,572,9377,9379⟩, ⟨572,573,9379,9382⟩, ⟨573,574,9382,9384⟩, ⟨574,575,9384,9387⟩, ⟨575,576,9387,9390⟩, ⟨576,577,9390,9392⟩, ⟨577,578,9392,9395⟩, ⟨578,579,9395,9397⟩, ⟨579,580,9397,9400⟩, ⟨580,581,9400,9402⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 559 581) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Mid.N80
namespace FM06.Chunk0MidSum_81
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_20 : terms 81 entries 0 20 = (420780589498860021/188115200000000000 : Rat) := by
  decide +kernel
theorem s_20_21 : terms 81 entries 20 21 = (500059032301272874097/1322004672000000000000 : Rat) := by
  decide +kernel
theorem s_0_41 : terms 81 entries 0 41 = (101616032824619920843960951/38857683324096000000000000 : Rat) := by
  rw [terms_split 81 entries 0 20 21, s_0_20, s_20_21]
  decide +kernel
theorem s_41_20 : terms 81 entries 41 20 = (374437624896724858829/2074614904320000000000 : Rat) := by
  decide +kernel
theorem s_61_21 : terms 81 entries 61 21 = (10257538908242402701459/231337832924160000000000 : Rat) := by
  decide +kernel
theorem s_41_41 : terms 81 entries 41 41 = (14049743725203101263856567327189/62491785952806294819840000000000 : Rat) := by
  rw [terms_split 81 entries 41 20 21, s_41_20, s_61_21]
  decide +kernel
theorem s_0_82 : terms 81 entries 0 82 = (4750956146045616658335011260616899798348067/1672926331646369202404785160832000000000000 : Rat) := by
  rw [terms_split 81 entries 0 41 41, s_0_41, s_41_41]
  decide +kernel
theorem cesaro : cesLo 81 = (4750956146045616658335011260616899798348067/1672926331646369202404785160832000000000000 : Rat) := by
  rw [ces_terms_cap 81 700 (by decide), primes_eq, entries_eq]
  exact s_0_82
end FM06.Chunk0MidSum_81
namespace FM06.Lower.C0.Chunk0Mid.N81
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨81, (9/1 : Rat), (9437185/1048576 : Rat), (11249778736269/2560000000000 : Rat), (703219475771/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (4750956146045616658335011260616899798348067/1672926331646369202404785160832000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1024666480867/160000000000 : Rat)
theorem core_eq : coreData 81 = base := by
  unfold coreData; simp only [show 81<NP by decide,ite_true,FM06.Chunk0MidSum_81.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((280162919053+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,202479368463), (3,126989336274), (5,81050231191), (7,68164350819), (11,53742552392), (13,49157072850), (17,42537978453), (19,40042979137), (23,36070710421), (29,31739567737), (31,30584703714), (37,27705849556), (41,26150175075), (43,25456353103), (47,24204609218), (53,22599782532), (59,21249404817), (61,20842774543), (67,19739709971), (71,19082381261), (73,18774649032), (79,17922078091)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 581 604 280162919053 weights = [582, 588, 590, 594, 598, 600, 602] := by decide +kernel
theorem family (q : Nat) (lo : 581≤q) (hi : q<604) :
    sumDiv q (wList anchor) 0 ≤ 280162919053 ∨ Ankeny.Checker.checkGen q 81=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=280162919053) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q582.fallback
    · exact Q588.fallback
    · exact Q590.fallback
    · exact Q594.fallback
    · exact Q598.fallback
    · exact Q600.fallback
    · exact Q602.fallback
def rowData : List FM06.LowerRows.Row := [⟨581,582,9402,9405⟩, ⟨582,583,9405,9407⟩, ⟨583,584,9407,9410⟩, ⟨584,585,9410,9412⟩, ⟨585,586,9412,9415⟩, ⟨586,587,9415,9417⟩, ⟨587,588,9417,9420⟩, ⟨588,589,9420,9422⟩, ⟨589,590,9422,9425⟩, ⟨590,591,9425,9427⟩, ⟨591,592,9427,9430⟩, ⟨592,593,9430,9432⟩, ⟨593,594,9432,9435⟩, ⟨594,595,9435,9437⟩, ⟨595,596,9437,9440⟩, ⟨596,597,9440,9442⟩, ⟨597,598,9442,9445⟩, ⟨598,599,9445,9447⟩, ⟨599,600,9447,9450⟩, ⟨600,601,9450,9452⟩, ⟨601,602,9452,9455⟩, ⟨602,603,9455,9457⟩, ⟨603,604,9457,9460⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 581 604) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Mid.N81
