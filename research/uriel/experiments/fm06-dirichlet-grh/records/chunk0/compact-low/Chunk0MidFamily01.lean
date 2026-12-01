import FamilyRows
import Chunk0MidLift01
namespace FM06.Chunk0MidSum_67
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_17 : terms 67 entries 0 17 = (304639019828956961/156083200000000000 : Rat) := by
  decide +kernel
theorem s_17_17 : terms 67 entries 17 17 = (45208322515442013518719/85914423744000000000000 : Rat) := by
  decide +kernel
theorem s_0_34 : terms 67 entries 0 34 = (38746671505811643695589323/15636425121408000000000000 : Rat) := by
  rw [terms_split 67 entries 0 17 17, s_0_17, s_17_17]
  decide +kernel
theorem s_34_17 : terms 67 entries 34 17 = (39825541753473593283/274116317440000000000 : Rat) := by
  decide +kernel
theorem s_51_17 : terms 67 entries 51 17 = (995342445051072483/32716925440000000000 : Rat) := by
  decide +kernel
theorem s_34_34 : terms 67 entries 34 34 = (18374637194322853943694879/104573730405455360000000000 : Rat) := by
  rw [terms_split 67 entries 34 17 17, s_34_17, s_51_17]
  decide +kernel
theorem s_0_68 : terms 67 entries 0 68 = (3614070511376893645750808228141134927/1361906404210429261521792000000000000 : Rat) := by
  rw [terms_split 67 entries 0 34 34, s_0_34, s_34_34]
  decide +kernel
theorem cesaro : cesLo 67 = (3614070511376893645750808228141134927/1361906404210429261521792000000000000 : Rat) := by
  rw [ces_terms_cap 67 700 (by decide), primes_eq, entries_eq]
  exact s_0_68
end FM06.Chunk0MidSum_67
namespace FM06.Lower.C0.Chunk0Mid.N67
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨67, (2145741/262144 : Rat), (8582965/1048576 : Rat), (43051371368433/10240000000000 : Rat), (168196495591/40000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (3614070511376893645750808228141134927/1361906404210429261521792000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (116643674019/20000000000 : Rat)
theorem core_eq : coreData 67 = base := by
  unfold coreData; simp only [show 67<NP by decide,ite_true,FM06.Chunk0MidSum_67.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((238136663313+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,189328887041), (3,117713785748), (5,75466517736), (7,63247303173), (11,49583198264), (13,45242530888), (17,38981682613), (19,36623614345), (23,32872195811), (29,28786644308), (31,27698366134), (37,24987762660), (41,23524682031), (43,22872541665), (47,21696745932), (53,20190899089), (59,18925257734), (61,18544515090), (67,17512243306)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 327 341 238136663313 weights = [330, 336, 340] := by decide +kernel
theorem family (q : Nat) (lo : 327≤q) (hi : q<341) :
    sumDiv q (wList anchor) 0 ≤ 238136663313 ∨ Ankeny.Checker.checkGen q 67=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=238136663313) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q330.fallback
    · exact Q336.fallback
    · exact Q340.fallback
def rowData : List FM06.LowerRows.Row := [⟨327,328,8553,8558⟩, ⟨328,329,8558,8562⟩, ⟨329,330,8562,8567⟩, ⟨330,331,8567,8571⟩, ⟨331,332,8571,8576⟩, ⟨332,333,8576,8580⟩, ⟨333,334,8580,8584⟩, ⟨334,335,8584,8589⟩, ⟨335,336,8589,8593⟩, ⟨336,337,8593,8598⟩, ⟨337,338,8598,8602⟩, ⟨338,339,8602,8606⟩, ⟨339,340,8606,8611⟩, ⟨340,341,8611,8615⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 327 341) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Mid.N67
namespace FM06.Chunk0MidSum_68
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_17 : terms 68 entries 0 17 = (9107494161512401/4659200000000000 : Rat) := by
  decide +kernel
theorem s_17_17 : terms 68 entries 17 17 = (10882091241469310254537/20516877312000000000000 : Rat) := by
  decide +kernel
theorem s_0_34 : terms 68 entries 0 34 = (4639827731323438555107127/1867035835392000000000000 : Rat) := by
  rw [terms_split 68 entries 0 17 17, s_0_17, s_17_17]
  decide +kernel
theorem s_34_17 : terms 68 entries 34 17 = (331605653912695289583/2225660846080000000000 : Rat) := by
  decide +kernel
theorem s_51_18 : terms 68 entries 51 18 = (76011556053664020303/2224750929920000000000 : Rat) := by
  decide +kernel
theorem s_34_35 : terms 68 entries 34 35 = (61291355635492386279804567/334635937297457152000000000 : Rat) := by
  rw [terms_split 68 entries 34 17 18, s_34_17, s_51_18]
  decide +kernel
theorem s_0_69 : terms 68 entries 0 69 = (14535838615560239503204008102674228233/5447625616841717046087168000000000000 : Rat) := by
  rw [terms_split 68 entries 0 34 35, s_0_34, s_34_35]
  decide +kernel
theorem cesaro : cesLo 68 = (14535838615560239503204008102674228233/5447625616841717046087168000000000000 : Rat) := by
  rw [ces_terms_cap 68 700 (by decide), primes_eq, entries_eq]
  exact s_0_69
end FM06.Chunk0MidSum_68
namespace FM06.Lower.C0.Chunk0Mid.N68
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨68, (8646779/1048576 : Rat), (2161695/262144 : Rat), (43203863748099/10240000000000 : Rat), (337584337899/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (14535838615560239503204008102674228233/5447625616841717046087168000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (23502021599/4000000000 : Rat)
theorem core_eq : coreData 68 = base := by
  unfold coreData; simp only [show 68<NP by decide,ite_true,FM06.Chunk0MidSum_68.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((241179344429+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,190316589091), (3,118412070200), (5,75886403616), (7,63617257891), (11,49896282178), (13,45537202888), (17,39249370664), (19,36880973480), (23,33112874018), (29,29008740611), (31,27915417003), (37,25192051784), (41,23721938061), (43,23066629847), (47,21885057888), (53,20371674547), (59,19099574578), (61,18716856732), (67,17679182021)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 341 356 241179344429 weights = [342, 348, 350, 354] := by decide +kernel
theorem family (q : Nat) (lo : 341≤q) (hi : q<356) :
    sumDiv q (wList anchor) 0 ≤ 241179344429 ∨ Ankeny.Checker.checkGen q 68=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=241179344429) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q342.fallback
    · exact Q348.fallback
    · exact Q350.fallback
    · exact Q354.fallback
def rowData : List FM06.LowerRows.Row := [⟨341,342,8615,8619⟩, ⟨342,343,8619,8624⟩, ⟨343,344,8624,8628⟩, ⟨344,345,8628,8632⟩, ⟨345,346,8632,8637⟩, ⟨346,347,8637,8641⟩, ⟨347,348,8641,8645⟩, ⟨348,349,8645,8649⟩, ⟨349,350,8649,8654⟩, ⟨350,351,8654,8658⟩, ⟨351,352,8658,8662⟩, ⟨352,353,8662,8666⟩, ⟨353,354,8666,8670⟩, ⟨354,355,8670,8674⟩, ⟨355,356,8674,8679⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 341 356) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Mid.N68
namespace FM06.Chunk0MidSum_69
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_17 : terms 69 entries 0 17 = (104890194384628769/53580800000000000 : Rat) := by
  decide +kernel
theorem s_17_18 : terms 69 entries 17 18 = (1370708783682525323039/2564609664000000000000 : Rat) := by
  decide +kernel
theorem s_0_35 : terms 69 entries 0 35 = (145399999734372506308811/58344869856000000000000 : Rat) := by
  rw [terms_split 69 entries 0 17 18, s_0_17, s_17_18]
  decide +kernel
theorem s_35_17 : terms 69 entries 35 17 = (57434495632933638817/376398525440000000000 : Rat) := by
  decide +kernel
theorem s_52_18 : terms 69 entries 52 18 = (5689011219260412283/150497857024000000000 : Rat) := by
  decide +kernel
theorem s_35_35 : terms 69 entries 35 35 = (915854614992530135109424803/4810391598650946560000000000 : Rat) := by
  rw [terms_split 69 entries 35 17 18, s_35_17, s_52_18]
  decide +kernel
theorem s_0_70 : terms 69 entries 0 70 = (3653272299518786504980175713122720577/1361906404210429261521792000000000000 : Rat) := by
  rw [terms_split 69 entries 0 35 35, s_0_35, s_35_35]
  decide +kernel
theorem cesaro : cesLo 69 = (3653272299518786504980175713122720577/1361906404210429261521792000000000000 : Rat) := by
  rw [ces_terms_cap 69 700 (by decide), primes_eq, entries_eq]
  exact s_0_70
end FM06.Chunk0MidSum_69
namespace FM06.Lower.C0.Chunk0Mid.N69
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨69, (4355063/524288 : Rat), (8710127/1048576 : Rat), (8671271225553/2048000000000 : Rat), (42346960577/10000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (3653272299518786504980175713122720577/1361906404210429261521792000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (946687423027/160000000000 : Rat)
theorem core_eq : coreData 69 = base := by
  unfold coreData; simp only [show 69<NP by decide,ite_true,FM06.Chunk0MidSum_69.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((244300621817+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,191304725281), (3,119111689008), (5,76306597941), (7,63987645996), (11,50209934751), (13,45832485218), (17,39517727770), (19,37139023292), (23,33354276567), (29,29231596911), (31,28133237126), (37,25397132846), (41,23919997967), (43,23261527176), (47,22074188370), (53,20553280278), (59,19274731387), (61,18890041186), (67,17846971252)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 356 371 244300621817 weights = [360, 364, 366, 370] := by decide +kernel
theorem family (q : Nat) (lo : 356≤q) (hi : q<371) :
    sumDiv q (wList anchor) 0 ≤ 244300621817 ∨ Ankeny.Checker.checkGen q 69=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=244300621817) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q360.fallback
    · exact Q364.fallback
    · exact Q366.fallback
    · exact Q370.fallback
def rowData : List FM06.LowerRows.Row := [⟨356,357,8679,8683⟩, ⟨357,358,8683,8687⟩, ⟨358,359,8687,8691⟩, ⟨359,360,8691,8695⟩, ⟨360,361,8695,8699⟩, ⟨361,362,8699,8703⟩, ⟨362,363,8703,8707⟩, ⟨363,364,8707,8711⟩, ⟨364,365,8711,8716⟩, ⟨365,366,8716,8720⟩, ⟨366,367,8720,8724⟩, ⟨367,368,8724,8728⟩, ⟨368,369,8728,8732⟩, ⟨369,370,8732,8736⟩, ⟨370,371,8736,8740⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 356 371) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Mid.N69
