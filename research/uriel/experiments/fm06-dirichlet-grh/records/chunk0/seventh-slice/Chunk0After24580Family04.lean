import FamilyRows
import Chunk0After24580Lift04
namespace FM06.Chunk0After24580Sum_216
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_27 : terms 216 entries 0 27 = (31951574811115825691563/12460750848000000000000 : Rat) := by
  decide +kernel
theorem s_27_27 : terms 216 entries 27 27 = (8772839632129874314442921/14035508249978880000000000 : Rat) := by
  decide +kernel
theorem s_0_54 : terms 216 entries 0 54 = (96067012639623271699548012110493/30122384005738006528000000000000 : Rat) := by
  rw [terms_split 216 entries 0 27 27, s_0_27, s_27_27]
  decide +kernel
theorem s_54_27 : terms 216 entries 54 27 = (2133531897493712619931479/8088256084459520000000000 : Rat) := by
  decide +kernel
theorem s_81_27 : terms 216 entries 81 27 = (32694496797388596222332717/196016850915901440000000000 : Rat) := by
  decide +kernel
theorem s_54_54 : terms 216 entries 54 54 = (52082036325467375460851862460796423/120959052053614384289339904000000000 : Rat) := by
  rw [terms_split 216 entries 54 27 27, s_54_27, s_81_27]
  decide +kernel
theorem s_0_108 : terms 216 entries 0 108 = (25759784922867083286399246081104933798342189097667834681/7116357451033251761311318042691541035083776000000000000 : Rat) := by
  rw [terms_split 216 entries 0 54 54, s_0_54, s_54_54]
  decide +kernel
theorem s_108_27 : terms 216 entries 108 27 = (3045759081175966609246693/34622933283840000000000000 : Rat) := by
  decide +kernel
theorem s_135_27 : terms 216 entries 135 27 = (1363809307867476857754349/24797088552591360000000000 : Rat) := by
  decide +kernel
theorem s_108_54 : terms 216 entries 108 54 = (499450831396302890885879049230200523/3493440521605807488714240000000000000 : Rat) := by
  rw [terms_split 216 entries 108 27 27, s_108_27, s_135_27]
  decide +kernel
theorem s_162_27 : terms 216 entries 162 27 = (1225942269984554481991163/36629718774005760000000000 : Rat) := by
  decide +kernel
theorem s_189_28 : terms 216 entries 189 28 = (1250526182191641370067683/112407397126594560000000000 : Rat) := by
  decide +kernel
theorem s_162_55 : terms 216 entries 162 55 = (1494233414466500123447742551810566697/33507904824748875941778309120000000000 : Rat) := by
  rw [terms_split 216 entries 162 27 28, s_162_27, s_189_28]
  decide +kernel
theorem s_108_109 : terms 216 entries 108 109 = (119116571624911523034335170713643516384600874985266479400743/635079603455341072798216496233793621818198947840000000000000 : Rat) := by
  rw [terms_split 216 entries 108 54 55, s_108_54, s_162_55]
  decide +kernel
theorem s_0_217 : terms 216 entries 0 217 = (107717285756796975830660507319064764508354167734560190763145208155047034897545861598670866595130607/28291851137123518282637876208882195252034884232378907082299754300913005220644443919360000000000000 : Rat) := by
  rw [terms_split 216 entries 0 108 109, s_0_108, s_108_109]
  decide +kernel
theorem cesaro : cesLo 216 = (107717285756796975830660507319064764508354167734560190763145208155047034897545861598670866595130607/28291851137123518282637876208882195252034884232378907082299754300913005220644443919360000000000000 : Rat) := by
  rw [ces_terms_cap 216 700 (by decide), primes_eq, entries_eq]
  exact s_0_217
end FM06.Chunk0After24580Sum_216
namespace FM06.Lower.C0.Chunk0After24580.N216
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨216, (1926357/131072 : Rat), (15410857/1048576 : Rat), (55042817587623/10240000000000 : Rat), (430076164837/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (107717285756796975830660507319064764508354167734560190763145208155047034897545861598670866595130607/28291851137123518282637876208882195252034884232378907082299754300913005220644443919360000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1663661538167/160000000000 : Rat)
theorem core_eq : coreData 216 = base := by
  unfold coreData; simp only [show 216<NP by decide,ite_true,FM06.Chunk0After24580Sum_216.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((628925765349+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,290226769148), (3,187842029136), (5,118048962039), (7,100611943129), (11,81077579981), (13,74858351318), (17,65868607088), (19,62474834915), (23,57063730412), (29,51148442683), (31,49567727984), (37,45619132428), (41,43479608999), (43,42523881348), (47,40796926971), (53,38577010527), (59,36703322215), (61,36137822562), (67,34601049101), (71,33682846953), (73,33252364799), (79,32057318449), (83,31332624658), (89,30337016409), (97,29152688671), (101,28611409859), (103,28355936191), (107,27857693359), (109,27620891124), (113,27164251378), (127,25730249117), (131,25361684900), (137,24839712091), (139,24674193423), (149,23887604128), (151,23738579501), (157,23312824241), (163,22906017975), (167,22650552857), (173,22276560877), (179,21924635075), (181,21812043599), (191,21266114653), (193,21163462478), (197,20961107380), (199,20861351584), (211,20291229173)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 32616 32771 628925765349 weights = [32640, 32670, 32718, 32760] := by decide +kernel
theorem family (q : Nat) (lo : 32616≤q) (hi : q<32771) :
    sumDiv q (wList anchor) 0 ≤ 628925765349 ∨ Ankeny.Checker.checkGen q 216=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=628925765349) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q32640.fallback
    · exact Q32670.fallback
    · exact Q32718.fallback
    · exact Q32760.fallback
def rowData : List FM06.LowerRows.Row := [⟨32616,32647,15353,15354⟩, ⟨32647,32678,15354,15355⟩, ⟨32678,32709,15355,15357⟩, ⟨32709,32740,15357,15358⟩, ⟨32740,32771,15358,15360⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 32616 32771) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After24580.N216
