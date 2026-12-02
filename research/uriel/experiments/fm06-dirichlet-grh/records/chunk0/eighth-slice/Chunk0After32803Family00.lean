import FamilyRows
import Chunk0After32803Lift00
namespace FM06.Chunk0After32803Sum_216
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
end FM06.Chunk0After32803Sum_216
namespace FM06.Lower.C0.Chunk0After32803.N216
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨216, (1926357/131072 : Rat), (15410857/1048576 : Rat), (55042817587623/10240000000000 : Rat), (430076164837/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (107717285756796975830660507319064764508354167734560190763145208155047034897545861598670866595130607/28291851137123518282637876208882195252034884232378907082299754300913005220644443919360000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1666910665577/160000000000 : Rat)
theorem core_eq : coreData 216 = base := by
  unfold coreData; simp only [show 216<NP by decide,ite_true,FM06.Chunk0After32803Sum_216.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((626853688337+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,290226769148), (3,187842029136), (5,118048962039), (7,100611943129), (11,81077579981), (13,74858351318), (17,65868607088), (19,62474834915), (23,57063730412), (29,51148442683), (31,49567727984), (37,45619132428), (41,43479608999), (43,42523881348), (47,40796926971), (53,38577010527), (59,36703322215), (61,36137822562), (67,34601049101), (71,33682846953), (73,33252364799), (79,32057318449), (83,31332624658), (89,30337016409), (97,29152688671), (101,28611409859), (103,28355936191), (107,27857693359), (109,27620891124), (113,27164251378), (127,25730249117), (131,25361684900), (137,24839712091), (139,24674193423), (149,23887604128), (151,23738579501), (157,23312824241), (163,22906017975), (167,22650552857), (173,22276560877), (179,21924635075), (181,21812043599), (191,21266114653), (193,21163462478), (197,20961107380), (199,20861351584), (211,20291229173)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 32803 33059 626853688337 weights = [32844, 32850, 32886, 32940, 32970, 33000] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 32803≤q) (hi : q<33059) : sumDiv q (wList anchor) 0 ≤ 626853688337 ∨ Ankeny.Checker.checkGen q 216=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=626853688337) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q32844.fallback
    · exact Q32850.fallback
    · exact Q32886.fallback
    · exact Q32940.fallback
    · exact Q32970.fallback
    · exact Q33000.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 33059 33315 626853688337 weights = [33060, 33110, 33120, 33150, 33180, 33210, 33264, 33300, 33306] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 33059≤q) (hi : q<33315) : sumDiv q (wList anchor) 0 ≤ 626853688337 ∨ Ankeny.Checker.checkGen q 216=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=626853688337) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q33060.fallback
    · exact Q33110.fallback
    · exact Q33120.fallback
    · exact Q33150.fallback
    · exact Q33180.fallback
    · exact Q33210.fallback
    · exact Q33264.fallback
    · exact Q33300.fallback
    · exact Q33306.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 33315 33443 626853688337 weights = [33330, 33390] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 33315≤q) (hi : q<33443) : sumDiv q (wList anchor) 0 ≤ 626853688337 ∨ Ankeny.Checker.checkGen q 216=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=626853688337) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q33330.fallback
    · exact Q33390.fallback
theorem family (q : Nat) (lo : 32803≤q) (hi : q<33443) : sumDiv q (wList anchor) 0 ≤ 626853688337 ∨ Ankeny.Checker.checkGen q 216=true := by
  by_cases bound0 : q < 33059
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 33315
    · exact familyPart1 q (by omega) bound1
    · exact familyPart2 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨32803,32835,15361,15363⟩, ⟨32835,32867,15363,15364⟩, ⟨32867,32899,15364,15365⟩, ⟨32899,32931,15365,15367⟩, ⟨32931,32963,15367,15368⟩, ⟨32963,32995,15368,15370⟩, ⟨32995,33027,15370,15371⟩, ⟨33027,33059,15371,15373⟩, ⟨33059,33091,15373,15374⟩, ⟨33091,33123,15374,15375⟩, ⟨33123,33155,15375,15377⟩, ⟨33155,33187,15377,15378⟩, ⟨33187,33219,15378,15380⟩, ⟨33219,33251,15380,15381⟩, ⟨33251,33283,15381,15383⟩, ⟨33283,33315,15383,15384⟩, ⟨33315,33347,15384,15385⟩, ⟨33347,33379,15385,15387⟩, ⟨33379,33411,15387,15388⟩, ⟨33411,33443,15388,15390⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 32803 33443) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After32803.N216
namespace FM06.Chunk0After32803Sum_217
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_27 : terms 217 entries 0 27 = (245708500006558667779/95804384000000000000 : Rat) := by
  decide +kernel
theorem s_27_27 : terms 217 entries 27 27 = (1463609332588537852934249/2339251374996480000000000 : Rat) := by
  decide +kernel
theorem s_0_54 : terms 217 entries 0 54 = (18019005469101839041361370402269/5647947001075876224000000000000 : Rat) := by
  rw [terms_split 217 entries 0 27 27, s_0_27, s_27_27]
  decide +kernel
theorem s_54_27 : terms 217 entries 54 27 = (3624611554887591143335269/13712121643185280000000000 : Rat) := by
  decide +kernel
theorem s_81_28 : terms 217 entries 81 28 = (10680856830973896742022753/63803484973125918720000000 : Rat) := by
  decide +kernel
theorem s_54_55 : terms 217 entries 54 55 = (48567115623386261534036141499492111031/112491918409861377389086110720000000000 : Rat) := by
  rw [terms_split 217 entries 54 27 28, s_54_27, s_81_28]
  decide +kernel
theorem s_0_109 : terms 217 entries 0 109 = (2416516494553364186909245198910023411503456522613184749/667158511034367352622936066502331972039104000000000000 : Rat) := by
  rw [terms_split 217 entries 0 54 55, s_0_54, s_54_55]
  decide +kernel
theorem s_109_27 : terms 217 entries 109 27 = (1731121071068849954299209/19565563860920000000000000 : Rat) := by
  decide +kernel
theorem s_136_27 : terms 217 entries 136 27 = (4150120134667223458878369/74735669665448960000000000 : Rat) := by
  decide +kernel
theorem s_109_54 : terms 217 entries 109 54 = (13974596843452108887524936788222143/97040014489050208019840000000000000 : Rat) := by
  rw [terms_split 217 entries 109 27 27, s_109_27, s_136_27]
  decide +kernel
theorem s_163_27 : terms 217 entries 163 27 = (705289160587792274794971/20699606703018880000000000 : Rat) := by
  decide +kernel
theorem s_190_28 : terms 217 entries 190 28 = (198002962951951835723169/16939170261438208000000000 : Rat) := by
  decide +kernel
theorem s_163_55 : terms 217 entries 163 55 = (577678450240541068366372575178969113/12623637755157128610010231040000000000 : Rat) := by
  rw [terms_split 217 entries 163 27 28, s_163_27, s_190_28]
  decide +kernel
theorem s_109_109 : terms 217 entries 109 109 = (181615760552699882941374206616106588865656010671769729277999/957029680207007033313979025574536221767702581120000000000000 : Rat) := by
  rw [terms_split 217 entries 109 54 55, s_109_54, s_163_55]
  decide +kernel
theorem s_0_218 : terms 217 entries 0 218 = (13480616959788623410530630048078789518192805454461735818792307127905031172983188976473886507047779/3536481392140439785329734526110274406504360529047363385287469287614125652580555489920000000000000 : Rat) := by
  rw [terms_split 217 entries 0 109 109, s_0_109, s_109_109]
  decide +kernel
theorem cesaro : cesLo 217 = (13480616959788623410530630048078789518192805454461735818792307127905031172983188976473886507047779/3536481392140439785329734526110274406504360529047363385287469287614125652580555489920000000000000 : Rat) := by
  rw [ces_terms_cap 217 700 (by decide), primes_eq, entries_eq]
  exact s_0_218
end FM06.Chunk0After32803Sum_217
namespace FM06.Lower.C0.Chunk0After32803.N217
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨217, (15446489/1048576 : Rat), (7723245/524288 : Rat), (55084406418441/10240000000000 : Rat), (215200538789/40000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (13480616959788623410530630048078789518192805454461735818792307127905031172983188976473886507047779/3536481392140439785329734526110274406504360529047363385287469287614125652580555489920000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (66823720399/6400000000 : Rat)
theorem core_eq : coreData 217 = base := by
  unfold coreData; simp only [show 217<NP by decide,ite_true,FM06.Chunk0After32803Sum_217.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((629311746584+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,290702307850), (3,188161665330), (5,118247379715), (7,100784410476), (11,81221184959), (13,74992821576), (17,65989921521), (19,62591198201), (23,57172221384), (29,51248346505), (31,49665342026), (37,45711026973), (41,43568407103), (43,42611295223), (47,40881839770), (53,38658708303), (59,36782301985), (61,36215982546), (67,34676975051), (71,33757437038), (73,33326327720), (79,32129538448), (83,31403785602), (89,30406719463), (97,29220652636), (101,28678577317), (103,28422726299), (107,27923748749), (109,27686596300), (113,27229280693), (127,25793148395), (131,25424034435), (137,24901281000), (139,24735514137), (149,23947743332), (151,23798494322), (157,23372096141), (163,22964674322), (167,22708821249), (173,22334260779), (179,21981798065), (181,21869034395), (191,21322269032), (193,21219458989), (197,21016792399), (199,20916882894), (211,20345879145)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 33443 33699 629311746584 weights = [33462, 33480, 33516, 33540, 33558, 33600, 33630, 33660, 33670] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 33443≤q) (hi : q<33699) : sumDiv q (wList anchor) 0 ≤ 629311746584 ∨ Ankeny.Checker.checkGen q 217=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=629311746584) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q33462.fallback
    · exact Q33480.fallback
    · exact Q33516.fallback
    · exact Q33540.fallback
    · exact Q33558.fallback
    · exact Q33600.fallback
    · exact Q33630.fallback
    · exact Q33660.fallback
    · exact Q33670.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 33699 33955 629311746584 weights = [33726, 33810, 33840, 33852, 33930] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 33699≤q) (hi : q<33955) : sumDiv q (wList anchor) 0 ≤ 629311746584 ∨ Ankeny.Checker.checkGen q 217=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=629311746584) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q33726.fallback
    · exact Q33810.fallback
    · exact Q33840.fallback
    · exact Q33852.fallback
    · exact Q33930.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 33955 34211 629311746584 weights = [33990, 34020, 34080, 34086, 34104, 34170, 34188, 34200] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 33955≤q) (hi : q<34211) : sumDiv q (wList anchor) 0 ≤ 629311746584 ∨ Ankeny.Checker.checkGen q 217=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=629311746584) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q33990.fallback
    · exact Q34020.fallback
    · exact Q34080.fallback
    · exact Q34086.fallback
    · exact Q34104.fallback
    · exact Q34170.fallback
    · exact Q34188.fallback
    · exact Q34200.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 34211 34224 629311746584 weights = [] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 34211≤q) (hi : q<34224) : sumDiv q (wList anchor) 0 ≤ 629311746584 ∨ Ankeny.Checker.checkGen q 217=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=629311746584) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp at bad
theorem family (q : Nat) (lo : 33443≤q) (hi : q<34224) : sumDiv q (wList anchor) 0 ≤ 629311746584 ∨ Ankeny.Checker.checkGen q 217=true := by
  by_cases bound0 : q < 33699
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 33955
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 34211
      · exact familyPart2 q (by omega) bound2
      · exact familyPart3 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨33443,33475,15390,15391⟩, ⟨33475,33507,15391,15392⟩, ⟨33507,33539,15392,15394⟩, ⟨33539,33571,15394,15395⟩, ⟨33571,33603,15395,15397⟩, ⟨33603,33635,15397,15398⟩, ⟨33635,33667,15398,15399⟩, ⟨33667,33699,15399,15401⟩, ⟨33699,33731,15401,15402⟩, ⟨33731,33763,15402,15404⟩, ⟨33763,33795,15404,15405⟩, ⟨33795,33828,15405,15407⟩, ⟨33828,33861,15407,15408⟩, ⟨33861,33894,15408,15409⟩, ⟨33894,33927,15409,15411⟩, ⟨33927,33960,15411,15412⟩, ⟨33960,33993,15412,15414⟩, ⟨33993,34026,15414,15415⟩, ⟨34026,34059,15415,15417⟩, ⟨34059,34092,15417,15418⟩, ⟨34092,34125,15418,15419⟩, ⟨34125,34158,15419,15421⟩, ⟨34158,34191,15421,15422⟩, ⟨34191,34224,15422,15424⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 33443 34224) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After32803.N217
namespace FM06.Chunk0After32803Sum_218
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_27 : terms 218 entries 0 27 = (96780739571794518464047/37728384512000000000000 : Rat) := by
  decide +kernel
theorem s_27_27 : terms 218 entries 27 27 = (31938422358674995285351891/50995679974923264000000000 : Rat) := by
  decide +kernel
theorem s_0_54 : terms 218 entries 0 54 = (7859068723370911280238280528219559/2462504892469082033664000000000000 : Rat) := by
  rw [terms_split 218 entries 0 27 27, s_0_27, s_27_27]
  decide +kernel
theorem s_54_27 : terms 218 entries 54 27 = (2335288340962907033943147/8816199132060876800000000 : Rat) := by
  decide +kernel
theorem s_81_28 : terms 218 entries 81 28 = (2692174174898472077002426423/16024377562374942720000000000 : Rat) := by
  decide +kernel
theorem s_54_55 : terms 218 entries 54 55 = (171224011669189534245092956123464366697/395536100215319036626141486080000000000 : Rat) := by
  rw [terms_split 218 entries 54 27 28, s_54_27, s_81_28]
  decide +kernel
theorem s_0_109 : terms 218 entries 0 109 = (2108530055792406482276110732738301004704283206345394115103/581762221621968331487200249990033479618098688000000000000 : Rat) := by
  rw [terms_split 218 entries 0 54 55, s_0_54, s_54_55]
  decide +kernel
theorem s_109_27 : terms 218 entries 109 27 = (256734335262564211507839/2885244440320000000000000 : Rat) := by
  decide +kernel
theorem s_136_28 : terms 218 entries 136 28 = (1565044199168497965928820391/24476104017438371840000000000 : Rat) := by
  decide +kernel
theorem s_109_55 : terms 218 entries 109 55 = (9675486820205340876782039088835563111/63270089446860735628935680000000000000 : Rat) := by
  rw [terms_split 218 entries 109 27 28, s_109_27, s_136_28]
  decide +kernel
theorem s_164_27 : terms 218 entries 164 27 = (2733921654094203828873/102061332984832000000000 : Rat) := by
  decide +kernel
theorem s_191_28 : terms 218 entries 191 28 = (4168539971503149318723711/340344619077744640000000000 : Rat) := by
  decide +kernel
theorem s_164_55 : terms 218 entries 164 55 = (12148099466413904511101498187085317/311210090822906226793953280000000000 : Rat) := by
  rw [terms_split 218 entries 164 27 28, s_164_27, s_191_28]
  decide +kernel
theorem s_109_110 : terms 218 entries 109 110 = (3386360801248302409747626736912805562466251538819077788163/17641100095981696466617124895383156161616637440000000000000 : Rat) := by
  rw [terms_split 218 entries 109 55 55, s_109_55, s_164_55]
  decide +kernel
theorem s_0_219 : terms 218 entries 0 219 = (26992853624905910208646419662857302836423073746818974263770097920408381530651061950693149963212933/7072962784280879570659469052220548813008721058094726770574938575228251305161110979840000000000000 : Rat) := by
  rw [terms_split 218 entries 0 109 110, s_0_109, s_109_110]
  decide +kernel
theorem cesaro : cesLo 218 = (26992853624905910208646419662857302836423073746818974263770097920408381530651061950693149963212933/7072962784280879570659469052220548813008721058094726770574938575228251305161110979840000000000000 : Rat) := by
  rw [ces_terms_cap 218 700 (by decide), primes_eq, entries_eq]
  exact s_0_219
end FM06.Chunk0After32803Sum_218
namespace FM06.Lower.C0.Chunk0After32803.N218
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨218, (15482039/1048576 : Rat), (1935255/131072 : Rat), (27566463360531/5120000000000 : Rat), (172312056977/32000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (26992853624905910208646419662857302836423073746818974263770097920408381530651061950693149963212933/7072962784280879570659469052220548813008721058094726770574938575228251305161110979840000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (837300133557/80000000000 : Rat)
theorem core_eq : coreData 218 = base := by
  unfold coreData; simp only [show 218<NP by decide,ite_true,FM06.Chunk0After32803Sum_218.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((631526218126+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,291209178798), (3,188509508186), (5,118460301544), (7,100970676002), (11,81377695952), (13,75139882451), (17,66123334955), (19,62719461576), (23,57292275529), (29,51359415075), (31,49774007329), (37,45813676577), (41,43667789977), (43,42709215837), (47,40977114124), (53,38750572089), (59,36871275470), (61,36304082103), (67,34762691409), (71,33841725103), (73,33409944649), (79,32211287413), (83,31484397762), (89,30485764375), (97,29297824171), (101,28754889138), (103,28498631219), (107,27998859111), (109,27761328083), (113,27303281043), (127,25864838033), (131,25495126446), (137,24971523758), (139,24805486865), (149,24016427796), (151,23866933721), (157,23439833645), (163,23031738486), (167,22775461310), (173,22400277790), (179,22047226687), (181,21934274348), (191,21386590418), (193,21283607095), (197,21080598228), (199,20980519639), (211,20408545481)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 34224 34480 631526218126 weights = [34230, 34272, 34314, 34320, 34398, 34410, 34440] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 34224≤q) (hi : q<34480) : sumDiv q (wList anchor) 0 ≤ 631526218126 ∨ Ankeny.Checker.checkGen q 218=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=631526218126) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q34230.fallback
    · exact Q34272.fallback
    · exact Q34314.fallback
    · exact Q34320.fallback
    · exact Q34398.fallback
    · exact Q34410.fallback
    · exact Q34440.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 34480 34736 631526218126 weights = [34500, 34580, 34650, 34680, 34710] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 34480≤q) (hi : q<34736) : sumDiv q (wList anchor) 0 ≤ 631526218126 ∨ Ankeny.Checker.checkGen q 218=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=631526218126) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q34500.fallback
    · exact Q34580.fallback
    · exact Q34650.fallback
    · exact Q34680.fallback
    · exact Q34710.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 34736 34992 631526218126 weights = [34770, 34776, 34782, 34800, 34830, 34860, 34944, 34980, 34986] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 34736≤q) (hi : q<34992) : sumDiv q (wList anchor) 0 ≤ 631526218126 ∨ Ankeny.Checker.checkGen q 218=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=631526218126) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q34770.fallback
    · exact Q34776.fallback
    · exact Q34782.fallback
    · exact Q34800.fallback
    · exact Q34830.fallback
    · exact Q34860.fallback
    · exact Q34944.fallback
    · exact Q34980.fallback
    · exact Q34986.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 34992 35090 631526218126 weights = [35040, 35070] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 34992≤q) (hi : q<35090) : sumDiv q (wList anchor) 0 ≤ 631526218126 ∨ Ankeny.Checker.checkGen q 218=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=631526218126) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q35040.fallback
    · exact Q35070.fallback
theorem family (q : Nat) (lo : 34224≤q) (hi : q<35090) : sumDiv q (wList anchor) 0 ≤ 631526218126 ∨ Ankeny.Checker.checkGen q 218=true := by
  by_cases bound0 : q < 34480
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 34736
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 34992
      · exact familyPart2 q (by omega) bound2
      · exact familyPart3 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨34224,34257,15424,15425⟩, ⟨34257,34290,15425,15427⟩, ⟨34290,34323,15427,15428⟩, ⟨34323,34356,15428,15429⟩, ⟨34356,34389,15429,15431⟩, ⟨34389,34422,15431,15432⟩, ⟨34422,34455,15432,15434⟩, ⟨34455,34488,15434,15435⟩, ⟨34488,34521,15435,15436⟩, ⟨34521,34554,15436,15438⟩, ⟨34554,34587,15438,15439⟩, ⟨34587,34620,15439,15441⟩, ⟨34620,34653,15441,15442⟩, ⟨34653,34686,15442,15444⟩, ⟨34686,34719,15444,15445⟩, ⟨34719,34752,15445,15446⟩, ⟨34752,34785,15446,15448⟩, ⟨34785,34818,15448,15449⟩, ⟨34818,34852,15449,15451⟩, ⟨34852,34886,15451,15452⟩, ⟨34886,34920,15452,15453⟩, ⟨34920,34954,15453,15455⟩, ⟨34954,34988,15455,15456⟩, ⟨34988,35022,15456,15458⟩, ⟨35022,35056,15458,15459⟩, ⟨35056,35090,15459,15461⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 34224 35090) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After32803.N218
