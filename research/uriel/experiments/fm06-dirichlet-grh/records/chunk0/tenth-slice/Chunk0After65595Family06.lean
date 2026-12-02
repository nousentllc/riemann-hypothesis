import FamilyRows
import Chunk0After65595Lift06
namespace FM06.Chunk0After65595Sum_264
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_16 : terms 264 entries 0 16 = (211286549071746817/102502400000000000 : Rat) := by
  decide +kernel
theorem s_16_17 : terms 264 entries 16 17 = (351968642082168362254639/451371300864000000000000 : Rat) := by
  decide +kernel
theorem s_0_33 : terms 264 entries 0 33 = (116695947308010464127584569/41074788378624000000000000 : Rat) := by
  rw [terms_split 264 entries 0 16 17, s_0_16, s_16_17]
  decide +kernel
theorem s_33_16 : terms 264 entries 33 16 = (17690328565928989391/58780958720000000000 : Rat) := by
  decide +kernel
theorem s_49_17 : terms 264 entries 49 17 = (1734038648442973674127/8422410895360000000000 : Rat) := by
  decide +kernel
theorem s_33_33 : terms 264 entries 33 33 = (27845755312188120576586711/54940228511522816000000000 : Rat) := by
  rw [terms_split 264 entries 33 16 17, s_33_16, s_49_17]
  decide +kernel
theorem s_0_66 : terms 264 entries 0 66 = (11977254524784701001388908344667285281/3577545181209485821310976000000000000 : Rat) := by
  rw [terms_split 264 entries 0 33 33, s_0_33, s_33_33]
  decide +kernel
theorem s_66_16 : terms 264 entries 66 16 = (10089447529707110584363/55622211194880000000000 : Rat) := by
  decide +kernel
theorem s_82_17 : terms 264 entries 82 17 = (64416300050414213601/645687623680000000000 : Rat) := by
  decide +kernel
theorem s_66_33 : terms 264 entries 66 33 = (44822480670709912197065586799/159421934349472481280000000000 : Rat) := by
  rw [terms_split 264 entries 66 16 17, s_66_16, s_82_17]
  decide +kernel
theorem s_99_16 : terms 264 entries 99 16 = (10100957494564414975931/77216473562624000000000 : Rat) := by
  decide +kernel
theorem s_115_17 : terms 264 entries 115 17 = (110267173219770687811/1873991680000000000000 : Rat) := by
  decide +kernel
theorem s_99_33 : terms 264 entries 99 33 = (4872789874040671757122135709527/25693009413227509760000000000000 : Rat) := by
  rw [terms_split 264 entries 99 16 17, s_99_16, s_115_17]
  decide +kernel
theorem s_66_66 : terms 264 entries 66 66 = (1070031741163687485300652993708605872127571069/2272743508032190240552917773982720000000000000 : Rat) := by
  rw [terms_split 264 entries 66 33 33, s_66_33, s_99_33]
  decide +kernel
theorem s_0_132 : terms 264 entries 0 132 = (918836244217416873114877220056882218980678857559744270916598307117/240614423096759722075480406898832888830100813704284160000000000000 : Rat) := by
  rw [terms_split 264 entries 0 66 66, s_0_66, s_66_66]
  decide +kernel
theorem s_132_16 : terms 264 entries 132 16 = (584845541922013529/17160028160000000000 : Rat) := by
  decide +kernel
theorem s_148_17 : terms 264 entries 148 17 = (2794332010582608290533/51883958263808000000000 : Rat) := by
  decide +kernel
theorem s_132_33 : terms 264 entries 132 33 = (868862278917823355482356051/9880262172176957440000000000 : Rat) := by
  rw [terms_split 264 entries 132 16 17, s_132_16, s_148_17]
  decide +kernel
theorem s_165_16 : terms 264 entries 165 16 = (165332985095768035107/4552383447040000000000 : Rat) := by
  decide +kernel
theorem s_181_17 : terms 264 entries 181 17 = (4555753390572351458167/148056718346240000000000 : Rat) := by
  decide +kernel
theorem s_165_33 : terms 264 entries 165 33 = (401439946126643754407480301149/5983762019020653936640000000000 : Rat) := by
  rw [terms_split 264 entries 165 16 17, s_165_16, s_181_17]
  decide +kernel
theorem s_132_66 : terms 264 entries 132 66 = (508555853741124114230996259200164296324853/3280425333132045831040383245840384000000000 : Rat) := by
  rw [terms_split 264 entries 132 33 33, s_132_33, s_165_33]
  decide +kernel
theorem s_198_16 : terms 264 entries 198 16 = (440430725195752367/37837127680000000000 : Rat) := by
  decide +kernel
theorem s_214_17 : terms 264 entries 214 17 = (21436200343961429783/2089194274816000000000 : Rat) := by
  decide +kernel
theorem s_198_33 : terms 264 entries 198 33 = (436635822622895896650029/19937086001192960000000000 : Rat) := by
  rw [terms_split 264 entries 198 16 17, s_198_16, s_214_17]
  decide +kernel
theorem s_231_17 : terms 264 entries 231 17 = (2370173731223177862209/326525616046080000000000 : Rat) := by
  decide +kernel
theorem s_248_17 : terms 264 entries 248 17 = (13901550288909779901/7643904040960000000000 : Rat) := by
  decide +kernel
theorem s_231_34 : terms 264 entries 231 34 = (50285406680477444674324387087/5539618421456818913280000000000 : Rat) := by
  rw [terms_split 264 entries 231 17 17, s_231_17, s_248_17]
  decide +kernel
theorem s_198_67 : terms 264 entries 198 67 = (83528816505453807659260562768260179274409/2696383029354916678529077850849280000000000 : Rat) := by
  rw [terms_split 264 entries 198 33 34, s_198_33, s_231_34]
  decide +kernel
theorem s_132_133 : terms 264 entries 132 133 = (36516144780222323569546011424927981847872053614525289759895876326468641/196317542554225795859937860097691418839097024187579467616337920000000000 : Rat) := by
  rw [terms_split 264 entries 132 66 67, s_132_66, s_198_67]
  decide +kernel
theorem s_0_265 : terms 264 entries 0 265 = (112140827184603729516706253536982607040759105960142404076036173179335422770380959591466220010657218764286613694314932251/28002208982678759107993079498497896495644465908170681807382372997340396258948775819592012481802872793764480000000000000 : Rat) := by
  rw [terms_split 264 entries 0 132 133, s_0_132, s_132_133]
  decide +kernel
theorem cesaro : cesLo 264 = (112140827184603729516706253536982607040759105960142404076036173179335422770380959591466220010657218764286613694314932251/28002208982678759107993079498497896495644465908170681807382372997340396258948775819592012481802872793764480000000000000 : Rat) := by
  rw [ces_terms_cap 264 700 (by decide), primes_eq, entries_eq]
  exact s_0_265
end FM06.Chunk0After65595Sum_264
namespace FM06.Lower.C0.Chunk0After65595.N264
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨264, (17037343/1048576 : Rat), (532417/32768 : Rat), (57094533241311/10240000000000 : Rat), (446105193393/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (112140827184603729516706253536982607040759105960142404076036173179335422770380959591466220010657218764286613694314932251/28002208982678759107993079498497896495644465908170681807382372997340396258948775819592012481802872793764480000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (367909527059/32000000000 : Rat)
theorem core_eq : coreData 264 = base := by
  unfold coreData; simp only [show 264<NP by decide,ite_true,FM06.Chunk0After65595Sum_264.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((739048027578+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,312878250476), (3,203271709511), (5,127541186994), (7,108897835860), (11,88019586981), (13,81374354337), (17,71770315984), (19,68145072796), (23,62365508332), (29,56047671937), (31,54359468915), (37,50142125197), (41,47856903273), (43,46836003826), (47,44991209056), (53,42619631937), (59,40617585966), (61,40013327551), (67,38370897880), (71,37389451415), (73,36929265450), (79,35651612508), (83,34876688195), (89,33811885332), (97,32544938312), (101,31965784892), (103,31692375931), (107,31159165280), (109,30905698354), (113,30416881242), (127,28881356180), (131,28486564235), (137,27927335634), (139,27749971389), (149,26906934991), (151,26747182044), (157,26290692925), (163,25854434077), (167,25580411922), (173,25179194861), (179,24801557347), (181,24680720549), (191,24094697180), (193,23984479361), (197,23767188699), (199,23660059030), (211,23047637668), (223,22483184822), (227,22305739502), (229,22218049937), (233,22048232728), (239,21796461335), (241,21716125946), (251,21322918447), (257,21096909028), (263,20878861875)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 97720 97976 739048027578 weights = [97812, 97860, 97890, 97944] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 97720≤q) (hi : q<97976) : sumDiv q (wList anchor) 0 ≤ 739048027578 ∨ Ankeny.Checker.checkGen q 264=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=739048027578) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q97812.fallback
    · exact Q97860.fallback
    · exact Q97890.fallback
    · exact Q97944.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 97976 98232 739048027578 weights = [97980, 98040, 98070, 98154] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 97976≤q) (hi : q<98232) : sumDiv q (wList anchor) 0 ≤ 739048027578 ∨ Ankeny.Checker.checkGen q 264=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=739048027578) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q97980.fallback
    · exact Q98040.fallback
    · exact Q98070.fallback
    · exact Q98154.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 98232 98385 739048027578 weights = [98280, 98340] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 98232≤q) (hi : q<98385) : sumDiv q (wList anchor) 0 ≤ 739048027578 ∨ Ankeny.Checker.checkGen q 264=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=739048027578) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q98280.fallback
    · exact Q98340.fallback
theorem family (q : Nat) (lo : 97720≤q) (hi : q<98385) : sumDiv q (wList anchor) 0 ≤ 739048027578 ∨ Ankeny.Checker.checkGen q 264=true := by
  by_cases bound0 : q < 97976
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 98232
    · exact familyPart1 q (by omega) bound1
    · exact familyPart2 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨97720,97815,16974,16975⟩, ⟨97815,97910,16975,16977⟩, ⟨97910,98005,16977,16978⟩, ⟨98005,98100,16978,16979⟩, ⟨98100,98195,16979,16981⟩, ⟨98195,98290,16981,16982⟩, ⟨98290,98385,16982,16984⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 97720 98385) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After65595.N264
