import FamilyRows
import Chunk0After98385Lift00
namespace FM06.Chunk0After98385Sum_264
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
end FM06.Chunk0After98385Sum_264
namespace FM06.Lower.C0.Chunk0After98385.N264
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨264, (17037343/1048576 : Rat), (532417/32768 : Rat), (57094533241311/10240000000000 : Rat), (446105193393/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (112140827184603729516706253536982607040759105960142404076036173179335422770380959591466220010657218764286613694314932251/28002208982678759107993079498497896495644465908170681807382372997340396258948775819592012481802872793764480000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (115127414561/10000000000 : Rat)
theorem core_eq : coreData 264 = base := by
  unfold coreData; simp only [show 264<NP by decide,ite_true,FM06.Chunk0After98385Sum_264.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((737346094819+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,312878250476), (3,203271709511), (5,127541186994), (7,108897835860), (11,88019586981), (13,81374354337), (17,71770315984), (19,68145072796), (23,62365508332), (29,56047671937), (31,54359468915), (37,50142125197), (41,47856903273), (43,46836003826), (47,44991209056), (53,42619631937), (59,40617585966), (61,40013327551), (67,38370897880), (71,37389451415), (73,36929265450), (79,35651612508), (83,34876688195), (89,33811885332), (97,32544938312), (101,31965784892), (103,31692375931), (107,31159165280), (109,30905698354), (113,30416881242), (127,28881356180), (131,28486564235), (137,27927335634), (139,27749971389), (149,26906934991), (151,26747182044), (157,26290692925), (163,25854434077), (167,25580411922), (173,25179194861), (179,24801557347), (181,24680720549), (191,24094697180), (193,23984479361), (197,23767188699), (199,23660059030), (211,23047637668), (223,22483184822), (227,22305739502), (229,22218049937), (233,22048232728), (239,21796461335), (241,21716125946), (251,21322918447), (257,21096909028), (263,20878861875)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 98385 98641 737346094819 weights = [98406, 98430, 98490, 98532, 98580] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 98385≤q) (hi : q<98641) : sumDiv q (wList anchor) 0 ≤ 737346094819 ∨ Ankeny.Checker.checkGen q 264=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=737346094819) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q98406.fallback
    · exact Q98430.fallback
    · exact Q98490.fallback
    · exact Q98532.fallback
    · exact Q98580.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 98641 98897 737346094819 weights = [98670, 98700, 98868] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 98641≤q) (hi : q<98897) : sumDiv q (wList anchor) 0 ≤ 737346094819 ∨ Ankeny.Checker.checkGen q 264=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=737346094819) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q98670.fallback
    · exact Q98700.fallback
    · exact Q98868.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 98897 99153 737346094819 weights = [98910, 98940, 98952, 99060, 99120] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 98897≤q) (hi : q<99153) : sumDiv q (wList anchor) 0 ≤ 737346094819 ∨ Ankeny.Checker.checkGen q 264=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=737346094819) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q98910.fallback
    · exact Q98940.fallback
    · exact Q98952.fallback
    · exact Q99060.fallback
    · exact Q99120.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 99153 99409 737346094819 weights = [99180, 99330] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 99153≤q) (hi : q<99409) : sumDiv q (wList anchor) 0 ≤ 737346094819 ∨ Ankeny.Checker.checkGen q 264=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=737346094819) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q99180.fallback
    · exact Q99330.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 99409 99665 737346094819 weights = [99450, 99528, 99540, 99660] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 99409≤q) (hi : q<99665) : sumDiv q (wList anchor) 0 ≤ 737346094819 ∨ Ankeny.Checker.checkGen q 264=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=737346094819) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q99450.fallback
    · exact Q99528.fallback
    · exact Q99540.fallback
    · exact Q99660.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 99665 99921 737346094819 weights = [99750, 99918] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 99665≤q) (hi : q<99921) : sumDiv q (wList anchor) 0 ≤ 737346094819 ∨ Ankeny.Checker.checkGen q 264=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=737346094819) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q99750.fallback
    · exact Q99918.fallback
theorem candidates_eq6 : FM06.Chunk0.CRT.budgetMisses 99921 99927 737346094819 weights = [] := by decide +kernel
theorem familyPart6 (q : Nat) (lo : 99921≤q) (hi : q<99927) : sumDiv q (wList anchor) 0 ≤ 737346094819 ∨ Ankeny.Checker.checkGen q 264=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=737346094819) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq6] at bad
    simp at bad
theorem family (q : Nat) (lo : 98385≤q) (hi : q<99927) : sumDiv q (wList anchor) 0 ≤ 737346094819 ∨ Ankeny.Checker.checkGen q 264=true := by
  by_cases bound0 : q < 98641
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 98897
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 99153
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 99409
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 99665
          · exact familyPart4 q (by omega) bound4
          · by_cases bound5 : q < 99921
            · exact familyPart5 q (by omega) bound5
            · exact familyPart6 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨98385,98481,16984,16985⟩, ⟨98481,98577,16985,16987⟩, ⟨98577,98673,16987,16988⟩, ⟨98673,98769,16988,16989⟩, ⟨98769,98865,16989,16991⟩, ⟨98865,98961,16991,16992⟩, ⟨98961,99057,16992,16994⟩, ⟨99057,99153,16994,16995⟩, ⟨99153,99249,16995,16997⟩, ⟨99249,99345,16997,16998⟩, ⟨99345,99442,16998,17000⟩, ⟨99442,99539,17000,17001⟩, ⟨99539,99636,17001,17002⟩, ⟨99636,99733,17002,17004⟩, ⟨99733,99830,17004,17005⟩, ⟨99830,99927,17005,17007⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 98385 99927) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After98385.N264
namespace FM06.Chunk0After98385Sum_265
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_16 : terms 265 entries 0 16 = (254526830772698779/123468800000000000 : Rat) := by
  decide +kernel
theorem s_16_17 : terms 265 entries 16 17 = (106029039378436177331857/135924312192000000000000 : Rat) := by
  decide +kernel
theorem s_0_33 : terms 265 entries 0 33 = (17573578517245328021419811/6184556204736000000000000 : Rat) := by
  rw [terms_split 265 entries 0 16 17, s_0_16, s_16_17]
  decide +kernel
theorem s_33_16 : terms 265 entries 33 16 = (26654899480269473193/88505420800000000000 : Rat) := by
  decide +kernel
theorem s_49_17 : terms 265 entries 49 17 = (49313067340608616719/239273036800000000000 : Rat) := by
  decide +kernel
theorem s_33_33 : terms 265 entries 33 33 = (989669859242530318031979/1951002432937600000000000 : Rat) := by
  rw [terms_split 265 entries 33 16 17, s_33_16, s_49_17]
  decide +kernel
theorem s_0_66 : terms 265 entries 0 66 = (34035346454838418769914327843482833/10163480628436039265088000000000000 : Rat) := by
  rw [terms_split 265 entries 0 33 33, s_0_33, s_33_33]
  decide +kernel
theorem s_66_16 : terms 265 entries 66 16 = (1148174700895048836103/6320705817600000000000 : Rat) := by
  decide +kernel
theorem s_82_17 : terms 265 entries 82 17 = (3036806327175943029/30381253600000000000 : Rat) := by
  decide +kernel
theorem s_66_33 : terms 265 entries 66 33 = (67597182730127622195245680289/240038707969376179200000000000 : Rat) := by
  rw [terms_split 265 entries 66 16 17, s_66_16, s_82_17]
  decide +kernel
theorem s_99_17 : terms 265 entries 99 17 = (487923681294666713926227/3720430089835520000000000 : Rat) := by
  decide +kernel
theorem s_116_17 : terms 265 entries 116 17 = (11454355948725108159/193987420000000000000 : Rat) := by
  decide +kernel
theorem s_99_34 : terms 265 entries 99 34 = (16187050309266277436465642050041/85108093681316126080000000000000 : Rat) := by
  rw [terms_split 265 entries 99 17 17, s_99_17, s_116_17]
  decide +kernel
theorem s_66_67 : terms 265 entries 66 67 = (1775977668495783199281668801285376795564249451/3764231435178315085915770063158880000000000000 : Rat) := by
  rw [terms_split 265 entries 66 33 34, s_66_33, s_99_34]
  decide +kernel
theorem s_0_133 : terms 265 entries 0 133 = (28727797889697227584442563517326280425529496223020019752457032031/7519200721773741314858762715588527775940650428258880000000000000 : Rat) := by
  rw [terms_split 265 entries 0 66 67, s_0_66, s_66_67]
  decide +kernel
theorem s_133_16 : terms 265 entries 133 16 = (884230439120069061/25837542400000000000 : Rat) := by
  decide +kernel
theorem s_149_17 : terms 265 entries 149 17 = (42298980521692390881057/781207326131200000000000 : Rat) := by
  decide +kernel
theorem s_133_33 : terms 265 entries 133 33 = (13146145340026586430117759/148765311115164416000000000 : Rat) := by
  rw [terms_split 265 entries 133 16 17, s_133_16, s_149_17]
  decide +kernel
theorem s_166_16 : terms 265 entries 166 16 = (56671225979880651632073/1240653818393600000000000 : Rat) := by
  decide +kernel
theorem s_182_17 : terms 265 entries 182 17 = (216447035182487039517/9853096524800000000000 : Rat) := by
  decide +kernel
theorem s_166_33 : terms 265 entries 166 33 = (19045799409401808222353325591/281551302386447672800000000000 : Rat) := by
  rw [terms_split 265 entries 166 16 17, s_166_16, s_182_17]
  decide +kernel
theorem s_133_66 : terms 265 entries 133 66 = (3852988571003944626979174447240553351324661/24696383899999776853002885231468800000000000 : Rat) := by
  rw [terms_split 265 entries 133 33 33, s_133_33, s_166_33]
  decide +kernel
theorem s_199_16 : terms 265 entries 199 16 = (134363302314992181/11394135040000000000 : Rat) := by
  decide +kernel
theorem s_215_17 : terms 265 entries 215 17 = (20629652515128549417/1966038646400000000000 : Rat) := by
  decide +kernel
theorem s_199_33 : terms 265 entries 199 33 = (14717585247489727269352449/660415973789516800000000000 : Rat) := by
  rw [terms_split 265 entries 199 16 17, s_199_16, s_215_17]
  decide +kernel
theorem s_232_17 : terms 265 entries 232 17 = (3691774833160449701563/491643683251200000000000 : Rat) := by
  decide +kernel
theorem s_249_17 : terms 265 entries 249 17 = (47567306297787292479/23018574668800000000000 : Rat) := by
  decide +kernel
theorem s_232_34 : terms 265 entries 232 34 = (39934242455808748641432974497/4170451368426298329600000000000 : Rat) := by
  rw [terms_split 265 entries 232 17 17, s_232_17, s_249_17]
  decide +kernel
theorem s_199_67 : terms 265 entries 199 67 = (5174067520891735448894277673372270065019/162395796086148390865955825107968000000000 : Rat) := by
  rw [terms_split 265 entries 199 33 34, s_199_33, s_232_34]
  decide +kernel
theorem s_133_133 : terms 265 entries 133 133 = (55534338452202187990906270347164701683176146099052110119025324909862611/295591754414033158539110982533455829502049496646071357490508800000000000 : Rat) := by
  rw [terms_split 265 entries 133 66 67, s_133_66, s_199_67]
  decide +kernel
theorem s_0_266 : terms 265 entries 0 266 = (112245933322755261963795267965559590879634598800014280971892097463547426447244184862052906690298528519954474792191338101/28002208982678759107993079498497896495644465908170681807382372997340396258948775819592012481802872793764480000000000000 : Rat) := by
  rw [terms_split 265 entries 0 133 133, s_0_133, s_133_133]
  decide +kernel
theorem cesaro : cesLo 265 = (112245933322755261963795267965559590879634598800014280971892097463547426447244184862052906690298528519954474792191338101/28002208982678759107993079498497896495644465908170681807382372997340396258948775819592012481802872793764480000000000000 : Rat) := by
  rw [ces_terms_cap 265 700 (by decide), primes_eq, entries_eq]
  exact s_0_266
end FM06.Chunk0After98385Sum_265
namespace FM06.Lower.C0.Chunk0After98385.N265
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨265, (4267395/262144 : Rat), (17069581/1048576 : Rat), (57136122072129/10240000000000 : Rat), (223215053067/40000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (112245933322755261963795267965559590879634598800014280971892097463547426447244184862052906690298528519954474792191338101/28002208982678759107993079498497896495644465908170681807382372997340396258948775819592012481802872793764480000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1845396064633/160000000000 : Rat)
theorem core_eq : coreData 265 = base := by
  unfold coreData; simp only [show 265<NP by decide,ite_true,FM06.Chunk0After98385Sum_265.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((739680055822+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,313336439545), (3,203585752512), (5,127733590825), (7,109066134094), (11,88161020061), (13,81507267963), (17,71890940836), (19,68261065730), (23,62474126002), (29,56148228883), (31,54457872760), (37,50235144457), (41,47947002347), (43,46924796493), (47,45077639119), (53,42703020432), (59,40698399538), (61,40093363383), (67,38448813436), (71,37466097480), (73,37005315217), (79,35726003685), (83,34950070657), (89,33883878015), (97,32615271199), (101,32035356720), (103,31761587403), (107,31227673950), (109,30973872103), (113,30484408221), (127,28946841983), (131,28551522590), (137,27991544700), (139,27813942214), (149,26969770266), (151,26809801457), (157,26352693974), (163,25915842411), (167,25641446835), (173,25239681768), (179,24861526716), (181,24740523955), (191,24153693352), (193,24043323221), (197,23825731837), (199,23718453680), (211,23105180452), (223,22539937690), (227,22362243070), (229,22274430116), (233,22104373654), (239,21852246590), (241,21771797530), (251,21378031951), (257,21151700516), (263,20933341833)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 99927 100183 739680055822 weights = [99960, 99990, 100050, 100170] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 99927≤q) (hi : q<100183) : sumDiv q (wList anchor) 0 ≤ 739680055822 ∨ Ankeny.Checker.checkGen q 265=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=739680055822) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q99960.fallback
    · exact Q99990.fallback
    · exact Q100050.fallback
    · exact Q100170.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 100183 100439 739680055822 weights = [100230, 100254, 100320, 100380] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 100183≤q) (hi : q<100439) : sumDiv q (wList anchor) 0 ≤ 739680055822 ∨ Ankeny.Checker.checkGen q 265=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=739680055822) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q100230.fallback
    · exact Q100254.fallback
    · exact Q100320.fallback
    · exact Q100380.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 100439 100695 739680055822 weights = [100464, 100470, 100590, 100620, 100650, 100674] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 100439≤q) (hi : q<100695) : sumDiv q (wList anchor) 0 ≤ 739680055822 ∨ Ankeny.Checker.checkGen q 265=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=739680055822) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q100464.fallback
    · exact Q100470.fallback
    · exact Q100590.fallback
    · exact Q100620.fallback
    · exact Q100650.fallback
    · exact Q100674.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 100695 100951 739680055822 weights = [100716, 100740, 100800, 100890] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 100695≤q) (hi : q<100951) : sumDiv q (wList anchor) 0 ≤ 739680055822 ∨ Ankeny.Checker.checkGen q 265=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=739680055822) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q100716.fallback
    · exact Q100740.fallback
    · exact Q100800.fallback
    · exact Q100890.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 100951 101207 739680055822 weights = [100980, 101010, 101178] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 100951≤q) (hi : q<101207) : sumDiv q (wList anchor) 0 ≤ 739680055822 ∨ Ankeny.Checker.checkGen q 265=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=739680055822) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q100980.fallback
    · exact Q101010.fallback
    · exact Q101178.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 101207 101463 739680055822 weights = [101220, 101430, 101460] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 101207≤q) (hi : q<101463) : sumDiv q (wList anchor) 0 ≤ 739680055822 ∨ Ankeny.Checker.checkGen q 265=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=739680055822) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q101220.fallback
    · exact Q101430.fallback
    · exact Q101460.fallback
theorem candidates_eq6 : FM06.Chunk0.CRT.budgetMisses 101463 101719 739680055822 weights = [101490, 101556, 101640] := by decide +kernel
theorem familyPart6 (q : Nat) (lo : 101463≤q) (hi : q<101719) : sumDiv q (wList anchor) 0 ≤ 739680055822 ∨ Ankeny.Checker.checkGen q 265=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=739680055822) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq6] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q101490.fallback
    · exact Q101556.fallback
    · exact Q101640.fallback
theorem candidates_eq7 : FM06.Chunk0.CRT.budgetMisses 101719 101975 739680055822 weights = [101790, 101850, 101970] := by decide +kernel
theorem familyPart7 (q : Nat) (lo : 101719≤q) (hi : q<101975) : sumDiv q (wList anchor) 0 ≤ 739680055822 ∨ Ankeny.Checker.checkGen q 265=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=739680055822) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq7] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q101790.fallback
    · exact Q101850.fallback
    · exact Q101970.fallback
theorem candidates_eq8 : FM06.Chunk0.CRT.budgetMisses 101975 102085 739680055822 weights = [102060] := by decide +kernel
theorem familyPart8 (q : Nat) (lo : 101975≤q) (hi : q<102085) : sumDiv q (wList anchor) 0 ≤ 739680055822 ∨ Ankeny.Checker.checkGen q 265=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=739680055822) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq8] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q102060.fallback
theorem family (q : Nat) (lo : 99927≤q) (hi : q<102085) : sumDiv q (wList anchor) 0 ≤ 739680055822 ∨ Ankeny.Checker.checkGen q 265=true := by
  by_cases bound0 : q < 100183
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 100439
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 100695
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 100951
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 101207
          · exact familyPart4 q (by omega) bound4
          · by_cases bound5 : q < 101463
            · exact familyPart5 q (by omega) bound5
            · by_cases bound6 : q < 101719
              · exact familyPart6 q (by omega) bound6
              · by_cases bound7 : q < 101975
                · exact familyPart7 q (by omega) bound7
                · exact familyPart8 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨99927,100024,17007,17008⟩, ⟨100024,100121,17008,17010⟩, ⟨100121,100218,17010,17011⟩, ⟨100218,100315,17011,17012⟩, ⟨100315,100412,17012,17014⟩, ⟨100412,100510,17014,17015⟩, ⟨100510,100608,17015,17017⟩, ⟨100608,100706,17017,17018⟩, ⟨100706,100804,17018,17020⟩, ⟨100804,100902,17020,17021⟩, ⟨100902,101000,17021,17022⟩, ⟨101000,101098,17022,17024⟩, ⟨101098,101196,17024,17025⟩, ⟨101196,101294,17025,17027⟩, ⟨101294,101392,17027,17028⟩, ⟨101392,101491,17028,17030⟩, ⟨101491,101590,17030,17031⟩, ⟨101590,101689,17031,17033⟩, ⟨101689,101788,17033,17034⟩, ⟨101788,101887,17034,17035⟩, ⟨101887,101986,17035,17037⟩, ⟨101986,102085,17037,17038⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 99927 102085) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After98385.N265
namespace FM06.Chunk0After98385Sum_266
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_16 : terms 266 entries 0 16 = (22813375237437623/11065600000000000 : Rat) := by
  decide +kernel
theorem s_16_17 : terms 266 entries 16 17 = (56035519016958866309117/71809070592000000000000 : Rat) := by
  decide +kernel
theorem s_0_33 : terms 266 entries 0 33 = (2653047359141216003564201/933517917696000000000000 : Rat) := by
  rw [terms_split 266 entries 0 16 17, s_0_16, s_16_17]
  decide +kernel
theorem s_33_16 : terms 266 entries 33 16 = (53548612223290924599/177678807040000000000 : Rat) := by
  decide +kernel
theorem s_49_17 : terms 266 entries 49 17 = (750322047268586531721/3636950159360000000000 : Rat) := by
  decide +kernel
theorem s_33_33 : terms 266 entries 33 33 = (60221958707834843006045361/118620947922606080000000000 : Rat) := by
  rw [terms_split 266 entries 33 16 17, s_33_16, s_49_17]
  decide +kernel
theorem s_0_66 : terms 266 entries 0 66 = (272354668495513870586854511234449249/81307845027488314120704000000000000 : Rat) := by
  rw [terms_split 266 entries 0 33 33, s_0_33, s_33_33]
  decide +kernel
theorem s_66_16 : terms 266 entries 66 16 = (3058491655831625656037/16813077474816000000000 : Rat) := by
  decide +kernel
theorem s_82_17 : terms 266 entries 82 17 = (195462309727278066909/1951737589760000000000 : Rat) := by
  decide +kernel
theorem s_66_33 : terms 266 entries 66 33 = (135921288908380752189785960759/481889028829087272960000000000 : Rat) := by
  rw [terms_split 266 entries 66 16 17, s_66_16, s_82_17]
  decide +kernel
theorem s_99_17 : terms 266 entries 99 17 = (245500701425120754503883/1867234724332544000000000 : Rat) := by
  decide +kernel
theorem s_116_17 : terms 266 entries 116 17 = (527424441561662360571/8901460480000000000000 : Rat) := by
  decide +kernel
theorem s_99_34 : terms 266 entries 99 34 = (162938940341983380744282362586429/854292562989814699520000000000000 : Rat) := by
  rw [terms_split 266 entries 99 17 17, s_99_17, s_116_17]
  decide +kernel
theorem s_66_67 : terms 266 entries 66 67 = (35728059281429640956345203259031078042360132763/75568721642070325498384515984925440000000000000 : Rat) := by
  rw [terms_split 266 entries 66 33 34, s_66_33, s_99_34]
  decide +kernel
theorem s_0_133 : terms 266 entries 0 133 = (229934853135213275685919446577854144930527290927299856653843336623/60153605774189930518870101724708222207525203426071040000000000000 : Rat) := by
  rw [terms_split 266 entries 0 66 67, s_0_66, s_66_67]
  decide +kernel
theorem s_133_16 : terms 266 entries 133 16 = (1782385130714235657/51870085120000000000 : Rat) := by
  decide +kernel
theorem s_149_17 : terms 266 entries 149 17 = (42682980884645657404119/784155278305280000000000 : Rat) := by
  decide +kernel
theorem s_133_33 : terms 266 entries 133 33 = (2651871299257164505600035447/29865337929534894080000000000 : Rat) := by
  rw [terms_split 266 entries 133 16 17, s_133_16, s_149_17]
  decide +kernel
theorem s_166_17 : terms 266 entries 166 17 = (28647655643546055745221/622667765457920000000000 : Rat) := by
  decide +kernel
theorem s_183_17 : terms 266 entries 183 17 = (28430756677401387100977/984082663101440000000000 : Rat) := by
  decide +kernel
theorem s_166_34 : terms 266 entries 166 34 = (33698438225379728105296687166649/449921106129033090173440000000000 : Rat) := by
  rw [terms_split 266 entries 166 17 17, s_166_17, s_183_17]
  decide +kernel
theorem s_133_67 : terms 266 entries 133 67 = (1292027792276868726851353454090815677764441319/7893001572000532455467802124332494848000000000 : Rat) := by
  rw [terms_split 266 entries 133 33 34, s_133_33, s_166_34]
  decide +kernel
theorem s_200_16 : terms 266 entries 200 16 = (301401188409849/57473024000000000 : Rat) := by
  decide +kernel
theorem s_216_17 : terms 266 entries 216 17 = (338605875324692134599/31575322562560000000000 : Rat) := by
  decide +kernel
theorem s_200_33 : terms 266 entries 200 33 = (106384895382463513064799/6662393060700160000000000 : Rat) := by
  rw [terms_split 266 entries 200 16 17, s_200_16, s_216_17]
  decide +kernel
theorem s_233_17 : terms 266 entries 233 17 = (61252625111778121757/7895983078932480000000 : Rat) := by
  decide +kernel
theorem s_250_17 : terms 266 entries 250 17 = (10685992345769049051/4621087442944000000000 : Rat) := by
  decide +kernel
theorem s_233_34 : terms 266 entries 233 34 = (33723543921007531021698126943/3348951136607985979392000000000 : Rat) := by
  rw [terms_split 266 entries 233 17 17, s_233_17, s_250_17]
  decide +kernel
theorem s_200_67 : terms 266 entries 200 67 = (133303837897637274208231975206478992827/5119617161149553424000219194880000000000 : Rat) := by
  rw [terms_split 266 entries 200 33 34, s_200_33, s_233_34]
  decide +kernel
theorem s_133_134 : terms 266 entries 133 134 = (112588919468141781254987047113874861189088423552632571196413670660044521/593414389993455246576630349840749061490906914021547027113021440000000000 : Rat) := by
  rw [terms_split 266 entries 133 67 67, s_133_67, s_200_67]
  decide +kernel
theorem s_0_267 : terms 266 entries 0 267 = (112350249189191369354891131909711183862578696956879602402365646377201445134055806935116385199416219405278968513391981501/28002208982678759107993079498497896495644465908170681807382372997340396258948775819592012481802872793764480000000000000 : Rat) := by
  rw [terms_split 266 entries 0 133 134, s_0_133, s_133_134]
  decide +kernel
theorem cesaro : cesLo 266 = (112350249189191369354891131909711183862578696956879602402365646377201445134055806935116385199416219405278968513391981501/28002208982678759107993079498497896495644465908170681807382372997340396258948775819592012481802872793764480000000000000 : Rat) := by
  rw [ces_terms_cap 266 700 (by decide), primes_eq, entries_eq]
  exact s_0_267
end FM06.Chunk0After98385Sum_266
namespace FM06.Lower.C0.Chunk0After98385.N266
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨266, (17101757/1048576 : Rat), (8550879/524288 : Rat), (7146347428893/1280000000000 : Rat), (893401733503/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (112350249189191369354891131909711183862578696956879602402365646377201445134055806935116385199416219405278968513391981501/28002208982678759107993079498497896495644465908170681807382372997340396258948775819592012481802872793764480000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1848861800537/160000000000 : Rat)
theorem core_eq : coreData 266 = base := by
  unfold coreData; simp only [show 266<NP by decide,ite_true,FM06.Chunk0After98385Sum_266.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((741957200572+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,313761445948), (3,203870210165), (5,127910670943), (7,109219888448), (11,88288881388), (13,81626949865), (17,71998860296), (19,68364564966), (23,62570606791), (29,56237068450), (31,54544678184), (37,50316874907), (41,48025989958), (43,47002558842), (47,45153189593), (53,42775731828), (59,40768714033), (61,40162955964), (67,38516439461), (71,37532549098), (73,37071215747), (79,35790374041), (83,35013512064), (89,33946041729), (97,32675912579), (101,32095301668), (103,31821202225), (107,31286647087), (109,31032539298), (113,30542485381), (127,29003062202), (131,28607264138), (137,28046606840), (139,27868788348), (149,27023589442), (151,26863425792), (157,26405759904), (163,25968374329), (167,25693642060), (173,25291384368), (179,24912764030), (181,24791612032), (191,24204057513), (193,24093550704), (197,23875689816), (199,23768278753), (211,23154243910), (223,22588296119), (227,22410379098), (229,22322456186), (233,22152186328), (239,21899742789), (241,21819192454), (251,21424930633), (257,21198313205), (263,20979677971)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 102085 102341 741957200572 weights = [102102, 102120, 102180, 102270, 102300] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 102085≤q) (hi : q<102341) : sumDiv q (wList anchor) 0 ≤ 741957200572 ∨ Ankeny.Checker.checkGen q 266=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=741957200572) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q102102.fallback
    · exact Q102120.fallback
    · exact Q102180.fallback
    · exact Q102270.fallback
    · exact Q102300.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 102341 102597 741957200572 weights = [102480, 102510, 102564, 102570] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 102341≤q) (hi : q<102597) : sumDiv q (wList anchor) 0 ≤ 741957200572 ∨ Ankeny.Checker.checkGen q 266=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=741957200572) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q102480.fallback
    · exact Q102510.fallback
    · exact Q102564.fallback
    · exact Q102570.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 102597 102853 741957200572 weights = [102648, 102660, 102690] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 102597≤q) (hi : q<102853) : sumDiv q (wList anchor) 0 ≤ 741957200572 ∨ Ankeny.Checker.checkGen q 266=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=741957200572) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q102648.fallback
    · exact Q102660.fallback
    · exact Q102690.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 102853 103109 741957200572 weights = [102900, 102942, 102960, 103020] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 102853≤q) (hi : q<103109) : sumDiv q (wList anchor) 0 ≤ 741957200572 ∨ Ankeny.Checker.checkGen q 266=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=741957200572) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q102900.fallback
    · exact Q102942.fallback
    · exact Q102960.fallback
    · exact Q103020.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 103109 103365 741957200572 weights = [103110, 103230, 103320, 103350] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 103109≤q) (hi : q<103365) : sumDiv q (wList anchor) 0 ≤ 741957200572 ∨ Ankeny.Checker.checkGen q 266=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=741957200572) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q103110.fallback
    · exact Q103230.fallback
    · exact Q103320.fallback
    · exact Q103350.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 103365 103621 741957200572 weights = [103530, 103620] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 103365≤q) (hi : q<103621) : sumDiv q (wList anchor) 0 ≤ 741957200572 ∨ Ankeny.Checker.checkGen q 266=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=741957200572) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q103530.fallback
    · exact Q103620.fallback
theorem candidates_eq6 : FM06.Chunk0.CRT.budgetMisses 103621 103877 741957200572 weights = [103740] := by decide +kernel
theorem familyPart6 (q : Nat) (lo : 103621≤q) (hi : q<103877) : sumDiv q (wList anchor) 0 ≤ 741957200572 ∨ Ankeny.Checker.checkGen q 266=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=741957200572) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq6] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q103740.fallback
theorem candidates_eq7 : FM06.Chunk0.CRT.budgetMisses 103877 104133 741957200572 weights = [103950, 104130] := by decide +kernel
theorem familyPart7 (q : Nat) (lo : 103877≤q) (hi : q<104133) : sumDiv q (wList anchor) 0 ≤ 741957200572 ∨ Ankeny.Checker.checkGen q 266=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=741957200572) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq7] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q103950.fallback
    · exact Q104130.fallback
theorem candidates_eq8 : FM06.Chunk0.CRT.budgetMisses 104133 104289 741957200572 weights = [104160, 104280] := by decide +kernel
theorem familyPart8 (q : Nat) (lo : 104133≤q) (hi : q<104289) : sumDiv q (wList anchor) 0 ≤ 741957200572 ∨ Ankeny.Checker.checkGen q 266=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=741957200572) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq8] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q104160.fallback
    · exact Q104280.fallback
theorem family (q : Nat) (lo : 102085≤q) (hi : q<104289) : sumDiv q (wList anchor) 0 ≤ 741957200572 ∨ Ankeny.Checker.checkGen q 266=true := by
  by_cases bound0 : q < 102341
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 102597
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 102853
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 103109
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 103365
          · exact familyPart4 q (by omega) bound4
          · by_cases bound5 : q < 103621
            · exact familyPart5 q (by omega) bound5
            · by_cases bound6 : q < 103877
              · exact familyPart6 q (by omega) bound6
              · by_cases bound7 : q < 104133
                · exact familyPart7 q (by omega) bound7
                · exact familyPart8 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨102085,102184,17038,17040⟩, ⟨102184,102283,17040,17041⟩, ⟨102283,102382,17041,17043⟩, ⟨102382,102481,17043,17044⟩, ⟨102481,102581,17044,17045⟩, ⟨102581,102681,17045,17047⟩, ⟨102681,102781,17047,17048⟩, ⟨102781,102881,17048,17050⟩, ⟨102881,102981,17050,17051⟩, ⟨102981,103081,17051,17053⟩, ⟨103081,103181,17053,17054⟩, ⟨103181,103281,17054,17055⟩, ⟨103281,103381,17055,17057⟩, ⟨103381,103481,17057,17058⟩, ⟨103481,103582,17058,17060⟩, ⟨103582,103683,17060,17061⟩, ⟨103683,103784,17061,17063⟩, ⟨103784,103885,17063,17064⟩, ⟨103885,103986,17064,17066⟩, ⟨103986,104087,17066,17067⟩, ⟨104087,104188,17067,17068⟩, ⟨104188,104289,17068,17070⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 102085 104289) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After98385.N266
