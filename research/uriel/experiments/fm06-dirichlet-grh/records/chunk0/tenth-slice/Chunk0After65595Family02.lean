import FamilyRows
import Chunk0After65595Lift02
namespace FM06.Chunk0After65595Sum_252
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_31 : terms 252 entries 0 31 = (6823525852018585363333/2509456768000000000000 : Rat) := by
  decide +kernel
theorem s_31_32 : terms 252 entries 31 32 = (1415431283089418676398347021/2322473296168919040000000000 : Rat) := by
  decide +kernel
theorem s_0_63 : terms 252 entries 0 63 = (541278465123300817105160305612760873/162615690054976628241408000000000000 : Rat) := by
  rw [terms_split 252 entries 0 31 32, s_0_31, s_31_32]
  decide +kernel
theorem s_63_31 : terms 252 entries 63 31 = (133093413237255769739185267/522939803395645440000000000 : Rat) := by
  decide +kernel
theorem s_94_32 : terms 252 entries 94 32 = (90388368185537657279364942967/524299855490216960000000000000 : Rat) := by
  decide +kernel
theorem s_63_63 : terms 252 entries 63 63 = (51029110637203196826939685399245100074673/119531800777073177885664666240000000000000 : Rat) := by
  rw [terms_split 252 entries 63 31 32, s_63_31, s_94_32]
  decide +kernel
theorem s_0_126 : terms 252 entries 0 126 = (27157040065922206693340282973224155786686270355463098635396833/7231304414761066360385899107376116151652966691840000000000000 : Rat) := by
  rw [terms_split 252 entries 0 63 63, s_0_63, s_63_63]
  decide +kernel
theorem s_126_31 : terms 252 entries 126 31 = (605770977510741623456394497/6131303897550397440000000000 : Rat) := by
  decide +kernel
theorem s_157_32 : terms 252 entries 157 32 = (647464156236176445809100037/10064015233158082560000000000 : Rat) := by
  decide +kernel
theorem s_126_63 : terms 252 entries 126 63 = (1560374480736640323528025905022706980023/9564970210824144878104375631872000000000 : Rat) := by
  rw [terms_split 252 entries 126 31 32, s_126_31, s_157_32]
  decide +kernel
theorem s_189_32 : terms 252 entries 189 32 = (750458946352198524238331/26228392662872064000000000 : Rat) := by
  decide +kernel
theorem s_221_32 : terms 252 entries 221 32 = (248628002175497190003380624281/21592578396591776378880000000000 : Rat) := by
  decide +kernel
theorem s_189_64 : terms 252 entries 189 64 = (462350596121782609129181588462027648438107/11522188818148958001143524874972160000000000 : Rat) := by
  rw [terms_split 252 entries 189 32 32, s_189_32, s_221_32]
  decide +kernel
theorem s_126_127 : terms 252 entries 126 127 = (3125181232272647860829713416190407358380465858857724895207394545453363/15375194309303270580707022081420902558693532584261028041072640000000000 : Rat) := by
  rw [terms_split 252 entries 126 63 64, s_126_63, s_189_64]
  decide +kernel
theorem s_0_253 : terms 252 entries 0 253 = (3280128448977811347357564867430394333993221309830685114004658487249418022614725420709655125566634203622603278426897/828578035024744688138748635128875042406369661883111118562600730787838506870701005151337085760023458560000000000000 : Rat) := by
  rw [terms_split 252 entries 0 126 127, s_0_126, s_126_127]
  decide +kernel
theorem cesaro : cesLo 252 = (3280128448977811347357564867430394333993221309830685114004658487249418022614725420709655125566634203622603278426897/828578035024744688138748635128875042406369661883111118562600730787838506870701005151337085760023458560000000000000 : Rat) := by
  rw [ces_terms_cap 252 700 (by decide), primes_eq, entries_eq]
  exact s_0_253
end FM06.Chunk0After65595Sum_252
namespace FM06.Lower.C0.Chunk0After65595.N252
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨252, (16645627/1048576 : Rat), (4161407/262144 : Rat), (7077032710863/1280000000000 : Rat), (884737393743/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (3280128448977811347357564867430394333993221309830685114004658487249418022614725420709655125566634203622603278426897/828578035024744688138748635128875042406369661883111118562600730787838506870701005151337085760023458560000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (899899988323/80000000000 : Rat)
theorem core_eq : coreData 252 = base := by
  unfold coreData; simp only [show 252<NP by decide,ite_true,FM06.Chunk0After65595Sum_252.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((710106432408+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,307453205429), (3,199583365052), (5,125269195563), (7,106915560075), (11,86359795093), (13,79816705679), (17,70359864006), (19,66790051206), (23,61098670659), (29,54877100045), (31,53214583930), (37,49061432555), (41,46810987197), (43,45805638821), (47,43988952381), (53,41653528751), (59,39682064040), (61,39087034567), (67,37469758981), (71,36503361469), (73,36050242089), (79,34792234439), (83,34029251488), (89,32980892649), (97,31733570632), (101,31163409615), (103,30894259916), (107,30369347775), (109,30119836073), (113,29638653964), (127,28127204604), (131,27738629404), (137,27188229986), (139,27013672967), (149,26184006858), (151,26026794075), (157,25577582556), (163,25148294695), (167,24878665376), (173,24483889202), (179,24112334669), (181,23993448663), (191,23416906253), (193,23308477674), (197,23094718296), (199,22989331626), (211,22386906446), (223,21831718199), (227,21657196395), (229,21570953348), (233,21403941680), (239,21156338038), (241,21077335161), (251,20690665948)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 75054 75310 710106432408 weights = [75180, 75210, 75240, 75270, 75306] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 75054≤q) (hi : q<75310) : sumDiv q (wList anchor) 0 ≤ 710106432408 ∨ Ankeny.Checker.checkGen q 252=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=710106432408) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q75180.fallback
    · exact Q75210.fallback
    · exact Q75240.fallback
    · exact Q75270.fallback
    · exact Q75306.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 75310 75566 710106432408 weights = [75348, 75390, 75480, 75516] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 75310≤q) (hi : q<75566) : sumDiv q (wList anchor) 0 ≤ 710106432408 ∨ Ankeny.Checker.checkGen q 252=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=710106432408) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q75348.fallback
    · exact Q75390.fallback
    · exact Q75480.fallback
    · exact Q75516.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 75566 75822 710106432408 weights = [75570, 75582, 75600, 75660, 75684, 75768, 75810] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 75566≤q) (hi : q<75822) : sumDiv q (wList anchor) 0 ≤ 710106432408 ∨ Ankeny.Checker.checkGen q 252=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=710106432408) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q75570.fallback
    · exact Q75582.fallback
    · exact Q75600.fallback
    · exact Q75660.fallback
    · exact Q75684.fallback
    · exact Q75768.fallback
    · exact Q75810.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 75822 76078 710106432408 weights = [75894, 75900, 75990, 76020, 76050] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 75822≤q) (hi : q<76078) : sumDiv q (wList anchor) 0 ≤ 710106432408 ∨ Ankeny.Checker.checkGen q 252=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=710106432408) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q75894.fallback
    · exact Q75900.fallback
    · exact Q75990.fallback
    · exact Q76020.fallback
    · exact Q76050.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 76078 76334 710106432408 weights = [76110, 76230, 76260] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 76078≤q) (hi : q<76334) : sumDiv q (wList anchor) 0 ≤ 710106432408 ∨ Ankeny.Checker.checkGen q 252=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=710106432408) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q76110.fallback
    · exact Q76230.fallback
    · exact Q76260.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 76334 76590 710106432408 weights = [76380, 76398, 76440, 76560] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 76334≤q) (hi : q<76590) : sumDiv q (wList anchor) 0 ≤ 710106432408 ∨ Ankeny.Checker.checkGen q 252=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=710106432408) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q76380.fallback
    · exact Q76398.fallback
    · exact Q76440.fallback
    · exact Q76560.fallback
theorem candidates_eq6 : FM06.Chunk0.CRT.budgetMisses 76590 76746 710106432408 weights = [76590, 76650, 76692] := by decide +kernel
theorem familyPart6 (q : Nat) (lo : 76590≤q) (hi : q<76746) : sumDiv q (wList anchor) 0 ≤ 710106432408 ∨ Ankeny.Checker.checkGen q 252=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=710106432408) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq6] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q76590.fallback
    · exact Q76650.fallback
    · exact Q76692.fallback
theorem family (q : Nat) (lo : 75054≤q) (hi : q<76746) : sumDiv q (wList anchor) 0 ≤ 710106432408 ∨ Ankeny.Checker.checkGen q 252=true := by
  by_cases bound0 : q < 75310
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 75566
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 75822
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 76078
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 76334
          · exact familyPart4 q (by omega) bound4
          · by_cases bound5 : q < 76590
            · exact familyPart5 q (by omega) bound5
            · exact familyPart6 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨75054,75127,16584,16585⟩, ⟨75127,75200,16585,16587⟩, ⟨75200,75273,16587,16588⟩, ⟨75273,75346,16588,16590⟩, ⟨75346,75419,16590,16591⟩, ⟨75419,75492,16591,16592⟩, ⟨75492,75565,16592,16594⟩, ⟨75565,75638,16594,16595⟩, ⟨75638,75711,16595,16597⟩, ⟨75711,75784,16597,16598⟩, ⟨75784,75858,16598,16600⟩, ⟨75858,75932,16600,16601⟩, ⟨75932,76006,16601,16602⟩, ⟨76006,76080,16602,16604⟩, ⟨76080,76154,16604,16605⟩, ⟨76154,76228,16605,16607⟩, ⟨76228,76302,16607,16608⟩, ⟨76302,76376,16608,16610⟩, ⟨76376,76450,16610,16611⟩, ⟨76450,76524,16611,16612⟩, ⟨76524,76598,16612,16614⟩, ⟨76598,76672,16614,16615⟩, ⟨76672,76746,16615,16617⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 75054 76746) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After65595.N252
namespace FM06.Chunk0After65595Sum_253
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_31 : terms 253 entries 0 31 = (20473939697529899823449/7528370304000000000000 : Rat) := by
  decide +kernel
theorem s_31_32 : terms 253 entries 31 32 = (14933740282139528449196052957/24482739330447354880000000000 : Rat) := by
  decide +kernel
theorem s_0_63 : terms 253 entries 0 63 = (186118514517914919769179854588203379/55899143456398215957984000000000000 : Rat) := by
  rw [terms_split 253 entries 0 31 32, s_0_31, s_31_32]
  decide +kernel
theorem s_63_32 : terms 253 entries 63 32 = (54757103298545434220552029/214778847823211520000000000 : Rat) := by
  decide +kernel
theorem s_95_32 : terms 253 entries 95 32 = (37231606834684385828547536511/215337440647767680000000000000 : Rat) := by
  decide +kernel
theorem s_63_64 : terms 253 entries 63 64 = (84017561566552865775911575093467288914311/196373672705191649383591951680000000000000 : Rat) := by
  rw [terms_split 253 entries 63 32 32, s_63_32, s_95_32]
  decide +kernel
theorem s_0_127 : terms 253 entries 0 127 = (1698175476827363005663453781698359874709097036808444644002513/451956525922566647524118694211007259478310418240000000000000 : Rat) := by
  rw [terms_split 253 entries 0 63 64, s_0_63, s_63_64]
  decide +kernel
theorem s_127_31 : terms 253 entries 127 31 = (161627247993328350360544098471/1449651917348805575680000000000 : Rat) := by
  decide +kernel
theorem s_158_32 : terms 253 entries 158 32 = (1016294379648868725674301/19306914270465536000000000 : Rat) := by
  decide +kernel
theorem s_127_63 : terms 253 entries 127 63 = (35463473604459461277963194023685082873351/216065844940938272692893485255680000000000 : Rat) := by
  rw [terms_split 253 entries 127 31 32, s_127_31, s_158_32]
  decide +kernel
theorem s_190_32 : terms 253 entries 190 32 = (358292653367096577119853/12343346993501920000000000 : Rat) := by
  decide +kernel
theorem s_222_32 : terms 253 entries 222 32 = (1506142272427845488265290692073/124157325780402714178560000000000 : Rat) := by
  decide +kernel
theorem s_190_64 : terms 253 entries 190 64 = (17140079994288562373968008967564569967993813/416444824427383767755615970481136640000000000 : Rat) := by
  rw [terms_split 253 entries 190 32 32, s_190_32, s_222_32]
  decide +kernel
theorem s_127_127 : terms 253 entries 127 127 = (7130051068859432747010042767496904380846643197216152834233742359151359/34731465716551138008204255237495431672763069141232500842780160000000000 : Rat) := by
  rw [terms_split 253 entries 127 63 64, s_127_63, s_190_64]
  decide +kernel
theorem s_0_254 : terms 253 entries 0 254 = (410423452655009754611661743138616084905520058681278965949722430428660720841786826156774043103718732843893150719909/103572254378093086017343579391109380300796207735388889820325091348479813358837625643917135720002932320000000000000 : Rat) := by
  rw [terms_split 253 entries 0 127 127, s_0_127, s_127_127]
  decide +kernel
theorem cesaro : cesLo 253 = (410423452655009754611661743138616084905520058681278965949722430428660720841786826156774043103718732843893150719909/103572254378093086017343579391109380300796207735388889820325091348479813358837625643917135720002932320000000000000 : Rat) := by
  rw [ces_terms_cap 253 700 (by decide), primes_eq, entries_eq]
  exact s_0_254
end FM06.Chunk0After65595Sum_253
namespace FM06.Lower.C0.Chunk0After65595.N253
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨253, (8339311/524288 : Rat), (16678623/1048576 : Rat), (28328925258861/5120000000000 : Rat), (35415488769/6400000000 : Rat), (0/1 : Rat), (0/1 : Rat), (410423452655009754611661743138616084905520058681278965949722430428660720841786826156774043103718732843893150719909/103572254378093086017343579391109380300796207735388889820325091348479813358837625643917135720002932320000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1803374016797/160000000000 : Rat)
theorem core_eq : coreData 253 = base := by
  unfold coreData; simp only [show 253<NP by decide,ite_true,FM06.Chunk0After65595Sum_253.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((712374903663+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,307915286259), (3,199898640159), (5,125462939039), (7,107084780005), (11,86501697373), (13,79949949107), (17,70480622219), (19,66906105175), (23,61207236751), (29,54977486144), (31,53312785961), (37,49154174122), (41,46900768645), (43,45894096230), (47,44075015814), (53,41736511318), (59,39762439266), (61,39166622527), (67,37547200891), (71,36579518850), (73,36125796180), (79,34866110832), (83,34102107761), (89,33052343712), (97,31803343934), (101,31232413827), (103,30962899922), (107,30437277748), (109,30187427660), (113,29705592190), (127,28192081522), (131,27802973822), (137,27251818015), (139,27077020501), (149,26246208428), (151,26088777852), (157,25638942405), (163,25209056656), (167,24939050623), (173,24543721802), (179,24171645341), (181,24052591960), (191,23475235705), (193,23366653554), (197,23152591015), (199,23047054674), (211,22443770950), (223,21887786751), (227,21713013756), (229,21626646399), (233,21459393668), (239,21211431764), (241,21132314369), (251,20745083052)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 76746 77002 712374903663 weights = [76830, 76860, 76890, 76908, 76986] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 76746≤q) (hi : q<77002) : sumDiv q (wList anchor) 0 ≤ 712374903663 ∨ Ankeny.Checker.checkGen q 253=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=712374903663) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q76830.fallback
    · exact Q76860.fallback
    · exact Q76890.fallback
    · exact Q76908.fallback
    · exact Q76986.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 77002 77258 712374903663 weights = [77010, 77070, 77154, 77190, 77220] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 77002≤q) (hi : q<77258) : sumDiv q (wList anchor) 0 ≤ 712374903663 ∨ Ankeny.Checker.checkGen q 253=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=712374903663) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q77010.fallback
    · exact Q77070.fallback
    · exact Q77154.fallback
    · exact Q77190.fallback
    · exact Q77220.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 77258 77514 712374903663 weights = [77280, 77406, 77418, 77430, 77490] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 77258≤q) (hi : q<77514) : sumDiv q (wList anchor) 0 ≤ 712374903663 ∨ Ankeny.Checker.checkGen q 253=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=712374903663) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q77280.fallback
    · exact Q77406.fallback
    · exact Q77418.fallback
    · exact Q77430.fallback
    · exact Q77490.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 77514 77770 712374903663 weights = [77520, 77532, 77550, 77610, 77700, 77748] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 77514≤q) (hi : q<77770) : sumDiv q (wList anchor) 0 ≤ 712374903663 ∨ Ankeny.Checker.checkGen q 253=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=712374903663) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q77520.fallback
    · exact Q77532.fallback
    · exact Q77550.fallback
    · exact Q77610.fallback
    · exact Q77700.fallback
    · exact Q77748.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 77770 78026 712374903663 weights = [77826, 77880, 77910, 77970, 78000] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 77770≤q) (hi : q<78026) : sumDiv q (wList anchor) 0 ≤ 712374903663 ∨ Ankeny.Checker.checkGen q 253=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=712374903663) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q77826.fallback
    · exact Q77880.fallback
    · exact Q77910.fallback
    · exact Q77970.fallback
    · exact Q78000.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 78026 78282 712374903663 weights = [78078, 78090, 78120, 78210] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 78026≤q) (hi : q<78282) : sumDiv q (wList anchor) 0 ≤ 712374903663 ∨ Ankeny.Checker.checkGen q 253=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=712374903663) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q78078.fallback
    · exact Q78090.fallback
    · exact Q78120.fallback
    · exact Q78210.fallback
theorem candidates_eq6 : FM06.Chunk0.CRT.budgetMisses 78282 78478 712374903663 weights = [78330, 78390] := by decide +kernel
theorem familyPart6 (q : Nat) (lo : 78282≤q) (hi : q<78478) : sumDiv q (wList anchor) 0 ≤ 712374903663 ∨ Ankeny.Checker.checkGen q 253=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=712374903663) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq6] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q78330.fallback
    · exact Q78390.fallback
theorem family (q : Nat) (lo : 76746≤q) (hi : q<78478) : sumDiv q (wList anchor) 0 ≤ 712374903663 ∨ Ankeny.Checker.checkGen q 253=true := by
  by_cases bound0 : q < 77002
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 77258
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 77514
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 77770
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 78026
          · exact familyPart4 q (by omega) bound4
          · by_cases bound5 : q < 78282
            · exact familyPart5 q (by omega) bound5
            · exact familyPart6 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨76746,76820,16617,16618⟩, ⟨76820,76895,16618,16620⟩, ⟨76895,76970,16620,16621⟩, ⟨76970,77045,16621,16623⟩, ⟨77045,77120,16623,16624⟩, ⟨77120,77195,16624,16625⟩, ⟨77195,77270,16625,16627⟩, ⟨77270,77345,16627,16628⟩, ⟨77345,77420,16628,16630⟩, ⟨77420,77495,16630,16631⟩, ⟨77495,77570,16631,16633⟩, ⟨77570,77645,16633,16634⟩, ⟨77645,77720,16634,16635⟩, ⟨77720,77795,16635,16637⟩, ⟨77795,77870,16637,16638⟩, ⟨77870,77946,16638,16640⟩, ⟨77946,78022,16640,16641⟩, ⟨78022,78098,16641,16643⟩, ⟨78098,78174,16643,16644⟩, ⟨78174,78250,16644,16645⟩, ⟨78250,78326,16645,16647⟩, ⟨78326,78402,16647,16648⟩, ⟨78402,78478,16648,16650⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 76746 78478) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After65595.N253
namespace FM06.Chunk0After65595Sum_254
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_31 : terms 254 entries 0 31 = (2600613971412039387992723/956103028608000000000000 : Rat) := by
  decide +kernel
theorem s_31_32 : terms 254 entries 31 32 = (30010904183680321592418924387/49159018102242119680000000000 : Rat) := by
  decide +kernel
theorem s_0_63 : terms 254 entries 0 63 = (270795827085234165334118797124841799/81307845027488314120704000000000000 : Rat) := by
  rw [terms_split 254 entries 0 31 32, s_0_31, s_31_32]
  decide +kernel
theorem s_63_32 : terms 254 entries 63 32 = (1211471826000697178051621873/4743811073660497920000000000 : Rat) := by
  decide +kernel
theorem s_95_32 : terms 254 entries 95 32 = (824695387056274060941807119781/4756148689089825280000000000000 : Rat) := by
  decide +kernel
theorem s_63_64 : terms 254 entries 63 64 = (116232795374313188023142539358733569346341/271081048190862385562132368080000000000000 : Rat) := by
  rw [terms_split 254 entries 63 32 32, s_63_32, s_95_32]
  decide +kernel
theorem s_0_127 : terms 254 entries 0 127 = (1726213640945483701782392626844358571849977370106116745431085833/459187830337327713884504593318383375629963384931840000000000000 : Rat) := by
  rw [terms_split 254 entries 0 63 64, s_0_63, s_63_64]
  decide +kernel
theorem s_127_32 : terms 254 entries 127 32 = (80249267699352605321763333/716231184460872320000000000 : Rat) := by
  decide +kernel
theorem s_159_32 : terms 254 entries 159 32 = (20577033732521060572285089/387664523691560960000000000 : Rat) := by
  decide +kernel
theorem s_127_64 : terms 254 entries 127 64 = (564071203029047484670012680068649743247/3416060789580051742180134154240000000000 : Rat) := by
  rw [terms_split 254 entries 127 32 32, s_127_32, s_159_32]
  decide +kernel
theorem s_191_32 : terms 254 entries 191 32 = (11673845620211203072095627/396548317641041920000000000 : Rat) := by
  decide +kernel
theorem s_223_32 : terms 254 entries 223 32 = (17471565856356277771623415895903/1371128728183577800058880000000000 : Rat) := by
  decide +kernel
theorem s_191_64 : terms 254 entries 191 64 = (8817769264096475409642740375248072296107887/209045425700702523735032522731637760000000000 : Rat) := by
  rw [terms_split 254 entries 191 32 32, s_191_32, s_223_32]
  decide +kernel
theorem s_127_128 : terms 254 entries 127 128 = (45533507811687608234036096683876486332832996611038895459847855061623/219645632990046722581528886877441465124193322632300400586752000000000 : Rat) := by
  rw [terms_split 254 entries 127 64 64, s_127_64, s_191_64]
  decide +kernel
theorem s_0_255 : terms 254 entries 0 255 = (1643310565364313045539173995339879014825302022567883081565556022811742630450083201306669753624137029998392614076011/414289017512372344069374317564437521203184830941555559281300365393919253435350502575668542880011729280000000000000 : Rat) := by
  rw [terms_split 254 entries 0 127 128, s_0_127, s_127_128]
  decide +kernel
theorem cesaro : cesLo 254 = (1643310565364313045539173995339879014825302022567883081565556022811742630450083201306669753624137029998392614076011/414289017512372344069374317564437521203184830941555559281300365393919253435350502575668542880011729280000000000000 : Rat) := by
  rw [ces_terms_cap 254 700 (by decide), primes_eq, entries_eq]
  exact s_0_255
end FM06.Chunk0After65595Sum_254
namespace FM06.Lower.C0.Chunk0After65595.N254
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨254, (16711551/1048576 : Rat), (130559/8192 : Rat), (2834971967427/512000000000 : Rat), (886037044707/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1643310565364313045539173995339879014825302022567883081565556022811742630450083201306669753624137029998392614076011/414289017512372344069374317564437521203184830941555559281300365393919253435350502575668542880011729280000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (451737014237/40000000000 : Rat)
theorem core_eq : coreData 254 = base := by
  unfold coreData; simp only [show 254<NP by decide,ite_true,FM06.Chunk0After65595Sum_254.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((714633374941+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,308377029274), (3,200213808512), (5,125656566231), (7,107253919954), (11,86643558976), (13,80083163966), (17,70601368926), (19,67022153921), (23,61315807401), (29,55077887161), (31,53411005600), (37,49246939888), (41,46990577761), (43,45982582838), (47,44161111171), (53,41819529222), (59,39842852645), (61,39246249468), (67,37624684020), (71,36655718756), (73,36201393404), (79,34940032018), (83,34175009818), (89,33123841899), (97,31873165920), (101,31301467421), (103,31031589643), (107,30505258064), (109,30255069892), (113,29772581633), (127,28257011406), (131,27867371645), (137,27315460066), (139,27140422252), (149,26308465120), (151,26150816919), (157,25700358028), (163,25269874839), (167,24999492377), (173,24603611313), (179,24231013306), (181,24111792673), (191,23533623147), (193,23424887534), (197,23210522045), (199,23104836136), (211,22500694449), (223,21943914822), (227,21768890800), (229,21682399213), (233,21514905576), (239,21266585634), (241,21187353796), (251,20799560724)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 78478 78734 714633374941 weights = [78540, 78660, 78690] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 78478≤q) (hi : q<78734) : sumDiv q (wList anchor) 0 ≤ 714633374941 ∨ Ankeny.Checker.checkGen q 254=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=714633374941) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q78540.fallback
    · exact Q78660.fallback
    · exact Q78690.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 78734 78990 714633374941 weights = [78750, 78780, 78810, 78870, 78936, 78960] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 78734≤q) (hi : q<78990) : sumDiv q (wList anchor) 0 ≤ 714633374941 ∨ Ankeny.Checker.checkGen q 254=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=714633374941) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q78750.fallback
    · exact Q78780.fallback
    · exact Q78810.fallback
    · exact Q78870.fallback
    · exact Q78936.fallback
    · exact Q78960.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 78990 79246 714633374941 weights = [79002, 79050, 79170, 79200, 79212, 79230] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 78990≤q) (hi : q<79246) : sumDiv q (wList anchor) 0 ≤ 714633374941 ∨ Ankeny.Checker.checkGen q 254=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=714633374941) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q79002.fallback
    · exact Q79050.fallback
    · exact Q79170.fallback
    · exact Q79200.fallback
    · exact Q79212.fallback
    · exact Q79230.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 79246 79502 714633374941 weights = [79254, 79380, 79464] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 79246≤q) (hi : q<79502) : sumDiv q (wList anchor) 0 ≤ 714633374941 ∨ Ankeny.Checker.checkGen q 254=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=714633374941) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q79254.fallback
    · exact Q79380.fallback
    · exact Q79464.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 79502 79758 714633374941 weights = [79530, 79560, 79590, 79716] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 79502≤q) (hi : q<79758) : sumDiv q (wList anchor) 0 ≤ 714633374941 ∨ Ankeny.Checker.checkGen q 254=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=714633374941) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q79530.fallback
    · exact Q79560.fallback
    · exact Q79590.fallback
    · exact Q79716.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 79758 80014 714633374941 weights = [79794, 79800, 79860, 79926, 79950, 79980, 80010] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 79758≤q) (hi : q<80014) : sumDiv q (wList anchor) 0 ≤ 714633374941 ∨ Ankeny.Checker.checkGen q 254=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=714633374941) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q79794.fallback
    · exact Q79800.fallback
    · exact Q79860.fallback
    · exact Q79926.fallback
    · exact Q79950.fallback
    · exact Q79980.fallback
    · exact Q80010.fallback
theorem candidates_eq6 : FM06.Chunk0.CRT.budgetMisses 80014 80248 714633374941 weights = [80040, 80070, 80190, 80220] := by decide +kernel
theorem familyPart6 (q : Nat) (lo : 80014≤q) (hi : q<80248) : sumDiv q (wList anchor) 0 ≤ 714633374941 ∨ Ankeny.Checker.checkGen q 254=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=714633374941) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq6] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q80040.fallback
    · exact Q80070.fallback
    · exact Q80190.fallback
    · exact Q80220.fallback
theorem family (q : Nat) (lo : 78478≤q) (hi : q<80248) : sumDiv q (wList anchor) 0 ≤ 714633374941 ∨ Ankeny.Checker.checkGen q 254=true := by
  by_cases bound0 : q < 78734
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 78990
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 79246
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 79502
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 79758
          · exact familyPart4 q (by omega) bound4
          · by_cases bound5 : q < 80014
            · exact familyPart5 q (by omega) bound5
            · exact familyPart6 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨78478,78554,16650,16651⟩, ⟨78554,78630,16651,16653⟩, ⟨78630,78706,16653,16654⟩, ⟨78706,78782,16654,16655⟩, ⟨78782,78858,16655,16657⟩, ⟨78858,78935,16657,16658⟩, ⟨78935,79012,16658,16660⟩, ⟨79012,79089,16660,16661⟩, ⟨79089,79166,16661,16663⟩, ⟨79166,79243,16663,16664⟩, ⟨79243,79320,16664,16666⟩, ⟨79320,79397,16666,16667⟩, ⟨79397,79474,16667,16668⟩, ⟨79474,79551,16668,16670⟩, ⟨79551,79628,16670,16671⟩, ⟨79628,79705,16671,16673⟩, ⟨79705,79782,16673,16674⟩, ⟨79782,79859,16674,16676⟩, ⟨79859,79936,16676,16677⟩, ⟨79936,80014,16677,16678⟩, ⟨80014,80092,16678,16680⟩, ⟨80092,80170,16680,16681⟩, ⟨80170,80248,16681,16683⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 78478 80248) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After65595.N254
