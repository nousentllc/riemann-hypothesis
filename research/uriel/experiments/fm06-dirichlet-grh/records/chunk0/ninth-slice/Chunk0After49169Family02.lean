import FamilyRows
import Chunk0After49169Lift02
namespace FM06.Chunk0After49169Sum_239
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_30 : terms 239 entries 0 30 = (20424309425058020779049/7528370304000000000000 : Rat) := by
  decide +kernel
theorem s_30_30 : terms 239 entries 30 30 = (209327412536443569112135893/379146938377303040000000000 : Rat) := by
  decide +kernel
theorem s_0_60 : terms 239 entries 0 60 = (130018257021958177597201755317439697/39820850331085465317312000000000000 : Rat) := by
  rw [terms_split 239 entries 0 30 30, s_0_30, s_30_30]
  decide +kernel
theorem s_60_30 : terms 239 entries 60 30 = (40664791348187160185423764021/136141774887591336960000000000 : Rat) := by
  decide +kernel
theorem s_90_30 : terms 239 entries 90 30 = (243431286231327536175759183/1627372278729374720000000000 : Rat) := by
  decide +kernel
theorem s_60_60 : terms 239 entries 60 60 = (4058165596032300388938279793669232012623/9052748693656882391662883995392000000000 : Rat) := by
  rw [terms_split 239 entries 60 30 30, s_60_30, s_90_30]
  decide +kernel
theorem s_0_120 : terms 239 entries 0 120 = (7292877283960072033080911074895267268666463692569727966395437/1963956539918062341059352143935104273005748908352000000000000 : Rat) := by
  rw [terms_split 239 entries 0 60 60, s_0_60, s_60_60]
  decide +kernel
theorem s_120_30 : terms 239 entries 120 30 = (7621100531702979201463899783/79426826842183040000000000000 : Rat) := by
  decide +kernel
theorem s_150_30 : terms 239 entries 150 30 = (1490559829343697582913312743/23888466571260328960000000000 : Rat) := by
  decide +kernel
theorem s_120_60 : terms 239 entries 120 60 = (122763648482853649656766894684205789900763/775278299016398137965432725440000000000000 : Rat) := by
  rw [terms_split 239 entries 120 30 30, s_120_30, s_150_30]
  decide +kernel
theorem s_180_30 : terms 239 entries 180 30 = (8611079251025552297201211/320078435512069120000000000 : Rat) := by
  decide +kernel
theorem s_210_30 : terms 239 entries 210 30 = (5142868877737625798399631/697384741299266560000000000 : Rat) := by
  decide +kernel
theorem s_180_60 : terms 239 entries 180 60 = (781592889911364366620898447177584877/22801898468661976369555018880000000000 : Rat) := by
  rw [terms_split 239 entries 180 30 30, s_180_30, s_210_30]
  decide +kernel
theorem s_120_120 : terms 239 entries 120 120 = (22262004802316496389104864623357495922189511589627141767447835789/115571502740120753940440106584757487089358035286016320000000000000 : Rat) := by
  rw [terms_split 239 entries 120 60 60, s_120_60, s_180_60]
  decide +kernel
theorem s_0_240 : terms 239 entries 0 240 = (2229266567754648425851489116295098866444396155017301815161480422401018561021820451750224619711124112230681883/570730931753445890117778288732259786859732344400483211388609277129268890462149331547487150815840000000000000 : Rat) := by
  rw [terms_split 239 entries 0 120 120, s_0_120, s_120_120]
  decide +kernel
theorem cesaro : cesLo 239 = (2229266567754648425851489116295098866444396155017301815161480422401018561021820451750224619711124112230681883/570730931753445890117778288732259786859732344400483211388609277129268890462149331547487150815840000000000000 : Rat) := by
  rw [ces_terms_cap 239 700 (by decide), primes_eq, entries_eq]
  exact s_0_240
end FM06.Chunk0After49169Sum_239
namespace FM06.Lower.C0.Chunk0After49169.N239
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨239, (16210591/1048576 : Rat), (506581/32768 : Rat), (5607560688627/1024000000000 : Rat), (876289662477/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (2229266567754648425851489116295098866444396155017301815161480422401018561021820451750224619711124112230681883/570730931753445890117778288732259786859732344400483211388609277129268890462149331547487150815840000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (876506270971/80000000000 : Rat)
theorem core_eq : coreData 239 = base := by
  unfold coreData; simp only [show 239<NP by decide,ite_true,FM06.Chunk0After49169Sum_239.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((680153193292+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,301414977080), (3,195474870646), (5,122739769856), (7,104708278725), (11,84511257396), (13,78081846447), (17,68788881611), (19,65280801656), (23,59687662984), (29,53573384910), (31,51939509015), (37,47857949732), (41,45646304868), (43,44658309834), (47,42872995665), (53,40577937183), (59,38640626832), (61,38055907901), (67,36466736820), (71,35517158301), (73,35071937548), (79,33835892573), (83,33086262280), (89,32056294425), (97,30830926793), (101,30270828098), (103,30006443834), (107,29490819879), (109,29245734861), (113,28773099095), (127,27288607544), (131,26906995183), (137,26366485526), (139,26195072966), (149,25380387551), (151,25226021500), (157,24784965472), (163,24363491498), (167,24098785766), (173,23711231069), (179,23346496654), (181,23229797787), (191,22663888185), (193,22557466082), (197,22347667296), (199,22244235799), (211,21653025014), (223,21108232368), (227,20936991153), (229,20852371492), (233,20688508099), (239,20445582578)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 55971 56227 680153193292 weights = [55986, 56028, 56070, 56100, 56160, 56166, 56202] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 55971≤q) (hi : q<56227) : sumDiv q (wList anchor) 0 ≤ 680153193292 ∨ Ankeny.Checker.checkGen q 239=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=680153193292) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q55986.fallback
    · exact Q56028.fallback
    · exact Q56070.fallback
    · exact Q56100.fallback
    · exact Q56160.fallback
    · exact Q56166.fallback
    · exact Q56202.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 56227 56483 680153193292 weights = [56238, 56280, 56364, 56406, 56430] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 56227≤q) (hi : q<56483) : sumDiv q (wList anchor) 0 ≤ 680153193292 ∨ Ankeny.Checker.checkGen q 239=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=680153193292) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q56238.fallback
    · exact Q56280.fallback
    · exact Q56364.fallback
    · exact Q56406.fallback
    · exact Q56430.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 56483 56739 680153193292 weights = [56490, 56550, 56580, 56610, 56658, 56700, 56730] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 56483≤q) (hi : q<56739) : sumDiv q (wList anchor) 0 ≤ 680153193292 ∨ Ankeny.Checker.checkGen q 239=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=680153193292) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q56490.fallback
    · exact Q56550.fallback
    · exact Q56580.fallback
    · exact Q56610.fallback
    · exact Q56658.fallback
    · exact Q56700.fallback
    · exact Q56730.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 56739 56995 680153193292 weights = [56760, 56826, 56910, 56940, 56994] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 56739≤q) (hi : q<56995) : sumDiv q (wList anchor) 0 ≤ 680153193292 ∨ Ankeny.Checker.checkGen q 239=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=680153193292) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q56760.fallback
    · exact Q56826.fallback
    · exact Q56910.fallback
    · exact Q56940.fallback
    · exact Q56994.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 56995 57251 680153193292 weights = [57000, 57018, 57090, 57120, 57246] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 56995≤q) (hi : q<57251) : sumDiv q (wList anchor) 0 ≤ 680153193292 ∨ Ankeny.Checker.checkGen q 239=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=680153193292) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q57000.fallback
    · exact Q57018.fallback
    · exact Q57090.fallback
    · exact Q57120.fallback
    · exact Q57246.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 57251 57284 680153193292 weights = [57270] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 57251≤q) (hi : q<57284) : sumDiv q (wList anchor) 0 ≤ 680153193292 ∨ Ankeny.Checker.checkGen q 239=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=680153193292) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q57270.fallback
theorem family (q : Nat) (lo : 55971≤q) (hi : q<57284) : sumDiv q (wList anchor) 0 ≤ 680153193292 ∨ Ankeny.Checker.checkGen q 239=true := by
  by_cases bound0 : q < 56227
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 56483
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 56739
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 56995
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 57251
          · exact familyPart4 q (by omega) bound4
          · exact familyPart5 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨55971,56025,16150,16152⟩, ⟨56025,56079,16152,16153⟩, ⟨56079,56133,16153,16155⟩, ⟨56133,56187,16155,16156⟩, ⟨56187,56241,16156,16158⟩, ⟨56241,56295,16158,16159⟩, ⟨56295,56349,16159,16160⟩, ⟨56349,56404,16160,16162⟩, ⟨56404,56459,16162,16163⟩, ⟨56459,56514,16163,16165⟩, ⟨56514,56569,16165,16166⟩, ⟨56569,56624,16166,16168⟩, ⟨56624,56679,16168,16169⟩, ⟨56679,56734,16169,16170⟩, ⟨56734,56789,16170,16172⟩, ⟨56789,56844,16172,16173⟩, ⟨56844,56899,16173,16175⟩, ⟨56899,56954,16175,16176⟩, ⟨56954,57009,16176,16178⟩, ⟨57009,57064,16178,16179⟩, ⟨57064,57119,16179,16180⟩, ⟨57119,57174,16180,16182⟩, ⟨57174,57229,16182,16183⟩, ⟨57229,57284,16183,16185⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 55971 57284) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After49169.N239
namespace FM06.Chunk0After49169Sum_240
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_30 : terms 240 entries 0 30 = (40856092932815675723713/15056740608000000000000 : Rat) := by
  decide +kernel
theorem s_30_30 : terms 240 entries 30 30 = (70132036122852864656253157/126911109080268800000000000 : Rat) := by
  decide +kernel
theorem s_0_60 : terms 240 entries 0 60 = (17413649394539204953028248352061031/5331661969015627155456000000000000 : Rat) := by
  rw [terms_split 240 entries 0 30 30, s_0_30, s_30_30]
  decide +kernel
theorem s_60_30 : terms 240 entries 60 30 = (1363701782006377337078090269/4557046858162053120000000000 : Rat) := by
  decide +kernel
theorem s_90_30 : terms 240 entries 90 30 = (81748365488263283145828969/544727122587238400000000000 : Rat) := by
  decide +kernel
theorem s_60_60 : terms 240 entries 60 60 = (27230871091005780591647545559390347266503/60604175355025154086446085324800000000000 : Rat) := by
  rw [terms_split 240 entries 60 30 30, s_60_30, s_90_30]
  decide +kernel
theorem s_0_120 : terms 240 entries 0 120 = (488495142112900463962079892294339839961551135059592017743143/131478262086564842916107256497747566393690303488000000000000 : Rat) := by
  rw [terms_split 240 entries 0 60 60, s_0_60, s_60_60]
  decide +kernel
theorem s_120_30 : terms 240 entries 120 30 = (512913085818445190680756327/5317277110773760000000000000 : Rat) := by
  decide +kernel
theorem s_150_30 : terms 240 entries 150 30 = (1007117638463552710352237933/15992278876157542400000000000 : Rat) := by
  decide +kernel
theorem s_120_60 : terms 240 entries 120 60 = (33100030943598323956520675369068636939963/207605904339119166651831357440000000000000 : Rat) := by
  rw [terms_split 240 entries 120 30 30, s_120_30, s_150_30]
  decide +kernel
theorem s_180_30 : terms 240 entries 180 30 = (234517630325580447082989/8571138022080512000000000 : Rat) := by
  decide +kernel
theorem s_210_31 : terms 240 entries 210 31 = (886165205789637474894334519/111581558607882649600000000000 : Rat) := by
  decide +kernel
theorem s_180_61 : terms 240 entries 180 61 = (8049794912801712815235866801306872007/228018984686619763695550188800000000000 : Rat) := by
  rw [terms_split 240 entries 180 30 31, s_180_30, s_210_31]
  decide +kernel
theorem s_120_121 : terms 240 entries 120 121 = (1440409437729941728403200050919735642567287261258611828256572827671/7396576175367728252188166821424479173718914258305044480000000000000 : Rat) := by
  rw [terms_split 240 entries 120 60 61, s_120_60, s_180_61]
  decide +kernel
theorem s_0_241 : terms 240 entries 0 241 = (285650094613955151534228729550799041838042314455820402800024341288913025859199039361878883641663979097060707949/73053559264441073935075620957729252718045740083261851057741987472546417979155114438078355304427520000000000000 : Rat) := by
  rw [terms_split 240 entries 0 120 121, s_0_120, s_120_121]
  decide +kernel
theorem cesaro : cesLo 240 = (285650094613955151534228729550799041838042314455820402800024341288913025859199039361878883641663979097060707949/73053559264441073935075620957729252718045740083261851057741987472546417979155114438078355304427520000000000000 : Rat) := by
  rw [ces_terms_cap 240 700 (by decide), primes_eq, entries_eq]
  exact s_0_241
end FM06.Chunk0After49169Sum_240
namespace FM06.Lower.C0.Chunk0After49169.N240
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨240, (16244469/1048576 : Rat), (8122235/524288 : Rat), (1753662366159/320000000000 : Rat), (876939487959/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (285650094613955151534228729550799041838042314455820402800024341288913025859199039361878883641663979097060707949/73053559264441073935075620957729252718045740083261851057741987472546417979155114438078355304427520000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1756586582093/160000000000 : Rat)
theorem core_eq : coreData 240 = base := by
  unfold coreData; simp only [show 240<NP by decide,ite_true,FM06.Chunk0After49169Sum_240.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((682517757361+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,301881583696), (3,195791598997), (5,122935078896), (7,104878581826), (11,84653720579), (13,78215489887), (17,68909813103), (19,65396945428), (23,59796188901), (29,53673593174), (31,52037497470), (37,47950390144), (41,45735739071), (43,44746399648), (47,42958655292), (53,40660470586), (59,38720515478), (61,38134998286), (67,36543651408), (71,35592771003), (73,35146938888), (79,33909194163), (83,33158530586), (89,32127139711), (97,30900073582), (101,30339196528), (103,30074443613), (107,29558101279), (109,29312673877), (113,28839377142), (127,27352801046), (131,26970650356), (137,26429376116), (139,26257720456), (149,25441877060), (151,25287290987), (157,24845604611), (163,24423526775), (167,24158440528), (173,23770327828), (179,23405066419), (181,23288198549), (191,22721467469), (193,22614890342), (197,22404785579), (199,22301203045), (211,21709126010), (223,21163530443), (227,20992035855), (229,20907290821), (233,20743184276), (239,20499897500)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 57284 57540 682517757361 weights = [57288, 57330, 57420, 57486] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 57284≤q) (hi : q<57540) : sumDiv q (wList anchor) 0 ≤ 682517757361 ∨ Ankeny.Checker.checkGen q 240=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=682517757361) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q57288.fallback
    · exact Q57330.fallback
    · exact Q57420.fallback
    · exact Q57486.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 57540 57796 682517757361 weights = [57540, 57570, 57630, 57684, 57720, 57750] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 57540≤q) (hi : q<57796) : sumDiv q (wList anchor) 0 ≤ 682517757361 ∨ Ankeny.Checker.checkGen q 240=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=682517757361) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q57540.fallback
    · exact Q57570.fallback
    · exact Q57630.fallback
    · exact Q57684.fallback
    · exact Q57720.fallback
    · exact Q57750.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 57796 58052 682517757361 weights = [57810, 57876, 57960] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 57796≤q) (hi : q<58052) : sumDiv q (wList anchor) 0 ≤ 682517757361 ∨ Ankeny.Checker.checkGen q 240=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=682517757361) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q57810.fallback
    · exact Q57876.fallback
    · exact Q57960.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 58052 58308 682517757361 weights = [58080, 58110, 58140, 58170, 58212, 58254, 58290] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 58052≤q) (hi : q<58308) : sumDiv q (wList anchor) 0 ≤ 682517757361 ∨ Ankeny.Checker.checkGen q 240=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=682517757361) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q58080.fallback
    · exact Q58110.fallback
    · exact Q58140.fallback
    · exact Q58170.fallback
    · exact Q58212.fallback
    · exact Q58254.fallback
    · exact Q58290.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 58308 58564 682517757361 weights = [58344, 58380, 58410, 58422, 58500, 58548] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 58308≤q) (hi : q<58564) : sumDiv q (wList anchor) 0 ≤ 682517757361 ∨ Ankeny.Checker.checkGen q 240=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=682517757361) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q58344.fallback
    · exact Q58380.fallback
    · exact Q58410.fallback
    · exact Q58422.fallback
    · exact Q58500.fallback
    · exact Q58548.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 58564 58573 682517757361 weights = [] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 58564≤q) (hi : q<58573) : sumDiv q (wList anchor) 0 ≤ 682517757361 ∨ Ankeny.Checker.checkGen q 240=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=682517757361) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp at bad
theorem family (q : Nat) (lo : 57284≤q) (hi : q<58573) : sumDiv q (wList anchor) 0 ≤ 682517757361 ∨ Ankeny.Checker.checkGen q 240=true := by
  by_cases bound0 : q < 57540
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 57796
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 58052
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 58308
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 58564
          · exact familyPart4 q (by omega) bound4
          · exact familyPart5 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨57284,57339,16185,16186⟩, ⟨57339,57394,16186,16188⟩, ⟨57394,57450,16188,16189⟩, ⟨57450,57506,16189,16190⟩, ⟨57506,57562,16190,16192⟩, ⟨57562,57618,16192,16193⟩, ⟨57618,57674,16193,16195⟩, ⟨57674,57730,16195,16196⟩, ⟨57730,57786,16196,16198⟩, ⟨57786,57842,16198,16199⟩, ⟨57842,57898,16199,16200⟩, ⟨57898,57954,16200,16202⟩, ⟨57954,58010,16202,16203⟩, ⟨58010,58066,16203,16205⟩, ⟨58066,58122,16205,16206⟩, ⟨58122,58178,16206,16208⟩, ⟨58178,58234,16208,16209⟩, ⟨58234,58290,16209,16210⟩, ⟨58290,58346,16210,16212⟩, ⟨58346,58402,16212,16213⟩, ⟨58402,58459,16213,16215⟩, ⟨58459,58516,16215,16216⟩, ⟨58516,58573,16216,16218⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 57284 58573) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After49169.N240
namespace FM06.Chunk0After49169Sum_241
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_30 : terms 241 entries 0 30 = (4924052351286895207498409/1814337243264000000000000 : Rat) := by
  decide +kernel
theorem s_30_30 : terms 241 entries 30 30 = (211464804200673618825383049/382319716104309760000000000 : Rat) := by
  decide +kernel
theorem s_0_60 : terms 241 entries 0 60 = (16398310487016237087277746245434471/5019259900518617751816000000000000 : Rat) := by
  rw [terms_split 241 entries 0 30 30, s_0_30, s_30_30]
  decide +kernel
theorem s_60_30 : terms 241 entries 60 30 = (41157315572195480039261652119/137281036602131850240000000000 : Rat) := by
  decide +kernel
theorem s_90_31 : terms 241 entries 90 31 = (247058906698252162699214631/1640990456794055680000000000 : Rat) := by
  decide +kernel
theorem s_60_61 : terms 241 entries 60 61 = (41110957312694337885559838741478721673279/91285039128506638342709416020480000000000 : Rat) := by
  rw [terms_split 241 entries 60 30 31, s_60_30, s_90_31]
  decide +kernel
theorem s_0_121 : terms 241 entries 0 121 = (7361976979426941885781485693934927930180070359218032565898853/1980391322678882946423865550997322718804960196288000000000000 : Rat) := by
  rw [terms_split 241 entries 0 60 61, s_0_60, s_60_61]
  decide +kernel
theorem s_121_30 : terms 241 entries 121 30 = (7766292042850376518958790027/80091486481029760000000000000 : Rat) := by
  decide +kernel
theorem s_151_30 : terms 241 entries 151 30 = (47837283938967517129481283/752761564287884320000000000 : Rat) := by
  decide +kernel
theorem s_121_60 : terms 241 entries 121 60 = (250973167188267560034276341167617974297919/1563531967053991223846604910720000000000000 : Rat) := by
  rw [terms_split 241 entries 121 30 30, s_121_30, s_151_30]
  decide +kernel
theorem s_181_30 : terms 241 entries 181 30 = (2244435755848245308505741/80689229035992320000000000 : Rat) := by
  decide +kernel
theorem s_211_31 : terms 241 entries 211 31 = (357337488897404964716372937/42017430663280810240000000000 : Rat) := by
  decide +kernel
theorem s_181_61 : terms 241 entries 181 61 = (199589455125666131508926877587287070733/5495257530947536305062759550080000000000 : Rat) := by
  rw [terms_split 241 entries 181 30 31, s_181_30, s_211_31]
  decide +kernel
theorem s_121_121 : terms 241 entries 121 121 = (10964903270441840652055875473831151587702722379037403659008526907923/55705464320738203399292131373853108777070573007859866240000000000000 : Rat) := by
  rw [terms_split 241 entries 121 60 61, s_121_60, s_181_61]
  decide +kernel
theorem s_0_242 : terms 241 entries 0 242 = (2153572580435883377899407348083871111249791992640765506705989835518321643551125238554968518181125035163378739087/550184618210321838073538270337898434532781980002065815778619343152615210405511955611777613386469760000000000000 : Rat) := by
  rw [terms_split 241 entries 0 121 121, s_0_121, s_121_121]
  decide +kernel
theorem cesaro : cesLo 241 = (2153572580435883377899407348083871111249791992640765506705989835518321643551125238554968518181125035163378739087/550184618210321838073538270337898434532781980002065815778619343152615210405511955611777613386469760000000000000 : Rat) := by
  rw [ces_terms_cap 241 700 (by decide), primes_eq, entries_eq]
  exact s_0_242
end FM06.Chunk0After49169Sum_241
namespace FM06.Lower.C0.Chunk0After49169.N241
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨241, (16278277/1048576 : Rat), (8139139/524288 : Rat), (28079392273953/5120000000000 : Rat), (877589313441/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (2153572580435883377899407348083871111249791992640765506705989835518321643551125238554968518181125035163378739087/550184618210321838073538270337898434532781980002065815778619343152615210405511955611777613386469760000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1760268926491/160000000000 : Rat)
theorem core_eq : coreData 241 = base := by
  unfold coreData; simp only [show 241<NP by decide,ite_true,FM06.Chunk0After49169Sum_241.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((684800065397+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,302347830203), (3,196108209616), (5,123130262742), (7,105048797764), (11,84796137774), (13,78349100024), (17,69030729168), (19,65513080353), (23,59904716219), (29,53773813693), (31,52135500997), (37,48042852533), (41,45825198886), (43,44834516677), (47,43044344990), (53,40743037635), (59,38800440720), (61,38214126134), (67,36620605805), (71,35668424882), (73,35221982042), (79,33982539306), (83,33230843482), (89,32198030990), (97,30969268001), (101,30407613317), (103,30142492102), (107,29625432048), (109,29379662576), (113,28905705472), (127,27417046663), (131,27034358103), (137,26492319926), (139,26320421372), (149,25503420942), (151,25348615023), (157,24906298804), (163,24483617578), (167,24218151116), (173,23829480835), (179,23463692832), (181,23346656086), (191,22779104131), (193,22672372095), (197,22461961575), (199,22358228113), (211,21765285435), (223,21218887498), (227,21047139708), (229,20962269384), (233,20797919853), (239,20554272058), (241,20476533746)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 58573 58829 684800065397 weights = [58590, 58650, 58674, 58710, 58740, 58800] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 58573≤q) (hi : q<58829) : sumDiv q (wList anchor) 0 ≤ 684800065397 ∨ Ankeny.Checker.checkGen q 241=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=684800065397) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q58590.fallback
    · exact Q58650.fallback
    · exact Q58674.fallback
    · exact Q58710.fallback
    · exact Q58740.fallback
    · exact Q58800.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 58829 59085 684800065397 weights = [58830, 58890, 58926, 58938, 59010, 59052, 59070] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 58829≤q) (hi : q<59085) : sumDiv q (wList anchor) 0 ≤ 684800065397 ∨ Ankeny.Checker.checkGen q 241=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=684800065397) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q58830.fallback
    · exact Q58890.fallback
    · exact Q58926.fallback
    · exact Q58938.fallback
    · exact Q59010.fallback
    · exact Q59052.fallback
    · exact Q59070.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 59085 59341 684800065397 weights = [59136, 59160, 59202, 59220, 59262, 59280, 59334, 59340] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 59085≤q) (hi : q<59341) : sumDiv q (wList anchor) 0 ≤ 684800065397 ∨ Ankeny.Checker.checkGen q 241=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=684800065397) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q59136.fallback
    · exact Q59160.fallback
    · exact Q59202.fallback
    · exact Q59220.fallback
    · exact Q59262.fallback
    · exact Q59280.fallback
    · exact Q59334.fallback
    · exact Q59340.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 59341 59597 684800065397 weights = [59400, 59430, 59466, 59514] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 59341≤q) (hi : q<59597) : sumDiv q (wList anchor) 0 ≤ 684800065397 ∨ Ankeny.Checker.checkGen q 241=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=684800065397) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q59400.fallback
    · exact Q59430.fallback
    · exact Q59466.fallback
    · exact Q59514.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 59597 59853 684800065397 weights = [59598, 59640, 59670, 59730, 59850] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 59597≤q) (hi : q<59853) : sumDiv q (wList anchor) 0 ≤ 684800065397 ∨ Ankeny.Checker.checkGen q 241=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=684800065397) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q59598.fallback
    · exact Q59640.fallback
    · exact Q59670.fallback
    · exact Q59730.fallback
    · exact Q59850.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 59853 59950 684800065397 weights = [59892] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 59853≤q) (hi : q<59950) : sumDiv q (wList anchor) 0 ≤ 684800065397 ∨ Ankeny.Checker.checkGen q 241=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=684800065397) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q59892.fallback
theorem family (q : Nat) (lo : 58573≤q) (hi : q<59950) : sumDiv q (wList anchor) 0 ≤ 684800065397 ∨ Ankeny.Checker.checkGen q 241=true := by
  by_cases bound0 : q < 58829
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 59085
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 59341
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 59597
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 59853
          · exact familyPart4 q (by omega) bound4
          · exact familyPart5 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨58573,58630,16218,16219⟩, ⟨58630,58687,16219,16220⟩, ⟨58687,58744,16220,16222⟩, ⟨58744,58801,16222,16223⟩, ⟨58801,58858,16223,16225⟩, ⟨58858,58915,16225,16226⟩, ⟨58915,58972,16226,16228⟩, ⟨58972,59029,16228,16229⟩, ⟨59029,59086,16229,16230⟩, ⟨59086,59143,16230,16232⟩, ⟨59143,59200,16232,16233⟩, ⟨59200,59257,16233,16235⟩, ⟨59257,59314,16235,16236⟩, ⟨59314,59371,16236,16238⟩, ⟨59371,59428,16238,16239⟩, ⟨59428,59486,16239,16240⟩, ⟨59486,59544,16240,16242⟩, ⟨59544,59602,16242,16243⟩, ⟨59602,59660,16243,16245⟩, ⟨59660,59718,16245,16246⟩, ⟨59718,59776,16246,16248⟩, ⟨59776,59834,16248,16249⟩, ⟨59834,59892,16249,16250⟩, ⟨59892,59950,16250,16252⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 58573 59950) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After49169.N241
