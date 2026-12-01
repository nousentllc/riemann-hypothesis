import FamilyRows
import Chunk0After10245Lift04
namespace FM06.Chunk0After10245Sum_182
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_22 : terms 182 entries 0 22 = (3564858196390254773/1504921600000000000 : Rat) := by
  decide +kernel
theorem s_22_23 : terms 182 entries 22 23 = (119024021720144068902784937/188527267149312000000000000 : Rat) := by
  decide +kernel
theorem s_0_45 : terms 182 entries 0 45 = (182691190493173521035908839181/60894307289227776000000000000 : Rat) := by
  rw [terms_split 182 entries 0 22 23, s_0_22, s_22_23]
  decide +kernel
theorem s_45_23 : terms 182 entries 45 23 = (9371148402110820411069/33345090408448000000000 : Rat) := by
  decide +kernel
theorem s_68_23 : terms 182 entries 68 23 = (104871349819439358745573/634162075013376000000000 : Rat) := by
  decide +kernel
theorem s_45_46 : terms 182 entries 45 46 = (405209974112554214922145017577063/907717707972613544767488000000000 : Rat) := by
  rw [terms_split 182 entries 45 23 23, s_45_23, s_68_23]
  decide +kernel
theorem s_0_91 : terms 182 entries 0 91 = (85184066551804987352260960274628589529050905883/24715813623743458596328295966131968000000000000 : Rat) := by
  rw [terms_split 182 entries 0 45 46, s_0_45, s_45_46]
  decide +kernel
theorem s_91_23 : terms 182 entries 91 23 = (28008820584795136051455783/247850840777193472000000000 : Rat) := by
  decide +kernel
theorem s_114_23 : terms 182 entries 114 23 = (208498193486439403167/6090472960000000000000 : Rat) := by
  decide +kernel
theorem s_91_46 : terms 182 entries 91 46 = (8348235312850290446454546647464551/56698048522639807162880000000000000 : Rat) := by
  rw [terms_split 182 entries 91 23 23, s_91_23, s_114_23]
  decide +kernel
theorem s_137_23 : terms 182 entries 137 23 = (2095892747399472462342099/62681529396828160000000000 : Rat) := by
  decide +kernel
theorem s_160_23 : terms 182 entries 160 23 = (191885514259666487596317/21367335951503360000000000 : Rat) := by
  decide +kernel
theorem s_137_46 : terms 182 entries 137 46 = (8709545776542979834564137757761597/205329133231955986186219520000000000 : Rat) := by
  rw [terms_split 182 entries 137 23 23, s_137_23, s_160_23]
  decide +kernel
theorem s_91_92 : terms 182 entries 91 92 = (4146541034128124100299270238177436217723980753900112349/21863283426789765316902763215854843416549120000000000000 : Rat) := by
  rw [terms_split 182 entries 91 46 46, s_91_46, s_137_46]
  decide +kernel
theorem s_0_183 : terms 182 entries 0 183 = (10543057423223673328149901872199079438920140441938290406707029295779622566628202394869/2899472218297213313358983531088263231805615615869079284595639732748353120000000000000 : Rat) := by
  rw [terms_split 182 entries 0 91 92, s_0_91, s_91_92]
  decide +kernel
theorem cesaro : cesLo 182 = (10543057423223673328149901872199079438920140441938290406707029295779622566628202394869/2899472218297213313358983531088263231805615615869079284595639732748353120000000000000 : Rat) := by
  rw [ces_terms_cap 182 700 (by decide), primes_eq, entries_eq]
  exact s_0_183
end FM06.Chunk0After10245Sum_182
namespace FM06.Lower.C0.Chunk0After10245.N182
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨182, (14146063/1048576 : Rat), (884129/65536 : Rat), (53282223749661/10240000000000 : Rat), (104080381367/20000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (10543057423223673328149901872199079438920140441938290406707029295779622566628202394869/2899472218297213313358983531088263231805615615869079284595639732748353120000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (765386113549/80000000000 : Rat)
theorem core_eq : coreData 182 = base := by
  unfold coreData; simp only [show 182<NP by decide,ite_true,FM06.Chunk0After10245Sum_182.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((545303473288+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,272232100379), (3,175498012144), (5,110490853327), (7,94001739106), (11,75526103710), (13,69643329446), (17,61139703099), (19,57929458025), (23,52811020738), (29,47216262501), (31,45721319258), (37,41987496756), (41,39964661306), (43,39061176985), (47,37428792436), (53,35330812540), (59,33560500906), (61,33026271616), (67,31574781723), (71,30707710398), (73,30301257307), (79,29173107330), (83,28489135591), (89,27549682049), (97,26432499933), (101,25922044862), (103,25681157713), (107,25211411390), (109,24988185860), (113,24557781720), (127,23206693779), (131,22859581197), (137,22368095624), (139,22212270816), (149,21471945295), (151,21331723694), (157,20931179769), (163,20548566740), (167,20308338139), (173,19956739233), (179,19625960445), (181,19520149648)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 13905 14161 545303473288 weights = [13920, 13944, 13950, 13980, 13986, 13992, 14010, 14022, 14028, 14040, 14058, 14070, 14076, 14100, 14124, 14130, 14136, 14160] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 13905≤q) (hi : q<14161) : sumDiv q (wList anchor) 0 ≤ 545303473288 ∨ Ankeny.Checker.checkGen q 182=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=545303473288) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q13920.fallback
    · exact Q13944.fallback
    · exact Q13950.fallback
    · exact Q13980.fallback
    · exact Q13986.fallback
    · exact Q13992.fallback
    · exact Q14010.fallback
    · exact Q14022.fallback
    · exact Q14028.fallback
    · exact Q14040.fallback
    · exact Q14058.fallback
    · exact Q14070.fallback
    · exact Q14076.fallback
    · exact Q14100.fallback
    · exact Q14124.fallback
    · exact Q14130.fallback
    · exact Q14136.fallback
    · exact Q14160.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 14161 14282 545303473288 weights = [14190, 14196, 14220, 14238, 14250, 14274, 14280] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 14161≤q) (hi : q<14282) : sumDiv q (wList anchor) 0 ≤ 545303473288 ∨ Ankeny.Checker.checkGen q 182=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=545303473288) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q14190.fallback
    · exact Q14196.fallback
    · exact Q14220.fallback
    · exact Q14238.fallback
    · exact Q14250.fallback
    · exact Q14274.fallback
    · exact Q14280.fallback
theorem family (q : Nat) (lo : 13905≤q) (hi : q<14282) : sumDiv q (wList anchor) 0 ≤ 545303473288 ∨ Ankeny.Checker.checkGen q 182=true := by
  by_cases bound0 : q < 14161
  · exact familyPart0 q (by omega) bound0
  · exact familyPart1 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨13905,13918,14093,14095⟩, ⟨13918,13931,14095,14096⟩, ⟨13931,13944,14096,14097⟩, ⟨13944,13957,14097,14099⟩, ⟨13957,13970,14099,14100⟩, ⟨13970,13983,14100,14101⟩, ⟨13983,13996,14101,14103⟩, ⟨13996,14009,14103,14104⟩, ⟨14009,14022,14104,14106⟩, ⟨14022,14035,14106,14107⟩, ⟨14035,14048,14107,14108⟩, ⟨14048,14061,14108,14110⟩, ⟨14061,14074,14110,14111⟩, ⟨14074,14087,14111,14112⟩, ⟨14087,14100,14112,14114⟩, ⟨14100,14113,14114,14115⟩, ⟨14113,14126,14115,14116⟩, ⟨14126,14139,14116,14118⟩, ⟨14139,14152,14118,14119⟩, ⟨14152,14165,14119,14121⟩, ⟨14165,14178,14121,14122⟩, ⟨14178,14191,14122,14123⟩, ⟨14191,14204,14123,14125⟩, ⟨14204,14217,14125,14126⟩, ⟨14217,14230,14126,14127⟩, ⟨14230,14243,14127,14129⟩, ⟨14243,14256,14129,14130⟩, ⟨14256,14269,14130,14131⟩, ⟨14269,14282,14131,14133⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 13905 14282) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After10245.N182
namespace FM06.Chunk0After10245Sum_183
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_23 : terms 183 entries 0 23 = (54377361168146392997/22950054400000000000 : Rat) := by
  decide +kernel
theorem s_23_23 : terms 183 entries 23 23 = (19969499795110578994980863/31593855209088000000000000 : Rat) := by
  decide +kernel
theorem s_0_46 : terms 183 entries 0 46 = (2787258686010858213365694911329/928638186160723584000000000000 : Rat) := by
  rw [terms_split 183 entries 0 23 23, s_0_23, s_23_23]
  decide +kernel
theorem s_46_23 : terms 183 entries 46 23 = (112908958968352891171/400782336640000000000 : Rat) := by
  decide +kernel
theorem s_69_23 : terms 183 entries 69 23 = (88238770752730531909853/531372068349120000000000 : Rat) := by
  decide +kernel
theorem s_46_46 : terms 183 entries 46 46 = (80087012720606215003901454727/178853583695738797440000000000 : Rat) := by
  rw [terms_split 183 entries 46 23 23, s_46_23, s_69_23]
  decide +kernel
theorem s_0_92 : terms 183 entries 0 92 = (42625227894941408241270872001041553227195169179/12357906811871729298164147983065984000000000000 : Rat) := by
  rw [terms_split 183 entries 0 46 46, s_0_46, s_46_46]
  decide +kernel
theorem s_92_23 : terms 183 entries 92 23 = (47285971052479331173002213/415354430972769280000000000 : Rat) := by
  decide +kernel
theorem s_115_23 : terms 183 entries 115 23 = (42767175701132723824197/978809279360000000000000 : Rat) := by
  decide +kernel
theorem s_92_46 : terms 183 entries 92 46 = (25633758315738482349638279519334411/162714832247150023509680000000000000 : Rat) := by
  rw [terms_split 183 entries 92 23 23, s_92_23, s_115_23]
  decide +kernel
theorem s_138_23 : terms 183 entries 138 23 = (3858082540696140955467/153347769840640000000000 : Rat) := by
  decide +kernel
theorem s_161_23 : terms 183 entries 161 23 = (91521927497311679918373/9310053521726464000000000 : Rat) := by
  decide +kernel
theorem s_138_46 : terms 183 entries 138 46 = (399859426376384667271282828179411/11427990079515798501240320000000000 : Rat) := by
  rw [terms_split 183 entries 138 23 23, s_138_23, s_161_23]
  decide +kernel
theorem s_92_92 : terms 183 entries 92 92 = (9170220164401640535412671099081392272046391872144968113/47630724608363417297538162720255194586053440000000000000 : Rat) := by
  rw [terms_split 183 entries 92 46 46, s_92_46, s_138_46]
  decide +kernel
theorem s_0_184 : terms 183 entries 0 184 = (42236664909140665200667499489178072505262709182119871859081192289365429477043979634101/11597888873188853253435934124353052927222462463476317138382558930993412480000000000000 : Rat) := by
  rw [terms_split 183 entries 0 92 92, s_0_92, s_92_92]
  decide +kernel
theorem cesaro : cesLo 183 = (42236664909140665200667499489178072505262709182119871859081192289365429477043979634101/11597888873188853253435934124353052927222462463476317138382558930993412480000000000000 : Rat) := by
  rw [ces_terms_cap 183 700 (by decide), primes_eq, entries_eq]
  exact s_0_184
end FM06.Chunk0After10245Sum_183
namespace FM06.Lower.C0.Chunk0After10245.N183
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨183, (14184873/1048576 : Rat), (7092437/524288 : Rat), (3334037937243/640000000000 : Rat), (833617789159/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (42236664909140665200667499489178072505262709182119871859081192289365429477043979634101/11597888873188853253435934124353052927222462463476317138382558930993412480000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (383721947121/40000000000 : Rat)
theorem core_eq : coreData 183 = base := by
  unfold coreData; simp only [show 183<NP by decide,ite_true,FM06.Chunk0After10245Sum_183.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((547774407448+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,272815833731), (3,175904949359), (5,110737322675), (7,94218339883), (11,75709216491), (13,69815760865), (17,61296657667), (19,58080553166), (23,52952747732), (29,47347693318), (31,45849986446), (37,42109228992), (41,40082614220), (43,39177435632), (47,37541979315), (53,35440028483), (59,33666342323), (61,33131089784), (67,31676807343), (71,30808058094), (73,30400815800), (79,29270465474), (83,28585152303), (89,27643846325), (97,26524444870), (101,26012969076), (103,25771599340), (107,25300907634), (109,25077231868), (113,24645956762), (127,23292110036), (131,22944282299), (137,22451779636), (139,22295631414), (149,21553759270), (151,21413242927), (157,21011855191), (163,20628430957), (167,20387691775), (173,20035340708), (179,19703851670), (181,19597813172)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 14282 14538 547774407448 weights = [14310, 14322, 14340, 14352, 14364, 14370, 14388, 14400, 14430, 14448, 14454, 14460, 14490, 14508, 14520, 14532] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 14282≤q) (hi : q<14538) : sumDiv q (wList anchor) 0 ≤ 547774407448 ∨ Ankeny.Checker.checkGen q 183=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=547774407448) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q14310.fallback
    · exact Q14322.fallback
    · exact Q14340.fallback
    · exact Q14352.fallback
    · exact Q14364.fallback
    · exact Q14370.fallback
    · exact Q14388.fallback
    · exact Q14400.fallback
    · exact Q14430.fallback
    · exact Q14448.fallback
    · exact Q14454.fallback
    · exact Q14460.fallback
    · exact Q14490.fallback
    · exact Q14508.fallback
    · exact Q14520.fallback
    · exact Q14532.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 14538 14655 547774407448 weights = [14550, 14580, 14586, 14610, 14616, 14630, 14640, 14652] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 14538≤q) (hi : q<14655) : sumDiv q (wList anchor) 0 ≤ 547774407448 ∨ Ankeny.Checker.checkGen q 183=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=547774407448) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q14550.fallback
    · exact Q14580.fallback
    · exact Q14586.fallback
    · exact Q14610.fallback
    · exact Q14616.fallback
    · exact Q14630.fallback
    · exact Q14640.fallback
    · exact Q14652.fallback
theorem family (q : Nat) (lo : 14282≤q) (hi : q<14655) : sumDiv q (wList anchor) 0 ≤ 547774407448 ∨ Ankeny.Checker.checkGen q 183=true := by
  by_cases bound0 : q < 14538
  · exact familyPart0 q (by omega) bound0
  · exact familyPart1 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨14282,14295,14133,14134⟩, ⟨14295,14308,14134,14135⟩, ⟨14308,14321,14135,14137⟩, ⟨14321,14334,14137,14138⟩, ⟨14334,14347,14138,14139⟩, ⟨14347,14361,14139,14141⟩, ⟨14361,14375,14141,14142⟩, ⟨14375,14389,14142,14144⟩, ⟨14389,14403,14144,14145⟩, ⟨14403,14417,14145,14147⟩, ⟨14417,14431,14147,14148⟩, ⟨14431,14445,14148,14149⟩, ⟨14445,14459,14149,14151⟩, ⟨14459,14473,14151,14152⟩, ⟨14473,14487,14152,14154⟩, ⟨14487,14501,14154,14155⟩, ⟨14501,14515,14155,14157⟩, ⟨14515,14529,14157,14158⟩, ⟨14529,14543,14158,14159⟩, ⟨14543,14557,14159,14161⟩, ⟨14557,14571,14161,14162⟩, ⟨14571,14585,14162,14164⟩, ⟨14585,14599,14164,14165⟩, ⟨14599,14613,14165,14167⟩, ⟨14613,14627,14167,14168⟩, ⟨14627,14641,14168,14169⟩, ⟨14641,14655,14169,14171⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 14282 14655) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After10245.N183
namespace FM06.Chunk0After10245Sum_184
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_23 : terms 184 entries 0 23 = (328126238146243531621/138452787200000000000 : Rat) := by
  decide +kernel
theorem s_23_23 : terms 184 entries 23 23 = (5243911992225342566825453/8286912841728000000000000 : Rat) := by
  decide +kernel
theorem s_0_46 : terms 184 entries 0 46 = (731400256402239484613940633499/243577229156911104000000000000 : Rat) := by
  rw [terms_split 184 entries 0 23 23, s_0_23, s_23_23]
  decide +kernel
theorem s_46_23 : terms 184 entries 46 23 = (333204669644795816309961/1179903199068160000000000 : Rat) := by
  decide +kernel
theorem s_69_23 : terms 184 entries 69 23 = (534508499935569589190371/3205654445122560000000000 : Rat) := by
  decide +kernel
theorem s_46_46 : terms 184 entries 46 46 = (14426013242064672176558586436562827/32119241974415556199464960000000000 : Rat) := by
  rw [terms_split 184 entries 46 23 23, s_46_23, s_69_23]
  decide +kernel
theorem s_0_92 : terms 184 entries 0 92 = (341264493623230502923886598582174210174339108007/98863254494973834385313183864527872000000000000 : Rat) := by
  rw [terms_split 184 entries 0 46 46, s_0_46, s_46_46]
  decide +kernel
theorem s_92_23 : terms 184 entries 92 23 = (143671723390900306780734363/1252872381950648320000000000 : Rat) := by
  decide +kernel
theorem s_115_23 : terms 184 entries 115 23 = (261396568263360402720711/5904947783680000000000000 : Rat) := by
  decide +kernel
theorem s_92_46 : terms 184 entries 92 46 = (1248164238417570028124866683831017469/7852991248124748675614720000000000000 : Rat) := by
  rw [terms_split 184 entries 92 23 23, s_92_23, s_115_23]
  decide +kernel
theorem s_138_23 : terms 184 entries 138 23 = (2382476584866504672393/92511441477632000000000 : Rat) := by
  decide +kernel
theorem s_161_24 : terms 184 entries 161 24 = (2996803964463036456350259/280827843934044160000000000 : Rat) := by
  decide +kernel
theorem s_138_47 : terms 184 entries 138 47 = (5022420692137414314579207693046773/137885257352846355687096320000000000 : Rat) := by
  rw [terms_split 184 entries 138 23 24, s_138_23, s_161_24]
  decide +kernel
theorem s_92_93 : terms 184 entries 92 93 = (56137608529154073121061540092670036434144952665038156819/287346010752094058450722030836949370617502720000000000000 : Rat) := by
  rw [terms_split 184 entries 92 46 47, s_92_46, s_138_47]
  decide +kernel
theorem s_0_185 : terms 184 entries 0 185 = (169201598970405419142416875001700971856354115628799949659586935882177868697668808752529/46391555492755413013743736497412211708889849853905268553530235723973649920000000000000 : Rat) := by
  rw [terms_split 184 entries 0 92 93, s_0_92, s_92_93]
  decide +kernel
theorem cesaro : cesLo 184 = (169201598970405419142416875001700971856354115628799949659586935882177868697668808752529/46391555492755413013743736497412211708889849853905268553530235723973649920000000000000 : Rat) := by
  rw [ces_terms_cap 184 700 (by decide), primes_eq, entries_eq]
  exact s_0_185
end FM06.Chunk0After10245Sum_184
namespace FM06.Lower.C0.Chunk0After10245.N184
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨184, (1777947/131072 : Rat), (14223577/1048576 : Rat), (6675007346289/1280000000000 : Rat), (166896844627/32000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (169201598970405419142416875001700971856354115628799949659586935882177868697668808752529/46391555492755413013743736497412211708889849853905268553530235723973649920000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1539111654117/160000000000 : Rat)
theorem core_eq : coreData 184 = base := by
  unfold coreData; simp only [show 184<NP by decide,ite_true,FM06.Chunk0After10245Sum_184.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((550186137515+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,273368322248), (3,176284423978), (5,110969478378), (7,94421435763), (11,75879827808), (13,69976040495), (17,61442000366), (19,58220253134), (23,53083444162), (29,47468521324), (31,45968171925), (37,42220794379), (41,40190580394), (43,39283789903), (47,37645414718), (53,35539698159), (59,33762817737), (61,33226598435), (67,31769678949), (71,30899347901), (73,30491362095), (79,29358941161), (83,28672367112), (89,27729321851), (97,26607839764), (101,26095408428), (103,25853586603), (107,25382011131), (109,25157914347), (113,24725825466), (127,23369405581), (131,23020911816), (137,22527462438), (139,22371013190), (149,21627703737), (151,21486913807), (157,21084742603), (163,20700566225), (167,20459353419), (173,20106305891), (179,19774159159), (181,19667909783)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 14655 14911 550186137515 weights = [14664, 14670, 14700, 14730, 14742, 14760, 14784, 14790, 14820, 14850, 14868, 14880, 14910] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 14655≤q) (hi : q<14911) : sumDiv q (wList anchor) 0 ≤ 550186137515 ∨ Ankeny.Checker.checkGen q 184=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=550186137515) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q14664.fallback
    · exact Q14670.fallback
    · exact Q14700.fallback
    · exact Q14730.fallback
    · exact Q14742.fallback
    · exact Q14760.fallback
    · exact Q14784.fallback
    · exact Q14790.fallback
    · exact Q14820.fallback
    · exact Q14850.fallback
    · exact Q14868.fallback
    · exact Q14880.fallback
    · exact Q14910.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 14911 15047 550186137515 weights = [14916, 14940, 14952, 14970, 14994, 15000, 15030, 15036] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 14911≤q) (hi : q<15047) : sumDiv q (wList anchor) 0 ≤ 550186137515 ∨ Ankeny.Checker.checkGen q 184=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=550186137515) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q14916.fallback
    · exact Q14940.fallback
    · exact Q14952.fallback
    · exact Q14970.fallback
    · exact Q14994.fallback
    · exact Q15000.fallback
    · exact Q15030.fallback
    · exact Q15036.fallback
theorem family (q : Nat) (lo : 14655≤q) (hi : q<15047) : sumDiv q (wList anchor) 0 ≤ 550186137515 ∨ Ankeny.Checker.checkGen q 184=true := by
  by_cases bound0 : q < 14911
  · exact familyPart0 q (by omega) bound0
  · exact familyPart1 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨14655,14669,14171,14172⟩, ⟨14669,14683,14172,14174⟩, ⟨14683,14697,14174,14175⟩, ⟨14697,14711,14175,14176⟩, ⟨14711,14725,14176,14178⟩, ⟨14725,14739,14178,14179⟩, ⟨14739,14753,14179,14181⟩, ⟨14753,14767,14181,14182⟩, ⟨14767,14781,14182,14183⟩, ⟨14781,14795,14183,14185⟩, ⟨14795,14809,14185,14186⟩, ⟨14809,14823,14186,14188⟩, ⟨14823,14837,14188,14189⟩, ⟨14837,14851,14189,14190⟩, ⟨14851,14865,14190,14192⟩, ⟨14865,14879,14192,14193⟩, ⟨14879,14893,14193,14195⟩, ⟨14893,14907,14195,14196⟩, ⟨14907,14921,14196,14197⟩, ⟨14921,14935,14197,14199⟩, ⟨14935,14949,14199,14200⟩, ⟨14949,14963,14200,14201⟩, ⟨14963,14977,14201,14203⟩, ⟨14977,14991,14203,14204⟩, ⟨14991,15005,14204,14206⟩, ⟨15005,15019,14206,14207⟩, ⟨15019,15033,14207,14208⟩, ⟨15033,15047,14208,14210⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 14655 15047) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After10245.N184
