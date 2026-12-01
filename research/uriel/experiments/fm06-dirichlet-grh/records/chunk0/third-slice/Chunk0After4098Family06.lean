import FamilyRows
import Chunk0After4098Lift06
namespace FM06.Chunk0After4098Sum_156
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_19 : terms 156 entries 0 19 = (53984430363607521/24371200000000000 : Rat) := by
  decide +kernel
theorem s_19_20 : terms 156 entries 19 20 = (178481972029963077289483/290253470208000000000000 : Rat) := by
  decide +kernel
theorem s_0_39 : terms 156 entries 0 39 = (195497930536873460480621899/69080325909504000000000000 : Rat) := by
  rw [terms_split 156 entries 0 19 20, s_0_19, s_19_20]
  decide +kernel
theorem s_39_19 : terms 156 entries 39 19 = (160929985138464121273/609491384320000000000 : Rat) := by
  decide +kernel
theorem s_58_20 : terms 156 entries 58 20 = (63278856120094666943747/332744712335360000000000 : Rat) := by
  decide +kernel
theorem s_39_39 : terms 156 entries 39 39 = (53229312607395644586923590447/117190409663021649920000000000 : Rat) := by
  rw [terms_split 156 entries 39 19 20, s_39_19, s_58_20]
  decide +kernel
theorem s_0_78 : terms 156 entries 0 78 = (185460245750187724196419857679405323267103/56470087144181238899739583488000000000000 : Rat) := by
  rw [terms_split 156 entries 0 39 39, s_0_39, s_39_39]
  decide +kernel
theorem s_78_19 : terms 156 entries 78 19 = (224835109089872443307/2796668559360000000000 : Rat) := by
  decide +kernel
theorem s_97_20 : terms 156 entries 97 20 = (30961678951318511817452697/354072629681704960000000000 : Rat) := by
  decide +kernel
theorem s_78_39 : terms 156 entries 78 39 = (624239454583739935179103980981961/3719290080982348955197440000000000 : Rat) := by
  rw [terms_split 156 entries 78 19 20, s_78_19, s_97_20]
  decide +kernel
theorem s_117_20 : terms 156 entries 117 20 = (256160161191808693709/12180945920000000000000 : Rat) := by
  decide +kernel
theorem s_137_20 : terms 156 entries 137 20 = (2467031410381872170643/228140234383360000000000 : Rat) := by
  decide +kernel
theorem s_117_40 : terms 156 entries 117 40 = (83093463986235562950207297319/2609453742112222720000000000000 : Rat) := by
  rw [terms_split 156 entries 117 20 20, s_117_20, s_137_20]
  decide +kernel
theorem s_78_79 : terms 156 entries 78 79 = (7279044009675867785033016206124099318210144286289/36453258037185480643203912366894136320000000000000 : Rat) := by
  rw [terms_split 156 entries 78 39 40, s_78_39, s_117_40]
  decide +kernel
theorem s_0_157 : terms 156 entries 0 157 = (89789643974410953975541971681787466699887726708924367772840550854044017211/25772719576937966155747104467384276580027307196511250660385280000000000000 : Rat) := by
  rw [terms_split 156 entries 0 78 79, s_0_78, s_78_79]
  decide +kernel
theorem cesaro : cesLo 156 = (89789643974410953975541971681787466699887726708924367772840550854044017211/25772719576937966155747104467384276580027307196511250660385280000000000000 : Rat) := by
  rw [ces_terms_cap 156 700 (by decide), primes_eq, entries_eq]
  exact s_0_157
end FM06.Chunk0After4098Sum_156
namespace FM06.Lower.C0.Chunk0After4098.N156
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨156, (6548355/524288 : Rat), (13096711/1048576 : Rat), (2585438982519/512000000000 : Rat), (808057986867/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (89789643974410953975541971681787466699887726708924367772840550854044017211/25772719576937966155747104467384276580027307196511250660385280000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1417810897477/160000000000 : Rat)
theorem core_eq : coreData 156 = base := by
  unfold coreData; simp only [show 156<NP by decide,ite_true,FM06.Chunk0After4098Sum_156.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((481131589527+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,257108884471), (3,165078421889), (5,104129458041), (7,88432030776), (11,70842541041), (13,65241960249), (17,57146712617), (19,54090889208), (23,49219066555), (29,43894940400), (31,42472542330), (37,38920594543), (41,36996744706), (43,36137610803), (47,34585580633), (53,32591361130), (59,30909135952), (61,30401589023), (67,29022897372), (71,28199526346), (73,27813620152), (79,26742720349), (83,26093628620), (89,25202313041), (97,24142755339), (101,23658781820), (103,23430419744), (107,22985181329), (109,22773629561), (113,22365797670), (127,21086139022), (131,20757527551), (137,20292346411), (139,20144885722), (149,19444524551), (151,19311914080)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 6855 7053 481131589527 weights = [6864, 6870, 6882, 6888, 6900, 6930, 6942, 6954, 6960, 6972, 6990, 6996, 7014, 7020, 7038, 7050] := by decide +kernel
theorem family (q : Nat) (lo : 6855≤q) (hi : q<7053) :
    sumDiv q (wList anchor) 0 ≤ 481131589527 ∨ Ankeny.Checker.checkGen q 156=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=481131589527) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q6864.fallback
    · exact Q6870.fallback
    · exact Q6882.fallback
    · exact Q6888.fallback
    · exact Q6900.fallback
    · exact Q6930.fallback
    · exact Q6942.fallback
    · exact Q6954.fallback
    · exact Q6960.fallback
    · exact Q6972.fallback
    · exact Q6990.fallback
    · exact Q6996.fallback
    · exact Q7014.fallback
    · exact Q7020.fallback
    · exact Q7038.fallback
    · exact Q7050.fallback
def rowData : List FM06.LowerRows.Row := [⟨6855,6861,13048,13050⟩, ⟨6861,6867,13050,13051⟩, ⟨6867,6873,13051,13052⟩, ⟨6873,6879,13052,13053⟩, ⟨6879,6885,13053,13055⟩, ⟨6885,6891,13055,13056⟩, ⟨6891,6897,13056,13057⟩, ⟨6897,6903,13057,13059⟩, ⟨6903,6909,13059,13060⟩, ⟨6909,6915,13060,13061⟩, ⟨6915,6921,13061,13062⟩, ⟨6921,6927,13062,13064⟩, ⟨6927,6933,13064,13065⟩, ⟨6933,6939,13065,13066⟩, ⟨6939,6945,13066,13068⟩, ⟨6945,6951,13068,13069⟩, ⟨6951,6957,13069,13070⟩, ⟨6957,6963,13070,13071⟩, ⟨6963,6969,13071,13073⟩, ⟨6969,6975,13073,13074⟩, ⟨6975,6981,13074,13075⟩, ⟨6981,6987,13075,13076⟩, ⟨6987,6993,13076,13078⟩, ⟨6993,6999,13078,13079⟩, ⟨6999,7005,13079,13080⟩, ⟨7005,7011,13080,13082⟩, ⟨7011,7017,13082,13083⟩, ⟨7017,7023,13083,13084⟩, ⟨7023,7029,13084,13085⟩, ⟨7029,7035,13085,13087⟩, ⟨7035,7041,13087,13088⟩, ⟨7041,7047,13088,13089⟩, ⟨7047,7053,13089,13090⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 6855 7053) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After4098.N156
namespace FM06.Chunk0After4098Sum_157
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_19 : terms 157 entries 0 19 = (13776920753096644777/6217702400000000000 : Rat) := by
  decide +kernel
theorem s_19_20 : terms 157 entries 19 20 = (539589992009371574624953/876342208128000000000000 : Rat) := by
  decide +kernel
theorem s_0_39 : terms 157 entries 0 39 = (239915703720669424880908631/84731337248376000000000000 : Rat) := by
  rw [terms_split 157 entries 0 19 20, s_0_19, s_19_20]
  decide +kernel
theorem s_39_20 : terms 157 entries 39 20 = (974360063660203433523/3680390282240000000000 : Rat) := by
  decide +kernel
theorem s_59_20 : terms 157 entries 59 20 = (191941028006260610765283/1004633073781760000000000 : Rat) := by
  decide +kernel
theorem s_39_40 : terms 157 entries 39 40 = (209655185106804682565410781391/459972357927359975936000000000 : Rat) := by
  rw [terms_split 157 entries 39 20 20, s_39_20, s_59_20]
  decide +kernel
theorem s_0_79 : terms 157 entries 0 79 = (1821527470134121516962722590486013886427231/554112730102278406703694662976000000000000 : Rat) := by
  rw [terms_split 157 entries 0 39 40, s_0_39, s_39_40]
  decide +kernel
theorem s_79_19 : terms 157 entries 79 19 = (40544362406429292895909/409523706639360000000000 : Rat) := by
  decide +kernel
theorem s_98_20 : terms 157 entries 98 20 = (31105950658517769024003/440835867248435200000000 : Rat) := by
  decide +kernel
theorem s_79_39 : terms 157 entries 79 39 = (59503510834887750403279803336293/350918595381147106950720000000000 : Rat) := by
  rw [terms_split 157 entries 79 19 20, s_79_19, s_98_20]
  decide +kernel
theorem s_118_20 : terms 157 entries 118 20 = (32992922184032697195357/1259615220160000000000000 : Rat) := by
  decide +kernel
theorem s_138_20 : terms 157 entries 138 20 = (17724393399629362941/2513897866240000000000 : Rat) := by
  decide +kernel
theorem s_118_40 : terms 157 entries 118 40 = (261909714305679610223746653129/7878543029069595520000000000000 : Rat) := by
  rw [terms_split 157 entries 118 20 20, s_118_20, s_138_20]
  decide +kernel
theorem s_79_79 : terms 157 entries 79 79 = (11160628175839941340473644068058408192165777447137/55030399152289619817144367707715186560000000000000 : Rat) := by
  rw [terms_split 157 entries 79 39 40, s_79_39, s_118_40]
  decide +kernel
theorem s_0_158 : terms 157 entries 0 158 = (3530507892002126383791170105013608982801537986844455175246729750171892645313/1011579243394815171613073850344832855766071807463066588420122240000000000000 : Rat) := by
  rw [terms_split 157 entries 0 79 79, s_0_79, s_79_79]
  decide +kernel
theorem cesaro : cesLo 157 = (3530507892002126383791170105013608982801537986844455175246729750171892645313/1011579243394815171613073850344832855766071807463066588420122240000000000000 : Rat) := by
  rw [ces_terms_cap 157 700 (by decide), primes_eq, entries_eq]
  exact s_0_158
end FM06.Chunk0After4098Sum_157
namespace FM06.Lower.C0.Chunk0After4098.N157
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨157, (13138619/1048576 : Rat), (3284655/262144 : Rat), (51771162896607/10240000000000 : Rat), (80903272509/16000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (3530507892002126383791170105013608982801537986844455175246729750171892645313/1011579243394815171613073850344832855766071807463066588420122240000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (355562842901/40000000000 : Rat)
theorem core_eq : coreData 157 = base := by
  unfold coreData; simp only [show 157<NP by decide,ite_true,FM06.Chunk0After4098Sum_157.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((483667994285+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,257704946007), (3,165487685888), (5,104379924150), (7,88651072963), (11,71026411316), (13,65414630413), (17,57303174891), (19,54241222902), (23,49359613025), (29,44024746846), (31,42599469909), (37,39040304794), (41,37112527030), (43,36251633245), (47,34696414557), (53,32698077872), (59,31012357530), (61,30503751902), (67,29122171790), (71,28297066878), (73,27910345456), (79,26837174202), (83,26186698598), (89,25293473156), (97,24231629262), (101,23746605132), (103,23517746141), (107,23071535434), (109,22859520535), (113,22450793150), (127,21168300796), (131,20838955372), (137,20372730723), (139,20224938225), (149,19522991681), (151,19390079284), (157,19010463967)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 7053 7250 483667994285 weights = [7056, 7062, 7068, 7080, 7098, 7110, 7128, 7134, 7140, 7150, 7170, 7176, 7182, 7194, 7200, 7224, 7230, 7242] := by decide +kernel
theorem family (q : Nat) (lo : 7053≤q) (hi : q<7250) :
    sumDiv q (wList anchor) 0 ≤ 483667994285 ∨ Ankeny.Checker.checkGen q 157=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=483667994285) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q7056.fallback
    · exact Q7062.fallback
    · exact Q7068.fallback
    · exact Q7080.fallback
    · exact Q7098.fallback
    · exact Q7110.fallback
    · exact Q7128.fallback
    · exact Q7134.fallback
    · exact Q7140.fallback
    · exact Q7150.fallback
    · exact Q7170.fallback
    · exact Q7176.fallback
    · exact Q7182.fallback
    · exact Q7194.fallback
    · exact Q7200.fallback
    · exact Q7224.fallback
    · exact Q7230.fallback
    · exact Q7242.fallback
def rowData : List FM06.LowerRows.Row := [⟨7053,7059,13090,13092⟩, ⟨7059,7065,13092,13093⟩, ⟨7065,7071,13093,13094⟩, ⟨7071,7077,13094,13095⟩, ⟨7077,7083,13095,13097⟩, ⟨7083,7089,13097,13098⟩, ⟨7089,7095,13098,13099⟩, ⟨7095,7101,13099,13100⟩, ⟨7101,7107,13100,13102⟩, ⟨7107,7113,13102,13103⟩, ⟨7113,7119,13103,13104⟩, ⟨7119,7125,13104,13105⟩, ⟨7125,7131,13105,13107⟩, ⟨7131,7137,13107,13108⟩, ⟨7137,7143,13108,13109⟩, ⟨7143,7149,13109,13110⟩, ⟨7149,7155,13110,13112⟩, ⟨7155,7161,13112,13113⟩, ⟨7161,7167,13113,13114⟩, ⟨7167,7173,13114,13115⟩, ⟨7173,7180,13115,13117⟩, ⟨7180,7187,13117,13118⟩, ⟨7187,7194,13118,13120⟩, ⟨7194,7201,13120,13121⟩, ⟨7201,7208,13121,13122⟩, ⟨7208,7215,13122,13124⟩, ⟨7215,7222,13124,13125⟩, ⟨7222,7229,13125,13127⟩, ⟨7229,7236,13127,13128⟩, ⟨7236,7243,13128,13130⟩, ⟨7243,7250,13130,13131⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 7053 7250) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After4098.N157
namespace FM06.Chunk0After4098Sum_158
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_19 : terms 158 entries 0 19 = (27737576818037565961/12514611200000000000 : Rat) := by
  decide +kernel
theorem s_19_20 : terms 158 entries 19 20 = (543734067928853917381457/881924005632000000000000 : Rat) := by
  decide +kernel
theorem s_0_39 : terms 158 entries 0 39 = (7730185747184778233633898323/2728672873425408000000000000 : Rat) := by
  rw [terms_split 158 entries 0 19 20, s_0_19, s_19_20]
  decide +kernel
theorem s_39_20 : terms 158 entries 39 20 = (61446263530601383713/231489516160000000000 : Rat) := by
  decide +kernel
theorem s_59_20 : terms 158 entries 59 20 = (7761819506089488827973/40441280422297600000000 : Rat) := by
  decide +kernel
theorem s_39_40 : terms 158 entries 39 40 = (2117160510447663512418195600387/4629021181689355171840000000000 : Rat) := by
  rw [terms_split 158 entries 39 20 20, s_39_20, s_59_20]
  decide +kernel
theorem s_0_79 : terms 158 entries 0 79 = (7339270176815650892041406274391303484000831/2230568442195158936539713547776000000000000 : Rat) := by
  rw [terms_split 158 entries 0 39 40, s_0_39, s_39_40]
  decide +kernel
theorem s_79_20 : terms 158 entries 79 20 = (1040947942254036842203/10433725009920000000000 : Rat) := by
  decide +kernel
theorem s_99_20 : terms 158 entries 99 20 = (79303737424081820100777/1109109347535872000000000 : Rat) := by
  decide +kernel
theorem s_79_40 : terms 158 entries 79 40 = (24500080122551850889526524944011/143049618499321113661440000000000 : Rat) := by
  rw [terms_split 158 entries 79 20 20, s_79_20, s_99_20]
  decide +kernel
theorem s_119_20 : terms 158 entries 119 20 = (136765202792694848556957/5070552988160000000000000 : Rat) := by
  decide +kernel
theorem s_139_20 : terms 158 entries 139 20 = (3120865065985910477301/397195862865920000000000 : Rat) := by
  decide +kernel
theorem s_119_40 : terms 158 entries 119 40 = (86712673579974258337775850939639/2489619597185992184320000000000000 : Rat) := by
  rw [terms_split 158 entries 119 20 20, s_119_20, s_139_20]
  decide +kernel
theorem s_79_80 : terms 158 entries 79 80 = (22683474609499713177030190935017592973393515048899/110060798304579239634288735415430373120000000000000 : Rat) := by
  rw [terms_split 158 entries 79 40 40, s_79_40, s_119_40]
  decide +kernel
theorem s_0_159 : terms 158 entries 0 159 = (14147596539698809704561617816589807480321338548948453668969613673079224323127/4046316973579260686452295401379331423064287229852266353680488960000000000000 : Rat) := by
  rw [terms_split 158 entries 0 79 80, s_0_79, s_79_80]
  decide +kernel
theorem cesaro : cesLo 158 = (14147596539698809704561617816589807480321338548948453668969613673079224323127/4046316973579260686452295401379331423064287229852266353680488960000000000000 : Rat) := by
  rw [ces_terms_cap 158 700 (by decide), primes_eq, entries_eq]
  exact s_0_159
end FM06.Chunk0After4098Sum_158
namespace FM06.Lower.C0.Chunk0After4098.N158
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨158, (13180395/1048576 : Rat), (3295099/262144 : Rat), (51840477614637/10240000000000 : Rat), (20252894189/4000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (14147596539698809704561617816589807480321338548948453668969613673079224323127/4046316973579260686452295401379331423064287229852266353680488960000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (713400074989/80000000000 : Rat)
theorem core_eq : coreData 158 = base := by
  unfold coreData; simp only [show 158<NP by decide,ite_true,FM06.Chunk0After4098Sum_158.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((486136160890+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,258330470970), (3,165923384371), (5,104643975103), (7,88883008200), (11,71222297831), (13,65599006150), (17,57470857786), (19,54402580759), (23,49510850560), (29,44164849980), (31,42736581740), (37,39169905670), (41,37238031043), (43,36375299944), (47,34816748619), (53,32814100541), (59,31124713841), (61,30614995694), (67,29230378831), (71,28403448116), (73,28015867731), (79,26940300631), (83,26288363790), (89,25393119650), (97,24328855885), (101,23842718209), (103,23613332884), (107,23166090290), (109,22953584013), (113,22543905786), (127,21258399733), (131,20928272643), (137,20460936098), (139,20312790035), (149,19609151718), (151,19475916778), (157,19095378159)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 7250 7460 486136160890 weights = [7254, 7260, 7266, 7280, 7290, 7308, 7314, 7320, 7326, 7332, 7350, 7380, 7392, 7410, 7434, 7440, 7446, 7458] := by decide +kernel
theorem family (q : Nat) (lo : 7250≤q) (hi : q<7460) :
    sumDiv q (wList anchor) 0 ≤ 486136160890 ∨ Ankeny.Checker.checkGen q 158=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=486136160890) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q7254.fallback
    · exact Q7260.fallback
    · exact Q7266.fallback
    · exact Q7280.fallback
    · exact Q7290.fallback
    · exact Q7308.fallback
    · exact Q7314.fallback
    · exact Q7320.fallback
    · exact Q7326.fallback
    · exact Q7332.fallback
    · exact Q7350.fallback
    · exact Q7380.fallback
    · exact Q7392.fallback
    · exact Q7410.fallback
    · exact Q7434.fallback
    · exact Q7440.fallback
    · exact Q7446.fallback
    · exact Q7458.fallback
def rowData : List FM06.LowerRows.Row := [⟨7250,7257,13131,13132⟩, ⟨7257,7264,13132,13134⟩, ⟨7264,7271,13134,13135⟩, ⟨7271,7278,13135,13137⟩, ⟨7278,7285,13137,13138⟩, ⟨7285,7292,13138,13140⟩, ⟨7292,7299,13140,13141⟩, ⟨7299,7306,13141,13142⟩, ⟨7306,7313,13142,13144⟩, ⟨7313,7320,13144,13145⟩, ⟨7320,7327,13145,13147⟩, ⟨7327,7334,13147,13148⟩, ⟨7334,7341,13148,13149⟩, ⟨7341,7348,13149,13151⟩, ⟨7348,7355,13151,13152⟩, ⟨7355,7362,13152,13154⟩, ⟨7362,7369,13154,13155⟩, ⟨7369,7376,13155,13156⟩, ⟨7376,7383,13156,13158⟩, ⟨7383,7390,13158,13159⟩, ⟨7390,7397,13159,13161⟩, ⟨7397,7404,13161,13162⟩, ⟨7404,7411,13162,13163⟩, ⟨7411,7418,13163,13165⟩, ⟨7418,7425,13165,13166⟩, ⟨7425,7432,13166,13168⟩, ⟨7432,7439,13168,13169⟩, ⟨7439,7446,13169,13170⟩, ⟨7446,7453,13170,13172⟩, ⟨7453,7460,13172,13173⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 7250 7460) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After4098.N158
