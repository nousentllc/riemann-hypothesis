import FamilyRows
import Chunk0After16389Lift02
namespace FM06.Chunk0After16389Sum_194
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_24 : terms 194 entries 0 24 = (8378615277969764588473/3357480089600000000000 : Rat) := by
  decide +kernel
theorem s_24_24 : terms 194 entries 24 24 = (2540532439783800700319849/4368644269824000000000000 : Rat) := by
  decide +kernel
theorem s_0_48 : terms 194 entries 0 48 = (4543832223211929646594840357333/1476686951763773568000000000000 : Rat) := by
  rw [terms_split 194 entries 0 24 24, s_0_24, s_24_24]
  decide +kernel
theorem s_48_24 : terms 194 entries 48 24 = (23388934767517537440232023/88326014478069760000000000 : Rat) := by
  decide +kernel
theorem s_72_25 : terms 194 entries 72 25 = (102899993186799276229933/761661925724160000000000 : Rat) := by
  decide +kernel
theorem s_48_49 : terms 194 entries 48 49 = (6771305015623660642900765526846023/16932426475642983431239680000000000 : Rat) := by
  rw [terms_split 194 entries 48 24 25, s_48_24, s_72_25]
  decide +kernel
theorem s_0_97 : terms 194 entries 0 97 = (8335749838934540158217613679384032768340634728201/2397433921503115483843844708714800896000000000000 : Rat) := by
  rw [terms_split 194 entries 0 48 49, s_0_48, s_48_49]
  decide +kernel
theorem s_97_24 : terms 194 entries 97 24 = (1668142533252818962866099/13618178064680960000000000 : Rat) := by
  decide +kernel
theorem s_121_25 : terms 194 entries 121 25 = (25852914315682668489889257/432697885692160000000000000 : Rat) := by
  decide +kernel
theorem s_97_49 : terms 194 entries 97 49 = (67571035975100460034099580697257289/370776421022194315866320000000000000 : Rat) := by
  rw [terms_split 194 entries 97 24 25, s_97_24, s_121_25]
  decide +kernel
theorem s_146_24 : terms 194 entries 146 24 = (209893791710933955284787843/6456324206623043584000000000 : Rat) := by
  decide +kernel
theorem s_170_25 : terms 194 entries 170 25 = (2359301084945957645721/296574619363840000000000 : Rat) := by
  decide +kernel
theorem s_146_49 : terms 194 entries 146 49 = (1560115659007569850444472532313189431/38554725637660587686914519040000000000 : Rat) := by
  rw [terms_split 194 entries 146 24 25, s_146_24, s_170_25]
  decide +kernel
theorem s_97_98 : terms 194 entries 97 98 = (51282810140141759910820153651792980832200405411898333657107/230270347703357462536281874407444883675500060160000000000000 : Rat) := by
  rw [terms_split 194 entries 97 49 49, s_97_49, s_146_49]
  decide +kernel
theorem s_0_195 : terms 194 entries 0 195 = (6326895700335926107639617986735869195636999032702202146693112304936472249291672513921626527/1710131910129442789925635358504106360224806535164509914688785079492840657000960000000000000 : Rat) := by
  rw [terms_split 194 entries 0 97 98, s_0_97, s_97_98]
  decide +kernel
theorem cesaro : cesLo 194 = (6326895700335926107639617986735869195636999032702202146693112304936472249291672513921626527/1710131910129442789925635358504106360224806535164509914688785079492840657000960000000000000 : Rat) := by
  rw [ces_terms_cap 194 700 (by decide), primes_eq, entries_eq]
  exact s_0_195
end FM06.Chunk0After16389Sum_194
namespace FM06.Lower.C0.Chunk0After16389.N194
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨194, (14604973/1048576 : Rat), (7302487/524288 : Rat), (26970356785473/5120000000000 : Rat), (842931954401/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (6326895700335926107639617986735869195636999032702202146693112304936472249291672513921626527/1710131910129442789925635358504106360224806535164509914688785079492840657000960000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1580050659483/160000000000 : Rat)
theorem core_eq : coreData 194 = base := by
  unfold coreData; simp only [show 194<NP by decide,ite_true,FM06.Chunk0After16389Sum_194.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((574404076212+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,278806634858), (3,180018066895), (5,113254308514), (7,96420078570), (11,77558656160), (13,71553182985), (17,62872166343), (19,59594908598), (23,54369546119), (29,48657591695), (31,47131266191), (37,43318824589), (41,41253245600), (43,40330618658), (47,38663570271), (53,36520869505), (59,34712623666), (61,34166913372), (67,32684106700), (71,31798250421), (73,31382967623), (79,30230227780), (83,29531282289), (89,28571173641), (97,27429282715), (101,26907480009), (103,26661224016), (107,26180982449), (109,25952757075), (113,25512688887), (127,24131043227), (131,23776021191), (137,23273292853), (139,23113893203), (149,22356498879), (151,22213028297), (157,21803180281), (163,21411635165), (167,21165782042), (173,20805912332), (179,20467323112), (181,20359008033), (191,19833901123), (193,19735176790)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 18955 19211 574404076212 weights = [18960, 18984, 19026, 19050, 19074, 19080, 19110, 19140, 19152, 19170] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 18955≤q) (hi : q<19211) : sumDiv q (wList anchor) 0 ≤ 574404076212 ∨ Ankeny.Checker.checkGen q 194=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=574404076212) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q18960.fallback
    · exact Q18984.fallback
    · exact Q19026.fallback
    · exact Q19050.fallback
    · exact Q19074.fallback
    · exact Q19080.fallback
    · exact Q19110.fallback
    · exact Q19140.fallback
    · exact Q19152.fallback
    · exact Q19170.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 19211 19441 574404076212 weights = [19260, 19266, 19278, 19320, 19344, 19350, 19380, 19404] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 19211≤q) (hi : q<19441) : sumDiv q (wList anchor) 0 ≤ 574404076212 ∨ Ankeny.Checker.checkGen q 194=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=574404076212) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q19260.fallback
    · exact Q19266.fallback
    · exact Q19278.fallback
    · exact Q19320.fallback
    · exact Q19344.fallback
    · exact Q19350.fallback
    · exact Q19380.fallback
    · exact Q19404.fallback
theorem family (q : Nat) (lo : 18955≤q) (hi : q<19441) : sumDiv q (wList anchor) 0 ≤ 574404076212 ∨ Ankeny.Checker.checkGen q 194=true := by
  by_cases bound0 : q < 19211
  · exact familyPart0 q (by omega) bound0
  · exact familyPart1 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨18955,18973,14551,14552⟩, ⟨18973,18991,14552,14554⟩, ⟨18991,19009,14554,14555⟩, ⟨19009,19027,14555,14556⟩, ⟨19027,19045,14556,14558⟩, ⟨19045,19063,14558,14559⟩, ⟨19063,19081,14559,14561⟩, ⟨19081,19099,14561,14562⟩, ⟨19099,19117,14562,14563⟩, ⟨19117,19135,14563,14565⟩, ⟨19135,19153,14565,14566⟩, ⟨19153,19171,14566,14568⟩, ⟨19171,19189,14568,14569⟩, ⟨19189,19207,14569,14570⟩, ⟨19207,19225,14570,14572⟩, ⟨19225,19243,14572,14573⟩, ⟨19243,19261,14573,14574⟩, ⟨19261,19279,14574,14576⟩, ⟨19279,19297,14576,14577⟩, ⟨19297,19315,14577,14579⟩, ⟨19315,19333,14579,14580⟩, ⟨19333,19351,14580,14581⟩, ⟨19351,19369,14581,14583⟩, ⟨19369,19387,14583,14584⟩, ⟨19387,19405,14584,14586⟩, ⟨19405,19423,14586,14587⟩, ⟨19423,19441,14587,14588⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 18955 19441) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After16389.N194
namespace FM06.Chunk0After16389Sum_195
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_24 : terms 195 entries 0 24 = (21599492783852138941/8653299200000000000 : Rat) := by
  decide +kernel
theorem s_24_25 : terms 195 entries 24 25 = (170436377776312107590953/292744203648000000000000 : Rat) := by
  decide +kernel
theorem s_0_49 : terms 195 entries 0 49 = (46862760130241444396824534729/15223576822306944000000000000 : Rat) := by
  rw [terms_split 195 entries 0 24 25, s_0_24, s_24_25]
  decide +kernel
theorem s_49_24 : terms 195 entries 49 24 = (1963674267953185477794127/7398441934374400000000000 : Rat) := by
  decide +kernel
theorem s_73_25 : terms 195 entries 73 25 = (37914942576627113438021/238019351788800000000000 : Rat) := by
  decide +kernel
theorem s_49_49 : terms 195 entries 49 49 = (4674399859255493545066089954246209/11006077209167939230305792000000000 : Rat) := by
  rw [terms_split 195 entries 49 24 25, s_49_24, s_73_25]
  decide +kernel
theorem s_0_98 : terms 195 entries 0 98 = (4199120318106907490618182136998051193782725454793/1198716960751557741921922354357400448000000000000 : Rat) := by
  rw [terms_split 195 entries 0 49 49, s_0_49, s_49_49]
  decide +kernel
theorem s_98_24 : terms 195 entries 98 24 = (5372931104824820710578543/50190707815705600000000000 : Rat) := by
  decide +kernel
theorem s_122_25 : terms 195 entries 122 25 = (139362510965963285798949/2635929013120000000000000 : Rat) := by
  decide +kernel
theorem s_98_49 : terms 195 entries 98 49 = (15893455568703704778700576759152387/99383370583268579510560000000000000 : Rat) := by
  rw [terms_split 195 entries 98 24 25, s_98_24, s_122_25]
  decide +kernel
theorem s_147_24 : terms 195 entries 147 24 = (3457591537468460217426229/104000067761324800000000000 : Rat) := by
  decide +kernel
theorem s_171_25 : terms 195 entries 171 25 = (429459807971849853019/49683892419200000000000 : Rat) := by
  decide +kernel
theorem s_147_49 : terms 195 entries 147 49 = (1040627188014217425941360336543571/24841962395399863200331520000000000 : Rat) := by
  rw [terms_split 195 entries 147 24 25, s_147_24, s_171_25]
  decide +kernel
theorem s_98_98 : terms 195 entries 98 98 = (7485662004749664340047912650524425994998547853695120329/37092517349123302599272209150683776365254520000000000000 : Rat) := by
  rw [terms_split 195 entries 98 49 49, s_98_49, s_147_49]
  decide +kernel
theorem s_0_196 : terms 195 entries 0 196 = (1583933973634457286674762801234020816012293488284127187896113921050182394618729976703821363/427532977532360697481408839626026590056201633791127478672196269873210164250240000000000000 : Rat) := by
  rw [terms_split 195 entries 0 98 98, s_0_98, s_98_98]
  decide +kernel
theorem cesaro : cesLo 195 = (1583933973634457286674762801234020816012293488284127187896113921050182394618729976703821363/427532977532360697481408839626026590056201633791127478672196269873210164250240000000000000 : Rat) := by
  rw [ces_terms_cap 195 700 (by decide), primes_eq, entries_eq]
  exact s_0_196
end FM06.Chunk0After16389Sum_195
namespace FM06.Lower.C0.Chunk0After16389.N195
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨195, (7321283/524288 : Rat), (14642567/1048576 : Rat), (53989233873567/10240000000000 : Rat), (84369008413/16000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1583933973634457286674762801234020816012293488284127187896113921050182394618729976703821363/427532977532360697481408839626026590056201633791127478672196269873210164250240000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (792028958311/80000000000 : Rat)
theorem core_eq : coreData 195 = base := by
  unfold coreData; simp only [show 195<NP by decide,ite_true,FM06.Chunk0After16389Sum_195.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((576856254361+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,279323132221), (3,180368650434), (5,113470508880), (7,96608545638), (11,77716202676), (13,71700920179), (17,63005749892), (19,59723155716), (23,54489293818), (29,48768046480), (31,47239237912), (37,43420585082), (41,41351636462), (43,40427501826), (47,38757726335), (53,36611513735), (59,34800294061), (61,34253685291), (67,32768429005), (71,31881105683), (73,31465133729), (79,30310476687), (83,29610365001), (89,28648649341), (97,27504838745), (101,26982155629), (103,26735482814), (107,26254428056), (109,26025815174), (113,25584998569), (127,24200990319), (131,23845357638), (137,23341761753), (139,23182086261), (149,22423376841), (151,22279656220), (157,21869091971), (163,21476860181), (167,21230574471), (173,20870069751), (179,20530880831), (181,20422373446), (191,19896330932), (193,19797430075)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 19441 19697 576856254361 weights = [19470, 19488, 19500, 19530, 19536, 19560, 19620, 19650, 19656, 19680] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 19441≤q) (hi : q<19697) : sumDiv q (wList anchor) 0 ≤ 576856254361 ∨ Ankeny.Checker.checkGen q 195=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=576856254361) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q19470.fallback
    · exact Q19488.fallback
    · exact Q19500.fallback
    · exact Q19530.fallback
    · exact Q19536.fallback
    · exact Q19560.fallback
    · exact Q19620.fallback
    · exact Q19650.fallback
    · exact Q19656.fallback
    · exact Q19680.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 19697 19934 576856254361 weights = [19698, 19710, 19734, 19740, 19782, 19800, 19824, 19866, 19890, 19908, 19920] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 19697≤q) (hi : q<19934) : sumDiv q (wList anchor) 0 ≤ 576856254361 ∨ Ankeny.Checker.checkGen q 195=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=576856254361) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q19698.fallback
    · exact Q19710.fallback
    · exact Q19734.fallback
    · exact Q19740.fallback
    · exact Q19782.fallback
    · exact Q19800.fallback
    · exact Q19824.fallback
    · exact Q19866.fallback
    · exact Q19890.fallback
    · exact Q19908.fallback
    · exact Q19920.fallback
theorem family (q : Nat) (lo : 19441≤q) (hi : q<19934) : sumDiv q (wList anchor) 0 ≤ 576856254361 ∨ Ankeny.Checker.checkGen q 195=true := by
  by_cases bound0 : q < 19697
  · exact familyPart0 q (by omega) bound0
  · exact familyPart1 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨19441,19459,14588,14590⟩, ⟨19459,19478,14590,14591⟩, ⟨19478,19497,14591,14592⟩, ⟨19497,19516,14592,14594⟩, ⟨19516,19535,14594,14595⟩, ⟨19535,19554,14595,14597⟩, ⟨19554,19573,14597,14598⟩, ⟨19573,19592,14598,14600⟩, ⟨19592,19611,14600,14601⟩, ⟨19611,19630,14601,14603⟩, ⟨19630,19649,14603,14604⟩, ⟨19649,19668,14604,14605⟩, ⟨19668,19687,14605,14607⟩, ⟨19687,19706,14607,14608⟩, ⟨19706,19725,14608,14610⟩, ⟨19725,19744,14610,14611⟩, ⟨19744,19763,14611,14613⟩, ⟨19763,19782,14613,14614⟩, ⟨19782,19801,14614,14615⟩, ⟨19801,19820,14615,14617⟩, ⟨19820,19839,14617,14618⟩, ⟨19839,19858,14618,14620⟩, ⟨19858,19877,14620,14621⟩, ⟨19877,19896,14621,14622⟩, ⟨19896,19915,14622,14624⟩, ⟨19915,19934,14624,14625⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 19441 19934) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After16389.N195
namespace FM06.Chunk0After16389Sum_196
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_24 : terms 196 entries 0 24 = (1209855584776414826501/484584755200000000000 : Rat) := by
  decide +kernel
theorem s_24_25 : terms 196 entries 24 25 = (2572558893505562527408741/4413681839616000000000000 : Rat) := by
  decide +kernel
theorem s_0_49 : terms 196 entries 0 49 = (46881693899848489905979019539/15223576822306944000000000000 : Rat) := by
  rw [terms_split 196 entries 0 24 25, s_0_24, s_24_25]
  decide +kernel
theorem s_49_24 : terms 196 entries 49 24 = (19378977684374623695369/72846197507686400000000 : Rat) := by
  decide +kernel
theorem s_73_25 : terms 196 entries 73 25 = (2387102669880480557137669/14928573744193536000000000 : Rat) := by
  decide +kernel
theorem s_49_49 : terms 196 entries 49 49 = (206056756115574281300188973821547/483783613589799526606848000000000 : Rat) := by
  rw [terms_split 196 entries 49 24 25, s_49_24, s_73_25]
  decide +kernel
theorem s_0_98 : terms 196 entries 0 98 = (1200591338474719807242204105801783574092020530393/342490560214730783406263529816400128000000000000 : Rat) := by
  rw [terms_split 196 entries 0 49 49, s_0_49, s_49_49]
  decide +kernel
theorem s_98_24 : terms 196 entries 98 24 = (3260673650904136128810861/30268857636548608000000000 : Rat) := by
  decide +kernel
theorem s_122_25 : terms 196 entries 122 25 = (1061951766867052596646479/19870849483520000000000000 : Rat) := by
  decide +kernel
theorem s_98_49 : terms 196 entries 98 49 = (965964028421713550282474423591170941/5993581733637120487406080000000000000 : Rat) := by
  rw [terms_split 196 entries 98 24 25, s_98_24, s_122_25]
  decide +kernel
theorem s_147_25 : terms 196 entries 147 25 = (1108068160825649399250027681/32614421249951457280000000000 : Rat) := by
  decide +kernel
theorem s_172_25 : terms 196 entries 172 25 = (2794216610716240590507/299632089666560000000000 : Rat) := by
  decide +kernel
theorem s_147_50 : terms 196 entries 147 50 = (1686641167596788518492571717702752089/38952197035986985498119823360000000000 : Rat) := by
  rw [terms_split 196 entries 147 25 25, s_147_25, s_172_25]
  decide +kernel
theorem s_98_99 : terms 196 entries 98 99 = (47568003485796810813306756340009378367251063717178981881563/232644268813701353902635295793088645362876349440000000000000 : Rat) := by
  rw [terms_split 196 entries 98 49 50, s_98_49, s_147_50]
  decide +kernel
theorem s_0_197 : terms 196 entries 0 197 = (12688971765352894921740245719370549479853061524275624455708917649802131829006472407726181429/3420263820258885579851270717008212720449613070329019829377570158985681314001920000000000000 : Rat) := by
  rw [terms_split 196 entries 0 98 99, s_0_98, s_98_99]
  decide +kernel
theorem cesaro : cesLo 196 = (12688971765352894921740245719370549479853061524275624455708917649802131829006472407726181429/3420263820258885579851270717008212720449613070329019829377570158985681314001920000000000000 : Rat) := by
  rw [ces_terms_cap 196 700 (by decide), primes_eq, entries_eq]
  exact s_0_197
end FM06.Chunk0After16389Sum_196
namespace FM06.Lower.C0.Chunk0After16389.N196
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨196, (14/1 : Rat), (14680065/1048576 : Rat), (54044685647991/10240000000000 : Rat), (422278259053/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (12688971765352894921740245719370549479853061524275624455708917649802131829006472407726181429/3420263820258885579851270717008212720449613070329019829377570158985681314001920000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (198521684751/20000000000 : Rat)
theorem core_eq : coreData 196 = base := by
  unfold coreData; simp only [show 196<NP by decide,ite_true,FM06.Chunk0After16389Sum_196.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((579204746853+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,279870357992), (3,180746857598), (5,113700914473), (7,96810514975), (11,77886362561), (13,71860956352), (17,63151142221), (19,59863013221), (23,54620315801), (29,48889377984), (31,47357973090), (37,43532813377), (41,41460325123), (43,40534604890), (47,38861957339), (53,36712037643), (59,34897672073), (61,34350110753), (67,32862255875), (71,31973373190), (73,31556668158), (79,30399969013), (83,29698613466), (89,28735181546), (97,27589317121), (101,27065690446), (103,26818571286), (107,26336643550), (109,26107614820), (113,25665994274), (127,24279442903), (131,23923151729), (137,23418619721), (139,23258646569), (149,22498515375), (151,22354524047), (157,21943184631), (163,21550208417), (167,21303453996), (173,20942259740), (179,20602419675), (181,20493703518), (191,19966643297), (193,19867550512)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 19934 20190 579204746853 weights = [19950, 19980, 19992, 20010, 20020, 20034, 20040, 20064, 20100, 20130, 20160] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 19934≤q) (hi : q<20190) : sumDiv q (wList anchor) 0 ≤ 579204746853 ∨ Ankeny.Checker.checkGen q 196=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=579204746853) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q19950.fallback
    · exact Q19980.fallback
    · exact Q19992.fallback
    · exact Q20010.fallback
    · exact Q20020.fallback
    · exact Q20034.fallback
    · exact Q20040.fallback
    · exact Q20064.fallback
    · exact Q20100.fallback
    · exact Q20130.fallback
    · exact Q20160.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 20190 20446 579204746853 weights = [20196, 20202, 20280, 20286, 20328, 20340, 20358, 20370, 20400] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 20190≤q) (hi : q<20446) : sumDiv q (wList anchor) 0 ≤ 579204746853 ∨ Ankeny.Checker.checkGen q 196=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=579204746853) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q20196.fallback
    · exact Q20202.fallback
    · exact Q20280.fallback
    · exact Q20286.fallback
    · exact Q20328.fallback
    · exact Q20340.fallback
    · exact Q20358.fallback
    · exact Q20370.fallback
    · exact Q20400.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 20446 20447 579204746853 weights = [] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 20446≤q) (hi : q<20447) : sumDiv q (wList anchor) 0 ≤ 579204746853 ∨ Ankeny.Checker.checkGen q 196=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=579204746853) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp at bad
theorem family (q : Nat) (lo : 19934≤q) (hi : q<20447) : sumDiv q (wList anchor) 0 ≤ 579204746853 ∨ Ankeny.Checker.checkGen q 196=true := by
  by_cases bound0 : q < 20190
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 20446
    · exact familyPart1 q (by omega) bound1
    · exact familyPart2 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨19934,19953,14625,14627⟩, ⟨19953,19972,14627,14628⟩, ⟨19972,19991,14628,14629⟩, ⟨19991,20010,14629,14631⟩, ⟨20010,20029,14631,14632⟩, ⟨20029,20048,14632,14634⟩, ⟨20048,20067,14634,14635⟩, ⟨20067,20086,14635,14636⟩, ⟨20086,20105,14636,14638⟩, ⟨20105,20124,14638,14639⟩, ⟨20124,20143,14639,14641⟩, ⟨20143,20162,14641,14642⟩, ⟨20162,20181,14642,14643⟩, ⟨20181,20200,14643,14645⟩, ⟨20200,20219,14645,14646⟩, ⟨20219,20238,14646,14648⟩, ⟨20238,20257,14648,14649⟩, ⟨20257,20276,14649,14650⟩, ⟨20276,20295,14650,14652⟩, ⟨20295,20314,14652,14653⟩, ⟨20314,20333,14653,14655⟩, ⟨20333,20352,14655,14656⟩, ⟨20352,20371,14656,14657⟩, ⟨20371,20390,14657,14659⟩, ⟨20390,20409,14659,14660⟩, ⟨20409,20428,14660,14661⟩, ⟨20428,20447,14661,14663⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 19934 20447) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After16389.N196
