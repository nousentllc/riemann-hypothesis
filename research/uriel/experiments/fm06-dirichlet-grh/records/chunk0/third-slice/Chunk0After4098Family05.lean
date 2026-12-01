import FamilyRows
import Chunk0After4098Lift05
namespace FM06.Chunk0After4098Sum_153
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_19 : terms 153 entries 0 19 = (262930394694276313/118809600000000000 : Rat) := by
  decide +kernel
theorem s_19_19 : terms 153 entries 19 19 = (58112632036826911510993/94890557568000000000000 : Rat) := by
  decide +kernel
theorem s_0_38 : terms 153 entries 0 38 = (4066323315124180308502063/1439173456448000000000000 : Rat) := by
  rw [terms_split 153 entries 0 19 19, s_0_19, s_19_19]
  decide +kernel
theorem s_38_19 : terms 153 entries 38 19 = (313079817447509536661/1195540792320000000000 : Rat) := by
  decide +kernel
theorem s_57_20 : terms 153 entries 57 20 = (12234879294823611401941/65269155111936000000000 : Rat) := by
  decide +kernel
theorem s_38_39 : terms 153 entries 38 39 = (335686202258263346432959444667/747088861601763018240000000000 : Rat) := by
  rw [terms_split 153 entries 38 19 20, s_38_19, s_57_20]
  decide +kernel
theorem s_0_77 : terms 153 entries 0 77 = (2889488846168229890150664506599290764927/882345111627831857808430992000000000000 : Rat) := by
  rw [terms_split 153 entries 0 38 39, s_0_38, s_38_39]
  decide +kernel
theorem s_77_19 : terms 153 entries 77 19 = (35925892011078869279/457147745280000000000 : Rat) := by
  decide +kernel
theorem s_96_19 : terms 153 entries 96 19 = (9715956239285399518574991/115754513549788160000000000 : Rat) := by
  decide +kernel
theorem s_77_38 : terms 153 entries 77 38 = (2906105253032116312801285378267/17881202312415139207680000000000 : Rat) := by
  rw [terms_split 153 entries 77 19 19, s_77_19, s_96_19]
  decide +kernel
theorem s_115_19 : terms 153 entries 115 19 = (844055050927230811/43921680000000000000 : Rat) := by
  decide +kernel
theorem s_134_20 : terms 153 entries 134 20 = (310106989554686920643/37292153697280000000000 : Rat) := by
  decide +kernel
theorem s_115_39 : terms 153 entries 115 39 = (70464141639262641577082536147/2559271939379295360000000000000 : Rat) := by
  rw [terms_split 153 entries 115 19 20, s_115_19, s_134_20]
  decide +kernel
theorem s_77_77 : terms 153 entries 77 77 = (1132486614503931409864129448063263481418170375147/5958705640693780489754485675357695360000000000000 : Rat) := by
  rw [terms_split 153 entries 77 38 39, s_77_38, s_115_39]
  decide +kernel
theorem s_0_154 : terms 153 entries 0 154 = (22324580287593004371313969067438025207698505921953175469430958710556789209/6443179894234491538936776116846069145006826799127812665096320000000000000 : Rat) := by
  rw [terms_split 153 entries 0 77 77, s_0_77, s_77_77]
  decide +kernel
theorem cesaro : cesLo 153 = (22324580287593004371313969067438025207698505921953175469430958710556789209/6443179894234491538936776116846069145006826799127812665096320000000000000 : Rat) := by
  rw [ces_terms_cap 153 700 (by decide), primes_eq, entries_eq]
  exact s_0_154
end FM06.Chunk0After4098Sum_153
namespace FM06.Lower.C0.Chunk0After4098.N153
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨153, (1621271/131072 : Rat), (12970169/1048576 : Rat), (51507766968093/10240000000000 : Rat), (100614645463/20000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (22324580287593004371313969067438025207698505921953175469430958710556789209/6443179894234491538936776116846069145006826799127812665096320000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (280832912471/32000000000 : Rat)
theorem core_eq : coreData 153 = base := by
  unfold coreData; simp only [show 153<NP by decide,ite_true,FM06.Chunk0After4098Sum_153.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((473631872582+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,255257769589), (3,163797173563), (5,103349617902), (7,87748375682), (11,70266728780), (13,64700546323), (17,56655141226), (19,53618188136), (23,48776536072), (29,43485569900), (31,42072072549), (37,38542460167), (41,36630782591), (43,35777105544), (47,34234968927), (53,32253539197), (59,30582182984), (61,30077931865), (67,28708234840), (71,27890268366), (73,27506904189), (79,26443091741), (83,25798320819), (89,24912972055), (97,23860563056), (101,23379877415), (103,23153069804), (107,22710876620), (109,22500775130), (113,22095748769), (127,20824976742), (131,20498668956), (137,20036764115), (139,19890345224), (149,19194966169), (151,19063305156)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 6297 6477 473631872582 weights = [6300, 6318, 6324, 6330, 6336, 6342, 6360, 6370, 6384, 6390, 6396, 6402, 6420, 6426, 6438, 6440, 6450, 6468, 6474] := by decide +kernel
theorem family (q : Nat) (lo : 6297≤q) (hi : q<6477) :
    sumDiv q (wList anchor) 0 ≤ 473631872582 ∨ Ankeny.Checker.checkGen q 153=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=473631872582) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q6300.fallback
    · exact Q6318.fallback
    · exact Q6324.fallback
    · exact Q6330.fallback
    · exact Q6336.fallback
    · exact Q6342.fallback
    · exact Q6360.fallback
    · exact Q6370.fallback
    · exact Q6384.fallback
    · exact Q6390.fallback
    · exact Q6396.fallback
    · exact Q6402.fallback
    · exact Q6420.fallback
    · exact Q6426.fallback
    · exact Q6438.fallback
    · exact Q6440.fallback
    · exact Q6450.fallback
    · exact Q6468.fallback
    · exact Q6474.fallback
def rowData : List FM06.LowerRows.Row := [⟨6297,6303,12923,12924⟩, ⟨6303,6309,12924,12926⟩, ⟨6309,6315,12926,12927⟩, ⟨6315,6321,12927,12928⟩, ⟨6321,6327,12928,12930⟩, ⟨6327,6333,12930,12931⟩, ⟨6333,6339,12931,12933⟩, ⟨6339,6345,12933,12934⟩, ⟨6345,6351,12934,12935⟩, ⟨6351,6357,12935,12937⟩, ⟨6357,6363,12937,12938⟩, ⟨6363,6369,12938,12940⟩, ⟨6369,6375,12940,12941⟩, ⟨6375,6381,12941,12942⟩, ⟨6381,6387,12942,12944⟩, ⟨6387,6393,12944,12945⟩, ⟨6393,6399,12945,12947⟩, ⟨6399,6405,12947,12948⟩, ⟨6405,6411,12948,12949⟩, ⟨6411,6417,12949,12951⟩, ⟨6417,6423,12951,12952⟩, ⟨6423,6429,12952,12953⟩, ⟨6429,6435,12953,12955⟩, ⟨6435,6441,12955,12956⟩, ⟨6441,6447,12956,12958⟩, ⟨6447,6453,12958,12959⟩, ⟨6453,6459,12959,12960⟩, ⟨6459,6465,12960,12962⟩, ⟨6465,6471,12962,12963⟩, ⟨6471,6477,12963,12964⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 6297 6477) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After4098.N153
namespace FM06.Chunk0After4098Sum_154
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_19 : terms 154 entries 0 19 = (3857519367237208619/1742540800000000000 : Rat) := by
  decide +kernel
theorem s_19_19 : terms 154 entries 19 19 = (75308252035846363765063/122799545088000000000000 : Rat) := by
  decide +kernel
theorem s_0_38 : terms 154 entries 0 38 = (1074093262098764526264944257/379941792502272000000000000 : Rat) := by
  rw [terms_split 154 entries 0 19 19, s_0_19, s_19_19]
  decide +kernel
theorem s_38_19 : terms 154 entries 38 19 = (33857843041855261281/128930869760000000000 : Rat) := by
  decide +kernel
theorem s_57_20 : terms 154 entries 57 20 = (16875240824393707360287/89585114859520000000000 : Rat) := by
  decide +kernel
theorem s_38_39 : terms 154 entries 38 39 = (290675124704170966480263493497/644547253146619074560000000000 : Rat) := by
  rw [terms_split 154 entries 38 19 20, s_38_19, s_57_20]
  decide +kernel
theorem s_0_77 : terms 154 entries 0 77 = (1018089855956998799325620374943187390119029/310585479292996813948567709184000000000000 : Rat) := by
  rw [terms_split 154 entries 0 38 39, s_0_38, s_38_39]
  decide +kernel
theorem s_77_19 : terms 154 entries 77 19 = (131189162644563774931/1656488300544000000000 : Rat) := by
  decide +kernel
theorem s_96_20 : terms 154 entries 96 20 = (89257416387030908928902643/1048599710980433920000000000 : Rat) := by
  decide +kernel
theorem s_77_39 : terms 154 entries 77 39 = (258561485402977627257432630759271/1573545803492532250275840000000000 : Rat) := by
  rw [terms_split 154 entries 77 19 20, s_77_19, s_96_20]
  decide +kernel
theorem s_116_19 : terms 154 entries 116 19 = (9289949466184704609/468497920000000000000 : Rat) := by
  decide +kernel
theorem s_135_20 : terms 154 entries 135 20 = (6188315285038115218359/675646078750720000000000 : Rat) := by
  decide +kernel
theorem s_116_39 : terms 154 entries 116 39 = (20365613387705531464033851783/702545238260983040000000000000 : Rat) := by
  rw [terms_split 154 entries 116 19 20, s_116_19, s_135_20]
  decide +kernel
theorem s_77_78 : terms 154 entries 77 78 = (1897171216702094973036597234807569190475289889823/9814338702319167865477976406471498240000000000000 : Rat) := by
  rw [terms_split 154 entries 77 39 39, s_77_39, s_116_39]
  decide +kernel
theorem s_0_155 : terms 154 entries 0 155 = (44732111181841933085143772425219683614075169496821307518556947397134606793/12886359788468983077873552233692138290013653598255625330192640000000000000 : Rat) := by
  rw [terms_split 154 entries 0 77 78, s_0_77, s_77_78]
  decide +kernel
theorem cesaro : cesLo 154 = (44732111181841933085143772425219683614075169496821307518556947397134606793/12886359788468983077873552233692138290013653598255625330192640000000000000 : Rat) := by
  rw [ces_terms_cap 154 700 (by decide), primes_eq, entries_eq]
  exact s_0_155
end FM06.Chunk0After4098Sum_154
namespace FM06.Lower.C0.Chunk0After4098.N154
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨154, (13012485/1048576 : Rat), (6506243/524288 : Rat), (51577081686123/10240000000000 : Rat), (403000103087/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (44732111181841933085143772425219683614075169496821307518556947397134606793/12886359788468983077873552233692138290013653598255625330192640000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1408713340729/160000000000 : Rat)
theorem core_eq : coreData 154 = base := by
  unfold coreData; simp only [show 154<NP by decide,ite_true,FM06.Chunk0After4098Sum_154.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((476144855243+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,255885260824), (3,164233129053), (5,103614287092), (7,87980664142), (11,70462681596), (13,64884899971), (17,56822677472), (19,53779353483), (23,48927509692), (29,43625333491), (31,42208825202), (37,38671653751), (41,36755853992), (43,35900328451), (47,34354839304), (53,32369073262), (59,30694030136), (61,30188660457), (67,28815910339), (71,27996108526), (73,27611880952), (79,26545660544), (83,25899421152), (89,25012043905), (97,23957203644), (101,23475399366), (103,23248062978), (107,22804833322), (109,22594238257), (113,22188256875), (127,20914458383), (131,20587365729), (137,20124344490), (139,19977570603), (149,19280493173), (151,19148508393)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 6477 6663 476144855243 weights = [6480, 6486, 6510, 6528, 6534, 6540, 6552, 6570, 6580, 6594, 6600, 6612, 6630, 6636, 6650, 6660] := by decide +kernel
theorem family (q : Nat) (lo : 6477≤q) (hi : q<6663) :
    sumDiv q (wList anchor) 0 ≤ 476144855243 ∨ Ankeny.Checker.checkGen q 154=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=476144855243) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q6480.fallback
    · exact Q6486.fallback
    · exact Q6510.fallback
    · exact Q6528.fallback
    · exact Q6534.fallback
    · exact Q6540.fallback
    · exact Q6552.fallback
    · exact Q6570.fallback
    · exact Q6580.fallback
    · exact Q6594.fallback
    · exact Q6600.fallback
    · exact Q6612.fallback
    · exact Q6630.fallback
    · exact Q6636.fallback
    · exact Q6650.fallback
    · exact Q6660.fallback
def rowData : List FM06.LowerRows.Row := [⟨6477,6483,12964,12966⟩, ⟨6483,6489,12966,12967⟩, ⟨6489,6495,12967,12969⟩, ⟨6495,6501,12969,12970⟩, ⟨6501,6507,12970,12971⟩, ⟨6507,6513,12971,12973⟩, ⟨6513,6519,12973,12974⟩, ⟨6519,6525,12974,12975⟩, ⟨6525,6531,12975,12977⟩, ⟨6531,6537,12977,12978⟩, ⟨6537,6543,12978,12979⟩, ⟨6543,6549,12979,12981⟩, ⟨6549,6555,12981,12982⟩, ⟨6555,6561,12982,12984⟩, ⟨6561,6567,12984,12985⟩, ⟨6567,6573,12985,12986⟩, ⟨6573,6579,12986,12988⟩, ⟨6579,6585,12988,12989⟩, ⟨6585,6591,12989,12990⟩, ⟨6591,6597,12990,12992⟩, ⟨6597,6603,12992,12993⟩, ⟨6603,6609,12993,12994⟩, ⟨6609,6615,12994,12996⟩, ⟨6615,6621,12996,12997⟩, ⟨6621,6627,12997,12998⟩, ⟨6627,6633,12998,13000⟩, ⟨6633,6639,13000,13001⟩, ⟨6639,6645,13001,13002⟩, ⟨6645,6651,13002,13004⟩, ⟨6651,6657,13004,13005⟩, ⟨6657,6663,13005,13006⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 6477 6663) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After4098.N154
namespace FM06.Chunk0After4098Sum_155
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_19 : terms 155 entries 0 19 = (1359318544125236837/613849600000000000 : Rat) := by
  decide +kernel
theorem s_19_20 : terms 155 entries 19 20 = (3427753807551012187819/5581797504000000000000 : Rat) := by
  decide +kernel
theorem s_0_39 : terms 155 entries 0 39 = (24424309880047446197740103/8635040738688000000000000 : Rat) := by
  rw [terms_split 155 entries 0 19 20, s_0_19, s_19_20]
  decide +kernel
theorem s_39_19 : terms 155 entries 39 19 = (956799758001366021753/3633506329600000000000 : Rat) := by
  decide +kernel
theorem s_58_20 : terms 155 entries 58 20 = (187732108714307390897199/991835200230400000000000 : Rat) := by
  decide +kernel
theorem s_39_39 : terms 155 entries 39 39 = (513833633077203363031483060239/1135282093610522233600000000000 : Rat) := by
  rw [terms_split 155 entries 39 19 20, s_39_19, s_58_20]
  decide +kernel
theorem s_0_78 : terms 155 entries 0 78 = (23160610606381149740225350119514708610081/7058760893022654862467447936000000000000 : Rat) := by
  rw [terms_split 155 entries 0 39 39, s_0_39, s_39_39]
  decide +kernel
theorem s_78_19 : terms 155 entries 78 19 = (41576598140388631393/521013974400000000000 : Rat) := by
  decide +kernel
theorem s_97_20 : terms 155 entries 97 20 = (91071226620493222190630367/1055408800012774400000000000 : Rat) := by
  decide +kernel
theorem s_78_39 : terms 155 entries 78 39 = (184132438078603159816967017913039/1108634543369738630876160000000000 : Rat) := by
  rw [terms_split 155 entries 78 19 20, s_78_19, s_97_20]
  decide +kernel
theorem s_117_19 : terms 155 entries 117 19 = (74190329623582416801/3630858880000000000000 : Rat) := by
  decide +kernel
theorem s_136_20 : terms 155 entries 136 20 = (849338094761483233143/85004173868800000000000 : Rat) := by
  decide +kernel
theorem s_117_39 : terms 155 entries 117 39 = (47330213922346753495499426157/1555635884720748160000000000000 : Rat) := by
  rw [terms_split 155 entries 117 19 20, s_117_19, s_136_20]
  decide +kernel
theorem s_78_78 : terms 155 entries 78 78 = (1067650385318766201462540455031388976246465541173/5432937495926682211246736939296722240000000000000 : Rat) := by
  rw [terms_split 155 entries 78 39 39, s_78_39, s_117_39]
  decide +kernel
theorem s_0_156 : terms 155 entries 0 156 = (22406995729044696943878088297843957547030352880333196845386020751248649659/6443179894234491538936776116846069145006826799127812665096320000000000000 : Rat) := by
  rw [terms_split 155 entries 0 78 78, s_0_78, s_78_78]
  decide +kernel
theorem cesaro : cesLo 155 = (22406995729044696943878088297843957547030352880333196845386020751248649659/6443179894234491538936776116846069145006826799127812665096320000000000000 : Rat) := by
  rw [ces_terms_cap 155 700 (by decide), primes_eq, entries_eq]
  exact s_0_156
end FM06.Chunk0After4098Sum_155
namespace FM06.Lower.C0.Chunk0After4098.N155
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨155, (13054665/1048576 : Rat), (6527333/524288 : Rat), (1032789298647/204800000000 : Rat), (806974944397/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (22406995729044696943878088297843957547030352880333196845386020751248649659/6443179894234491538936776116846069145006826799127812665096320000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1413262119103/160000000000 : Rat)
theorem core_eq : coreData 155 = base := by
  unfold coreData; simp only [show 155<NP by decide,ite_true,FM06.Chunk0After4098Sum_155.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((478658100581+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,256482380082), (3,164642596137), (5,103865099669), (7,88199920297), (11,70646622389), (13,65057596460), (17,56979103795), (19,53929628297), (23,49067961579), (29,43755007545), (31,42335610571), (37,38791197737), (41,36871457391), (43,36014166378), (47,34465478767), (53,32475583085), (59,30797034517), (61,30290603120), (67,28914956371), (71,28093415904), (73,27708370885), (79,26639872969), (83,25992246086), (89,25102954084), (97,24045821935), (101,23562964500), (103,23335129977), (107,22890925736), (109,22679866442), (113,22272987477), (127,20996348896), (131,20668520687), (137,20204453688), (139,20057347278), (149,19358681174), (151,19226393856)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 6663 6855 478658100581 weights = [6666, 6678, 6690, 6708, 6720, 6726, 6732, 6750, 6762, 6780, 6786, 6798, 6804, 6810, 6834, 6840, 6846] := by decide +kernel
theorem family (q : Nat) (lo : 6663≤q) (hi : q<6855) :
    sumDiv q (wList anchor) 0 ≤ 478658100581 ∨ Ankeny.Checker.checkGen q 155=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=478658100581) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q6666.fallback
    · exact Q6678.fallback
    · exact Q6690.fallback
    · exact Q6708.fallback
    · exact Q6720.fallback
    · exact Q6726.fallback
    · exact Q6732.fallback
    · exact Q6750.fallback
    · exact Q6762.fallback
    · exact Q6780.fallback
    · exact Q6786.fallback
    · exact Q6798.fallback
    · exact Q6804.fallback
    · exact Q6810.fallback
    · exact Q6834.fallback
    · exact Q6840.fallback
    · exact Q6846.fallback
def rowData : List FM06.LowerRows.Row := [⟨6663,6669,13006,13008⟩, ⟨6669,6675,13008,13009⟩, ⟨6675,6681,13009,13010⟩, ⟨6681,6687,13010,13012⟩, ⟨6687,6693,13012,13013⟩, ⟨6693,6699,13013,13014⟩, ⟨6699,6705,13014,13016⟩, ⟨6705,6711,13016,13017⟩, ⟨6711,6717,13017,13018⟩, ⟨6717,6723,13018,13020⟩, ⟨6723,6729,13020,13021⟩, ⟨6729,6735,13021,13022⟩, ⟨6735,6741,13022,13023⟩, ⟨6741,6747,13023,13025⟩, ⟨6747,6753,13025,13026⟩, ⟨6753,6759,13026,13027⟩, ⟨6759,6765,13027,13029⟩, ⟨6765,6771,13029,13030⟩, ⟨6771,6777,13030,13031⟩, ⟨6777,6783,13031,13033⟩, ⟨6783,6789,13033,13034⟩, ⟨6789,6795,13034,13035⟩, ⟨6795,6801,13035,13037⟩, ⟨6801,6807,13037,13038⟩, ⟨6807,6813,13038,13039⟩, ⟨6813,6819,13039,13040⟩, ⟨6819,6825,13040,13042⟩, ⟨6825,6831,13042,13043⟩, ⟨6831,6837,13043,13044⟩, ⟨6837,6843,13044,13046⟩, ⟨6843,6849,13046,13047⟩, ⟨6849,6855,13047,13048⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 6663 6855) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After4098.N155
