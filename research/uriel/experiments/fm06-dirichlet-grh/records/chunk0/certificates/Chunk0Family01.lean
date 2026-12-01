import FamilyRows
import Chunk0Lift01
namespace FM06.LowerSum0_99
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_25 : terms 99 entries 0 25 = (226992169076425151631/95186291200000000000 : Rat) := by
  decide +kernel
theorem s_25_25 : terms 99 entries 25 25 = (5792770849745812595471969/12137625058944000000000000 : Rat) := by
  decide +kernel
theorem s_0_50 : terms 99 entries 0 50 = (3354848024071476875810920409303/1172215415317634688000000000000 : Rat) := by
  rw [terms_split 99 entries 0 25 25, s_0_25, s_25_25]
  decide +kernel
theorem s_50_25 : terms 99 entries 50 25 = (812057912718169491050351/5595870210332160000000000 : Rat) := by
  decide +kernel
theorem s_75_25 : terms 99 entries 75 25 = (36897203410756946321/1304215626240000000000 : Rat) := by
  decide +kernel
theorem s_50_50 : terms 99 entries 50 50 = (16478783601428328749347208717927/95028924097996335583488000000000 : Rat) := by
  rw [terms_split 99 entries 50 25 25, s_50_25, s_75_25]
  decide +kernel
theorem s_0_100 : terms 99 entries 0 100 = (40024181155667506588924614403986586110683103094243/13185886568267135161141145897931404928000000000000 : Rat) := by
  rw [terms_split 99 entries 0 50 50, s_0_50, s_50_50]
  decide +kernel
theorem cesaro : cesLo 99 = (40024181155667506588924614403986586110683103094243/13185886568267135161141145897931404928000000000000 : Rat) := by
  rw [ces_terms_cap 99 700 (by decide), primes_eq, entries_eq]
  exact s_0_100
end FM06.LowerSum0_99
namespace FM06.Lower.C0.N99
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨99, (10433199/1048576 : Rat), (652075/65536 : Rat), (11762707649691/2560000000000 : Rat), (735277532883/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (40024181155667506588924614403986586110683103094243/13185886568267135161141145897931404928000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1131671076903/160000000000 : Rat)
theorem core_eq : coreData 99 = base := by
  unfold coreData; simp only [show 99<NP by decide,ite_true,FM06.LowerSum0_99.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((331163800149+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,217615727712), (3,137610496918), (5,87461420904), (7,73803183647), (11,58507346776), (13,53640605317), (17,46611191478), (19,43959820203), (23,39736023136), (29,35126174066), (31,33895975672), (37,30827162035), (41,29167252936), (43,28426566942), (47,27089558471), (53,25373876639), (59,23928801784), (61,23493304132), (67,22311344783), (71,21606386528), (73,21276211781), (79,20360873327), (83,19806729839), (89,19046677556), (97,18144620825)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 1137 1179 331163800149 weights = [1140, 1146, 1150, 1152, 1155, 1158, 1160, 1164, 1170, 1176] := by decide +kernel
theorem family (q : Nat) (lo : 1137≤q) (hi : q<1179) :
    sumDiv q (wList anchor) 0 ≤ 331163800149 ∨ Ankeny.Checker.checkGen q 99=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=331163800149) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1140.fallback
    · exact Q1146.fallback
    · exact Q1150.fallback
    · exact Q1152.fallback
    · exact Q1155.fallback
    · exact Q1158.fallback
    · exact Q1160.fallback
    · exact Q1164.fallback
    · exact Q1170.fallback
    · exact Q1176.fallback
def rowData : List FM06.LowerRows.Row := [⟨1137,1138,10394,10395⟩, ⟨1138,1139,10395,10397⟩, ⟨1139,1140,10397,10398⟩, ⟨1140,1141,10398,10399⟩, ⟨1141,1142,10399,10401⟩, ⟨1142,1143,10401,10402⟩, ⟨1143,1144,10402,10403⟩, ⟨1144,1145,10403,10404⟩, ⟨1145,1146,10404,10406⟩, ⟨1146,1147,10406,10407⟩, ⟨1147,1148,10407,10408⟩, ⟨1148,1149,10408,10410⟩, ⟨1149,1150,10410,10411⟩, ⟨1150,1151,10411,10412⟩, ⟨1151,1152,10412,10414⟩, ⟨1152,1153,10414,10415⟩, ⟨1153,1154,10415,10416⟩, ⟨1154,1155,10416,10417⟩, ⟨1155,1156,10417,10419⟩, ⟨1156,1157,10419,10420⟩, ⟨1157,1158,10420,10421⟩, ⟨1158,1159,10421,10422⟩, ⟨1159,1160,10422,10424⟩, ⟨1160,1161,10424,10425⟩, ⟨1161,1162,10425,10426⟩, ⟨1162,1163,10426,10428⟩, ⟨1163,1164,10428,10429⟩, ⟨1164,1165,10429,10430⟩, ⟨1165,1166,10430,10431⟩, ⟨1166,1167,10431,10433⟩, ⟨1167,1168,10433,10434⟩, ⟨1168,1169,10434,10435⟩, ⟨1169,1170,10435,10436⟩, ⟨1170,1171,10436,10438⟩, ⟨1171,1172,10438,10439⟩, ⟨1172,1173,10439,10440⟩, ⟨1173,1174,10440,10441⟩, ⟨1174,1175,10441,10443⟩, ⟨1175,1176,10443,10444⟩, ⟨1176,1177,10444,10445⟩, ⟨1177,1178,10445,10446⟩, ⟨1178,1179,10446,10448⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 1137 1179) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.N99
namespace FM06.LowerSum0_100
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_25 : terms 100 entries 0 25 = (33048367608865778623/13845278720000000000 : Rat) := by
  decide +kernel
theorem s_25_25 : terms 100 entries 25 25 = (10592678829321922550957/22068409198080000000000 : Rat) := by
  decide +kernel
theorem s_0_50 : terms 100 entries 0 50 = (48883007282613170259163354039/17050406040983777280000000000 : Rat) := by
  rw [terms_split 100 entries 0 25 25, s_0_25, s_25_25]
  decide +kernel
theorem s_50_25 : terms 100 entries 50 25 = (10018575585687611220090369/67828729822208000000000000 : Rat) := by
  decide +kernel
theorem s_75_26 : terms 100 entries 75 26 = (3151491035174015097067/104337250099200000000000 : Rat) := by
  decide +kernel
theorem s_50_51 : terms 100 entries 50 51 = (3073906885946182350543964181519723/17277986199635697378816000000000000 : Rat) := by
  rw [terms_split 100 entries 50 25 26, s_50_25, s_75_26]
  decide +kernel
theorem s_0_101 : terms 100 entries 0 101 = (7299896531276367727958560590025656480712850960263/2397433921503115483843844708714800896000000000000 : Rat) := by
  rw [terms_split 100 entries 0 50 51, s_0_50, s_50_51]
  decide +kernel
theorem cesaro : cesLo 100 = (7299896531276367727958560590025656480712850960263/2397433921503115483843844708714800896000000000000 : Rat) := by
  rw [ces_terms_cap 100 700 (by decide), primes_eq, entries_eq]
  exact s_0_101
end FM06.LowerSum0_100
namespace FM06.Lower.C0.N100
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨100, (10/1 : Rat), (10485761/1048576 : Rat), (47154802675809/10240000000000 : Rat), (184225524147/40000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (7299896531276367727958560590025656480712850960263/2397433921503115483843844708714800896000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (2274389187/320000000 : Rat)
theorem core_eq : coreData 100 = base := by
  unfold coreData; simp only [show 100<NP by decide,ite_true,FM06.LowerSum0_100.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((333943342038+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,218413782150), (3,138169825487), (5,87799200514), (7,74100213727), (11,58758341479), (13,53876809965), (17,46825846271), (19,44166272163), (23,39929294972), (29,35304862876), (31,34070727588), (37,30991995361), (41,29326650293), (43,28583521521), (47,27242071370), (53,25520620511), (59,24070621952), (61,23633624734), (67,22447568068), (71,21740138231), (73,21408799259), (79,20490206426), (83,19934073672), (89,19171267451), (97,18265900022)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 1179 1221 333943342038 weights = [1182, 1188, 1190, 1194, 1200, 1206, 1210, 1212, 1218] := by decide +kernel
theorem family (q : Nat) (lo : 1179≤q) (hi : q<1221) :
    sumDiv q (wList anchor) 0 ≤ 333943342038 ∨ Ankeny.Checker.checkGen q 100=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=333943342038) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1182.fallback
    · exact Q1188.fallback
    · exact Q1190.fallback
    · exact Q1194.fallback
    · exact Q1200.fallback
    · exact Q1206.fallback
    · exact Q1210.fallback
    · exact Q1212.fallback
    · exact Q1218.fallback
def rowData : List FM06.LowerRows.Row := [⟨1179,1180,10448,10449⟩, ⟨1180,1181,10449,10450⟩, ⟨1181,1182,10450,10451⟩, ⟨1182,1183,10451,10453⟩, ⟨1183,1184,10453,10454⟩, ⟨1184,1185,10454,10455⟩, ⟨1185,1186,10455,10456⟩, ⟨1186,1187,10456,10458⟩, ⟨1187,1188,10458,10459⟩, ⟨1188,1189,10459,10460⟩, ⟨1189,1190,10460,10461⟩, ⟨1190,1191,10461,10463⟩, ⟨1191,1192,10463,10464⟩, ⟨1192,1193,10464,10465⟩, ⟨1193,1194,10465,10466⟩, ⟨1194,1195,10466,10468⟩, ⟨1195,1196,10468,10469⟩, ⟨1196,1197,10469,10470⟩, ⟨1197,1198,10470,10471⟩, ⟨1198,1199,10471,10473⟩, ⟨1199,1200,10473,10474⟩, ⟨1200,1201,10474,10475⟩, ⟨1201,1202,10475,10476⟩, ⟨1202,1203,10476,10477⟩, ⟨1203,1204,10477,10479⟩, ⟨1204,1205,10479,10480⟩, ⟨1205,1206,10480,10481⟩, ⟨1206,1207,10481,10482⟩, ⟨1207,1208,10482,10484⟩, ⟨1208,1209,10484,10485⟩, ⟨1209,1210,10485,10486⟩, ⟨1210,1211,10486,10487⟩, ⟨1211,1212,10487,10489⟩, ⟨1212,1213,10489,10490⟩, ⟨1213,1214,10490,10491⟩, ⟨1214,1215,10491,10492⟩, ⟨1215,1216,10492,10493⟩, ⟨1216,1217,10493,10495⟩, ⟨1217,1218,10495,10496⟩, ⟨1218,1219,10496,10497⟩, ⟨1219,1220,10497,10498⟩, ⟨1220,1221,10498,10499⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 1179 1221) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.N100
namespace FM06.LowerSum0_101
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_25 : terms 101 entries 0 25 = (522029107355098990799/218495804800000000000 : Rat) := by
  decide +kernel
theorem s_25_26 : terms 101 entries 25 26 = (53791850645506912150322279/111445466450304000000000000 : Rat) := by
  decide +kernel
theorem s_0_51 : terms 101 entries 0 51 = (30910126886623170941655908865023/10763068813371009408000000000000 : Rat) := by
  rw [terms_split 101 entries 0 25 26, s_0_25, s_25_26]
  decide +kernel
theorem s_51_25 : terms 101 entries 51 25 = (5146228109378594273788263/34253508560215040000000000 : Rat) := by
  decide +kernel
theorem s_76_26 : terms 101 entries 76 26 = (8451808900540200113777/263451556500480000000000 : Rat) := by
  decide +kernel
theorem s_51_51 : terms 101 entries 51 51 = (1590816361817632763102715396906293/8725383030816027176302080000000000 : Rat) := by
  rw [terms_split 101 entries 51 25 26, s_51_25, s_76_26]
  decide +kernel
theorem s_0_102 : terms 101 entries 0 102 = (369772022726629213495534529366686373075137168178113/121070413035907331934114157790097445248000000000000 : Rat) := by
  rw [terms_split 101 entries 0 51 51, s_0_51, s_51_51]
  decide +kernel
theorem cesaro : cesLo 101 = (369772022726629213495534529366686373075137168178113/121070413035907331934114157790097445248000000000000 : Rat) := by
  rw [ces_terms_cap 101 700 (by decide), primes_eq, entries_eq]
  exact s_0_102
end FM06.LowerSum0_101
namespace FM06.Lower.C0.N101
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨101, (5269029/524288 : Rat), (10538059/1048576 : Rat), (23629387376427/5120000000000 : Rat), (738526660293/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (369772022726629213495534529366686373075137168178113/121070413035907331934114157790097445248000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (142853301793/20000000000 : Rat)
theorem core_eq : coreData 101 = base := by
  unfold coreData; simp only [show 101<NP by decide,ite_true,FM06.LowerSum0_101.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((336632841165+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,219211388123), (3,138729402018), (5,88136882689), (7,74397251175), (11,59009457016), (13,54113170401), (17,47040706111), (19,44372947307), (23,40122818229), (29,35483833017), (31,34245768599), (37,31157136809), (41,29486365785), (43,28740798656), (47,27394914693), (53,25667704661), (59,24212790526), (61,23774296132), (67,22584148611), (71,21874250963), (73,21541749519), (79,20619907098), (83,20061787939), (89,19296231650), (97,18387558027), (101,17973074988)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 1221 1264 336632841165 weights = [1224, 1230, 1232, 1236, 1240, 1242, 1248, 1254, 1260] := by decide +kernel
theorem family (q : Nat) (lo : 1221≤q) (hi : q<1264) :
    sumDiv q (wList anchor) 0 ≤ 336632841165 ∨ Ankeny.Checker.checkGen q 101=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=336632841165) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1224.fallback
    · exact Q1230.fallback
    · exact Q1232.fallback
    · exact Q1236.fallback
    · exact Q1240.fallback
    · exact Q1242.fallback
    · exact Q1248.fallback
    · exact Q1254.fallback
    · exact Q1260.fallback
def rowData : List FM06.LowerRows.Row := [⟨1221,1222,10499,10501⟩, ⟨1222,1223,10501,10502⟩, ⟨1223,1224,10502,10503⟩, ⟨1224,1225,10503,10504⟩, ⟨1225,1226,10504,10505⟩, ⟨1226,1227,10505,10507⟩, ⟨1227,1228,10507,10508⟩, ⟨1228,1229,10508,10509⟩, ⟨1229,1230,10509,10510⟩, ⟨1230,1231,10510,10511⟩, ⟨1231,1232,10511,10513⟩, ⟨1232,1233,10513,10514⟩, ⟨1233,1234,10514,10515⟩, ⟨1234,1235,10515,10516⟩, ⟨1235,1236,10516,10517⟩, ⟨1236,1237,10517,10519⟩, ⟨1237,1238,10519,10520⟩, ⟨1238,1239,10520,10521⟩, ⟨1239,1240,10521,10522⟩, ⟨1240,1241,10522,10523⟩, ⟨1241,1242,10523,10525⟩, ⟨1242,1243,10525,10526⟩, ⟨1243,1244,10526,10527⟩, ⟨1244,1245,10527,10528⟩, ⟨1245,1246,10528,10529⟩, ⟨1246,1247,10529,10531⟩, ⟨1247,1248,10531,10532⟩, ⟨1248,1249,10532,10533⟩, ⟨1249,1250,10533,10534⟩, ⟨1250,1251,10534,10535⟩, ⟨1251,1252,10535,10536⟩, ⟨1252,1253,10536,10538⟩, ⟨1253,1254,10538,10539⟩, ⟨1254,1255,10539,10540⟩, ⟨1255,1256,10540,10541⟩, ⟨1256,1257,10541,10542⟩, ⟨1257,1258,10542,10544⟩, ⟨1258,1259,10544,10545⟩, ⟨1259,1260,10545,10546⟩, ⟨1260,1261,10546,10547⟩, ⟨1261,1262,10547,10548⟩, ⟨1262,1263,10548,10549⟩, ⟨1263,1264,10549,10551⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 1221 1264) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.N101
