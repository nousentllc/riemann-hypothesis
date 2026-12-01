import FamilyRows
import Chunk0Lift00
namespace FM06.LowerSum0_96
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_24 : terms 96 entries 0 24 = (1316766106725981311269/553811148800000000000 : Rat) := by
  decide +kernel
theorem s_24_24 : terms 96 entries 24 24 = (323745402472490390988047/720601116672000000000000 : Rat) := by
  decide +kernel
theorem s_0_48 : terms 96 entries 0 48 = (172143087793669483435897170031/60894307289227776000000000000 : Rat) := by
  rw [terms_split 96 entries 0 24 24, s_0_24, s_24_24]
  decide +kernel
theorem s_48_24 : terms 96 entries 48 24 = (82981371617201129294359/582769580061491200000000 : Rat) := by
  decide +kernel
theorem s_72_25 : terms 96 entries 72 25 = (4633493855964698482549/125634956820480000000000 : Rat) := by
  decide +kernel
theorem s_48_49 : terms 96 entries 48 49 = (500702679011891000115428966651527/2792977562992657060823040000000000 : Rat) := by
  rw [terms_split 96 entries 48 24 25, s_48_24, s_72_25]
  decide +kernel
theorem s_0_97 : terms 96 entries 0 97 = (1188806093350733988909679647280859537299483112203/395453017979895337541252735458111488000000000000 : Rat) := by
  rw [terms_split 96 entries 0 48 49, s_0_48, s_48_49]
  decide +kernel
theorem cesaro : cesLo 96 = (1188806093350733988909679647280859537299483112203/395453017979895337541252735458111488000000000000 : Rat) := by
  rw [ces_terms_cap 96 700 (by decide), primes_eq, entries_eq]
  exact s_0_97
end FM06.LowerSum0_96
namespace FM06.Lower.C0.N96
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨96, (642119/65536 : Rat), (10273905/1048576 : Rat), (46738914367629/10240000000000 : Rat), (91300480221/20000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1188806093350733988909679647280859537299483112203/395453017979895337541252735458111488000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (111445070163/16000000000 : Rat)
theorem core_eq : coreData 96 = base := by
  unfold coreData; simp only [show 96<NP by decide,ite_true,FM06.LowerSum0_96.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((322991645532+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,215218835095), (3,135933999406), (5,86447474986), (7,72912119496), (11,57755074275), (13,52932914164), (17,45968447492), (19,43341794288), (23,39157708200), (29,34591788892), (31,33373448095), (37,30334505182), (41,28690964488), (43,27957633540), (47,26633997637), (53,24935682421), (59,23505427791), (61,23074443269), (67,21904814916), (71,21207294190), (73,20880622713), (79,19975076341), (83,19426917929), (89,18675150835)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 1024 1059 322991645532 weights = [1026, 1032, 1038, 1040, 1044, 1050, 1056] := by decide +kernel
theorem family (q : Nat) (lo : 1024≤q) (hi : q<1059) :
    sumDiv q (wList anchor) 0 ≤ 322991645532 ∨ Ankeny.Checker.checkGen q 96=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=322991645532) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1026.fallback
    · exact Q1032.fallback
    · exact Q1038.fallback
    · exact Q1040.fallback
    · exact Q1044.fallback
    · exact Q1050.fallback
    · exact Q1056.fallback
def rowData : List FM06.LowerRows.Row := [⟨1024,1025,10240,10241⟩, ⟨1025,1026,10241,10242⟩, ⟨1026,1027,10242,10244⟩, ⟨1027,1028,10244,10245⟩, ⟨1028,1029,10245,10247⟩, ⟨1029,1030,10247,10248⟩, ⟨1030,1031,10248,10250⟩, ⟨1031,1032,10250,10251⟩, ⟨1032,1033,10251,10252⟩, ⟨1033,1034,10252,10254⟩, ⟨1034,1035,10254,10255⟩, ⟨1035,1036,10255,10257⟩, ⟨1036,1037,10257,10258⟩, ⟨1037,1038,10258,10260⟩, ⟨1038,1039,10260,10261⟩, ⟨1039,1040,10261,10262⟩, ⟨1040,1041,10262,10264⟩, ⟨1041,1042,10264,10265⟩, ⟨1042,1043,10265,10267⟩, ⟨1043,1044,10267,10268⟩, ⟨1044,1045,10268,10269⟩, ⟨1045,1046,10269,10271⟩, ⟨1046,1047,10271,10272⟩, ⟨1047,1048,10272,10274⟩, ⟨1048,1049,10274,10275⟩, ⟨1049,1050,10275,10277⟩, ⟨1050,1051,10277,10278⟩, ⟨1051,1052,10278,10279⟩, ⟨1052,1053,10279,10281⟩, ⟨1053,1054,10281,10282⟩, ⟨1054,1055,10282,10284⟩, ⟨1055,1056,10284,10285⟩, ⟨1056,1057,10285,10286⟩, ⟨1057,1058,10286,10288⟩, ⟨1058,1059,10288,10289⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 1024 1059) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.N96
namespace FM06.LowerSum0_97
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_24 : terms 97 entries 0 24 = (998871306977628383081/419685011200000000000 : Rat) := by
  decide +kernel
theorem s_24_25 : terms 97 entries 24 25 = (987249434278352086508587/2184322134912000000000000 : Rat) := by
  decide +kernel
theorem s_0_49 : terms 97 entries 0 49 = (4182007886021289966652635638233/1476686951763773568000000000000 : Rat) := by
  rw [terms_split 97 entries 0 24 25, s_0_24, s_24_25]
  decide +kernel
theorem s_49_24 : terms 97 entries 49 24 = (3199379659605386495187213/22081503619517440000000000 : Rat) := by
  decide +kernel
theorem s_73_25 : terms 97 entries 73 25 = (7404319924859829258427/190415481431040000000000 : Rat) := by
  decide +kernel
theorem s_49_49 : terms 97 entries 49 49 = (155587535314371369057643464104531/846621323782149171561984000000000 : Rat) := by
  rw [terms_split 97 entries 49 24 25, s_49_24, s_73_25]
  decide +kernel
theorem s_0_98 : terms 97 entries 0 98 = (3615084928612225825825861133041981205331532861013/1198716960751557741921922354357400448000000000000 : Rat) := by
  rw [terms_split 97 entries 0 49 49, s_0_49, s_49_49]
  decide +kernel
theorem cesaro : cesLo 97 = (3615084928612225825825861133041981205331532861013/1198716960751557741921922354357400448000000000000 : Rat) := by
  rw [ces_terms_cap 97 700 (by decide), primes_eq, entries_eq]
  exact s_0_98
end FM06.LowerSum0_97
namespace FM06.Lower.C0.N97
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨97, (10327275/1048576 : Rat), (2581819/262144 : Rat), (23421443222337/5120000000000 : Rat), (732028405473/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (3615084928612225825825861133041981205331532861013/1198716960751557741921922354357400448000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (140037391371/20000000000 : Rat)
theorem core_eq : coreData 97 = base := by
  unfold coreData; simp only [show 97<NP by decide,ite_true,FM06.LowerSum0_97.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((325654876179+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,216018261439), (3,136492585560), (5,86785561731), (7,73209139425), (11,58005715314), (13,53168659324), (17,46182493669), (19,43547582725), (23,39350231022), (29,34769638147), (31,33547336947), (37,30498417840), (41,28849410862), (43,28113623751), (47,26785522352), (53,25081408275), (59,23646205331), (61,23213714011), (67,22039968776), (71,21339965051), (73,21012124040), (79,20103308784), (83,19553152449), (89,18798619703), (97,17903197947)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 1059 1098 325654876179 weights = [1060, 1062, 1064, 1068, 1074, 1078, 1080, 1086, 1092] := by decide +kernel
theorem family (q : Nat) (lo : 1059≤q) (hi : q<1098) :
    sumDiv q (wList anchor) 0 ≤ 325654876179 ∨ Ankeny.Checker.checkGen q 97=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=325654876179) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1060.fallback
    · exact Q1062.fallback
    · exact Q1064.fallback
    · exact Q1068.fallback
    · exact Q1074.fallback
    · exact Q1078.fallback
    · exact Q1080.fallback
    · exact Q1086.fallback
    · exact Q1092.fallback
def rowData : List FM06.LowerRows.Row := [⟨1059,1060,10289,10291⟩, ⟨1060,1061,10291,10292⟩, ⟨1061,1062,10292,10293⟩, ⟨1062,1063,10293,10295⟩, ⟨1063,1064,10295,10296⟩, ⟨1064,1065,10296,10297⟩, ⟨1065,1066,10297,10299⟩, ⟨1066,1067,10299,10300⟩, ⟨1067,1068,10300,10302⟩, ⟨1068,1069,10302,10303⟩, ⟨1069,1070,10303,10304⟩, ⟨1070,1071,10304,10306⟩, ⟨1071,1072,10306,10307⟩, ⟨1072,1073,10307,10309⟩, ⟨1073,1074,10309,10310⟩, ⟨1074,1075,10310,10311⟩, ⟨1075,1076,10311,10313⟩, ⟨1076,1077,10313,10314⟩, ⟨1077,1078,10314,10315⟩, ⟨1078,1079,10315,10317⟩, ⟨1079,1080,10317,10318⟩, ⟨1080,1081,10318,10320⟩, ⟨1081,1082,10320,10321⟩, ⟨1082,1083,10321,10322⟩, ⟨1083,1084,10322,10324⟩, ⟨1084,1085,10324,10325⟩, ⟨1085,1086,10325,10326⟩, ⟨1086,1087,10326,10328⟩, ⟨1087,1088,10328,10329⟩, ⟨1088,1089,10329,10330⟩, ⟨1089,1090,10330,10332⟩, ⟨1090,1091,10332,10333⟩, ⟨1091,1092,10333,10334⟩, ⟨1092,1093,10334,10336⟩, ⟨1093,1094,10336,10337⟩, ⟨1094,1095,10337,10339⟩, ⟨1095,1096,10339,10340⟩, ⟨1096,1097,10340,10341⟩, ⟨1097,1098,10341,10343⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 1059 1098) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.N97
namespace FM06.LowerSum0_98
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_24 : terms 98 entries 0 24 = (577238876520440447263/242292377600000000000 : Rat) := by
  decide +kernel
theorem s_24_25 : terms 98 entries 24 25 = (1003262661139233000053033/2206840919808000000000000 : Rat) := by
  decide +kernel
theorem s_0_49 : terms 98 entries 0 49 = (6169944118067802231550640227/2174796688900992000000000000 : Rat) := by
  rw [terms_split 98 entries 0 24 25, s_0_24, s_24_25]
  decide +kernel
theorem s_49_25 : terms 98 entries 49 25 = (10790364627785889603445929/66472155225763840000000000 : Rat) := by
  decide +kernel
theorem s_74_25 : terms 98 entries 74 25 = (13465129925449426000897/511252525486080000000000 : Rat) := by
  decide +kernel
theorem s_49_50 : terms 98 entries 49 50 = (319458375189869349154385402555857/1693242647564298343123968000000000 : Rat) := by
  rw [terms_split 98 entries 49 25 25, s_49_25, s_74_25]
  decide +kernel
theorem s_0_99 : terms 98 entries 0 99 = (906735801628052888272232218802233994787380886947/299679240187889435480480588589350112000000000000 : Rat) := by
  rw [terms_split 98 entries 0 49 50, s_0_49, s_49_50]
  decide +kernel
theorem cesaro : cesLo 98 = (906735801628052888272232218802233994787380886947/299679240187889435480480588589350112000000000000 : Rat) := by
  rw [ces_terms_cap 98 700 (by decide), primes_eq, entries_eq]
  exact s_0_99
end FM06.LowerSum0_98
namespace FM06.Lower.C0.N98
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨98, (2595093/262144 : Rat), (10380373/1048576 : Rat), (46946858521719/10240000000000 : Rat), (366826484589/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (906735801628052888272232218802233994787380886947/299679240187889435480480588589350112000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (225164529513/32000000000 : Rat)
theorem core_eq : coreData 98 = base := by
  unfold coreData; simp only [show 98<NP by decide,ite_true,FM06.LowerSum0_98.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((328508633225+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,216817223374), (3,137051417596), (5,87123542558), (7,73506159886), (11,58256472132), (13,53404555767), (17,46396741160), (19,43753590898), (23,39543002262), (29,34947766196), (31,33721512480), (37,30662636506), (41,29008173414), (43,28269934630), (47,26937375725), (53,25227472797), (59,23787329795), (61,23353334104), (67,22175478550), (71,21472995657), (73,21143986893), (79,20231907620), (83,19679756265), (89,18922461797), (97,18023720281)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 1098 1137 328508633225 weights = [1098, 1100, 1104, 1110, 1116, 1120, 1122, 1128, 1134] := by decide +kernel
theorem family (q : Nat) (lo : 1098≤q) (hi : q<1137) :
    sumDiv q (wList anchor) 0 ≤ 328508633225 ∨ Ankeny.Checker.checkGen q 98=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=328508633225) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1098.fallback
    · exact Q1100.fallback
    · exact Q1104.fallback
    · exact Q1110.fallback
    · exact Q1116.fallback
    · exact Q1120.fallback
    · exact Q1122.fallback
    · exact Q1128.fallback
    · exact Q1134.fallback
def rowData : List FM06.LowerRows.Row := [⟨1098,1099,10343,10344⟩, ⟨1099,1100,10344,10345⟩, ⟨1100,1101,10345,10347⟩, ⟨1101,1102,10347,10348⟩, ⟨1102,1103,10348,10349⟩, ⟨1103,1104,10349,10351⟩, ⟨1104,1105,10351,10352⟩, ⟨1105,1106,10352,10353⟩, ⟨1106,1107,10353,10355⟩, ⟨1107,1108,10355,10356⟩, ⟨1108,1109,10356,10357⟩, ⟨1109,1110,10357,10359⟩, ⟨1110,1111,10359,10360⟩, ⟨1111,1112,10360,10361⟩, ⟨1112,1113,10361,10363⟩, ⟨1113,1114,10363,10364⟩, ⟨1114,1115,10364,10365⟩, ⟨1115,1116,10365,10367⟩, ⟨1116,1117,10367,10368⟩, ⟨1117,1118,10368,10369⟩, ⟨1118,1119,10369,10371⟩, ⟨1119,1120,10371,10372⟩, ⟨1120,1121,10372,10373⟩, ⟨1121,1122,10373,10375⟩, ⟨1122,1123,10375,10376⟩, ⟨1123,1124,10376,10377⟩, ⟨1124,1125,10377,10378⟩, ⟨1125,1126,10378,10380⟩, ⟨1126,1127,10380,10381⟩, ⟨1127,1128,10381,10382⟩, ⟨1128,1129,10382,10384⟩, ⟨1129,1130,10384,10385⟩, ⟨1130,1131,10385,10386⟩, ⟨1131,1132,10386,10388⟩, ⟨1132,1133,10388,10389⟩, ⟨1133,1134,10389,10390⟩, ⟨1134,1135,10390,10392⟩, ⟨1135,1136,10392,10393⟩, ⟨1136,1137,10393,10394⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 1098 1137) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.N98
