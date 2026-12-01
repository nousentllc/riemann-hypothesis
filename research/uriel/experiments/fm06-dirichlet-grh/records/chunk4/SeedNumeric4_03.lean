import LowerSeedArithmetic
namespace FM06.Lower.C4
open Ankeny.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q1217370
def allowed : List Nat := [13, 19, 23, 29, 61, 97, 173, 211, 227, 239, 277]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1217370 392 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1217370 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 1217370 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1217370 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[61]]
theorem step30 : FM06.SeedNumeric.valid 1217370 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 1217370 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 1217370 2310 17 allowed words2310 = true := by decide +kernel
def words39270 : List (List Nat) := [[173, 227], [19, 97, 277]]
theorem step39270 : FM06.SeedNumeric.valid 1217370 39270 31 allowed words39270 = true := by decide +kernel
end Q1217370
namespace Q1221990
def allowed : List Nat := [13, 17, 29, 31, 83, 167, 211, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1221990 392 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1221990 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1221990 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1221990 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1221990 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 1221990 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem step2310 : FM06.SeedNumeric.valid 1221990 2310 529 allowed words2310 = true := by decide +kernel
end Q1221990
namespace Q1205820
def allowed : List Nat := [13, 17, 19, 23, 43, 47, 83, 89, 109, 157, 199, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1205820 392 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 1205820 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[13], [17]]
theorem step4 : FM06.SeedNumeric.valid 1205820 4 27 allowed words4 = true := by decide +kernel
def words108 : List (List Nat) := [[109], [17, 89]]
theorem step108 : FM06.SeedNumeric.valid 1205820 108 5 allowed words108 = true := by decide +kernel
def words540 : List (List Nat) := [[23, 47]]
theorem step540 : FM06.SeedNumeric.valid 1205820 540 7 allowed words540 = true := by decide +kernel
def words3780 : List (List Nat) := [[19, 199]]
theorem step3780 : FM06.SeedNumeric.valid 1205820 3780 11 allowed words3780 = true := by decide +kernel
def words41580 : List (List Nat) := [[13, 13, 83, 83], [43, 157, 271]]
theorem step41580 : FM06.SeedNumeric.valid 1205820 41580 29 allowed words41580 = true := by decide +kernel
end Q1205820
namespace Q1224300
def allowed : List Nat := [13, 17, 19, 29, 31, 67, 79, 107, 263, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1224300 392 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 1224300 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 1224300 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 1224300 12 25 allowed words12 = true := by decide +kernel
def words300 : List (List Nat) := [[19, 79]]
theorem step300 : FM06.SeedNumeric.valid 1224300 300 7 allowed words300 = true := by decide +kernel
def words2100 : List (List Nat) := [[31, 271]]
theorem step2100 : FM06.SeedNumeric.valid 1224300 2100 11 allowed words2100 = true := by decide +kernel
def words23100 : List (List Nat) := [[17, 31, 263], [29, 67, 107]]
theorem step23100 : FM06.SeedNumeric.valid 1224300 23100 53 allowed words23100 = true := by decide +kernel
end Q1224300
namespace Q1206660
def allowed : List Nat := [11, 23, 29, 37, 41, 61, 71, 127, 137, 191, 359]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1206660 392 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 1206660 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 1206660 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 1206660 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 1206660 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[29, 29], [41, 41], [11, 191]]
theorem step420 : FM06.SeedNumeric.valid 1206660 420 169 allowed words420 = true := by decide +kernel
def words70980 : List (List Nat) := [[127, 137, 359], [11, 11, 23, 37, 71]]
theorem step70980 : FM06.SeedNumeric.valid 1206660 70980 17 allowed words70980 = true := by decide +kernel
end Q1206660
namespace Q1212120
def allowed : List Nat := [11, 17, 19, 23, 29, 31, 41, 47, 71, 73, 79, 139, 181, 191, 269, 359]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1212120 392 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [23]]
theorem step1 : FM06.SeedNumeric.valid 1212120 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17], [41]]
theorem step8 : FM06.SeedNumeric.valid 1212120 8 9 allowed words8 = true := by decide +kernel
def words72 : List (List Nat) := [[73]]
theorem step72 : FM06.SeedNumeric.valid 1212120 72 5 allowed words72 = true := by decide +kernel
def words360 : List (List Nat) := [[19, 19], [23, 47]]
theorem step360 : FM06.SeedNumeric.valid 1212120 360 7 allowed words360 = true := by decide +kernel
def words2520 : List (List Nat) := [[71, 71], [11, 29, 79]]
theorem step2520 : FM06.SeedNumeric.valid 1212120 2520 13 allowed words2520 = true := by decide +kernel
def words32760 : List (List Nat) := [[181, 181], [11, 19, 31, 359], [139, 191, 269]]
theorem step32760 : FM06.SeedNumeric.valid 1212120 32760 37 allowed words32760 = true := by decide +kernel
end Q1212120
namespace Q1220940
def allowed : List Nat := [11, 13, 23, 29, 47, 103, 109, 167, 179, 359, 367]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1220940 392 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 1220940 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[13], [29]]
theorem step4 : FM06.SeedNumeric.valid 1220940 4 27 allowed words4 = true := by decide +kernel
def words108 : List (List Nat) := [[109], [11, 167]]
theorem step108 : FM06.SeedNumeric.valid 1220940 108 5 allowed words108 = true := by decide +kernel
def words540 : List (List Nat) := [[23, 47]]
theorem step540 : FM06.SeedNumeric.valid 1220940 540 7 allowed words540 = true := by decide +kernel
def words3780 : List (List Nat) := [[103, 367]]
theorem step3780 : FM06.SeedNumeric.valid 1220940 3780 17 allowed words3780 = true := by decide +kernel
def words64260 : List (List Nat) := [[179, 359]]
theorem step64260 : FM06.SeedNumeric.valid 1220940 64260 19 allowed words64260 = true := by decide +kernel
end Q1220940
namespace Q1222650
def allowed : List Nat := [7, 17, 29, 37, 53, 61, 191, 193, 199, 251, 293, 311, 313, 317]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1222650 392 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1222650 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[7], [17]]
theorem step2 : FM06.SeedNumeric.valid 1222650 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[37]]
theorem step18 : FM06.SeedNumeric.valid 1222650 18 25 allowed words18 = true := by decide +kernel
def words450 : List (List Nat) := [[17, 53], [7, 193]]
theorem step450 : FM06.SeedNumeric.valid 1222650 450 11 allowed words450 = true := by decide +kernel
def words4950 : List (List Nat) := [[199, 199], [191, 311], [7, 61, 313]]
theorem step4950 : FM06.SeedNumeric.valid 1222650 4950 13 allowed words4950 = true := by decide +kernel
def words64350 : List (List Nat) := [[7, 29, 317], [7, 251, 293]]
theorem step64350 : FM06.SeedNumeric.valid 1222650 64350 19 allowed words64350 = true := by decide +kernel
end Q1222650
namespace Q1231230
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 151, 211, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1231230 393 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1231230 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1231230 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 1231230 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1231230 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 1231230 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 1231230 2310 13 allowed words2310 = true := by decide +kernel
def words30030 : List (List Nat) := [[37, 43, 151]]
theorem step30030 : FM06.SeedNumeric.valid 1231230 30030 41 allowed words30030 = true := by decide +kernel
end Q1231230
namespace Q1228920
def allowed : List Nat := [13, 17, 23, 31, 59, 73, 83, 167, 191, 241, 389]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1228920 393 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [23]]
theorem step1 : FM06.SeedNumeric.valid 1228920 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17]]
theorem step8 : FM06.SeedNumeric.valid 1228920 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 1228920 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[241]]
theorem step120 : FM06.SeedNumeric.valid 1228920 120 49 allowed words120 = true := by decide +kernel
def words5880 : List (List Nat) := [[13, 23, 59]]
theorem step5880 : FM06.SeedNumeric.valid 1228920 5880 11 allowed words5880 = true := by decide +kernel
def words64680 : List (List Nat) := [[31, 59, 389], [13, 13, 83, 83], [73, 167, 191]]
theorem step64680 : FM06.SeedNumeric.valid 1228920 64680 19 allowed words64680 = true := by decide +kernel
end Q1228920
namespace Q1226610
def allowed : List Nat := [13, 17, 19, 29, 31, 61, 67, 107, 109, 163, 199, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1226610 393 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1226610 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [17]]
theorem step2 : FM06.SeedNumeric.valid 1226610 2 27 allowed words2 = true := by decide +kernel
def words54 : List (List Nat) := [[109], [163]]
theorem step54 : FM06.SeedNumeric.valid 1226610 54 5 allowed words54 = true := by decide +kernel
def words270 : List (List Nat) := [[271]]
theorem step270 : FM06.SeedNumeric.valid 1226610 270 7 allowed words270 = true := by decide +kernel
def words1890 : List (List Nat) := [[31, 61], [19, 199]]
theorem step1890 : FM06.SeedNumeric.valid 1226610 1890 11 allowed words1890 = true := by decide +kernel
def words20790 : List (List Nat) := [[29, 67, 107]]
theorem step20790 : FM06.SeedNumeric.valid 1226610 20790 59 allowed words20790 = true := by decide +kernel
end Q1226610
namespace Q1238160
def allowed : List Nat := [13, 17, 19, 31, 37, 41, 43, 97, 151, 241, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1238160 393 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 1238160 1 16 allowed words1 = true := by decide +kernel
def words16 : List (List Nat) := [[17]]
theorem step16 : FM06.SeedNumeric.valid 1238160 16 3 allowed words16 = true := by decide +kernel
def words48 : List (List Nat) := [[97]]
theorem step48 : FM06.SeedNumeric.valid 1238160 48 5 allowed words48 = true := by decide +kernel
def words240 : List (List Nat) := [[241]]
theorem step240 : FM06.SeedNumeric.valid 1238160 240 7 allowed words240 = true := by decide +kernel
def words1680 : List (List Nat) := [[41, 41], [31, 271]]
theorem step1680 : FM06.SeedNumeric.valid 1238160 1680 11 allowed words1680 = true := by decide +kernel
def words18480 : List (List Nat) := [[37, 43, 151]]
theorem step18480 : FM06.SeedNumeric.valid 1238160 18480 67 allowed words18480 = true := by decide +kernel
end Q1238160
namespace Q1233540
def allowed : List Nat := [13, 17, 19, 37, 83, 97, 167, 181]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1233540 393 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 1233540 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[13], [17]]
theorem step4 : FM06.SeedNumeric.valid 1233540 4 9 allowed words4 = true := by decide +kernel
def words36 : List (List Nat) := [[37]]
theorem step36 : FM06.SeedNumeric.valid 1233540 36 5 allowed words36 = true := by decide +kernel
def words180 : List (List Nat) := [[181], [19, 19]]
theorem step180 : FM06.SeedNumeric.valid 1233540 180 7 allowed words180 = true := by decide +kernel
def words1260 : List (List Nat) := [[13, 97]]
theorem step1260 : FM06.SeedNumeric.valid 1233540 1260 11 allowed words1260 = true := by decide +kernel
def words13860 : List (List Nat) := [[83, 167]]
theorem step13860 : FM06.SeedNumeric.valid 1233540 13860 89 allowed words13860 = true := by decide +kernel
end Q1233540
namespace Q1244880
def allowed : List Nat := [11, 17, 23, 29, 37, 43, 67, 71, 79, 97, 109, 131, 139, 149, 191, 269]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1244880 393 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [23]]
theorem step1 : FM06.SeedNumeric.valid 1244880 1 16 allowed words1 = true := by decide +kernel
def words16 : List (List Nat) := [[17], [97]]
theorem step16 : FM06.SeedNumeric.valid 1244880 16 9 allowed words16 = true := by decide +kernel
def words144 : List (List Nat) := [[17, 17], [37, 109]]
theorem step144 : FM06.SeedNumeric.valid 1244880 144 5 allowed words144 = true := by decide +kernel
def words720 : List (List Nat) := [[11, 131], [43, 67]]
theorem step720 : FM06.SeedNumeric.valid 1244880 720 7 allowed words720 = true := by decide +kernel
def words5040 : List (List Nat) := [[71, 71], [11, 29, 79]]
theorem step5040 : FM06.SeedNumeric.valid 1244880 5040 13 allowed words5040 = true := by decide +kernel
def words65520 : List (List Nat) := [[11, 11, 149, 149], [139, 191, 269]]
theorem step65520 : FM06.SeedNumeric.valid 1244880 65520 19 allowed words65520 = true := by decide +kernel
end Q1244880
namespace Q1231650
def allowed : List Nat := [11, 19, 29, 37, 41, 79, 101, 109, 181, 241]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1231650 393 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1231650 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1231650 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 1231650 18 25 allowed words18 = true := by decide +kernel
def words450 : List (List Nat) := [[11, 41]]
theorem step450 : FM06.SeedNumeric.valid 1231650 450 7 allowed words450 = true := by decide +kernel
def words3150 : List (List Nat) := [[11, 29, 79]]
theorem step3150 : FM06.SeedNumeric.valid 1231650 3150 17 allowed words3150 = true := by decide +kernel
def words53550 : List (List Nat) := [[11, 101, 241], [19, 109, 181]]
theorem step53550 : FM06.SeedNumeric.valid 1231650 53550 23 allowed words53550 = true := by decide +kernel
end Q1231650
namespace Q1242360
def allowed : List Nat := [11, 13, 19, 23, 37, 41, 47, 59, 71, 73, 97, 251]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1242360 393 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [13]]
theorem step1 : FM06.SeedNumeric.valid 1242360 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[41]]
theorem step8 : FM06.SeedNumeric.valid 1242360 8 9 allowed words8 = true := by decide +kernel
def words72 : List (List Nat) := [[73]]
theorem step72 : FM06.SeedNumeric.valid 1242360 72 5 allowed words72 = true := by decide +kernel
def words360 : List (List Nat) := [[19, 19], [23, 47]]
theorem step360 : FM06.SeedNumeric.valid 1242360 360 7 allowed words360 = true := by decide +kernel
def words2520 : List (List Nat) := [[71, 71], [13, 23, 59]]
theorem step2520 : FM06.SeedNumeric.valid 1242360 2520 17 allowed words2520 = true := by decide +kernel
def words42840 : List (List Nat) := [[11, 11, 73, 97], [11, 13, 37, 251]]
theorem step42840 : FM06.SeedNumeric.valid 1242360 42840 29 allowed words42840 = true := by decide +kernel
end Q1242360
namespace Q1236900
def allowed : List Nat := [11, 13, 17, 43, 53, 59, 61, 173, 191, 241]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1236900 393 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 1236900 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 1236900 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 1236900 12 25 allowed words12 = true := by decide +kernel
def words300 : List (List Nat) := [[17, 53]]
theorem step300 : FM06.SeedNumeric.valid 1236900 300 7 allowed words300 = true := by decide +kernel
def words2100 : List (List Nat) := [[11, 191], [61, 241]]
theorem step2100 : FM06.SeedNumeric.valid 1236900 2100 19 allowed words2100 = true := by decide +kernel
def words39900 : List (List Nat) := [[43, 59, 173]]
theorem step39900 : FM06.SeedNumeric.valid 1236900 39900 31 allowed words39900 = true := by decide +kernel
end Q1236900
namespace Q1239810
def allowed : List Nat := [7, 23, 29, 31, 61, 211, 317, 331]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1239810 393 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1239810 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 1239810 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[7]]
theorem step6 : FM06.SeedNumeric.valid 1239810 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 1239810 30 11 allowed words30 = true := by decide +kernel
def words330 : List (List Nat) := [[331]]
theorem step330 : FM06.SeedNumeric.valid 1239810 330 13 allowed words330 = true := by decide +kernel
def words4290 : List (List Nat) := [[61, 211], [7, 29, 317]]
theorem step4290 : FM06.SeedNumeric.valid 1239810 4290 289 allowed words4290 = true := by decide +kernel
end Q1239810
namespace Q1261260
def allowed : List Nat := [17, 19, 23, 29, 37, 67, 73, 83, 97, 167, 181, 191, 229, 293, 379]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1261260 394 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 1261260 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17], [29]]
theorem step4 : FM06.SeedNumeric.valid 1261260 4 9 allowed words4 = true := by decide +kernel
def words36 : List (List Nat) := [[37]]
theorem step36 : FM06.SeedNumeric.valid 1261260 36 5 allowed words36 = true := by decide +kernel
def words180 : List (List Nat) := [[181], [19, 19]]
theorem step180 : FM06.SeedNumeric.valid 1261260 180 49 allowed words180 = true := by decide +kernel
def words8820 : List (List Nat) := [[19, 67, 97]]
theorem step8820 : FM06.SeedNumeric.valid 1261260 8820 11 allowed words8820 = true := by decide +kernel
def words97020 : List (List Nat) := [[73, 167, 191], [83, 293, 379], [23, 23, 181, 229]]
theorem step97020 : FM06.SeedNumeric.valid 1261260 97020 13 allowed words97020 = true := by decide +kernel
end Q1261260
namespace Q1256640
def allowed : List Nat := [13, 19, 23, 29, 31, 71, 89, 97, 109, 137, 167, 193, 257, 269, 313]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1256640 394 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 1256640 1 64 allowed words1 = true := by decide +kernel
def words64 : List (List Nat) := [[257]]
theorem step64 : FM06.SeedNumeric.valid 1256640 64 3 allowed words64 = true := by decide +kernel
def words192 : List (List Nat) := [[193]]
theorem step192 : FM06.SeedNumeric.valid 1256640 192 5 allowed words192 = true := by decide +kernel
def words960 : List (List Nat) := [[31, 31], [23, 167]]
theorem step960 : FM06.SeedNumeric.valid 1256640 960 7 allowed words960 = true := by decide +kernel
def words6720 : List (List Nat) := [[13, 23, 29, 31], [19, 71, 269]]
theorem step6720 : FM06.SeedNumeric.valid 1256640 6720 11 allowed words6720 = true := by decide +kernel
def words73920 : List (List Nat) := [[13, 109, 313], [89, 97, 137]]
theorem step73920 : FM06.SeedNumeric.valid 1256640 73920 17 allowed words73920 = true := by decide +kernel
end Q1256640
namespace Q1268190
def allowed : List Nat := [13, 17, 19, 29, 67, 73, 83, 107, 109, 163, 167, 191, 199, 271, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1268190 394 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1268190 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [17]]
theorem step2 : FM06.SeedNumeric.valid 1268190 2 27 allowed words2 = true := by decide +kernel
def words54 : List (List Nat) := [[109], [163]]
theorem step54 : FM06.SeedNumeric.valid 1268190 54 5 allowed words54 = true := by decide +kernel
def words270 : List (List Nat) := [[271]]
theorem step270 : FM06.SeedNumeric.valid 1268190 270 7 allowed words270 = true := by decide +kernel
def words1890 : List (List Nat) := [[19, 199]]
theorem step1890 : FM06.SeedNumeric.valid 1268190 1890 11 allowed words1890 = true := by decide +kernel
def words20790 : List (List Nat) := [[29, 67, 107], [29, 73, 383], [13, 13, 83, 83], [73, 167, 191]]
theorem step20790 : FM06.SeedNumeric.valid 1268190 20790 61 allowed words20790 = true := by decide +kernel
end Q1268190
namespace Q1253070
def allowed : List Nat := [11, 19, 23, 29, 53, 71, 73, 107, 163, 251, 257, 317, 353, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1253070 394 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1253070 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1253070 2 81 allowed words2 = true := by decide +kernel
def words162 : List (List Nat) := [[163]]
theorem step162 : FM06.SeedNumeric.valid 1253070 162 5 allowed words162 = true := by decide +kernel
def words810 : List (List Nat) := [[23, 317], [71, 251]]
theorem step810 : FM06.SeedNumeric.valid 1253070 810 7 allowed words810 = true := by decide +kernel
def words5670 : List (List Nat) := [[53, 107], [257, 353]]
theorem step5670 : FM06.SeedNumeric.valid 1253070 5670 13 allowed words5670 = true := by decide +kernel
def words73710 : List (List Nat) := [[29, 73, 383], [19, 257, 317]]
theorem step73710 : FM06.SeedNumeric.valid 1253070 73710 17 allowed words73710 = true := by decide +kernel
end Q1253070
namespace Q1255800
def allowed : List Nat := [11, 17, 19, 29, 31, 53, 73, 271, 317, 353, 379, 389]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1255800 394 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [29]]
theorem step1 : FM06.SeedNumeric.valid 1255800 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17]]
theorem step8 : FM06.SeedNumeric.valid 1255800 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 1255800 24 25 allowed words24 = true := by decide +kernel
def words600 : List (List Nat) := [[17, 353], [19, 379]]
theorem step600 : FM06.SeedNumeric.valid 1255800 600 7 allowed words600 = true := by decide +kernel
def words4200 : List (List Nat) := [[31, 271], [53, 317]]
theorem step4200 : FM06.SeedNumeric.valid 1255800 4200 13 allowed words4200 = true := by decide +kernel
def words54600 : List (List Nat) := [[11, 11, 29, 389]]
theorem step54600 : FM06.SeedNumeric.valid 1255800 54600 23 allowed words54600 = true := by decide +kernel
end Q1255800
namespace Q1266720
def allowed : List Nat := [11, 17, 19, 23, 31, 37, 53, 59, 67, 83, 97, 101, 107, 131, 241, 257, 317]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1266720 394 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [23]]
theorem step1 : FM06.SeedNumeric.valid 1266720 1 32 allowed words1 = true := by decide +kernel
def words32 : List (List Nat) := [[257]]
theorem step32 : FM06.SeedNumeric.valid 1266720 32 3 allowed words32 = true := by decide +kernel
def words96 : List (List Nat) := [[97]]
theorem step96 : FM06.SeedNumeric.valid 1266720 96 5 allowed words96 = true := by decide +kernel
def words480 : List (List Nat) := [[31, 31], [11, 131]]
theorem step480 : FM06.SeedNumeric.valid 1266720 480 7 allowed words480 = true := by decide +kernel
def words3360 : List (List Nat) := [[53, 317], [17, 59, 67]]
theorem step3360 : FM06.SeedNumeric.valid 1266720 3360 13 allowed words3360 = true := by decide +kernel
def words43680 : List (List Nat) := [[11, 11, 19, 19], [83, 107, 241], [23, 31, 37, 101]]
theorem step43680 : FM06.SeedNumeric.valid 1266720 43680 29 allowed words43680 = true := by decide +kernel
end Q1266720
namespace Q1269450
def allowed : List Nat := [11, 17, 19, 23, 29, 37, 41, 53, 79, 97, 137, 149, 373]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1269450 394 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1269450 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1269450 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 1269450 18 25 allowed words18 = true := by decide +kernel
def words450 : List (List Nat) := [[11, 41]]
theorem step450 : FM06.SeedNumeric.valid 1269450 450 7 allowed words450 = true := by decide +kernel
def words3150 : List (List Nat) := [[23, 137], [11, 29, 79]]
theorem step3150 : FM06.SeedNumeric.valid 1269450 3150 13 allowed words3150 = true := by decide +kernel
def words40950 : List (List Nat) := [[17, 97, 149], [29, 53, 373]]
theorem step40950 : FM06.SeedNumeric.valid 1269450 40950 31 allowed words40950 = true := by decide +kernel
end Q1269450
namespace Q1291290
def allowed : List Nat := [17, 19, 29, 31, 37, 73, 97, 211, 239, 277, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1291290 395 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1291290 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1291290 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 1291290 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1291290 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 1291290 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 1291290 2310 13 allowed words2310 = true := by decide +kernel
def words30030 : List (List Nat) := [[19, 97, 277], [29, 73, 383]]
theorem step30030 : FM06.SeedNumeric.valid 1291290 30030 43 allowed words30030 = true := by decide +kernel
end Q1291290
namespace Q1272810
def allowed : List Nat := [13, 17, 31, 43, 59, 83, 167, 173, 211]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1272810 395 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1272810 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1272810 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1272810 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1272810 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 1272810 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[83, 167]]
theorem step2310 : FM06.SeedNumeric.valid 1272810 2310 19 allowed words2310 = true := by decide +kernel
def words43890 : List (List Nat) := [[43, 59, 173]]
theorem step43890 : FM06.SeedNumeric.valid 1272810 43890 29 allowed words43890 = true := by decide +kernel
end Q1272810
namespace Q1275120
def allowed : List Nat := [13, 17, 19, 37, 43, 67, 71, 73, 97, 109, 131, 167, 191, 277, 313]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1275120 395 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 1275120 1 16 allowed words1 = true := by decide +kernel
def words16 : List (List Nat) := [[17], [97]]
theorem step16 : FM06.SeedNumeric.valid 1275120 16 9 allowed words16 = true := by decide +kernel
def words144 : List (List Nat) := [[17, 17], [37, 109]]
theorem step144 : FM06.SeedNumeric.valid 1275120 144 5 allowed words144 = true := by decide +kernel
def words720 : List (List Nat) := [[43, 67], [13, 277]]
theorem step720 : FM06.SeedNumeric.valid 1275120 720 7 allowed words720 = true := by decide +kernel
def words5040 : List (List Nat) := [[71, 71], [17, 43, 131]]
theorem step5040 : FM06.SeedNumeric.valid 1275120 5040 11 allowed words5040 = true := by decide +kernel
def words55440 : List (List Nat) := [[13, 109, 313], [73, 167, 191]]
theorem step55440 : FM06.SeedNumeric.valid 1275120 55440 23 allowed words55440 = true := by decide +kernel
end Q1275120
end FM06.Lower.C4
