import LowerSeedArithmetic
namespace FM06.Lower.C4
open Ankeny.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q1051050
def allowed : List Nat := [17, 19, 29, 31, 37, 53, 61, 71, 137, 151, 233, 241, 347]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1051050 384 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1051050 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1051050 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 1051050 6 25 allowed words6 = true := by decide +kernel
def words150 : List (List Nat) := [[151], [17, 53]]
theorem step150 : FM06.SeedNumeric.valid 1051050 150 49 allowed words150 = true := by decide +kernel
def words7350 : List (List Nat) := [[61, 241], [29, 37, 137]]
theorem step7350 : FM06.SeedNumeric.valid 1051050 7350 11 allowed words7350 = true := by decide +kernel
def words80850 : List (List Nat) := [[233, 347], [19, 29, 31, 71]]
theorem step80850 : FM06.SeedNumeric.valid 1051050 80850 13 allowed words80850 = true := by decide +kernel
end Q1051050
namespace Q1060290
def allowed : List Nat := [13, 23, 29, 53, 71, 73, 107, 163, 211, 251, 317, 347, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1060290 384 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1060290 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [23]]
theorem step2 : FM06.SeedNumeric.valid 1060290 2 81 allowed words2 = true := by decide +kernel
def words162 : List (List Nat) := [[163]]
theorem step162 : FM06.SeedNumeric.valid 1060290 162 5 allowed words162 = true := by decide +kernel
def words810 : List (List Nat) := [[23, 317], [71, 251]]
theorem step810 : FM06.SeedNumeric.valid 1060290 810 7 allowed words810 = true := by decide +kernel
def words5670 : List (List Nat) := [[53, 107]]
theorem step5670 : FM06.SeedNumeric.valid 1060290 5670 11 allowed words5670 = true := by decide +kernel
def words62370 : List (List Nat) := [[29, 73, 383], [23, 211, 347]]
theorem step62370 : FM06.SeedNumeric.valid 1060290 62370 17 allowed words62370 = true := by decide +kernel
end Q1060290
namespace Q1053360
def allowed : List Nat := [13, 17, 23, 37, 43, 67, 71, 73, 97, 109, 131, 167, 191, 277, 313]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1053360 384 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [23]]
theorem step1 : FM06.SeedNumeric.valid 1053360 1 16 allowed words1 = true := by decide +kernel
def words16 : List (List Nat) := [[17], [97]]
theorem step16 : FM06.SeedNumeric.valid 1053360 16 9 allowed words16 = true := by decide +kernel
def words144 : List (List Nat) := [[17, 17], [37, 109]]
theorem step144 : FM06.SeedNumeric.valid 1053360 144 5 allowed words144 = true := by decide +kernel
def words720 : List (List Nat) := [[43, 67], [13, 277]]
theorem step720 : FM06.SeedNumeric.valid 1053360 720 7 allowed words720 = true := by decide +kernel
def words5040 : List (List Nat) := [[71, 71], [17, 43, 131]]
theorem step5040 : FM06.SeedNumeric.valid 1053360 5040 11 allowed words5040 = true := by decide +kernel
def words55440 : List (List Nat) := [[13, 109, 313], [73, 167, 191]]
theorem step55440 : FM06.SeedNumeric.valid 1053360 55440 19 allowed words55440 = true := by decide +kernel
end Q1053360
namespace Q1056510
def allowed : List Nat := [11, 17, 29, 31, 61, 73, 97, 109, 149, 157, 163, 271, 313, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1056510 384 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1056510 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1056510 2 27 allowed words2 = true := by decide +kernel
def words54 : List (List Nat) := [[109], [163]]
theorem step54 : FM06.SeedNumeric.valid 1056510 54 5 allowed words54 = true := by decide +kernel
def words270 : List (List Nat) := [[271]]
theorem step270 : FM06.SeedNumeric.valid 1056510 270 7 allowed words270 = true := by decide +kernel
def words1890 : List (List Nat) := [[31, 61]]
theorem step1890 : FM06.SeedNumeric.valid 1056510 1890 13 allowed words1890 = true := by decide +kernel
def words24570 : List (List Nat) := [[157, 313], [17, 97, 149], [29, 73, 383]]
theorem step24570 : FM06.SeedNumeric.valid 1056510 24570 43 allowed words24570 = true := by decide +kernel
end Q1056510
namespace Q1059240
def allowed : List Nat := [11, 17, 23, 29, 41, 53, 67, 73, 163, 241, 317]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1059240 384 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [23]]
theorem step1 : FM06.SeedNumeric.valid 1059240 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17]]
theorem step8 : FM06.SeedNumeric.valid 1059240 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 1059240 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[11, 11], [241]]
theorem step120 : FM06.SeedNumeric.valid 1059240 120 7 allowed words120 = true := by decide +kernel
def words840 : List (List Nat) := [[29, 29], [41, 41], [53, 317]]
theorem step840 : FM06.SeedNumeric.valid 1059240 840 13 allowed words840 = true := by decide +kernel
def words10920 : List (List Nat) := [[67, 163]]
theorem step10920 : FM06.SeedNumeric.valid 1059240 10920 97 allowed words10920 = true := by decide +kernel
end Q1059240
namespace Q1056720
def allowed : List Nat := [11, 13, 19, 29, 41, 47, 97, 113, 239, 241, 311]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1056720 384 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [13]]
theorem step1 : FM06.SeedNumeric.valid 1056720 1 16 allowed words1 = true := by decide +kernel
def words16 : List (List Nat) := [[113]]
theorem step16 : FM06.SeedNumeric.valid 1056720 16 3 allowed words16 = true := by decide +kernel
def words48 : List (List Nat) := [[97]]
theorem step48 : FM06.SeedNumeric.valid 1056720 48 5 allowed words48 = true := by decide +kernel
def words240 : List (List Nat) := [[241]]
theorem step240 : FM06.SeedNumeric.valid 1056720 240 7 allowed words240 = true := by decide +kernel
def words1680 : List (List Nat) := [[41, 41], [11, 13, 47]]
theorem step1680 : FM06.SeedNumeric.valid 1056720 1680 17 allowed words1680 = true := by decide +kernel
def words28560 : List (List Nat) := [[13, 13, 13, 13], [239, 239], [19, 29, 311]]
theorem step28560 : FM06.SeedNumeric.valid 1056720 28560 37 allowed words28560 = true := by decide +kernel
end Q1056720
namespace Q1053150
def allowed : List Nat := [11, 13, 19, 41, 101, 109, 151, 181, 191, 241]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1053150 384 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1053150 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1053150 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1053150 6 25 allowed words6 = true := by decide +kernel
def words150 : List (List Nat) := [[151], [11, 41]]
theorem step150 : FM06.SeedNumeric.valid 1053150 150 7 allowed words150 = true := by decide +kernel
def words1050 : List (List Nat) := [[11, 191]]
theorem step1050 : FM06.SeedNumeric.valid 1053150 1050 17 allowed words1050 = true := by decide +kernel
def words17850 : List (List Nat) := [[11, 101, 241], [19, 109, 181]]
theorem step17850 : FM06.SeedNumeric.valid 1053150 17850 59 allowed words17850 = true := by decide +kernel
end Q1053150
namespace Q1059630
def allowed : List Nat := [7, 17, 31, 43, 47, 61, 149, 151, 181, 331, 349, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1059630 384 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1059630 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1059630 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[7]]
theorem step6 : FM06.SeedNumeric.valid 1059630 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 1059630 30 11 allowed words30 = true := by decide +kernel
def words330 : List (List Nat) := [[331]]
theorem step330 : FM06.SeedNumeric.valid 1059630 330 169 allowed words330 = true := by decide +kernel
def words55770 : List (List Nat) := [[17, 47, 349], [43, 149, 383], [151, 151, 181]]
theorem step55770 : FM06.SeedNumeric.valid 1059630 55770 19 allowed words55770 = true := by decide +kernel
end Q1059630
namespace Q1062600
def allowed : List Nat := [13, 17, 19, 31, 37, 73, 113, 263, 271, 277]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1062600 385 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 1062600 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17]]
theorem step8 : FM06.SeedNumeric.valid 1062600 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 1062600 24 25 allowed words24 = true := by decide +kernel
def words600 : List (List Nat) := [[13, 277]]
theorem step600 : FM06.SeedNumeric.valid 1062600 600 7 allowed words600 = true := by decide +kernel
def words4200 : List (List Nat) := [[31, 271]]
theorem step4200 : FM06.SeedNumeric.valid 1062600 4200 11 allowed words4200 = true := by decide +kernel
def words46200 : List (List Nat) := [[17, 31, 263], [13, 17, 37, 113]]
theorem step46200 : FM06.SeedNumeric.valid 1062600 46200 23 allowed words46200 = true := by decide +kernel
end Q1062600
namespace Q1071840
def allowed : List Nat := [13, 17, 19, 37, 53, 59, 67, 97, 109, 113, 257, 313, 317]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1071840 385 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 1071840 1 32 allowed words1 = true := by decide +kernel
def words32 : List (List Nat) := [[257]]
theorem step32 : FM06.SeedNumeric.valid 1071840 32 3 allowed words32 = true := by decide +kernel
def words96 : List (List Nat) := [[97]]
theorem step96 : FM06.SeedNumeric.valid 1071840 96 5 allowed words96 = true := by decide +kernel
def words480 : List (List Nat) := [[13, 37]]
theorem step480 : FM06.SeedNumeric.valid 1071840 480 7 allowed words480 = true := by decide +kernel
def words3360 : List (List Nat) := [[53, 317], [17, 59, 67]]
theorem step3360 : FM06.SeedNumeric.valid 1071840 3360 11 allowed words3360 = true := by decide +kernel
def words36960 : List (List Nat) := [[13, 109, 313], [13, 17, 37, 113]]
theorem step36960 : FM06.SeedNumeric.valid 1071840 36960 29 allowed words36960 = true := by decide +kernel
end Q1071840
namespace Q1074150
def allowed : List Nat := [13, 17, 19, 23, 29, 37, 47, 53, 67, 83, 107, 109, 137, 151]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1074150 385 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1074150 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [17]]
theorem step2 : FM06.SeedNumeric.valid 1074150 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 1074150 18 25 allowed words18 = true := by decide +kernel
def words450 : List (List Nat) := [[17, 53]]
theorem step450 : FM06.SeedNumeric.valid 1074150 450 7 allowed words450 = true := by decide +kernel
def words3150 : List (List Nat) := [[23, 137], [17, 17, 109]]
theorem step3150 : FM06.SeedNumeric.valid 1074150 3150 11 allowed words3150 = true := by decide +kernel
def words34650 : List (List Nat) := [[29, 67, 107], [47, 83, 151]]
theorem step34650 : FM06.SeedNumeric.valid 1074150 34650 31 allowed words34650 = true := by decide +kernel
end Q1074150
namespace Q1067430
def allowed : List Nat := [11, 19, 31, 37, 41, 43, 47, 53, 61, 67, 71, 127, 157, 163, 211, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1067430 385 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1067430 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1067430 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 1067430 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1067430 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [41, 41], [31, 61]]
theorem step210 : FM06.SeedNumeric.valid 1067430 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem step2730 : FM06.SeedNumeric.valid 1067430 2730 17 allowed words2730 = true := by decide +kernel
def words46410 : List (List Nat) := [[37, 53, 71], [47, 157, 239]]
theorem step46410 : FM06.SeedNumeric.valid 1067430 46410 23 allowed words46410 = true := by decide +kernel
end Q1067430
namespace Q1078350
def allowed : List Nat := [11, 17, 19, 31, 37, 41, 73, 151, 191, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1078350 385 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1078350 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1078350 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 1078350 6 25 allowed words6 = true := by decide +kernel
def words150 : List (List Nat) := [[151], [11, 41]]
theorem step150 : FM06.SeedNumeric.valid 1078350 150 7 allowed words150 = true := by decide +kernel
def words1050 : List (List Nat) := [[11, 191], [31, 271]]
theorem step1050 : FM06.SeedNumeric.valid 1078350 1050 13 allowed words1050 = true := by decide +kernel
def words13650 : List (List Nat) := [[11, 17, 73]]
theorem step13650 : FM06.SeedNumeric.valid 1078350 13650 79 allowed words13650 = true := by decide +kernel
end Q1078350
namespace Q1074570
def allowed : List Nat := [11, 13, 31, 41, 61, 67, 151, 251, 331, 373]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1074570 385 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1074570 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1074570 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1074570 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 1074570 30 49 allowed words30 = true := by decide +kernel
def words1470 : List (List Nat) := [[41, 251]]
theorem step1470 : FM06.SeedNumeric.valid 1074570 1470 17 allowed words1470 = true := by decide +kernel
def words24990 : List (List Nat) := [[67, 373], [151, 331]]
theorem step24990 : FM06.SeedNumeric.valid 1074570 24990 43 allowed words24990 = true := by decide +kernel
end Q1074570
namespace Q1072260
def allowed : List Nat := [11, 13, 17, 19, 73, 97, 131, 181, 227, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1072260 385 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 1072260 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[13], [17]]
theorem step4 : FM06.SeedNumeric.valid 1072260 4 9 allowed words4 = true := by decide +kernel
def words36 : List (List Nat) := [[73]]
theorem step36 : FM06.SeedNumeric.valid 1072260 36 5 allowed words36 = true := by decide +kernel
def words180 : List (List Nat) := [[181], [19, 19]]
theorem step180 : FM06.SeedNumeric.valid 1072260 180 7 allowed words180 = true := by decide +kernel
def words1260 : List (List Nat) := [[13, 97]]
theorem step1260 : FM06.SeedNumeric.valid 1072260 1260 23 allowed words1260 = true := by decide +kernel
def words28980 : List (List Nat) := [[227, 383], [11, 131, 181]]
theorem step28980 : FM06.SeedNumeric.valid 1072260 28980 37 allowed words28980 = true := by decide +kernel
end Q1072260
namespace Q1063920
def allowed : List Nat := [7, 17, 19, 37, 43, 97, 103, 139, 151, 241]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1063920 385 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[7], [19]]
theorem step1 : FM06.SeedNumeric.valid 1063920 1 16 allowed words1 = true := by decide +kernel
def words16 : List (List Nat) := [[17]]
theorem step16 : FM06.SeedNumeric.valid 1063920 16 3 allowed words16 = true := by decide +kernel
def words48 : List (List Nat) := [[7, 7], [97]]
theorem step48 : FM06.SeedNumeric.valid 1063920 48 5 allowed words48 = true := by decide +kernel
def words240 : List (List Nat) := [[241], [7, 103]]
theorem step240 : FM06.SeedNumeric.valid 1063920 240 11 allowed words240 = true := by decide +kernel
def words2640 : List (List Nat) := [[19, 139]]
theorem step2640 : FM06.SeedNumeric.valid 1063920 2640 13 allowed words2640 = true := by decide +kernel
def words34320 : List (List Nat) := [[37, 43, 151]]
theorem step34320 : FM06.SeedNumeric.valid 1063920 34320 31 allowed words34320 = true := by decide +kernel
end Q1063920
namespace Q1065900
def allowed : List Nat := [7, 13, 23, 29, 37, 41, 43, 53, 59, 73, 191, 229]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1065900 385 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[7]]
theorem step1 : FM06.SeedNumeric.valid 1065900 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 1065900 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 1065900 12 25 allowed words12 = true := by decide +kernel
def words300 : List (List Nat) := [[7, 43], [37, 73]]
theorem step300 : FM06.SeedNumeric.valid 1065900 300 11 allowed words300 = true := by decide +kernel
def words3300 : List (List Nat) := [[7, 23, 41]]
theorem step3300 : FM06.SeedNumeric.valid 1065900 3300 17 allowed words3300 = true := by decide +kernel
def words56100 : List (List Nat) := [[29, 53, 73], [59, 191, 229]]
theorem step56100 : FM06.SeedNumeric.valid 1065900 56100 19 allowed words56100 = true := by decide +kernel
end Q1065900
namespace Q1081080
def allowed : List Nat := [17, 19, 23, 29, 41, 43, 47, 71, 89, 103, 157, 269, 271, 367]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1081080 386 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19], [23]]
theorem step1 : FM06.SeedNumeric.valid 1081080 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17], [41]]
theorem step8 : FM06.SeedNumeric.valid 1081080 8 27 allowed words8 = true := by decide +kernel
def words216 : List (List Nat) := [[17, 89]]
theorem step216 : FM06.SeedNumeric.valid 1081080 216 5 allowed words216 = true := by decide +kernel
def words1080 : List (List Nat) := [[23, 47]]
theorem step1080 : FM06.SeedNumeric.valid 1081080 1080 7 allowed words1080 = true := by decide +kernel
def words7560 : List (List Nat) := [[103, 367], [19, 71, 269]]
theorem step7560 : FM06.SeedNumeric.valid 1081080 7560 11 allowed words7560 = true := by decide +kernel
def words83160 : List (List Nat) := [[29, 29, 41, 41], [43, 157, 271]]
theorem step83160 : FM06.SeedNumeric.valid 1081080 83160 13 allowed words83160 = true := by decide +kernel
end Q1081080
namespace Q1099560
def allowed : List Nat := [13, 19, 23, 41, 47, 59, 73, 83, 167, 191, 241, 347, 349]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1099560 386 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 1099560 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[41]]
theorem step8 : FM06.SeedNumeric.valid 1099560 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 1099560 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[241]]
theorem step120 : FM06.SeedNumeric.valid 1099560 120 49 allowed words120 = true := by decide +kernel
def words5880 : List (List Nat) := [[13, 23, 59]]
theorem step5880 : FM06.SeedNumeric.valid 1099560 5880 11 allowed words5880 = true := by decide +kernel
def words64680 : List (List Nat) := [[13, 13, 83, 83], [73, 167, 191], [47, 347, 349]]
theorem step64680 : FM06.SeedNumeric.valid 1099560 64680 17 allowed words64680 = true := by decide +kernel
end Q1099560
namespace Q1097250
def allowed : List Nat := [13, 17, 23, 37, 43, 53, 59, 89, 109, 113, 157, 353, 379]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1097250 386 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1097250 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1097250 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1097250 6 125 allowed words6 = true := by decide +kernel
def words750 : List (List Nat) := [[17, 353], [43, 157]]
theorem step750 : FM06.SeedNumeric.valid 1097250 750 7 allowed words750 = true := by decide +kernel
def words5250 : List (List Nat) := [[59, 89], [17, 17, 109]]
theorem step5250 : FM06.SeedNumeric.valid 1097250 5250 11 allowed words5250 = true := by decide +kernel
def words57750 : List (List Nat) := [[23, 53, 379], [13, 17, 37, 113]]
theorem step57750 : FM06.SeedNumeric.valid 1097250 57750 19 allowed words57750 = true := by decide +kernel
end Q1097250
namespace Q1092630
def allowed : List Nat := [13, 17, 31, 37, 131, 137, 173, 211, 353]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1092630 386 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1092630 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1092630 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1092630 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1092630 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 1092630 210 121 allowed words210 = true := by decide +kernel
def words25410 : List (List Nat) := [[37, 131, 173], [31, 137, 353]]
theorem step25410 : FM06.SeedNumeric.valid 1092630 25410 43 allowed words25410 = true := by decide +kernel
end Q1092630
namespace Q1085700
def allowed : List Nat := [13, 17, 19, 31, 53, 263, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1085700 386 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 1085700 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 1085700 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 1085700 12 25 allowed words12 = true := by decide +kernel
def words300 : List (List Nat) := [[17, 53]]
theorem step300 : FM06.SeedNumeric.valid 1085700 300 7 allowed words300 = true := by decide +kernel
def words2100 : List (List Nat) := [[31, 271]]
theorem step2100 : FM06.SeedNumeric.valid 1085700 2100 11 allowed words2100 = true := by decide +kernel
def words23100 : List (List Nat) := [[17, 31, 263]]
theorem step23100 : FM06.SeedNumeric.valid 1085700 23100 47 allowed words23100 = true := by decide +kernel
end Q1085700
namespace Q1090320
def allowed : List Nat := [13, 17, 19, 31, 37, 41, 43, 97, 151, 241, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1090320 386 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 1090320 1 16 allowed words1 = true := by decide +kernel
def words16 : List (List Nat) := [[17]]
theorem step16 : FM06.SeedNumeric.valid 1090320 16 3 allowed words16 = true := by decide +kernel
def words48 : List (List Nat) := [[97]]
theorem step48 : FM06.SeedNumeric.valid 1090320 48 5 allowed words48 = true := by decide +kernel
def words240 : List (List Nat) := [[241]]
theorem step240 : FM06.SeedNumeric.valid 1090320 240 7 allowed words240 = true := by decide +kernel
def words1680 : List (List Nat) := [[41, 41], [31, 271]]
theorem step1680 : FM06.SeedNumeric.valid 1090320 1680 11 allowed words1680 = true := by decide +kernel
def words18480 : List (List Nat) := [[37, 43, 151]]
theorem step18480 : FM06.SeedNumeric.valid 1090320 18480 59 allowed words18480 = true := by decide +kernel
end Q1090320
namespace Q1083390
def allowed : List Nat := [13, 17, 31, 41, 61, 103, 139, 157, 173, 233, 251, 347, 349]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1083390 386 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1083390 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1083390 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1083390 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 1083390 30 49 allowed words30 = true := by decide +kernel
def words1470 : List (List Nat) := [[17, 173], [41, 251]]
theorem step1470 : FM06.SeedNumeric.valid 1083390 1470 11 allowed words1470 = true := by decide +kernel
def words16170 : List (List Nat) := [[103, 157], [139, 349], [233, 347]]
theorem step16170 : FM06.SeedNumeric.valid 1083390 16170 67 allowed words16170 = true := by decide +kernel
end Q1083390
namespace Q1094940
def allowed : List Nat := [13, 17, 19, 31, 37, 83, 97, 167, 181, 263]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1094940 386 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 1094940 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[13], [17]]
theorem step4 : FM06.SeedNumeric.valid 1094940 4 9 allowed words4 = true := by decide +kernel
def words36 : List (List Nat) := [[37]]
theorem step36 : FM06.SeedNumeric.valid 1094940 36 5 allowed words36 = true := by decide +kernel
def words180 : List (List Nat) := [[181], [19, 19]]
theorem step180 : FM06.SeedNumeric.valid 1094940 180 7 allowed words180 = true := by decide +kernel
def words1260 : List (List Nat) := [[13, 97]]
theorem step1260 : FM06.SeedNumeric.valid 1094940 1260 11 allowed words1260 = true := by decide +kernel
def words13860 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem step13860 : FM06.SeedNumeric.valid 1094940 13860 79 allowed words13860 = true := by decide +kernel
end Q1094940
namespace Q1088010
def allowed : List Nat := [13, 17, 19, 29, 31, 37, 97, 181, 239, 263, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1088010 386 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1088010 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [17]]
theorem step2 : FM06.SeedNumeric.valid 1088010 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 1088010 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 1088010 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[13, 97]]
theorem step630 : FM06.SeedNumeric.valid 1088010 630 11 allowed words630 = true := by decide +kernel
def words6930 : List (List Nat) := [[29, 239], [17, 31, 263]]
theorem step6930 : FM06.SeedNumeric.valid 1088010 6930 157 allowed words6930 = true := by decide +kernel
end Q1088010
namespace Q1089270
def allowed : List Nat := [11, 29, 37, 53, 101, 131, 139, 181, 271, 349, 373]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1089270 386 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1089270 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1089270 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[37]]
theorem step18 : FM06.SeedNumeric.valid 1089270 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 1089270 90 49 allowed words90 = true := by decide +kernel
def words4410 : List (List Nat) := [[101, 131], [139, 349]]
theorem step4410 : FM06.SeedNumeric.valid 1089270 4410 13 allowed words4410 = true := by decide +kernel
def words57330 : List (List Nat) := [[29, 53, 373]]
theorem step57330 : FM06.SeedNumeric.valid 1089270 57330 19 allowed words57330 = true := by decide +kernel
end Q1089270
namespace Q1100190
def allowed : List Nat := [11, 19, 29, 37, 41, 61, 67, 109, 191, 211, 277]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1100190 386 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1100190 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1100190 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 1100190 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[61]]
theorem step30 : FM06.SeedNumeric.valid 1100190 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [41, 41], [11, 191]]
theorem step210 : FM06.SeedNumeric.valid 1100190 210 169 allowed words210 = true := by decide +kernel
def words35490 : List (List Nat) := [[29, 29, 211], [67, 109, 277]]
theorem step35490 : FM06.SeedNumeric.valid 1100190 35490 31 allowed words35490 = true := by decide +kernel
end Q1100190
end FM06.Lower.C4
