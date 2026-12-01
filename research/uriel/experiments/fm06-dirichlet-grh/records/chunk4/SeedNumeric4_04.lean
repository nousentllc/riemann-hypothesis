import LowerSeedArithmetic
namespace FM06.Lower.C4
open Ankeny.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q1288980
def allowed : List Nat := [13, 17, 19, 23, 29, 47, 67, 83, 89, 107, 109, 199]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1288980 395 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 1288980 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[13], [17]]
theorem step4 : FM06.SeedNumeric.valid 1288980 4 27 allowed words4 = true := by decide +kernel
def words108 : List (List Nat) := [[109], [17, 89]]
theorem step108 : FM06.SeedNumeric.valid 1288980 108 5 allowed words108 = true := by decide +kernel
def words540 : List (List Nat) := [[23, 47]]
theorem step540 : FM06.SeedNumeric.valid 1288980 540 7 allowed words540 = true := by decide +kernel
def words3780 : List (List Nat) := [[19, 199]]
theorem step3780 : FM06.SeedNumeric.valid 1288980 3780 11 allowed words3780 = true := by decide +kernel
def words41580 : List (List Nat) := [[29, 67, 107], [13, 13, 83, 83]]
theorem step41580 : FM06.SeedNumeric.valid 1288980 41580 31 allowed words41580 = true := by decide +kernel
end Q1288980
namespace Q1282050
def allowed : List Nat := [13, 17, 19, 23, 29, 31, 53, 67, 73, 107, 109, 137, 263]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1282050 395 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1282050 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [17]]
theorem step2 : FM06.SeedNumeric.valid 1282050 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [73]]
theorem step18 : FM06.SeedNumeric.valid 1282050 18 25 allowed words18 = true := by decide +kernel
def words450 : List (List Nat) := [[17, 53]]
theorem step450 : FM06.SeedNumeric.valid 1282050 450 7 allowed words450 = true := by decide +kernel
def words3150 : List (List Nat) := [[23, 137], [17, 17, 109]]
theorem step3150 : FM06.SeedNumeric.valid 1282050 3150 11 allowed words3150 = true := by decide +kernel
def words34650 : List (List Nat) := [[17, 31, 263], [29, 67, 107]]
theorem step34650 : FM06.SeedNumeric.valid 1282050 34650 37 allowed words34650 = true := by decide +kernel
end Q1282050
namespace Q1277430
def allowed : List Nat := [13, 17, 31, 41, 61, 103, 139, 157, 173, 233, 251, 347, 349]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1277430 395 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1277430 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1277430 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1277430 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 1277430 30 49 allowed words30 = true := by decide +kernel
def words1470 : List (List Nat) := [[17, 173], [41, 251]]
theorem step1470 : FM06.SeedNumeric.valid 1277430 1470 11 allowed words1470 = true := by decide +kernel
def words16170 : List (List Nat) := [[103, 157], [139, 349], [233, 347]]
theorem step16170 : FM06.SeedNumeric.valid 1277430 16170 79 allowed words16170 = true := by decide +kernel
end Q1277430
namespace Q1283100
def allowed : List Nat := [11, 17, 31, 37, 41, 53, 59, 79, 97, 149, 191, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1283100 395 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 1283100 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 1283100 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 1283100 12 25 allowed words12 = true := by decide +kernel
def words300 : List (List Nat) := [[17, 53]]
theorem step300 : FM06.SeedNumeric.valid 1283100 300 7 allowed words300 = true := by decide +kernel
def words2100 : List (List Nat) := [[11, 191], [31, 271]]
theorem step2100 : FM06.SeedNumeric.valid 1283100 2100 13 allowed words2100 = true := by decide +kernel
def words27300 : List (List Nat) := [[41, 59, 79], [17, 97, 149]]
theorem step27300 : FM06.SeedNumeric.valid 1283100 27300 47 allowed words27300 = true := by decide +kernel
end Q1283100
namespace Q1288770
def allowed : List Nat := [11, 13, 23, 31, 37, 127, 193, 211]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1288770 395 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1288770 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1288770 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1288770 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1288770 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 1288770 210 17 allowed words210 = true := by decide +kernel
def words3570 : List (List Nat) := [[37, 193], [11, 23, 127]]
theorem step3570 : FM06.SeedNumeric.valid 1288770 3570 361 allowed words3570 = true := by decide +kernel
end Q1288770
namespace Q1284780
def allowed : List Nat := [11, 13, 17, 53, 61, 173, 199]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1284780 395 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 1284780 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 1284780 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 1284780 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 1284780 60 49 allowed words60 = true := by decide +kernel
def words2940 : List (List Nat) := [[17, 173]]
theorem step2940 : FM06.SeedNumeric.valid 1284780 2940 19 allowed words2940 = true := by decide +kernel
def words55860 : List (List Nat) := [[11, 13, 53, 199]]
theorem step55860 : FM06.SeedNumeric.valid 1284780 55860 23 allowed words55860 = true := by decide +kernel
end Q1284780
namespace Q1282710
def allowed : List Nat := [7, 17, 19, 31, 47, 53, 61, 269, 331, 349]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1282710 395 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1282710 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1282710 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[7]]
theorem step6 : FM06.SeedNumeric.valid 1282710 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 1282710 30 11 allowed words30 = true := by decide +kernel
def words330 : List (List Nat) := [[331]]
theorem step330 : FM06.SeedNumeric.valid 1282710 330 169 allowed words330 = true := by decide +kernel
def words55770 : List (List Nat) := [[17, 47, 349], [7, 19, 53, 269]]
theorem step55770 : FM06.SeedNumeric.valid 1282710 55770 23 allowed words55770 = true := by decide +kernel
end Q1282710
namespace Q1295910
def allowed : List Nat := [13, 19, 23, 37, 97, 131, 173, 181, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1295910 396 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1295910 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [23]]
theorem step2 : FM06.SeedNumeric.valid 1295910 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 1295910 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 1295910 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[13, 97]]
theorem step630 : FM06.SeedNumeric.valid 1295910 630 121 allowed words630 = true := by decide +kernel
def words76230 : List (List Nat) := [[37, 131, 173]]
theorem step76230 : FM06.SeedNumeric.valid 1295910 76230 17 allowed words76230 = true := by decide +kernel
end Q1295910
namespace Q1302840
def allowed : List Nat := [13, 17, 19, 23, 31, 41, 59, 71, 73, 263, 277]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1302840 396 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 1302840 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17], [41]]
theorem step8 : FM06.SeedNumeric.valid 1302840 8 9 allowed words8 = true := by decide +kernel
def words72 : List (List Nat) := [[73]]
theorem step72 : FM06.SeedNumeric.valid 1302840 72 5 allowed words72 = true := by decide +kernel
def words360 : List (List Nat) := [[19, 19], [13, 277]]
theorem step360 : FM06.SeedNumeric.valid 1302840 360 7 allowed words360 = true := by decide +kernel
def words2520 : List (List Nat) := [[71, 71], [13, 23, 59]]
theorem step2520 : FM06.SeedNumeric.valid 1302840 2520 11 allowed words2520 = true := by decide +kernel
def words27720 : List (List Nat) := [[17, 31, 263]]
theorem step27720 : FM06.SeedNumeric.valid 1302840 27720 47 allowed words27720 = true := by decide +kernel
end Q1302840
namespace Q1312080
def allowed : List Nat := [13, 17, 19, 31, 37, 41, 43, 97, 109, 151, 241, 271, 313]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1312080 396 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 1312080 1 16 allowed words1 = true := by decide +kernel
def words16 : List (List Nat) := [[17]]
theorem step16 : FM06.SeedNumeric.valid 1312080 16 3 allowed words16 = true := by decide +kernel
def words48 : List (List Nat) := [[97]]
theorem step48 : FM06.SeedNumeric.valid 1312080 48 5 allowed words48 = true := by decide +kernel
def words240 : List (List Nat) := [[241]]
theorem step240 : FM06.SeedNumeric.valid 1312080 240 7 allowed words240 = true := by decide +kernel
def words1680 : List (List Nat) := [[41, 41], [31, 271]]
theorem step1680 : FM06.SeedNumeric.valid 1312080 1680 11 allowed words1680 = true := by decide +kernel
def words18480 : List (List Nat) := [[37, 43, 151], [13, 109, 313]]
theorem step18480 : FM06.SeedNumeric.valid 1312080 18480 71 allowed words18480 = true := by decide +kernel
end Q1312080
namespace Q1299480
def allowed : List Nat := [11, 19, 23, 41, 59, 61, 67, 73, 97, 101, 193, 239, 241]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1299480 396 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [23]]
theorem step1 : FM06.SeedNumeric.valid 1299480 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[41]]
theorem step8 : FM06.SeedNumeric.valid 1299480 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 1299480 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[11, 11], [241]]
theorem step120 : FM06.SeedNumeric.valid 1299480 120 49 allowed words120 = true := by decide +kernel
def words5880 : List (List Nat) := [[19, 67, 97]]
theorem step5880 : FM06.SeedNumeric.valid 1299480 5880 13 allowed words5880 = true := by decide +kernel
def words76440 : List (List Nat) := [[19, 101, 239], [23, 59, 61, 193]]
theorem step76440 : FM06.SeedNumeric.valid 1299480 76440 17 allowed words76440 = true := by decide +kernel
end Q1299480
namespace Q1296750
def allowed : List Nat := [11, 17, 31, 37, 59, 89, 109, 157, 179, 353]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1296750 396 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1296750 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1296750 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[31], [37]]
theorem step6 : FM06.SeedNumeric.valid 1296750 6 125 allowed words6 = true := by decide +kernel
def words750 : List (List Nat) := [[11, 11, 31], [17, 353]]
theorem step750 : FM06.SeedNumeric.valid 1296750 750 7 allowed words750 = true := by decide +kernel
def words5250 : List (List Nat) := [[59, 89], [17, 17, 109]]
theorem step5250 : FM06.SeedNumeric.valid 1296750 5250 13 allowed words5250 = true := by decide +kernel
def words68250 : List (List Nat) := [[17, 157, 179]]
theorem step68250 : FM06.SeedNumeric.valid 1296750 68250 19 allowed words68250 = true := by decide +kernel
end Q1296750
namespace Q1313130
def allowed : List Nat := [11, 19, 29, 31, 41, 43, 61, 67, 109, 163, 211, 277]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1313130 396 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1313130 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1313130 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [43]]
theorem step6 : FM06.SeedNumeric.valid 1313130 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1313130 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [41, 41], [31, 61]]
theorem step210 : FM06.SeedNumeric.valid 1313130 210 169 allowed words210 = true := by decide +kernel
def words35490 : List (List Nat) := [[29, 29, 211], [67, 109, 277], [11, 29, 43, 163]]
theorem step35490 : FM06.SeedNumeric.valid 1313130 35490 37 allowed words35490 = true := by decide +kernel
end Q1313130
namespace Q1302210
def allowed : List Nat := [11, 29, 31, 61, 73, 109, 157, 163, 271, 313, 353, 367, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1302210 396 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1302210 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1302210 2 27 allowed words2 = true := by decide +kernel
def words54 : List (List Nat) := [[109], [163]]
theorem step54 : FM06.SeedNumeric.valid 1302210 54 5 allowed words54 = true := by decide +kernel
def words270 : List (List Nat) := [[271]]
theorem step270 : FM06.SeedNumeric.valid 1302210 270 7 allowed words270 = true := by decide +kernel
def words1890 : List (List Nat) := [[31, 61]]
theorem step1890 : FM06.SeedNumeric.valid 1302210 1890 13 allowed words1890 = true := by decide +kernel
def words24570 : List (List Nat) := [[157, 313], [29, 73, 383], [11, 353, 367]]
theorem step24570 : FM06.SeedNumeric.valid 1302210 24570 53 allowed words24570 = true := by decide +kernel
end Q1302210
namespace Q1313760
def allowed : List Nat := [11, 13, 19, 29, 37, 47, 97, 239, 257, 311]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1313760 396 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [13]]
theorem step1 : FM06.SeedNumeric.valid 1313760 1 32 allowed words1 = true := by decide +kernel
def words32 : List (List Nat) := [[257]]
theorem step32 : FM06.SeedNumeric.valid 1313760 32 3 allowed words32 = true := by decide +kernel
def words96 : List (List Nat) := [[97]]
theorem step96 : FM06.SeedNumeric.valid 1313760 96 5 allowed words96 = true := by decide +kernel
def words480 : List (List Nat) := [[13, 37]]
theorem step480 : FM06.SeedNumeric.valid 1313760 480 7 allowed words480 = true := by decide +kernel
def words3360 : List (List Nat) := [[11, 13, 47]]
theorem step3360 : FM06.SeedNumeric.valid 1313760 3360 17 allowed words3360 = true := by decide +kernel
def words57120 : List (List Nat) := [[239, 239], [19, 29, 311]]
theorem step57120 : FM06.SeedNumeric.valid 1313760 57120 23 allowed words57120 = true := by decide +kernel
end Q1313760
namespace Q1312740
def allowed : List Nat := [7, 23, 29, 31, 37, 47, 53, 71, 73, 109, 251]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1312740 396 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[7]]
theorem step1 : FM06.SeedNumeric.valid 1312740 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 1312740 4 27 allowed words4 = true := by decide +kernel
def words108 : List (List Nat) := [[109], [7, 31]]
theorem step108 : FM06.SeedNumeric.valid 1312740 108 5 allowed words108 = true := by decide +kernel
def words540 : List (List Nat) := [[23, 47], [37, 73]]
theorem step540 : FM06.SeedNumeric.valid 1312740 540 11 allowed words540 = true := by decide +kernel
def words5940 : List (List Nat) := [[109, 109], [71, 251]]
theorem step5940 : FM06.SeedNumeric.valid 1312740 5940 13 allowed words5940 = true := by decide +kernel
def words77220 : List (List Nat) := [[31, 47, 53]]
theorem step77220 : FM06.SeedNumeric.valid 1312740 77220 17 allowed words77220 = true := by decide +kernel
end Q1312740
namespace Q1304160
def allowed : List Nat := [7, 17, 23, 29, 31, 59, 73, 97, 113, 127, 137, 179, 193, 263, 359]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1304160 396 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[7], [29]]
theorem step1 : FM06.SeedNumeric.valid 1304160 1 32 allowed words1 = true := by decide +kernel
def words32 : List (List Nat) := [[7, 23]]
theorem step32 : FM06.SeedNumeric.valid 1304160 32 3 allowed words32 = true := by decide +kernel
def words96 : List (List Nat) := [[97]]
theorem step96 : FM06.SeedNumeric.valid 1304160 96 5 allowed words96 = true := by decide +kernel
def words480 : List (List Nat) := [[31, 31], [17, 113]]
theorem step480 : FM06.SeedNumeric.valid 1304160 480 11 allowed words480 = true := by decide +kernel
def words5280 : List (List Nat) := [[59, 179], [7, 31, 73]]
theorem step5280 : FM06.SeedNumeric.valid 1304160 5280 13 allowed words5280 = true := by decide +kernel
def words68640 : List (List Nat) := [[7, 17, 193, 263], [127, 137, 359]]
theorem step68640 : FM06.SeedNumeric.valid 1304160 68640 19 allowed words68640 = true := by decide +kernel
end Q1304160
namespace Q1321320
def allowed : List Nat := [17, 19, 23, 29, 31, 43, 59, 73, 157, 241, 271, 389]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1321320 397 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19], [23]]
theorem step1 : FM06.SeedNumeric.valid 1321320 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17]]
theorem step8 : FM06.SeedNumeric.valid 1321320 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 1321320 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[241]]
theorem step120 : FM06.SeedNumeric.valid 1321320 120 7 allowed words120 = true := by decide +kernel
def words840 : List (List Nat) := [[29, 29], [31, 271]]
theorem step840 : FM06.SeedNumeric.valid 1321320 840 121 allowed words840 = true := by decide +kernel
def words101640 : List (List Nat) := [[31, 59, 389], [43, 157, 271]]
theorem step101640 : FM06.SeedNumeric.valid 1321320 101640 13 allowed words101640 = true := by decide +kernel
end Q1321320
namespace Q1335180
def allowed : List Nat := [13, 19, 29, 61, 83, 97, 167]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1335180 397 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 1335180 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 1335180 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 1335180 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 1335180 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[29, 29], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 1335180 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167]]
theorem step4620 : FM06.SeedNumeric.valid 1335180 4620 289 allowed words4620 = true := by decide +kernel
end Q1335180
namespace Q1316700
def allowed : List Nat := [13, 17, 23, 31, 37, 53, 109, 263]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1316700 397 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[23]]
theorem step1 : FM06.SeedNumeric.valid 1316700 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[13], [17]]
theorem step4 : FM06.SeedNumeric.valid 1316700 4 9 allowed words4 = true := by decide +kernel
def words36 : List (List Nat) := [[37]]
theorem step36 : FM06.SeedNumeric.valid 1316700 36 25 allowed words36 = true := by decide +kernel
def words900 : List (List Nat) := [[17, 53]]
theorem step900 : FM06.SeedNumeric.valid 1316700 900 7 allowed words900 = true := by decide +kernel
def words6300 : List (List Nat) := [[17, 17, 109]]
theorem step6300 : FM06.SeedNumeric.valid 1316700 6300 11 allowed words6300 = true := by decide +kernel
def words69300 : List (List Nat) := [[17, 31, 263]]
theorem step69300 : FM06.SeedNumeric.valid 1316700 69300 19 allowed words69300 = true := by decide +kernel
end Q1316700
namespace Q1328250
def allowed : List Nat := [13, 17, 19, 29, 31, 37, 59, 71, 79, 89, 109, 113]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1328250 397 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1328250 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1328250 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1328250 6 125 allowed words6 = true := by decide +kernel
def words750 : List (List Nat) := [[19, 79]]
theorem step750 : FM06.SeedNumeric.valid 1328250 750 7 allowed words750 = true := by decide +kernel
def words5250 : List (List Nat) := [[59, 89], [17, 17, 109]]
theorem step5250 : FM06.SeedNumeric.valid 1328250 5250 11 allowed words5250 = true := by decide +kernel
def words57750 : List (List Nat) := [[13, 17, 37, 113], [19, 29, 31, 71]]
theorem step57750 : FM06.SeedNumeric.valid 1328250 57750 23 allowed words57750 = true := by decide +kernel
end Q1328250
namespace Q1325940
def allowed : List Nat := [13, 17, 19, 23, 31, 59, 61, 73, 173, 389]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1325940 397 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 1325940 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 1325940 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 1325940 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 1325940 60 49 allowed words60 = true := by decide +kernel
def words2940 : List (List Nat) := [[17, 173], [13, 23, 59]]
theorem step2940 : FM06.SeedNumeric.valid 1325940 2940 11 allowed words2940 = true := by decide +kernel
def words32340 : List (List Nat) := [[31, 59, 389], [13, 17, 19, 23, 73]]
theorem step32340 : FM06.SeedNumeric.valid 1325940 32340 41 allowed words32340 = true := by decide +kernel
end Q1325940
namespace Q1318590
def allowed : List Nat := [11, 19, 37, 101, 131, 139, 181, 239, 271, 349]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1318590 397 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1318590 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1318590 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 1318590 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 1318590 90 49 allowed words90 = true := by decide +kernel
def words4410 : List (List Nat) := [[101, 131], [139, 349]]
theorem step4410 : FM06.SeedNumeric.valid 1318590 4410 13 allowed words4410 = true := by decide +kernel
def words57330 : List (List Nat) := [[19, 101, 239]]
theorem step57330 : FM06.SeedNumeric.valid 1318590 57330 23 allowed words57330 = true := by decide +kernel
end Q1318590
namespace Q1328040
def allowed : List Nat := [11, 13, 19, 23, 29, 41, 47, 59, 71, 73, 311]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1328040 397 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [13]]
theorem step1 : FM06.SeedNumeric.valid 1328040 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[41]]
theorem step8 : FM06.SeedNumeric.valid 1328040 8 9 allowed words8 = true := by decide +kernel
def words72 : List (List Nat) := [[73]]
theorem step72 : FM06.SeedNumeric.valid 1328040 72 5 allowed words72 = true := by decide +kernel
def words360 : List (List Nat) := [[19, 19], [23, 47]]
theorem step360 : FM06.SeedNumeric.valid 1328040 360 7 allowed words360 = true := by decide +kernel
def words2520 : List (List Nat) := [[71, 71], [13, 23, 59]]
theorem step2520 : FM06.SeedNumeric.valid 1328040 2520 17 allowed words2520 = true := by decide +kernel
def words42840 : List (List Nat) := [[19, 29, 311]]
theorem step42840 : FM06.SeedNumeric.valid 1328040 42840 31 allowed words42840 = true := by decide +kernel
end Q1328040
namespace Q1351350
def allowed : List Nat := [17, 19, 23, 29, 37, 43, 47, 59, 67, 73, 103, 107, 109, 157, 163, 271, 367]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1351350 398 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1351350 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17], [23]]
theorem step2 : FM06.SeedNumeric.valid 1351350 2 27 allowed words2 = true := by decide +kernel
def words54 : List (List Nat) := [[109], [163]]
theorem step54 : FM06.SeedNumeric.valid 1351350 54 25 allowed words54 = true := by decide +kernel
def words1350 : List (List Nat) := [[37, 73], [43, 157]]
theorem step1350 : FM06.SeedNumeric.valid 1351350 1350 7 allowed words1350 = true := by decide +kernel
def words9450 : List (List Nat) := [[103, 367], [23, 47, 271]]
theorem step9450 : FM06.SeedNumeric.valid 1351350 9450 11 allowed words9450 = true := by decide +kernel
def words103950 : List (List Nat) := [[29, 67, 107], [19, 47, 59, 73]]
theorem step103950 : FM06.SeedNumeric.valid 1351350 103950 13 allowed words103950 = true := by decide +kernel
end Q1351350
namespace Q1360590
def allowed : List Nat := [13, 17, 29, 43, 59, 61, 173, 211, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1360590 398 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1360590 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1360590 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1360590 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[61]]
theorem step30 : FM06.SeedNumeric.valid 1360590 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 1360590 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 1360590 2310 19 allowed words2310 = true := by decide +kernel
def words43890 : List (List Nat) := [[43, 59, 173]]
theorem step43890 : FM06.SeedNumeric.valid 1360590 43890 31 allowed words43890 = true := by decide +kernel
end Q1360590
namespace Q1339800
def allowed : List Nat := [13, 17, 19, 31, 73, 263, 271, 277]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1339800 398 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 1339800 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17]]
theorem step8 : FM06.SeedNumeric.valid 1339800 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 1339800 24 25 allowed words24 = true := by decide +kernel
def words600 : List (List Nat) := [[13, 277]]
theorem step600 : FM06.SeedNumeric.valid 1339800 600 7 allowed words600 = true := by decide +kernel
def words4200 : List (List Nat) := [[31, 271]]
theorem step4200 : FM06.SeedNumeric.valid 1339800 4200 11 allowed words4200 = true := by decide +kernel
def words46200 : List (List Nat) := [[17, 31, 263]]
theorem step46200 : FM06.SeedNumeric.valid 1339800 46200 29 allowed words46200 = true := by decide +kernel
end Q1339800
namespace Q1346730
def allowed : List Nat := [13, 17, 31, 37, 59, 131, 173, 211, 389]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1346730 398 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1346730 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1346730 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1346730 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1346730 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 1346730 210 121 allowed words210 = true := by decide +kernel
def words25410 : List (List Nat) := [[31, 59, 389], [37, 131, 173]]
theorem step25410 : FM06.SeedNumeric.valid 1346730 25410 53 allowed words25410 = true := by decide +kernel
end Q1346730
end FM06.Lower.C4
