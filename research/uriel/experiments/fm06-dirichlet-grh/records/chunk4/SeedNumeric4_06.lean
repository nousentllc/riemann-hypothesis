import LowerSeedArithmetic
namespace FM06.Lower.C4
open Ankeny.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q1441440
def allowed : List Nat := [17, 19, 23, 37, 43, 59, 67, 71, 73, 97, 109, 149, 167, 191, 257, 269, 347, 353, 379]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1441440 402 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[17], [19], [23]]
theorem step1 : FM06.SeedNumeric.valid 1441440 1 32 allowed words1 = true := by decide +kernel
def words32 : List (List Nat) := [[97], [257]]
theorem step32 : FM06.SeedNumeric.valid 1441440 32 9 allowed words32 = true := by decide +kernel
def words288 : List (List Nat) := [[17, 17], [37, 109]]
theorem step288 : FM06.SeedNumeric.valid 1441440 288 5 allowed words288 = true := by decide +kernel
def words1440 : List (List Nat) := [[43, 67], [19, 379]]
theorem step1440 : FM06.SeedNumeric.valid 1441440 1440 7 allowed words1440 = true := by decide +kernel
def words10080 : List (List Nat) := [[257, 353], [19, 71, 269]]
theorem step10080 : FM06.SeedNumeric.valid 1441440 10080 11 allowed words10080 = true := by decide +kernel
def words110880 : List (List Nat) := [[73, 167, 191], [17, 23, 59, 149], [17, 43, 73, 347]]
theorem step110880 : FM06.SeedNumeric.valid 1441440 110880 13 allowed words110880 = true := by decide +kernel
end Q1441440
namespace Q1452990
def allowed : List Nat := [13, 19, 23, 29, 31, 97, 173, 211, 227, 239, 277]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1452990 402 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1452990 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 1452990 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1452990 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1452990 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 1452990 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 1452990 2310 17 allowed words2310 = true := by decide +kernel
def words39270 : List (List Nat) := [[173, 227], [19, 97, 277]]
theorem step39270 : FM06.SeedNumeric.valid 1452990 39270 37 allowed words39270 = true := by decide +kernel
end Q1452990
namespace Q1448370
def allowed : List Nat := [13, 17, 37, 97, 131, 139, 173, 181, 241, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1448370 402 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1448370 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [17]]
theorem step2 : FM06.SeedNumeric.valid 1448370 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[37]]
theorem step18 : FM06.SeedNumeric.valid 1448370 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 1448370 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[13, 97]]
theorem step630 : FM06.SeedNumeric.valid 1448370 630 121 allowed words630 = true := by decide +kernel
def words76230 : List (List Nat) := [[37, 131, 173], [17, 17, 139, 241]]
theorem step76230 : FM06.SeedNumeric.valid 1448370 76230 19 allowed words76230 = true := by decide +kernel
end Q1448370
namespace Q1438710
def allowed : List Nat := [11, 19, 37, 41, 43, 53, 61, 67, 71, 97, 127, 163, 191, 211, 277]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1438710 402 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1438710 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1438710 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 1438710 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[61]]
theorem step30 : FM06.SeedNumeric.valid 1438710 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [41, 41], [11, 191]]
theorem step210 : FM06.SeedNumeric.valid 1438710 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem step2730 : FM06.SeedNumeric.valid 1438710 2730 17 allowed words2730 = true := by decide +kernel
def words46410 : List (List Nat) := [[37, 53, 71], [19, 97, 277]]
theorem step46410 : FM06.SeedNumeric.valid 1438710 46410 31 allowed words46410 = true := by decide +kernel
end Q1438710
namespace Q1452360
def allowed : List Nat := [11, 17, 23, 41, 73, 137, 241, 283, 313]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1452360 402 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [23]]
theorem step1 : FM06.SeedNumeric.valid 1452360 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17]]
theorem step8 : FM06.SeedNumeric.valid 1452360 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 1452360 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[11, 11], [241]]
theorem step120 : FM06.SeedNumeric.valid 1452360 120 49 allowed words120 = true := by decide +kernel
def words5880 : List (List Nat) := [[11, 17, 283]]
theorem step5880 : FM06.SeedNumeric.valid 1452360 5880 13 allowed words5880 = true := by decide +kernel
def words76440 : List (List Nat) := [[17, 17, 23, 23], [41, 137, 313]]
theorem step76440 : FM06.SeedNumeric.valid 1452360 76440 19 allowed words76440 = true := by decide +kernel
end Q1452360
namespace Q1444170
def allowed : List Nat := [11, 19, 31, 37, 41, 43, 61, 127, 211]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1444170 402 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1444170 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1444170 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 1444170 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1444170 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [41, 41], [31, 61]]
theorem step210 : FM06.SeedNumeric.valid 1444170 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127]]
theorem step2730 : FM06.SeedNumeric.valid 1444170 2730 529 allowed words2730 = true := by decide +kernel
end Q1444170
namespace Q1455090
def allowed : List Nat := [11, 19, 29, 31, 37, 43, 61, 163, 211]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1455090 402 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1455090 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1455090 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 1455090 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1455090 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [31, 61]]
theorem step210 : FM06.SeedNumeric.valid 1455090 210 169 allowed words210 = true := by decide +kernel
def words35490 : List (List Nat) := [[29, 29, 211], [11, 29, 43, 163]]
theorem step35490 : FM06.SeedNumeric.valid 1455090 35490 41 allowed words35490 = true := by decide +kernel
end Q1455090
namespace Q1458600
def allowed : List Nat := [7, 19, 23, 41, 43, 67, 73, 239, 307, 337, 359, 379]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1458600 402 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[7], [19]]
theorem step1 : FM06.SeedNumeric.valid 1458600 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[41]]
theorem step8 : FM06.SeedNumeric.valid 1458600 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[7, 7], [73]]
theorem step24 : FM06.SeedNumeric.valid 1458600 24 25 allowed words24 = true := by decide +kernel
def words600 : List (List Nat) := [[7, 7, 7, 7], [19, 379]]
theorem step600 : FM06.SeedNumeric.valid 1458600 600 11 allowed words600 = true := by decide +kernel
def words6600 : List (List Nat) := [[7, 23, 41], [43, 307]]
theorem step6600 : FM06.SeedNumeric.valid 1458600 6600 13 allowed words6600 = true := by decide +kernel
def words85800 : List (List Nat) := [[239, 359], [19, 67, 337]]
theorem step85800 : FM06.SeedNumeric.valid 1458600 85800 17 allowed words85800 = true := by decide +kernel
end Q1458600
namespace Q1471470
def allowed : List Nat := [17, 19, 31, 37, 41, 43, 53, 61, 149, 251]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1471470 403 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1471470 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1471470 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 1471470 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 1471470 30 343 allowed words30 = true := by decide +kernel
def words10290 : List (List Nat) := [[41, 251]]
theorem step10290 : FM06.SeedNumeric.valid 1471470 10290 11 allowed words10290 = true := by decide +kernel
def words113190 : List (List Nat) := [[43, 53, 149]]
theorem step113190 : FM06.SeedNumeric.valid 1471470 113190 13 allowed words113190 = true := by decide +kernel
end Q1471470
namespace Q1487640
def allowed : List Nat := [13, 17, 19, 31, 59, 67, 73, 83, 97, 241, 389]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1487640 403 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 1487640 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17]]
theorem step8 : FM06.SeedNumeric.valid 1487640 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 1487640 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[241]]
theorem step120 : FM06.SeedNumeric.valid 1487640 120 49 allowed words120 = true := by decide +kernel
def words5880 : List (List Nat) := [[19, 67, 97]]
theorem step5880 : FM06.SeedNumeric.valid 1487640 5880 11 allowed words5880 = true := by decide +kernel
def words64680 : List (List Nat) := [[31, 59, 389], [13, 13, 83, 83]]
theorem step64680 : FM06.SeedNumeric.valid 1487640 64680 23 allowed words64680 = true := by decide +kernel
end Q1487640
namespace Q1473780
def allowed : List Nat := [13, 17, 19, 31, 43, 59, 61, 97, 157, 271, 389]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1473780 403 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 1473780 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 1473780 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 1473780 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 1473780 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[13, 97]]
theorem step420 : FM06.SeedNumeric.valid 1473780 420 121 allowed words420 = true := by decide +kernel
def words50820 : List (List Nat) := [[31, 59, 389], [43, 157, 271]]
theorem step50820 : FM06.SeedNumeric.valid 1473780 50820 29 allowed words50820 = true := by decide +kernel
end Q1473780
namespace Q1469160
def allowed : List Nat := [13, 17, 19, 23, 31, 41, 43, 47, 59, 71, 73, 157, 263, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1469160 403 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 1469160 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17], [41]]
theorem step8 : FM06.SeedNumeric.valid 1469160 8 9 allowed words8 = true := by decide +kernel
def words72 : List (List Nat) := [[73]]
theorem step72 : FM06.SeedNumeric.valid 1469160 72 5 allowed words72 = true := by decide +kernel
def words360 : List (List Nat) := [[19, 19], [23, 47]]
theorem step360 : FM06.SeedNumeric.valid 1469160 360 7 allowed words360 = true := by decide +kernel
def words2520 : List (List Nat) := [[71, 71], [13, 23, 59]]
theorem step2520 : FM06.SeedNumeric.valid 1469160 2520 11 allowed words2520 = true := by decide +kernel
def words27720 : List (List Nat) := [[17, 31, 263], [43, 157, 271]]
theorem step27720 : FM06.SeedNumeric.valid 1469160 27720 53 allowed words27720 = true := by decide +kernel
end Q1469160
namespace Q1485120
def allowed : List Nat := [11, 19, 23, 31, 37, 43, 47, 71, 79, 83, 167, 193, 211, 233, 257, 269, 337]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1485120 403 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [23]]
theorem step1 : FM06.SeedNumeric.valid 1485120 1 64 allowed words1 = true := by decide +kernel
def words64 : List (List Nat) := [[257]]
theorem step64 : FM06.SeedNumeric.valid 1485120 64 3 allowed words64 = true := by decide +kernel
def words192 : List (List Nat) := [[193]]
theorem step192 : FM06.SeedNumeric.valid 1485120 192 5 allowed words192 = true := by decide +kernel
def words960 : List (List Nat) := [[31, 31], [23, 167]]
theorem step960 : FM06.SeedNumeric.valid 1485120 960 7 allowed words960 = true := by decide +kernel
def words6720 : List (List Nat) := [[19, 71, 269], [23, 79, 233], [11, 19, 43, 83]]
theorem step6720 : FM06.SeedNumeric.valid 1485120 6720 13 allowed words6720 = true := by decide +kernel
def words87360 : List (List Nat) := [[43, 211, 337], [37, 37, 47, 167]]
theorem step87360 : FM06.SeedNumeric.valid 1485120 87360 17 allowed words87360 = true := by decide +kernel
end Q1485120
namespace Q1477980
def allowed : List Nat := [11, 13, 19, 29, 37, 41, 73, 109, 149, 167, 179, 199, 359]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1477980 403 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 1477980 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[13], [29]]
theorem step4 : FM06.SeedNumeric.valid 1477980 4 27 allowed words4 = true := by decide +kernel
def words108 : List (List Nat) := [[109], [11, 167]]
theorem step108 : FM06.SeedNumeric.valid 1477980 108 5 allowed words108 = true := by decide +kernel
def words540 : List (List Nat) := [[37, 73], [29, 149]]
theorem step540 : FM06.SeedNumeric.valid 1477980 540 7 allowed words540 = true := by decide +kernel
def words3780 : List (List Nat) := [[19, 199]]
theorem step3780 : FM06.SeedNumeric.valid 1477980 3780 17 allowed words3780 = true := by decide +kernel
def words64260 : List (List Nat) := [[179, 359], [29, 29, 41, 41]]
theorem step64260 : FM06.SeedNumeric.valid 1477980 64260 23 allowed words64260 = true := by decide +kernel
end Q1477980
namespace Q1468320
def allowed : List Nat := [11, 13, 37, 47, 97, 193, 229, 257]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1468320 403 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [13]]
theorem step1 : FM06.SeedNumeric.valid 1468320 1 32 allowed words1 = true := by decide +kernel
def words32 : List (List Nat) := [[257]]
theorem step32 : FM06.SeedNumeric.valid 1468320 32 3 allowed words32 = true := by decide +kernel
def words96 : List (List Nat) := [[97]]
theorem step96 : FM06.SeedNumeric.valid 1468320 96 5 allowed words96 = true := by decide +kernel
def words480 : List (List Nat) := [[13, 37]]
theorem step480 : FM06.SeedNumeric.valid 1468320 480 7 allowed words480 = true := by decide +kernel
def words3360 : List (List Nat) := [[11, 13, 47]]
theorem step3360 : FM06.SeedNumeric.valid 1468320 3360 19 allowed words3360 = true := by decide +kernel
def words63840 : List (List Nat) := [[13, 193, 229]]
theorem step63840 : FM06.SeedNumeric.valid 1468320 63840 23 allowed words63840 = true := by decide +kernel
end Q1468320
namespace Q1501500
def allowed : List Nat := [17, 19, 23, 37, 53, 79, 109, 379]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1501500 404 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 1501500 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 1501500 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 1501500 12 125 allowed words12 = true := by decide +kernel
def words1500 : List (List Nat) := [[19, 79]]
theorem step1500 : FM06.SeedNumeric.valid 1501500 1500 7 allowed words1500 = true := by decide +kernel
def words10500 : List (List Nat) := [[17, 17, 109]]
theorem step10500 : FM06.SeedNumeric.valid 1501500 10500 11 allowed words10500 = true := by decide +kernel
def words115500 : List (List Nat) := [[23, 53, 379]]
theorem step115500 : FM06.SeedNumeric.valid 1501500 115500 13 allowed words115500 = true := by decide +kernel
end Q1501500
namespace Q1492260
def allowed : List Nat := [13, 23, 29, 41, 61, 83, 97, 167, 179, 229, 251]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1492260 404 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[23]]
theorem step1 : FM06.SeedNumeric.valid 1492260 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 1492260 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 1492260 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 1492260 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[29, 29], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 1492260 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167]]
theorem step4620 : FM06.SeedNumeric.valid 1492260 4620 17 allowed words4620 = true := by decide +kernel
def words78540 : List (List Nat) := [[29, 29, 41, 41], [179, 229, 251]]
theorem step78540 : FM06.SeedNumeric.valid 1492260 78540 19 allowed words78540 = true := by decide +kernel
end Q1492260
namespace Q1503810
def allowed : List Nat := [13, 17, 19, 23, 37, 43, 53, 59, 101, 131, 139, 149, 181, 271, 349]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1503810 404 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1503810 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [17]]
theorem step2 : FM06.SeedNumeric.valid 1503810 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 1503810 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 1503810 90 49 allowed words90 = true := by decide +kernel
def words4410 : List (List Nat) := [[101, 131], [13, 23, 59]]
theorem step4410 : FM06.SeedNumeric.valid 1503810 4410 11 allowed words4410 = true := by decide +kernel
def words48510 : List (List Nat) := [[139, 349], [43, 53, 149]]
theorem step48510 : FM06.SeedNumeric.valid 1503810 48510 31 allowed words48510 = true := by decide +kernel
end Q1503810
namespace Q1489950
def allowed : List Nat := [13, 17, 19, 23, 31, 37, 53, 109, 137, 263]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1489950 404 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1489950 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [17]]
theorem step2 : FM06.SeedNumeric.valid 1489950 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 1489950 18 25 allowed words18 = true := by decide +kernel
def words450 : List (List Nat) := [[17, 53]]
theorem step450 : FM06.SeedNumeric.valid 1489950 450 7 allowed words450 = true := by decide +kernel
def words3150 : List (List Nat) := [[23, 137], [17, 17, 109]]
theorem step3150 : FM06.SeedNumeric.valid 1489950 3150 11 allowed words3150 = true := by decide +kernel
def words34650 : List (List Nat) := [[17, 31, 263]]
theorem step34650 : FM06.SeedNumeric.valid 1489950 34650 43 allowed words34650 = true := by decide +kernel
end Q1489950
namespace Q1504230
def allowed : List Nat := [11, 31, 37, 41, 43, 47, 61, 67, 127, 131, 157, 163, 211, 239, 281, 293, 311]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1504230 404 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1504230 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1504230 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[37]]
theorem step6 : FM06.SeedNumeric.valid 1504230 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1504230 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [41, 41], [31, 61]]
theorem step210 : FM06.SeedNumeric.valid 1504230 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem step2730 : FM06.SeedNumeric.valid 1504230 2730 19 allowed words2730 = true := by decide +kernel
def words51870 : List (List Nat) := [[31, 131, 281], [47, 157, 239], [37, 293, 311]]
theorem step51870 : FM06.SeedNumeric.valid 1504230 51870 29 allowed words51870 = true := by decide +kernel
end Q1504230
namespace Q1506960
def allowed : List Nat := [11, 17, 19, 29, 37, 43, 67, 71, 79, 97, 101, 109, 131, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1506960 404 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [29]]
theorem step1 : FM06.SeedNumeric.valid 1506960 1 16 allowed words1 = true := by decide +kernel
def words16 : List (List Nat) := [[17], [97]]
theorem step16 : FM06.SeedNumeric.valid 1506960 16 9 allowed words16 = true := by decide +kernel
def words144 : List (List Nat) := [[17, 17], [37, 109]]
theorem step144 : FM06.SeedNumeric.valid 1506960 144 5 allowed words144 = true := by decide +kernel
def words720 : List (List Nat) := [[11, 131], [43, 67]]
theorem step720 : FM06.SeedNumeric.valid 1506960 720 7 allowed words720 = true := by decide +kernel
def words5040 : List (List Nat) := [[71, 71], [11, 29, 79]]
theorem step5040 : FM06.SeedNumeric.valid 1506960 5040 13 allowed words5040 = true := by decide +kernel
def words65520 : List (List Nat) := [[19, 101, 239]]
theorem step65520 : FM06.SeedNumeric.valid 1506960 65520 23 allowed words65520 = true := by decide +kernel
end Q1506960
namespace Q1531530
def allowed : List Nat := [19, 23, 29, 31, 37, 61, 73, 107, 127, 137, 179, 181, 239, 271, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1531530 405 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1531530 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 1531530 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 1531530 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 1531530 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[31, 61], [23, 137]]
theorem step630 : FM06.SeedNumeric.valid 1531530 630 11 allowed words630 = true := by decide +kernel
def words6930 : List (List Nat) := [[29, 239]]
theorem step6930 : FM06.SeedNumeric.valid 1531530 6930 13 allowed words6930 = true := by decide +kernel
def words90090 : List (List Nat) := [[29, 73, 383], [107, 127, 179]]
theorem step90090 : FM06.SeedNumeric.valid 1531530 90090 17 allowed words90090 = true := by decide +kernel
end Q1531530
namespace Q1536150
def allowed : List Nat := [13, 17, 53, 61, 79, 151, 191, 233, 241, 347, 359, 389]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1536150 405 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1536150 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1536150 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1536150 6 25 allowed words6 = true := by decide +kernel
def words150 : List (List Nat) := [[151], [17, 53]]
theorem step150 : FM06.SeedNumeric.valid 1536150 150 49 allowed words150 = true := by decide +kernel
def words7350 : List (List Nat) := [[61, 241], [359, 389]]
theorem step7350 : FM06.SeedNumeric.valid 1536150 7350 11 allowed words7350 = true := by decide +kernel
def words80850 : List (List Nat) := [[233, 347], [79, 191, 359]]
theorem step80850 : FM06.SeedNumeric.valid 1536150 80850 19 allowed words80850 = true := by decide +kernel
end Q1536150
namespace Q1540770
def allowed : List Nat := [13, 17, 31, 61, 67, 83, 167, 211]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1540770 405 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1540770 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1540770 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1540770 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1540770 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 1540770 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[83, 167]]
theorem step2310 : FM06.SeedNumeric.valid 1540770 2310 23 allowed words2310 = true := by decide +kernel
def words53130 : List (List Nat) := [[13, 61, 67]]
theorem step53130 : FM06.SeedNumeric.valid 1540770 53130 29 allowed words53130 = true := by decide +kernel
end Q1540770
namespace Q1538460
def allowed : List Nat := [13, 17, 19, 23, 29, 47, 67, 89, 107, 109, 199]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1538460 405 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 1538460 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[13], [17]]
theorem step4 : FM06.SeedNumeric.valid 1538460 4 27 allowed words4 = true := by decide +kernel
def words108 : List (List Nat) := [[109], [17, 89]]
theorem step108 : FM06.SeedNumeric.valid 1538460 108 5 allowed words108 = true := by decide +kernel
def words540 : List (List Nat) := [[23, 47]]
theorem step540 : FM06.SeedNumeric.valid 1538460 540 7 allowed words540 = true := by decide +kernel
def words3780 : List (List Nat) := [[19, 199]]
theorem step3780 : FM06.SeedNumeric.valid 1538460 3780 11 allowed words3780 = true := by decide +kernel
def words41580 : List (List Nat) := [[29, 67, 107]]
theorem step41580 : FM06.SeedNumeric.valid 1538460 41580 37 allowed words41580 = true := by decide +kernel
end Q1538460
namespace Q1515360
def allowed : List Nat := [13, 17, 19, 37, 53, 59, 67, 97, 109, 257, 313, 317]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1515360 405 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 1515360 1 32 allowed words1 = true := by decide +kernel
def words32 : List (List Nat) := [[257]]
theorem step32 : FM06.SeedNumeric.valid 1515360 32 3 allowed words32 = true := by decide +kernel
def words96 : List (List Nat) := [[97]]
theorem step96 : FM06.SeedNumeric.valid 1515360 96 5 allowed words96 = true := by decide +kernel
def words480 : List (List Nat) := [[13, 37]]
theorem step480 : FM06.SeedNumeric.valid 1515360 480 7 allowed words480 = true := by decide +kernel
def words3360 : List (List Nat) := [[53, 317], [17, 59, 67]]
theorem step3360 : FM06.SeedNumeric.valid 1515360 3360 11 allowed words3360 = true := by decide +kernel
def words36960 : List (List Nat) := [[13, 109, 313]]
theorem step36960 : FM06.SeedNumeric.valid 1515360 36960 41 allowed words36960 = true := by decide +kernel
end Q1515360
namespace Q1519980
def allowed : List Nat := [13, 17, 19, 23, 31, 59, 61, 157, 173, 281, 389]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1519980 405 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 1519980 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 1519980 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 1519980 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 1519980 60 49 allowed words60 = true := by decide +kernel
def words2940 : List (List Nat) := [[17, 173], [13, 23, 59]]
theorem step2940 : FM06.SeedNumeric.valid 1519980 2940 11 allowed words2940 = true := by decide +kernel
def words32340 : List (List Nat) := [[31, 59, 389], [157, 173, 281]]
theorem step32340 : FM06.SeedNumeric.valid 1519980 32340 47 allowed words32340 = true := by decide +kernel
end Q1519980
namespace Q1523340
def allowed : List Nat := [11, 17, 19, 23, 29, 47, 89, 109, 157, 199, 313, 353, 367]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1523340 405 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 1523340 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17], [29]]
theorem step4 : FM06.SeedNumeric.valid 1523340 4 27 allowed words4 = true := by decide +kernel
def words108 : List (List Nat) := [[109], [17, 89]]
theorem step108 : FM06.SeedNumeric.valid 1523340 108 5 allowed words108 = true := by decide +kernel
def words540 : List (List Nat) := [[23, 47]]
theorem step540 : FM06.SeedNumeric.valid 1523340 540 7 allowed words540 = true := by decide +kernel
def words3780 : List (List Nat) := [[19, 199]]
theorem step3780 : FM06.SeedNumeric.valid 1523340 3780 13 allowed words3780 = true := by decide +kernel
def words49140 : List (List Nat) := [[157, 313], [11, 353, 367]]
theorem step49140 : FM06.SeedNumeric.valid 1523340 49140 31 allowed words49140 = true := by decide +kernel
end Q1523340
end FM06.Lower.C4
