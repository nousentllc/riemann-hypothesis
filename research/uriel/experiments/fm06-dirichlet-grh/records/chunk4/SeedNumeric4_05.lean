import LowerSeedArithmetic
namespace FM06.Lower.C4
open Ankeny.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q1362900
def allowed : List Nat := [13, 17, 19, 31, 53, 263, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1362900 398 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 1362900 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 1362900 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 1362900 12 25 allowed words12 = true := by decide +kernel
def words300 : List (List Nat) := [[17, 53]]
theorem step300 : FM06.SeedNumeric.valid 1362900 300 7 allowed words300 = true := by decide +kernel
def words2100 : List (List Nat) := [[31, 271]]
theorem step2100 : FM06.SeedNumeric.valid 1362900 2100 11 allowed words2100 = true := by decide +kernel
def words23100 : List (List Nat) := [[17, 31, 263]]
theorem step23100 : FM06.SeedNumeric.valid 1362900 23100 59 allowed words23100 = true := by decide +kernel
end Q1362900
namespace Q1349040
def allowed : List Nat := [13, 17, 19, 31, 37, 41, 43, 97, 109, 149, 151, 241, 271, 313, 353]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1349040 398 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 1349040 1 16 allowed words1 = true := by decide +kernel
def words16 : List (List Nat) := [[17]]
theorem step16 : FM06.SeedNumeric.valid 1349040 16 3 allowed words16 = true := by decide +kernel
def words48 : List (List Nat) := [[97]]
theorem step48 : FM06.SeedNumeric.valid 1349040 48 5 allowed words48 = true := by decide +kernel
def words240 : List (List Nat) := [[241]]
theorem step240 : FM06.SeedNumeric.valid 1349040 240 7 allowed words240 = true := by decide +kernel
def words1680 : List (List Nat) := [[41, 41], [31, 271]]
theorem step1680 : FM06.SeedNumeric.valid 1349040 1680 11 allowed words1680 = true := by decide +kernel
def words18480 : List (List Nat) := [[37, 43, 151], [13, 109, 313], [13, 149, 353]]
theorem step18480 : FM06.SeedNumeric.valid 1349040 18480 73 allowed words18480 = true := by decide +kernel
end Q1349040
namespace Q1345890
def allowed : List Nat := [11, 19, 31, 37, 41, 43, 53, 61, 67, 71, 127, 163, 211]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1345890 398 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1345890 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1345890 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 1345890 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1345890 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [41, 41], [31, 61]]
theorem step210 : FM06.SeedNumeric.valid 1345890 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem step2730 : FM06.SeedNumeric.valid 1345890 2730 17 allowed words2730 = true := by decide +kernel
def words46410 : List (List Nat) := [[37, 53, 71]]
theorem step46410 : FM06.SeedNumeric.valid 1345890 46410 29 allowed words46410 = true := by decide +kernel
end Q1345890
namespace Q1348620
def allowed : List Nat := [11, 17, 23, 29, 37, 41, 61, 127, 137, 191, 317, 331, 359]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1348620 398 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 1348620 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 1348620 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 1348620 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 1348620 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[29, 29], [41, 41], [11, 191]]
theorem step420 : FM06.SeedNumeric.valid 1348620 420 169 allowed words420 = true := by decide +kernel
def words70980 : List (List Nat) := [[23, 317, 331], [127, 137, 359]]
theorem step70980 : FM06.SeedNumeric.valid 1348620 70980 19 allowed words70980 = true := by decide +kernel
end Q1348620
namespace Q1354080
def allowed : List Nat := [11, 17, 19, 23, 53, 59, 67, 83, 97, 107, 113, 131, 241, 257, 269, 277, 317]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1354080 398 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [23]]
theorem step1 : FM06.SeedNumeric.valid 1354080 1 32 allowed words1 = true := by decide +kernel
def words32 : List (List Nat) := [[257]]
theorem step32 : FM06.SeedNumeric.valid 1354080 32 3 allowed words32 = true := by decide +kernel
def words96 : List (List Nat) := [[97]]
theorem step96 : FM06.SeedNumeric.valid 1354080 96 5 allowed words96 = true := by decide +kernel
def words480 : List (List Nat) := [[11, 131], [17, 113]]
theorem step480 : FM06.SeedNumeric.valid 1354080 480 7 allowed words480 = true := by decide +kernel
def words3360 : List (List Nat) := [[53, 317], [17, 59, 67]]
theorem step3360 : FM06.SeedNumeric.valid 1354080 3360 13 allowed words3360 = true := by decide +kernel
def words43680 : List (List Nat) := [[11, 11, 19, 19], [17, 269, 277], [83, 107, 241]]
theorem step43680 : FM06.SeedNumeric.valid 1354080 43680 31 allowed words43680 = true := by decide +kernel
end Q1354080
namespace Q1343160
def allowed : List Nat := [11, 17, 19, 23, 29, 47, 71, 73, 79, 97, 101, 181, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1343160 398 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [23]]
theorem step1 : FM06.SeedNumeric.valid 1343160 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17], [97]]
theorem step8 : FM06.SeedNumeric.valid 1343160 8 9 allowed words8 = true := by decide +kernel
def words72 : List (List Nat) := [[73]]
theorem step72 : FM06.SeedNumeric.valid 1343160 72 5 allowed words72 = true := by decide +kernel
def words360 : List (List Nat) := [[19, 19], [23, 47]]
theorem step360 : FM06.SeedNumeric.valid 1343160 360 7 allowed words360 = true := by decide +kernel
def words2520 : List (List Nat) := [[71, 71], [11, 29, 79]]
theorem step2520 : FM06.SeedNumeric.valid 1343160 2520 13 allowed words2520 = true := by decide +kernel
def words32760 : List (List Nat) := [[181, 181], [19, 101, 239]]
theorem step32760 : FM06.SeedNumeric.valid 1343160 32760 41 allowed words32760 = true := by decide +kernel
end Q1343160
namespace Q1356600
def allowed : List Nat := [11, 13, 31, 41, 73, 97, 271, 277]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1356600 398 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [13]]
theorem step1 : FM06.SeedNumeric.valid 1356600 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[41]]
theorem step8 : FM06.SeedNumeric.valid 1356600 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 1356600 24 25 allowed words24 = true := by decide +kernel
def words600 : List (List Nat) := [[13, 277]]
theorem step600 : FM06.SeedNumeric.valid 1356600 600 7 allowed words600 = true := by decide +kernel
def words4200 : List (List Nat) := [[31, 271]]
theorem step4200 : FM06.SeedNumeric.valid 1356600 4200 17 allowed words4200 = true := by decide +kernel
def words71400 : List (List Nat) := [[11, 11, 73, 97]]
theorem step71400 : FM06.SeedNumeric.valid 1356600 71400 19 allowed words71400 = true := by decide +kernel
end Q1356600
namespace Q1381380
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 61, 83, 131, 151, 167, 199, 263, 281]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1381380 399 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 1381380 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 1381380 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 1381380 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 1381380 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[29, 29], [19, 199]]
theorem step420 : FM06.SeedNumeric.valid 1381380 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem step4620 : FM06.SeedNumeric.valid 1381380 4620 13 allowed words4620 = true := by decide +kernel
def words60060 : List (List Nat) := [[37, 43, 151], [31, 131, 281]]
theorem step60060 : FM06.SeedNumeric.valid 1381380 60060 23 allowed words60060 = true := by decide +kernel
end Q1381380
namespace Q1374450
def allowed : List Nat := [13, 19, 23, 29, 31, 61, 71, 79, 151, 233, 241, 347, 359, 389]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1374450 399 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1374450 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 1374450 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1374450 6 25 allowed words6 = true := by decide +kernel
def words150 : List (List Nat) := [[151], [19, 79]]
theorem step150 : FM06.SeedNumeric.valid 1374450 150 49 allowed words150 = true := by decide +kernel
def words7350 : List (List Nat) := [[61, 241], [359, 389]]
theorem step7350 : FM06.SeedNumeric.valid 1374450 7350 11 allowed words7350 = true := by decide +kernel
def words80850 : List (List Nat) := [[233, 347], [19, 29, 31, 71]]
theorem step80850 : FM06.SeedNumeric.valid 1374450 80850 17 allowed words80850 = true := by decide +kernel
end Q1374450
namespace Q1367520
def allowed : List Nat := [13, 17, 19, 31, 53, 59, 67, 97, 109, 113, 257, 313, 317]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1367520 399 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 1367520 1 32 allowed words1 = true := by decide +kernel
def words32 : List (List Nat) := [[257]]
theorem step32 : FM06.SeedNumeric.valid 1367520 32 3 allowed words32 = true := by decide +kernel
def words96 : List (List Nat) := [[97]]
theorem step96 : FM06.SeedNumeric.valid 1367520 96 5 allowed words96 = true := by decide +kernel
def words480 : List (List Nat) := [[31, 31], [17, 113]]
theorem step480 : FM06.SeedNumeric.valid 1367520 480 7 allowed words480 = true := by decide +kernel
def words3360 : List (List Nat) := [[53, 317], [17, 59, 67]]
theorem step3360 : FM06.SeedNumeric.valid 1367520 3360 11 allowed words3360 = true := by decide +kernel
def words36960 : List (List Nat) := [[13, 109, 313]]
theorem step36960 : FM06.SeedNumeric.valid 1367520 36960 37 allowed words36960 = true := by decide +kernel
end Q1367520
namespace Q1376550
def allowed : List Nat := [11, 13, 17, 29, 37, 41, 53, 67, 79, 103, 109, 191, 337, 367]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1376550 399 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1376550 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1376550 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[37]]
theorem step18 : FM06.SeedNumeric.valid 1376550 18 25 allowed words18 = true := by decide +kernel
def words450 : List (List Nat) := [[11, 41]]
theorem step450 : FM06.SeedNumeric.valid 1376550 450 7 allowed words450 = true := by decide +kernel
def words3150 : List (List Nat) := [[11, 29, 79], [17, 17, 109], [103, 367]]
theorem step3150 : FM06.SeedNumeric.valid 1376550 3150 19 allowed words3150 = true := by decide +kernel
def words59850 : List (List Nat) := [[13, 13, 37, 67], [53, 191, 337]]
theorem step59850 : FM06.SeedNumeric.valid 1376550 59850 23 allowed words59850 = true := by decide +kernel
end Q1376550
namespace Q1385670
def allowed : List Nat := [7, 23, 29, 31, 37, 61, 79, 109, 191, 211, 317, 331]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1385670 399 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1385670 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 1385670 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[7]]
theorem step6 : FM06.SeedNumeric.valid 1385670 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 1385670 30 11 allowed words30 = true := by decide +kernel
def words330 : List (List Nat) := [[331]]
theorem step330 : FM06.SeedNumeric.valid 1385670 330 13 allowed words330 = true := by decide +kernel
def words4290 : List (List Nat) := [[61, 211], [7, 29, 317]]
theorem step4290 : FM06.SeedNumeric.valid 1385670 4290 17 allowed words4290 = true := by decide +kernel
def words72930 : List (List Nat) := [[29, 79, 191], [7, 31, 37, 109]]
theorem step72930 : FM06.SeedNumeric.valid 1385670 72930 19 allowed words72930 = true := by decide +kernel
end Q1385670
namespace Q1411410
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 97, 151, 211, 239, 277]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1411410 400 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1411410 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1411410 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 1411410 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1411410 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 1411410 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 1411410 2310 13 allowed words2310 = true := by decide +kernel
def words30030 : List (List Nat) := [[37, 43, 151], [19, 97, 277]]
theorem step30030 : FM06.SeedNumeric.valid 1411410 30030 47 allowed words30030 = true := by decide +kernel
end Q1411410
namespace Q1404480
def allowed : List Nat := [13, 17, 23, 31, 59, 67, 73, 79, 109, 113, 193, 211, 257, 313]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1404480 400 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [23]]
theorem step1 : FM06.SeedNumeric.valid 1404480 1 64 allowed words1 = true := by decide +kernel
def words64 : List (List Nat) := [[257]]
theorem step64 : FM06.SeedNumeric.valid 1404480 64 3 allowed words64 = true := by decide +kernel
def words192 : List (List Nat) := [[193]]
theorem step192 : FM06.SeedNumeric.valid 1404480 192 5 allowed words192 = true := by decide +kernel
def words960 : List (List Nat) := [[31, 31], [17, 113]]
theorem step960 : FM06.SeedNumeric.valid 1404480 960 7 allowed words960 = true := by decide +kernel
def words6720 : List (List Nat) := [[17, 59, 67]]
theorem step6720 : FM06.SeedNumeric.valid 1404480 6720 11 allowed words6720 = true := by decide +kernel
def words73920 : List (List Nat) := [[13, 109, 313], [13, 73, 79, 211]]
theorem step73920 : FM06.SeedNumeric.valid 1404480 73920 19 allowed words73920 = true := by decide +kernel
end Q1404480
namespace Q1406790
def allowed : List Nat := [13, 17, 19, 23, 37, 43, 53, 59, 101, 131, 139, 149, 181, 271, 349]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1406790 400 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1406790 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [17]]
theorem step2 : FM06.SeedNumeric.valid 1406790 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 1406790 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 1406790 90 49 allowed words90 = true := by decide +kernel
def words4410 : List (List Nat) := [[101, 131], [13, 23, 59]]
theorem step4410 : FM06.SeedNumeric.valid 1406790 4410 11 allowed words4410 = true := by decide +kernel
def words48510 : List (List Nat) := [[139, 349], [43, 53, 149]]
theorem step48510 : FM06.SeedNumeric.valid 1406790 48510 29 allowed words48510 = true := by decide +kernel
end Q1406790
namespace Q1390620
def allowed : List Nat := [13, 17, 19, 23, 31, 59, 61, 173, 389]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1390620 400 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 1390620 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 1390620 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 1390620 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 1390620 60 49 allowed words60 = true := by decide +kernel
def words2940 : List (List Nat) := [[17, 173], [13, 23, 59]]
theorem step2940 : FM06.SeedNumeric.valid 1390620 2940 11 allowed words2940 = true := by decide +kernel
def words32340 : List (List Nat) := [[31, 59, 389]]
theorem step32340 : FM06.SeedNumeric.valid 1390620 32340 43 allowed words32340 = true := by decide +kernel
end Q1390620
namespace Q1409100
def allowed : List Nat := [13, 17, 19, 29, 31, 43, 53, 59, 67, 107, 173, 263, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1409100 400 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 1409100 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 1409100 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 1409100 12 25 allowed words12 = true := by decide +kernel
def words300 : List (List Nat) := [[17, 53]]
theorem step300 : FM06.SeedNumeric.valid 1409100 300 7 allowed words300 = true := by decide +kernel
def words2100 : List (List Nat) := [[31, 271]]
theorem step2100 : FM06.SeedNumeric.valid 1409100 2100 11 allowed words2100 = true := by decide +kernel
def words23100 : List (List Nat) := [[17, 31, 263], [29, 67, 107], [43, 59, 173]]
theorem step23100 : FM06.SeedNumeric.valid 1409100 23100 61 allowed words23100 = true := by decide +kernel
end Q1409100
namespace Q1392300
def allowed : List Nat := [11, 19, 29, 37, 53, 73, 79, 373, 379]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1392300 400 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 1392300 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 1392300 4 9 allowed words4 = true := by decide +kernel
def words36 : List (List Nat) := [[37]]
theorem step36 : FM06.SeedNumeric.valid 1392300 36 25 allowed words36 = true := by decide +kernel
def words900 : List (List Nat) := [[37, 73], [19, 379]]
theorem step900 : FM06.SeedNumeric.valid 1392300 900 7 allowed words900 = true := by decide +kernel
def words6300 : List (List Nat) := [[11, 29, 79]]
theorem step6300 : FM06.SeedNumeric.valid 1392300 6300 13 allowed words6300 = true := by decide +kernel
def words81900 : List (List Nat) := [[29, 53, 373]]
theorem step81900 : FM06.SeedNumeric.valid 1392300 81900 17 allowed words81900 = true := by decide +kernel
end Q1392300
namespace Q1400490
def allowed : List Nat := [11, 23, 29, 53, 71, 73, 107, 127, 163, 179, 251, 257, 317, 353, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1400490 400 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1400490 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1400490 2 81 allowed words2 = true := by decide +kernel
def words162 : List (List Nat) := [[163]]
theorem step162 : FM06.SeedNumeric.valid 1400490 162 5 allowed words162 = true := by decide +kernel
def words810 : List (List Nat) := [[23, 317], [71, 251]]
theorem step810 : FM06.SeedNumeric.valid 1400490 810 7 allowed words810 = true := by decide +kernel
def words5670 : List (List Nat) := [[53, 107], [257, 353]]
theorem step5670 : FM06.SeedNumeric.valid 1400490 5670 13 allowed words5670 = true := by decide +kernel
def words73710 : List (List Nat) := [[29, 73, 383], [107, 127, 179]]
theorem step73710 : FM06.SeedNumeric.valid 1400490 73710 19 allowed words73710 = true := by decide +kernel
end Q1400490
namespace Q1408680
def allowed : List Nat := [11, 17, 19, 23, 29, 41, 47, 71, 73, 79, 101, 181, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1408680 400 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [23]]
theorem step1 : FM06.SeedNumeric.valid 1408680 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17], [41]]
theorem step8 : FM06.SeedNumeric.valid 1408680 8 9 allowed words8 = true := by decide +kernel
def words72 : List (List Nat) := [[73]]
theorem step72 : FM06.SeedNumeric.valid 1408680 72 5 allowed words72 = true := by decide +kernel
def words360 : List (List Nat) := [[19, 19], [23, 47]]
theorem step360 : FM06.SeedNumeric.valid 1408680 360 7 allowed words360 = true := by decide +kernel
def words2520 : List (List Nat) := [[71, 71], [11, 29, 79]]
theorem step2520 : FM06.SeedNumeric.valid 1408680 2520 13 allowed words2520 = true := by decide +kernel
def words32760 : List (List Nat) := [[181, 181], [19, 101, 239]]
theorem step32760 : FM06.SeedNumeric.valid 1408680 32760 43 allowed words32760 = true := by decide +kernel
end Q1408680
namespace Q1395870
def allowed : List Nat := [11, 13, 31, 41, 191, 211]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1395870 400 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1395870 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1395870 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1395870 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1395870 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 1395870 210 289 allowed words210 = true := by decide +kernel
def words60690 : List (List Nat) := [[31, 41, 191]]
theorem step60690 : FM06.SeedNumeric.valid 1395870 60690 23 allowed words60690 = true := by decide +kernel
end Q1395870
namespace Q1413720
def allowed : List Nat := [13, 19, 23, 41, 43, 47, 53, 71, 83, 103, 157, 211, 269, 271, 349, 367]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1413720 401 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 1413720 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[41]]
theorem step8 : FM06.SeedNumeric.valid 1413720 8 27 allowed words8 = true := by decide +kernel
def words216 : List (List Nat) := [[53, 53], [13, 349]]
theorem step216 : FM06.SeedNumeric.valid 1413720 216 5 allowed words216 = true := by decide +kernel
def words1080 : List (List Nat) := [[23, 47]]
theorem step1080 : FM06.SeedNumeric.valid 1413720 1080 7 allowed words1080 = true := by decide +kernel
def words7560 : List (List Nat) := [[103, 367], [19, 71, 269]]
theorem step7560 : FM06.SeedNumeric.valid 1413720 7560 11 allowed words7560 = true := by decide +kernel
def words83160 : List (List Nat) := [[13, 13, 83, 83], [43, 157, 271], [13, 43, 211, 349]]
theorem step83160 : FM06.SeedNumeric.valid 1413720 83160 17 allowed words83160 = true := by decide +kernel
end Q1413720
namespace Q1434510
def allowed : List Nat := [13, 17, 29, 47, 53, 71, 73, 107, 163, 251, 293, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1434510 401 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1434510 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [17]]
theorem step2 : FM06.SeedNumeric.valid 1434510 2 81 allowed words2 = true := by decide +kernel
def words162 : List (List Nat) := [[163]]
theorem step162 : FM06.SeedNumeric.valid 1434510 162 5 allowed words162 = true := by decide +kernel
def words810 : List (List Nat) := [[47, 293], [71, 251]]
theorem step810 : FM06.SeedNumeric.valid 1434510 810 7 allowed words810 = true := by decide +kernel
def words5670 : List (List Nat) := [[53, 107]]
theorem step5670 : FM06.SeedNumeric.valid 1434510 5670 11 allowed words5670 = true := by decide +kernel
def words62370 : List (List Nat) := [[29, 73, 383]]
theorem step62370 : FM06.SeedNumeric.valid 1434510 62370 23 allowed words62370 = true := by decide +kernel
end Q1434510
namespace Q1432200
def allowed : List Nat := [13, 17, 19, 23, 37, 41, 53, 59, 67, 73, 113, 211, 251, 277, 317, 379]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1432200 401 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 1432200 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17]]
theorem step8 : FM06.SeedNumeric.valid 1432200 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 1432200 24 25 allowed words24 = true := by decide +kernel
def words600 : List (List Nat) := [[13, 277]]
theorem step600 : FM06.SeedNumeric.valid 1432200 600 7 allowed words600 = true := by decide +kernel
def words4200 : List (List Nat) := [[53, 317], [17, 59, 67]]
theorem step4200 : FM06.SeedNumeric.valid 1432200 4200 11 allowed words4200 = true := by decide +kernel
def words46200 : List (List Nat) := [[23, 53, 379], [13, 17, 37, 113], [41, 211, 251]]
theorem step46200 : FM06.SeedNumeric.valid 1432200 46200 31 allowed words46200 = true := by decide +kernel
end Q1432200
namespace Q1420650
def allowed : List Nat := [13, 17, 19, 23, 29, 31, 37, 53, 71, 109, 137, 263]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1420650 401 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1420650 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [17]]
theorem step2 : FM06.SeedNumeric.valid 1420650 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 1420650 18 25 allowed words18 = true := by decide +kernel
def words450 : List (List Nat) := [[17, 53]]
theorem step450 : FM06.SeedNumeric.valid 1420650 450 7 allowed words450 = true := by decide +kernel
def words3150 : List (List Nat) := [[23, 137], [17, 17, 109]]
theorem step3150 : FM06.SeedNumeric.valid 1420650 3150 11 allowed words3150 = true := by decide +kernel
def words34650 : List (List Nat) := [[17, 31, 263], [19, 29, 31, 71]]
theorem step34650 : FM06.SeedNumeric.valid 1420650 34650 41 allowed words34650 = true := by decide +kernel
end Q1420650
namespace Q1425060
def allowed : List Nat := [11, 17, 19, 23, 41, 47, 89, 109, 157, 199, 313]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1425060 401 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 1425060 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17], [41]]
theorem step4 : FM06.SeedNumeric.valid 1425060 4 27 allowed words4 = true := by decide +kernel
def words108 : List (List Nat) := [[109], [17, 89]]
theorem step108 : FM06.SeedNumeric.valid 1425060 108 5 allowed words108 = true := by decide +kernel
def words540 : List (List Nat) := [[23, 47]]
theorem step540 : FM06.SeedNumeric.valid 1425060 540 7 allowed words540 = true := by decide +kernel
def words3780 : List (List Nat) := [[19, 199]]
theorem step3780 : FM06.SeedNumeric.valid 1425060 3780 13 allowed words3780 = true := by decide +kernel
def words49140 : List (List Nat) := [[157, 313]]
theorem step49140 : FM06.SeedNumeric.valid 1425060 49140 29 allowed words49140 = true := by decide +kernel
end Q1425060
namespace Q1414140
def allowed : List Nat := [11, 17, 23, 29, 53, 61, 73, 173, 241, 373]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1414140 401 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 1414140 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 1414140 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[73]]
theorem step12 : FM06.SeedNumeric.valid 1414140 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 1414140 60 49 allowed words60 = true := by decide +kernel
def words2940 : List (List Nat) := [[17, 173], [61, 241]]
theorem step2940 : FM06.SeedNumeric.valid 1414140 2940 13 allowed words2940 = true := by decide +kernel
def words38220 : List (List Nat) := [[17, 17, 23, 23], [29, 53, 373]]
theorem step38220 : FM06.SeedNumeric.valid 1414140 38220 37 allowed words38220 = true := by decide +kernel
end Q1414140
namespace Q1424430
def allowed : List Nat := [11, 13, 37, 43, 73, 79, 101, 131, 181, 271, 317, 401]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1424430 401 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1424430 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1424430 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[37]]
theorem step18 : FM06.SeedNumeric.valid 1424430 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 1424430 90 49 allowed words90 = true := by decide +kernel
def words4410 : List (List Nat) := [[11, 401], [101, 131]]
theorem step4410 : FM06.SeedNumeric.valid 1424430 4410 17 allowed words4410 = true := by decide +kernel
def words74970 : List (List Nat) := [[13, 73, 79], [11, 43, 317]]
theorem step74970 : FM06.SeedNumeric.valid 1424430 74970 19 allowed words74970 = true := by decide +kernel
end Q1424430
end FM06.Lower.C4
