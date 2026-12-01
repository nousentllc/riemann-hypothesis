import LowerSeedArithmetic
namespace FM06.Lower.C4
open Ankeny.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q1157520
def allowed : List Nat := [11, 17, 19, 23, 29, 37, 41, 43, 79, 97, 151, 241]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1157520 389 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [23]]
theorem step1 : FM06.SeedNumeric.valid 1157520 1 16 allowed words1 = true := by decide +kernel
def words16 : List (List Nat) := [[17]]
theorem step16 : FM06.SeedNumeric.valid 1157520 16 3 allowed words16 = true := by decide +kernel
def words48 : List (List Nat) := [[97]]
theorem step48 : FM06.SeedNumeric.valid 1157520 48 5 allowed words48 = true := by decide +kernel
def words240 : List (List Nat) := [[241]]
theorem step240 : FM06.SeedNumeric.valid 1157520 240 7 allowed words240 = true := by decide +kernel
def words1680 : List (List Nat) := [[41, 41], [11, 29, 79]]
theorem step1680 : FM06.SeedNumeric.valid 1157520 1680 13 allowed words1680 = true := by decide +kernel
def words21840 : List (List Nat) := [[11, 11, 19, 19], [37, 43, 151]]
theorem step21840 : FM06.SeedNumeric.valid 1157520 21840 53 allowed words21840 = true := by decide +kernel
end Q1157520
namespace Q1153110
def allowed : List Nat := [11, 13, 31, 41, 101, 131, 191, 211]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1153110 389 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1153110 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1153110 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1153110 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1153110 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 1153110 210 289 allowed words210 = true := by decide +kernel
def words60690 : List (List Nat) := [[31, 41, 191], [101, 131, 211]]
theorem step60690 : FM06.SeedNumeric.valid 1153110 60690 19 allowed words60690 = true := by decide +kernel
end Q1153110
namespace Q1149540
def allowed : List Nat := [11, 13, 19, 29, 31, 43, 47, 61, 67, 71, 97, 151, 241, 331]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1149540 389 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 1149540 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 1149540 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 1149540 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 1149540 60 49 allowed words60 = true := by decide +kernel
def words2940 : List (List Nat) := [[61, 241], [19, 67, 97]]
theorem step2940 : FM06.SeedNumeric.valid 1149540 2940 17 allowed words2940 = true := by decide +kernel
def words49980 : List (List Nat) := [[151, 331], [31, 43, 47, 71]]
theorem step49980 : FM06.SeedNumeric.valid 1149540 49980 23 allowed words49980 = true := by decide +kernel
end Q1149540
namespace Q1157100
def allowed : List Nat := [11, 13, 17, 31, 53, 61, 191, 211, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1157100 389 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 1157100 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 1157100 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 1157100 12 25 allowed words12 = true := by decide +kernel
def words300 : List (List Nat) := [[17, 53]]
theorem step300 : FM06.SeedNumeric.valid 1157100 300 7 allowed words300 = true := by decide +kernel
def words2100 : List (List Nat) := [[11, 191], [31, 271]]
theorem step2100 : FM06.SeedNumeric.valid 1157100 2100 19 allowed words2100 = true := by decide +kernel
def words39900 : List (List Nat) := [[31, 61, 211]]
theorem step39900 : FM06.SeedNumeric.valid 1157100 39900 29 allowed words39900 = true := by decide +kernel
end Q1157100
namespace Q1171170
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 61, 137, 181, 239, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1171170 390 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1171170 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17], [23]]
theorem step2 : FM06.SeedNumeric.valid 1171170 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 1171170 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 1171170 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[31, 61], [23, 137]]
theorem step630 : FM06.SeedNumeric.valid 1171170 630 11 allowed words630 = true := by decide +kernel
def words6930 : List (List Nat) := [[29, 239]]
theorem step6930 : FM06.SeedNumeric.valid 1171170 6930 169 allowed words6930 = true := by decide +kernel
end Q1171170
namespace Q1178100
def allowed : List Nat := [13, 19, 29, 37, 41, 67, 73, 83, 103, 107, 109, 277, 353, 367, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1178100 390 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 1178100 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[13], [29]]
theorem step4 : FM06.SeedNumeric.valid 1178100 4 9 allowed words4 = true := by decide +kernel
def words36 : List (List Nat) := [[37]]
theorem step36 : FM06.SeedNumeric.valid 1178100 36 25 allowed words36 = true := by decide +kernel
def words900 : List (List Nat) := [[37, 73], [13, 277]]
theorem step900 : FM06.SeedNumeric.valid 1178100 900 7 allowed words900 = true := by decide +kernel
def words6300 : List (List Nat) := [[103, 367], [37, 41, 353]]
theorem step6300 : FM06.SeedNumeric.valid 1178100 6300 11 allowed words6300 = true := by decide +kernel
def words69300 : List (List Nat) := [[29, 67, 107], [83, 109, 383]]
theorem step69300 : FM06.SeedNumeric.valid 1178100 69300 17 allowed words69300 = true := by decide +kernel
end Q1178100
namespace Q1168860
def allowed : List Nat := [13, 17, 19, 29, 31, 43, 59, 61, 97, 157, 271, 389]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1168860 390 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 1168860 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 1168860 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 1168860 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 1168860 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[29, 29], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 1168860 420 121 allowed words420 = true := by decide +kernel
def words50820 : List (List Nat) := [[31, 59, 389], [43, 157, 271]]
theorem step50820 : FM06.SeedNumeric.valid 1168860 50820 23 allowed words50820 = true := by decide +kernel
end Q1168860
namespace Q1180410
def allowed : List Nat := [13, 17, 31, 41, 61, 103, 139, 157, 173, 251, 349]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1180410 390 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1180410 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1180410 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1180410 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 1180410 30 49 allowed words30 = true := by decide +kernel
def words1470 : List (List Nat) := [[17, 173], [41, 251]]
theorem step1470 : FM06.SeedNumeric.valid 1180410 1470 11 allowed words1470 = true := by decide +kernel
def words16170 : List (List Nat) := [[103, 157], [139, 349]]
theorem step16170 : FM06.SeedNumeric.valid 1180410 16170 73 allowed words16170 = true := by decide +kernel
end Q1180410
namespace Q1166550
def allowed : List Nat := [13, 17, 23, 31, 53, 137, 151, 233, 271, 347]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1166550 390 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1166550 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1166550 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1166550 6 25 allowed words6 = true := by decide +kernel
def words150 : List (List Nat) := [[151], [17, 53]]
theorem step150 : FM06.SeedNumeric.valid 1166550 150 7 allowed words150 = true := by decide +kernel
def words1050 : List (List Nat) := [[23, 137], [31, 271]]
theorem step1050 : FM06.SeedNumeric.valid 1166550 1050 11 allowed words1050 = true := by decide +kernel
def words11550 : List (List Nat) := [[233, 347]]
theorem step11550 : FM06.SeedNumeric.valid 1166550 11550 101 allowed words11550 = true := by decide +kernel
end Q1166550
namespace Q1173900
def allowed : List Nat := [11, 17, 31, 37, 41, 53, 59, 79, 97, 149, 191, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1173900 390 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 1173900 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 1173900 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 1173900 12 25 allowed words12 = true := by decide +kernel
def words300 : List (List Nat) := [[17, 53]]
theorem step300 : FM06.SeedNumeric.valid 1173900 300 7 allowed words300 = true := by decide +kernel
def words2100 : List (List Nat) := [[11, 191], [31, 271]]
theorem step2100 : FM06.SeedNumeric.valid 1173900 2100 13 allowed words2100 = true := by decide +kernel
def words27300 : List (List Nat) := [[41, 59, 79], [17, 97, 149]]
theorem step27300 : FM06.SeedNumeric.valid 1173900 27300 43 allowed words27300 = true := by decide +kernel
end Q1173900
namespace Q1165710
def allowed : List Nat := [11, 17, 19, 31, 37, 41, 47, 59, 79, 101, 107, 173, 239, 251]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1165710 390 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1165710 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1165710 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 1165710 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [11, 11]]
theorem step30 : FM06.SeedNumeric.valid 1165710 30 49 allowed words30 = true := by decide +kernel
def words1470 : List (List Nat) := [[17, 173], [41, 251]]
theorem step1470 : FM06.SeedNumeric.valid 1165710 1470 13 allowed words1470 = true := by decide +kernel
def words19110 : List (List Nat) := [[19, 47, 107], [41, 59, 79], [19, 101, 239]]
theorem step19110 : FM06.SeedNumeric.valid 1165710 19110 61 allowed words19110 = true := by decide +kernel
end Q1165710
namespace Q1162980
def allowed : List Nat := [11, 17, 19, 29, 37, 97, 149, 157, 181, 199, 313]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1162980 390 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 1162980 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17], [29]]
theorem step4 : FM06.SeedNumeric.valid 1162980 4 9 allowed words4 = true := by decide +kernel
def words36 : List (List Nat) := [[37]]
theorem step36 : FM06.SeedNumeric.valid 1162980 36 5 allowed words36 = true := by decide +kernel
def words180 : List (List Nat) := [[181], [19, 19]]
theorem step180 : FM06.SeedNumeric.valid 1162980 180 7 allowed words180 = true := by decide +kernel
def words1260 : List (List Nat) := [[19, 199]]
theorem step1260 : FM06.SeedNumeric.valid 1162980 1260 13 allowed words1260 = true := by decide +kernel
def words16380 : List (List Nat) := [[181, 181], [157, 313], [17, 97, 149]]
theorem step16380 : FM06.SeedNumeric.valid 1162980 16380 71 allowed words16380 = true := by decide +kernel
end Q1162980
namespace Q1170960
def allowed : List Nat := [11, 13, 19, 29, 47, 71, 97, 113, 239, 241, 311]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1170960 390 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [13]]
theorem step1 : FM06.SeedNumeric.valid 1170960 1 16 allowed words1 = true := by decide +kernel
def words16 : List (List Nat) := [[113]]
theorem step16 : FM06.SeedNumeric.valid 1170960 16 3 allowed words16 = true := by decide +kernel
def words48 : List (List Nat) := [[97]]
theorem step48 : FM06.SeedNumeric.valid 1170960 48 5 allowed words48 = true := by decide +kernel
def words240 : List (List Nat) := [[241]]
theorem step240 : FM06.SeedNumeric.valid 1170960 240 7 allowed words240 = true := by decide +kernel
def words1680 : List (List Nat) := [[71, 71], [11, 13, 47]]
theorem step1680 : FM06.SeedNumeric.valid 1170960 1680 17 allowed words1680 = true := by decide +kernel
def words28560 : List (List Nat) := [[13, 13, 13, 13], [239, 239], [19, 29, 311]]
theorem step28560 : FM06.SeedNumeric.valid 1170960 28560 41 allowed words28560 = true := by decide +kernel
end Q1170960
namespace Q1181040
def allowed : List Nat := [11, 13, 17, 41, 43, 47, 97, 131, 137, 233, 241]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1181040 390 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [13]]
theorem step1 : FM06.SeedNumeric.valid 1181040 1 16 allowed words1 = true := by decide +kernel
def words16 : List (List Nat) := [[17]]
theorem step16 : FM06.SeedNumeric.valid 1181040 16 3 allowed words16 = true := by decide +kernel
def words48 : List (List Nat) := [[97]]
theorem step48 : FM06.SeedNumeric.valid 1181040 48 5 allowed words48 = true := by decide +kernel
def words240 : List (List Nat) := [[241]]
theorem step240 : FM06.SeedNumeric.valid 1181040 240 7 allowed words240 = true := by decide +kernel
def words1680 : List (List Nat) := [[41, 41], [11, 13, 47]]
theorem step1680 : FM06.SeedNumeric.valid 1181040 1680 19 allowed words1680 = true := by decide +kernel
def words31920 : List (List Nat) := [[137, 233], [17, 43, 131]]
theorem step31920 : FM06.SeedNumeric.valid 1181040 31920 37 allowed words31920 = true := by decide +kernel
end Q1181040
namespace Q1166880
def allowed : List Nat := [7, 19, 23, 31, 43, 59, 67, 73, 83, 89, 97, 101, 127, 137, 179, 317, 359, 367]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1166880 390 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[7], [19]]
theorem step1 : FM06.SeedNumeric.valid 1166880 1 32 allowed words1 = true := by decide +kernel
def words32 : List (List Nat) := [[7, 23]]
theorem step32 : FM06.SeedNumeric.valid 1166880 32 3 allowed words32 = true := by decide +kernel
def words96 : List (List Nat) := [[97]]
theorem step96 : FM06.SeedNumeric.valid 1166880 96 5 allowed words96 = true := by decide +kernel
def words480 : List (List Nat) := [[31, 31], [43, 67]]
theorem step480 : FM06.SeedNumeric.valid 1166880 480 11 allowed words480 = true := by decide +kernel
def words5280 : List (List Nat) := [[59, 179], [7, 31, 73]]
theorem step5280 : FM06.SeedNumeric.valid 1166880 5280 13 allowed words5280 = true := by decide +kernel
def words68640 : List (List Nat) := [[127, 137, 359], [59, 317, 367], [23, 83, 89, 101]]
theorem step68640 : FM06.SeedNumeric.valid 1166880 68640 17 allowed words68640 = true := by decide +kernel
end Q1166880
namespace Q1172490
def allowed : List Nat := [7, 13, 23, 31, 37, 47, 53, 61, 101, 113, 137, 149, 179, 197, 257, 347]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1172490 390 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1172490 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 1172490 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[7]]
theorem step6 : FM06.SeedNumeric.valid 1172490 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 1172490 30 121 allowed words30 = true := by decide +kernel
def words3630 : List (List Nat) := [[53, 137], [113, 257]]
theorem step3630 : FM06.SeedNumeric.valid 1172490 3630 17 allowed words3630 = true := by decide +kernel
def words61710 : List (List Nat) := [[13, 47, 101], [7, 179, 197], [37, 149, 347]]
theorem step61710 : FM06.SeedNumeric.valid 1172490 61710 19 allowed words61710 = true := by decide +kernel
end Q1172490
namespace Q1201200
def allowed : List Nat := [17, 19, 23, 31, 53, 97, 271, 353, 379]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1201200 391 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19], [23]]
theorem step1 : FM06.SeedNumeric.valid 1201200 1 16 allowed words1 = true := by decide +kernel
def words16 : List (List Nat) := [[17]]
theorem step16 : FM06.SeedNumeric.valid 1201200 16 3 allowed words16 = true := by decide +kernel
def words48 : List (List Nat) := [[97]]
theorem step48 : FM06.SeedNumeric.valid 1201200 48 25 allowed words48 = true := by decide +kernel
def words1200 : List (List Nat) := [[17, 353], [19, 379]]
theorem step1200 : FM06.SeedNumeric.valid 1201200 1200 7 allowed words1200 = true := by decide +kernel
def words8400 : List (List Nat) := [[31, 271]]
theorem step8400 : FM06.SeedNumeric.valid 1201200 8400 11 allowed words8400 = true := by decide +kernel
def words92400 : List (List Nat) := [[23, 53, 379]]
theorem step92400 : FM06.SeedNumeric.valid 1201200 92400 13 allowed words92400 = true := by decide +kernel
end Q1201200
namespace Q1185030
def allowed : List Nat := [13, 17, 23, 29, 53, 71, 73, 107, 163, 211, 251, 317, 347, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1185030 391 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1185030 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [17]]
theorem step2 : FM06.SeedNumeric.valid 1185030 2 81 allowed words2 = true := by decide +kernel
def words162 : List (List Nat) := [[163]]
theorem step162 : FM06.SeedNumeric.valid 1185030 162 5 allowed words162 = true := by decide +kernel
def words810 : List (List Nat) := [[23, 317], [71, 251]]
theorem step810 : FM06.SeedNumeric.valid 1185030 810 7 allowed words810 = true := by decide +kernel
def words5670 : List (List Nat) := [[53, 107]]
theorem step5670 : FM06.SeedNumeric.valid 1185030 5670 11 allowed words5670 = true := by decide +kernel
def words62370 : List (List Nat) := [[29, 73, 383], [23, 211, 347]]
theorem step62370 : FM06.SeedNumeric.valid 1185030 62370 19 allowed words62370 = true := by decide +kernel
end Q1185030
namespace Q1196580
def allowed : List Nat := [13, 17, 19, 23, 31, 59, 61, 73, 167, 173, 191, 389]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1196580 391 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 1196580 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 1196580 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 1196580 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 1196580 60 49 allowed words60 = true := by decide +kernel
def words2940 : List (List Nat) := [[17, 173], [13, 23, 59]]
theorem step2940 : FM06.SeedNumeric.valid 1196580 2940 11 allowed words2940 = true := by decide +kernel
def words32340 : List (List Nat) := [[31, 59, 389], [73, 167, 191]]
theorem step32340 : FM06.SeedNumeric.valid 1196580 32340 37 allowed words32340 = true := by decide +kernel
end Q1196580
namespace Q1191960
def allowed : List Nat := [13, 17, 19, 23, 31, 41, 47, 59, 71, 73, 263]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1191960 391 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 1191960 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17], [41]]
theorem step8 : FM06.SeedNumeric.valid 1191960 8 9 allowed words8 = true := by decide +kernel
def words72 : List (List Nat) := [[73]]
theorem step72 : FM06.SeedNumeric.valid 1191960 72 5 allowed words72 = true := by decide +kernel
def words360 : List (List Nat) := [[19, 19], [23, 47]]
theorem step360 : FM06.SeedNumeric.valid 1191960 360 7 allowed words360 = true := by decide +kernel
def words2520 : List (List Nat) := [[71, 71], [13, 23, 59]]
theorem step2520 : FM06.SeedNumeric.valid 1191960 2520 11 allowed words2520 = true := by decide +kernel
def words27720 : List (List Nat) := [[17, 31, 263]]
theorem step27720 : FM06.SeedNumeric.valid 1191960 27720 43 allowed words27720 = true := by decide +kernel
end Q1191960
namespace Q1194270
def allowed : List Nat := [13, 17, 31, 43, 59, 157, 211, 271, 389]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1194270 391 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1194270 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1194270 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1194270 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1194270 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 1194270 210 121 allowed words210 = true := by decide +kernel
def words25410 : List (List Nat) := [[31, 59, 389], [43, 157, 271]]
theorem step25410 : FM06.SeedNumeric.valid 1194270 25410 47 allowed words25410 = true := by decide +kernel
end Q1194270
namespace Q1189650
def allowed : List Nat := [13, 17, 23, 31, 53, 137, 151, 233, 271, 347]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1189650 391 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1189650 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1189650 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1189650 6 25 allowed words6 = true := by decide +kernel
def words150 : List (List Nat) := [[151], [17, 53]]
theorem step150 : FM06.SeedNumeric.valid 1189650 150 7 allowed words150 = true := by decide +kernel
def words1050 : List (List Nat) := [[23, 137], [31, 271]]
theorem step1050 : FM06.SeedNumeric.valid 1189650 1050 11 allowed words1050 = true := by decide +kernel
def words11550 : List (List Nat) := [[233, 347]]
theorem step11550 : FM06.SeedNumeric.valid 1189650 11550 103 allowed words11550 = true := by decide +kernel
end Q1189650
namespace Q1193010
def allowed : List Nat := [11, 29, 31, 37, 41, 43, 61, 67, 127, 131, 163, 211, 281, 349]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1193010 391 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1193010 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1193010 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[37]]
theorem step6 : FM06.SeedNumeric.valid 1193010 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1193010 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [41, 41], [31, 61]]
theorem step210 : FM06.SeedNumeric.valid 1193010 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem step2730 : FM06.SeedNumeric.valid 1193010 2730 19 allowed words2730 = true := by decide +kernel
def words51870 : List (List Nat) := [[29, 41, 349], [31, 131, 281]]
theorem step51870 : FM06.SeedNumeric.valid 1193010 51870 23 allowed words51870 = true := by decide +kernel
end Q1193010
namespace Q1187550
def allowed : List Nat := [11, 17, 19, 23, 37, 41, 97, 109, 113, 137, 149, 173, 199]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1187550 391 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1187550 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1187550 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 1187550 18 25 allowed words18 = true := by decide +kernel
def words450 : List (List Nat) := [[11, 41]]
theorem step450 : FM06.SeedNumeric.valid 1187550 450 7 allowed words450 = true := by decide +kernel
def words3150 : List (List Nat) := [[23, 137], [17, 17, 109]]
theorem step3150 : FM06.SeedNumeric.valid 1187550 3150 13 allowed words3150 = true := by decide +kernel
def words40950 : List (List Nat) := [[17, 97, 149], [113, 173, 199]]
theorem step40950 : FM06.SeedNumeric.valid 1187550 40950 29 allowed words40950 = true := by decide +kernel
end Q1187550
namespace Q1184820
def allowed : List Nat := [11, 17, 23, 37, 41, 59, 61, 79, 173, 241]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1184820 391 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 1184820 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 1184820 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 1184820 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 1184820 60 49 allowed words60 = true := by decide +kernel
def words2940 : List (List Nat) := [[17, 173], [61, 241]]
theorem step2940 : FM06.SeedNumeric.valid 1184820 2940 13 allowed words2940 = true := by decide +kernel
def words38220 : List (List Nat) := [[17, 17, 23, 23], [41, 59, 79]]
theorem step38220 : FM06.SeedNumeric.valid 1184820 38220 31 allowed words38220 = true := by decide +kernel
end Q1184820
namespace Q1195740
def allowed : List Nat := [11, 17, 19, 29, 37, 97, 149, 157, 181, 199, 313]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1195740 391 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 1195740 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17], [29]]
theorem step4 : FM06.SeedNumeric.valid 1195740 4 9 allowed words4 = true := by decide +kernel
def words36 : List (List Nat) := [[37]]
theorem step36 : FM06.SeedNumeric.valid 1195740 36 5 allowed words36 = true := by decide +kernel
def words180 : List (List Nat) := [[181], [19, 19]]
theorem step180 : FM06.SeedNumeric.valid 1195740 180 7 allowed words180 = true := by decide +kernel
def words1260 : List (List Nat) := [[19, 199]]
theorem step1260 : FM06.SeedNumeric.valid 1195740 1260 13 allowed words1260 = true := by decide +kernel
def words16380 : List (List Nat) := [[181, 181], [157, 313], [17, 97, 149]]
theorem step16380 : FM06.SeedNumeric.valid 1195740 16380 73 allowed words16380 = true := by decide +kernel
end Q1195740
namespace Q1188810
def allowed : List Nat := [11, 19, 23, 31, 61, 109, 127, 163, 199, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1188810 391 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1188810 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1188810 2 27 allowed words2 = true := by decide +kernel
def words54 : List (List Nat) := [[109], [163]]
theorem step54 : FM06.SeedNumeric.valid 1188810 54 5 allowed words54 = true := by decide +kernel
def words270 : List (List Nat) := [[271]]
theorem step270 : FM06.SeedNumeric.valid 1188810 270 7 allowed words270 = true := by decide +kernel
def words1890 : List (List Nat) := [[31, 61], [19, 199]]
theorem step1890 : FM06.SeedNumeric.valid 1188810 1890 17 allowed words1890 = true := by decide +kernel
def words32130 : List (List Nat) := [[11, 23, 127]]
theorem step32130 : FM06.SeedNumeric.valid 1188810 32130 37 allowed words32130 = true := by decide +kernel
end Q1188810
namespace Q1184040
def allowed : List Nat := [7, 17, 19, 31, 41, 73, 89, 103, 233, 251, 293]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1184040 391 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[7], [19]]
theorem step1 : FM06.SeedNumeric.valid 1184040 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17], [41]]
theorem step8 : FM06.SeedNumeric.valid 1184040 8 9 allowed words8 = true := by decide +kernel
def words72 : List (List Nat) := [[73]]
theorem step72 : FM06.SeedNumeric.valid 1184040 72 5 allowed words72 = true := by decide +kernel
def words360 : List (List Nat) := [[19, 19], [7, 103]]
theorem step360 : FM06.SeedNumeric.valid 1184040 360 11 allowed words360 = true := by decide +kernel
def words3960 : List (List Nat) := [[17, 233], [89, 89], [7, 31, 73]]
theorem step3960 : FM06.SeedNumeric.valid 1184040 3960 13 allowed words3960 = true := by decide +kernel
def words51480 : List (List Nat) := [[7, 251, 293]]
theorem step51480 : FM06.SeedNumeric.valid 1184040 51480 23 allowed words51480 = true := by decide +kernel
end Q1184040
end FM06.Lower.C4
