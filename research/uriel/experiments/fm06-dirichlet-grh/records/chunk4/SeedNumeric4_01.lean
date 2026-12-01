import LowerSeedArithmetic
namespace FM06.Lower.C4
open Ankeny.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q1097460
def allowed : List Nat := [11, 17, 19, 29, 37, 157, 181, 199, 313]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1097460 386 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 1097460 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17], [29]]
theorem step4 : FM06.SeedNumeric.valid 1097460 4 9 allowed words4 = true := by decide +kernel
def words36 : List (List Nat) := [[37]]
theorem step36 : FM06.SeedNumeric.valid 1097460 36 5 allowed words36 = true := by decide +kernel
def words180 : List (List Nat) := [[181], [19, 19]]
theorem step180 : FM06.SeedNumeric.valid 1097460 180 7 allowed words180 = true := by decide +kernel
def words1260 : List (List Nat) := [[19, 199]]
theorem step1260 : FM06.SeedNumeric.valid 1097460 1260 13 allowed words1260 = true := by decide +kernel
def words16380 : List (List Nat) := [[181, 181], [157, 313]]
theorem step16380 : FM06.SeedNumeric.valid 1097460 16380 67 allowed words16380 = true := by decide +kernel
end Q1097460
namespace Q1085280
def allowed : List Nat := [11, 13, 37, 47, 73, 97, 239, 257]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1085280 386 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [13]]
theorem step1 : FM06.SeedNumeric.valid 1085280 1 32 allowed words1 = true := by decide +kernel
def words32 : List (List Nat) := [[257]]
theorem step32 : FM06.SeedNumeric.valid 1085280 32 3 allowed words32 = true := by decide +kernel
def words96 : List (List Nat) := [[97]]
theorem step96 : FM06.SeedNumeric.valid 1085280 96 5 allowed words96 = true := by decide +kernel
def words480 : List (List Nat) := [[13, 37]]
theorem step480 : FM06.SeedNumeric.valid 1085280 480 7 allowed words480 = true := by decide +kernel
def words3360 : List (List Nat) := [[11, 13, 47]]
theorem step3360 : FM06.SeedNumeric.valid 1085280 3360 17 allowed words3360 = true := by decide +kernel
def words57120 : List (List Nat) := [[239, 239], [11, 11, 73, 97]]
theorem step57120 : FM06.SeedNumeric.valid 1085280 57120 19 allowed words57120 = true := by decide +kernel
end Q1085280
namespace Q1093950
def allowed : List Nat := [7, 19, 23, 29, 37, 43, 73, 103, 191, 193, 199, 311, 317]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1093950 386 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1093950 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[7], [23]]
theorem step2 : FM06.SeedNumeric.valid 1093950 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 1093950 18 25 allowed words18 = true := by decide +kernel
def words450 : List (List Nat) := [[7, 193], [37, 73]]
theorem step450 : FM06.SeedNumeric.valid 1093950 450 11 allowed words450 = true := by decide +kernel
def words4950 : List (List Nat) := [[199, 199], [191, 311], [19, 43, 103]]
theorem step4950 : FM06.SeedNumeric.valid 1093950 4950 13 allowed words4950 = true := by decide +kernel
def words64350 : List (List Nat) := [[7, 29, 317]]
theorem step64350 : FM06.SeedNumeric.valid 1093950 64350 17 allowed words64350 = true := by decide +kernel
end Q1093950
namespace Q1085370
def allowed : List Nat := [7, 17, 31, 53, 61, 89, 97, 127, 137, 139, 167]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1085370 386 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1085370 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1085370 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[7]]
theorem step6 : FM06.SeedNumeric.valid 1085370 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 1085370 30 121 allowed words30 = true := by decide +kernel
def words3630 : List (List Nat) := [[53, 137]]
theorem step3630 : FM06.SeedNumeric.valid 1085370 3630 13 allowed words3630 = true := by decide +kernel
def words47190 : List (List Nat) := [[7, 97, 139], [89, 127, 167]]
theorem step47190 : FM06.SeedNumeric.valid 1085370 47190 23 allowed words47190 = true := by decide +kernel
end Q1085370
namespace Q1111110
def allowed : List Nat := [17, 19, 29, 31, 43, 97, 211, 239, 277]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1111110 387 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1111110 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1111110 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [43]]
theorem step6 : FM06.SeedNumeric.valid 1111110 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1111110 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 1111110 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 1111110 2310 13 allowed words2310 = true := by decide +kernel
def words30030 : List (List Nat) := [[19, 97, 277]]
theorem step30030 : FM06.SeedNumeric.valid 1111110 30030 37 allowed words30030 = true := by decide +kernel
end Q1111110
namespace Q1115730
def allowed : List Nat := [13, 17, 19, 37, 43, 53, 73, 79, 101, 131, 139, 149, 181, 271, 349]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1115730 387 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1115730 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [17]]
theorem step2 : FM06.SeedNumeric.valid 1115730 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 1115730 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 1115730 90 49 allowed words90 = true := by decide +kernel
def words4410 : List (List Nat) := [[101, 131], [13, 73, 79]]
theorem step4410 : FM06.SeedNumeric.valid 1115730 4410 11 allowed words4410 = true := by decide +kernel
def words48510 : List (List Nat) := [[139, 349], [43, 53, 149]]
theorem step48510 : FM06.SeedNumeric.valid 1115730 48510 23 allowed words48510 = true := by decide +kernel
end Q1115730
namespace Q1101870
def allowed : List Nat := [13, 17, 19, 29, 31, 61, 67, 107, 109, 163, 199, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1101870 387 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1101870 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [17]]
theorem step2 : FM06.SeedNumeric.valid 1101870 2 27 allowed words2 = true := by decide +kernel
def words54 : List (List Nat) := [[109], [163]]
theorem step54 : FM06.SeedNumeric.valid 1101870 54 5 allowed words54 = true := by decide +kernel
def words270 : List (List Nat) := [[271]]
theorem step270 : FM06.SeedNumeric.valid 1101870 270 7 allowed words270 = true := by decide +kernel
def words1890 : List (List Nat) := [[31, 61], [19, 199]]
theorem step1890 : FM06.SeedNumeric.valid 1101870 1890 11 allowed words1890 = true := by decide +kernel
def words20790 : List (List Nat) := [[29, 67, 107]]
theorem step20790 : FM06.SeedNumeric.valid 1101870 20790 53 allowed words20790 = true := by decide +kernel
end Q1101870
namespace Q1120350
def allowed : List Nat := [13, 17, 19, 23, 29, 31, 53, 61, 67, 107, 137, 151, 233, 263, 271, 347]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1120350 387 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1120350 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1120350 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1120350 6 25 allowed words6 = true := by decide +kernel
def words150 : List (List Nat) := [[151], [17, 53]]
theorem step150 : FM06.SeedNumeric.valid 1120350 150 7 allowed words150 = true := by decide +kernel
def words1050 : List (List Nat) := [[23, 137], [31, 271]]
theorem step1050 : FM06.SeedNumeric.valid 1120350 1050 11 allowed words1050 = true := by decide +kernel
def words11550 : List (List Nat) := [[233, 347], [17, 31, 263], [29, 67, 107], [17, 17, 19, 61]]
theorem step11550 : FM06.SeedNumeric.valid 1120350 11550 97 allowed words11550 = true := by decide +kernel
end Q1120350
namespace Q1113840
def allowed : List Nat := [11, 19, 23, 29, 31, 37, 43, 47, 67, 71, 79, 97, 101, 109, 113, 131, 167, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1113840 387 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [23]]
theorem step1 : FM06.SeedNumeric.valid 1113840 1 16 allowed words1 = true := by decide +kernel
def words16 : List (List Nat) := [[97], [113]]
theorem step16 : FM06.SeedNumeric.valid 1113840 16 9 allowed words16 = true := by decide +kernel
def words144 : List (List Nat) := [[31, 79], [37, 109]]
theorem step144 : FM06.SeedNumeric.valid 1113840 144 5 allowed words144 = true := by decide +kernel
def words720 : List (List Nat) := [[11, 131], [43, 67]]
theorem step720 : FM06.SeedNumeric.valid 1113840 720 7 allowed words720 = true := by decide +kernel
def words5040 : List (List Nat) := [[71, 71], [11, 29, 79]]
theorem step5040 : FM06.SeedNumeric.valid 1113840 5040 13 allowed words5040 = true := by decide +kernel
def words65520 : List (List Nat) := [[19, 101, 239], [37, 37, 47, 167]]
theorem step65520 : FM06.SeedNumeric.valid 1113840 65520 17 allowed words65520 = true := by decide +kernel
end Q1113840
namespace Q1108380
def allowed : List Nat := [11, 17, 23, 37, 43, 61, 173, 211, 241, 337]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1108380 387 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 1108380 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 1108380 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 1108380 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 1108380 60 49 allowed words60 = true := by decide +kernel
def words2940 : List (List Nat) := [[17, 173], [61, 241]]
theorem step2940 : FM06.SeedNumeric.valid 1108380 2940 13 allowed words2940 = true := by decide +kernel
def words38220 : List (List Nat) := [[17, 17, 23, 23], [43, 211, 337]]
theorem step38220 : FM06.SeedNumeric.valid 1108380 38220 29 allowed words38220 = true := by decide +kernel
end Q1108380
namespace Q1119300
def allowed : List Nat := [11, 17, 31, 37, 53, 97, 149, 191, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1119300 387 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 1119300 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 1119300 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 1119300 12 25 allowed words12 = true := by decide +kernel
def words300 : List (List Nat) := [[17, 53]]
theorem step300 : FM06.SeedNumeric.valid 1119300 300 7 allowed words300 = true := by decide +kernel
def words2100 : List (List Nat) := [[11, 191], [31, 271]]
theorem step2100 : FM06.SeedNumeric.valid 1119300 2100 13 allowed words2100 = true := by decide +kernel
def words27300 : List (List Nat) := [[17, 97, 149]]
theorem step27300 : FM06.SeedNumeric.valid 1119300 27300 41 allowed words27300 = true := by decide +kernel
end Q1119300
namespace Q1106700
def allowed : List Nat := [11, 13, 19, 29, 37, 41, 73, 79, 97, 191, 353]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1106700 387 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 1106700 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 1106700 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 1106700 12 25 allowed words12 = true := by decide +kernel
def words300 : List (List Nat) := [[19, 79]]
theorem step300 : FM06.SeedNumeric.valid 1106700 300 7 allowed words300 = true := by decide +kernel
def words2100 : List (List Nat) := [[11, 191]]
theorem step2100 : FM06.SeedNumeric.valid 1106700 2100 17 allowed words2100 = true := by decide +kernel
def words35700 : List (List Nat) := [[37, 41, 353], [11, 11, 73, 97]]
theorem step35700 : FM06.SeedNumeric.valid 1106700 35700 31 allowed words35700 = true := by decide +kernel
end Q1106700
namespace Q1101240
def allowed : List Nat := [11, 13, 17, 41, 43, 67, 71, 73, 103, 131, 193, 229, 367]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1101240 387 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [13]]
theorem step1 : FM06.SeedNumeric.valid 1101240 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17], [41]]
theorem step8 : FM06.SeedNumeric.valid 1101240 8 9 allowed words8 = true := by decide +kernel
def words72 : List (List Nat) := [[73]]
theorem step72 : FM06.SeedNumeric.valid 1101240 72 5 allowed words72 = true := by decide +kernel
def words360 : List (List Nat) := [[11, 131], [43, 67]]
theorem step360 : FM06.SeedNumeric.valid 1101240 360 7 allowed words360 = true := by decide +kernel
def words2520 : List (List Nat) := [[71, 71], [103, 367]]
theorem step2520 : FM06.SeedNumeric.valid 1101240 2520 19 allowed words2520 = true := by decide +kernel
def words47880 : List (List Nat) := [[17, 43, 131], [13, 193, 229]]
theorem step47880 : FM06.SeedNumeric.valid 1101240 47880 23 allowed words47880 = true := by decide +kernel
end Q1101240
namespace Q1113210
def allowed : List Nat := [11, 23, 53, 107, 109, 127, 163, 251, 271, 367, 379]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1113210 387 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1113210 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1113210 2 27 allowed words2 = true := by decide +kernel
def words54 : List (List Nat) := [[109], [163]]
theorem step54 : FM06.SeedNumeric.valid 1113210 54 5 allowed words54 = true := by decide +kernel
def words270 : List (List Nat) := [[271]]
theorem step270 : FM06.SeedNumeric.valid 1113210 270 7 allowed words270 = true := by decide +kernel
def words1890 : List (List Nat) := [[53, 107], [11, 23, 127]]
theorem step1890 : FM06.SeedNumeric.valid 1113210 1890 19 allowed words1890 = true := by decide +kernel
def words35910 : List (List Nat) := [[379, 379], [23, 251, 367]]
theorem step35910 : FM06.SeedNumeric.valid 1113210 35910 31 allowed words35910 = true := by decide +kernel
end Q1113210
namespace Q1119690
def allowed : List Nat := [7, 17, 19, 31, 43, 47, 53, 67, 83, 107, 109, 127, 163, 179, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1119690 387 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1119690 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[7], [17]]
theorem step2 : FM06.SeedNumeric.valid 1119690 2 27 allowed words2 = true := by decide +kernel
def words54 : List (List Nat) := [[109], [163]]
theorem step54 : FM06.SeedNumeric.valid 1119690 54 5 allowed words54 = true := by decide +kernel
def words270 : List (List Nat) := [[271]]
theorem step270 : FM06.SeedNumeric.valid 1119690 270 11 allowed words270 = true := by decide +kernel
def words2970 : List (List Nat) := [[7, 19, 67]]
theorem step2970 : FM06.SeedNumeric.valid 1119690 2970 13 allowed words2970 = true := by decide +kernel
def words38610 : List (List Nat) := [[31, 47, 53], [7, 17, 43, 83], [107, 127, 179]]
theorem step38610 : FM06.SeedNumeric.valid 1119690 38610 29 allowed words38610 = true := by decide +kernel
end Q1119690
namespace Q1141140
def allowed : List Nat := [17, 23, 29, 31, 37, 43, 61, 83, 127, 137, 151, 167, 193, 263, 359]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1141140 388 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[23]]
theorem step1 : FM06.SeedNumeric.valid 1141140 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 1141140 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 1141140 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 1141140 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[29, 29], [37, 193]]
theorem step420 : FM06.SeedNumeric.valid 1141140 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem step4620 : FM06.SeedNumeric.valid 1141140 4620 13 allowed words4620 = true := by decide +kernel
def words60060 : List (List Nat) := [[37, 43, 151], [127, 137, 359]]
theorem step60060 : FM06.SeedNumeric.valid 1141140 60060 19 allowed words60060 = true := by decide +kernel
end Q1141140
namespace Q1138830
def allowed : List Nat := [13, 23, 31, 47, 83, 151, 167, 173, 211, 227]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1138830 388 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1138830 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 1138830 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1138830 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1138830 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 1138830 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[83, 167]]
theorem step2310 : FM06.SeedNumeric.valid 1138830 2310 17 allowed words2310 = true := by decide +kernel
def words39270 : List (List Nat) := [[173, 227], [47, 83, 151]]
theorem step39270 : FM06.SeedNumeric.valid 1138830 39270 29 allowed words39270 = true := by decide +kernel
end Q1138830
namespace Q1136520
def allowed : List Nat := [13, 17, 19, 23, 31, 47, 59, 71, 73, 97, 109, 263, 313]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1136520 388 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 1136520 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17], [97]]
theorem step8 : FM06.SeedNumeric.valid 1136520 8 9 allowed words8 = true := by decide +kernel
def words72 : List (List Nat) := [[73]]
theorem step72 : FM06.SeedNumeric.valid 1136520 72 5 allowed words72 = true := by decide +kernel
def words360 : List (List Nat) := [[19, 19], [23, 47]]
theorem step360 : FM06.SeedNumeric.valid 1136520 360 7 allowed words360 = true := by decide +kernel
def words2520 : List (List Nat) := [[71, 71], [13, 23, 59]]
theorem step2520 : FM06.SeedNumeric.valid 1136520 2520 11 allowed words2520 = true := by decide +kernel
def words27720 : List (List Nat) := [[17, 31, 263], [13, 109, 313]]
theorem step27720 : FM06.SeedNumeric.valid 1136520 27720 41 allowed words27720 = true := by decide +kernel
end Q1136520
namespace Q1127280
def allowed : List Nat := [13, 17, 19, 31, 37, 41, 43, 97, 109, 151, 241, 271, 313]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1127280 388 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 1127280 1 16 allowed words1 = true := by decide +kernel
def words16 : List (List Nat) := [[17]]
theorem step16 : FM06.SeedNumeric.valid 1127280 16 3 allowed words16 = true := by decide +kernel
def words48 : List (List Nat) := [[97]]
theorem step48 : FM06.SeedNumeric.valid 1127280 48 5 allowed words48 = true := by decide +kernel
def words240 : List (List Nat) := [[241]]
theorem step240 : FM06.SeedNumeric.valid 1127280 240 7 allowed words240 = true := by decide +kernel
def words1680 : List (List Nat) := [[41, 41], [31, 271]]
theorem step1680 : FM06.SeedNumeric.valid 1127280 1680 11 allowed words1680 = true := by decide +kernel
def words18480 : List (List Nat) := [[37, 43, 151], [13, 109, 313]]
theorem step18480 : FM06.SeedNumeric.valid 1127280 18480 61 allowed words18480 = true := by decide +kernel
end Q1127280
namespace Q1130220
def allowed : List Nat := [11, 17, 19, 29, 37, 73, 89, 97, 109, 149, 157, 199, 313]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1130220 388 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 1130220 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17], [29]]
theorem step4 : FM06.SeedNumeric.valid 1130220 4 27 allowed words4 = true := by decide +kernel
def words108 : List (List Nat) := [[109], [17, 89]]
theorem step108 : FM06.SeedNumeric.valid 1130220 108 5 allowed words108 = true := by decide +kernel
def words540 : List (List Nat) := [[37, 73], [29, 149]]
theorem step540 : FM06.SeedNumeric.valid 1130220 540 7 allowed words540 = true := by decide +kernel
def words3780 : List (List Nat) := [[19, 199]]
theorem step3780 : FM06.SeedNumeric.valid 1130220 3780 13 allowed words3780 = true := by decide +kernel
def words49140 : List (List Nat) := [[157, 313], [17, 97, 149]]
theorem step49140 : FM06.SeedNumeric.valid 1130220 49140 23 allowed words49140 = true := by decide +kernel
end Q1130220
namespace Q1127490
def allowed : List Nat := [11, 17, 19, 31, 37, 41, 47, 61, 107, 173, 251]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1127490 388 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1127490 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1127490 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 1127490 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 1127490 30 49 allowed words30 = true := by decide +kernel
def words1470 : List (List Nat) := [[17, 173], [41, 251]]
theorem step1470 : FM06.SeedNumeric.valid 1127490 1470 13 allowed words1470 = true := by decide +kernel
def words19110 : List (List Nat) := [[19, 47, 107]]
theorem step19110 : FM06.SeedNumeric.valid 1127490 19110 59 allowed words19110 = true := by decide +kernel
end Q1127490
namespace Q1132950
def allowed : List Nat := [11, 17, 19, 31, 37, 41, 73, 151, 191, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1132950 388 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1132950 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1132950 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 1132950 6 25 allowed words6 = true := by decide +kernel
def words150 : List (List Nat) := [[151], [11, 41]]
theorem step150 : FM06.SeedNumeric.valid 1132950 150 7 allowed words150 = true := by decide +kernel
def words1050 : List (List Nat) := [[11, 191], [31, 271]]
theorem step1050 : FM06.SeedNumeric.valid 1132950 1050 13 allowed words1050 = true := by decide +kernel
def words13650 : List (List Nat) := [[11, 17, 73]]
theorem step13650 : FM06.SeedNumeric.valid 1132950 13650 83 allowed words13650 = true := by decide +kernel
end Q1132950
namespace Q1120560
def allowed : List Nat := [11, 13, 17, 37, 41, 47, 97, 241]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1120560 388 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [13]]
theorem step1 : FM06.SeedNumeric.valid 1120560 1 16 allowed words1 = true := by decide +kernel
def words16 : List (List Nat) := [[17]]
theorem step16 : FM06.SeedNumeric.valid 1120560 16 3 allowed words16 = true := by decide +kernel
def words48 : List (List Nat) := [[97]]
theorem step48 : FM06.SeedNumeric.valid 1120560 48 5 allowed words48 = true := by decide +kernel
def words240 : List (List Nat) := [[241]]
theorem step240 : FM06.SeedNumeric.valid 1120560 240 7 allowed words240 = true := by decide +kernel
def words1680 : List (List Nat) := [[41, 41], [11, 13, 47]]
theorem step1680 : FM06.SeedNumeric.valid 1120560 1680 23 allowed words1680 = true := by decide +kernel
def words38640 : List (List Nat) := [[13, 37, 241]]
theorem step38640 : FM06.SeedNumeric.valid 1120560 38640 29 allowed words38640 = true := by decide +kernel
end Q1120560
namespace Q1145760
def allowed : List Nat := [13, 17, 19, 37, 53, 59, 67, 89, 97, 109, 113, 137, 257, 313, 317]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1145760 389 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 1145760 1 32 allowed words1 = true := by decide +kernel
def words32 : List (List Nat) := [[257]]
theorem step32 : FM06.SeedNumeric.valid 1145760 32 3 allowed words32 = true := by decide +kernel
def words96 : List (List Nat) := [[97]]
theorem step96 : FM06.SeedNumeric.valid 1145760 96 5 allowed words96 = true := by decide +kernel
def words480 : List (List Nat) := [[13, 37]]
theorem step480 : FM06.SeedNumeric.valid 1145760 480 7 allowed words480 = true := by decide +kernel
def words3360 : List (List Nat) := [[53, 317], [17, 59, 67]]
theorem step3360 : FM06.SeedNumeric.valid 1145760 3360 11 allowed words3360 = true := by decide +kernel
def words36960 : List (List Nat) := [[13, 109, 313], [13, 17, 37, 113], [89, 97, 137]]
theorem step36960 : FM06.SeedNumeric.valid 1145760 36960 31 allowed words36960 = true := by decide +kernel
end Q1145760
namespace Q1148070
def allowed : List Nat := [13, 17, 31, 41, 61, 103, 139, 157, 173, 233, 251, 347, 349]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1148070 389 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1148070 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1148070 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1148070 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 1148070 30 49 allowed words30 = true := by decide +kernel
def words1470 : List (List Nat) := [[17, 173], [41, 251]]
theorem step1470 : FM06.SeedNumeric.valid 1148070 1470 11 allowed words1470 = true := by decide +kernel
def words16170 : List (List Nat) := [[103, 157], [139, 349], [233, 347]]
theorem step16170 : FM06.SeedNumeric.valid 1148070 16170 71 allowed words16170 = true := by decide +kernel
end Q1148070
namespace Q1150380
def allowed : List Nat := [13, 17, 19, 31, 37, 97, 181, 263]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1150380 389 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 1150380 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[13], [17]]
theorem step4 : FM06.SeedNumeric.valid 1150380 4 9 allowed words4 = true := by decide +kernel
def words36 : List (List Nat) := [[37]]
theorem step36 : FM06.SeedNumeric.valid 1150380 36 5 allowed words36 = true := by decide +kernel
def words180 : List (List Nat) := [[181], [19, 19]]
theorem step180 : FM06.SeedNumeric.valid 1150380 180 7 allowed words180 = true := by decide +kernel
def words1260 : List (List Nat) := [[13, 97]]
theorem step1260 : FM06.SeedNumeric.valid 1150380 1260 11 allowed words1260 = true := by decide +kernel
def words13860 : List (List Nat) := [[17, 31, 263]]
theorem step13860 : FM06.SeedNumeric.valid 1150380 13860 83 allowed words13860 = true := by decide +kernel
end Q1150380
namespace Q1160250
def allowed : List Nat := [11, 19, 29, 37, 59, 79, 89, 251, 281, 389]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1160250 389 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1160250 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1160250 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 1160250 6 125 allowed words6 = true := by decide +kernel
def words750 : List (List Nat) := [[19, 79]]
theorem step750 : FM06.SeedNumeric.valid 1160250 750 7 allowed words750 = true := by decide +kernel
def words5250 : List (List Nat) := [[59, 89], [251, 251], [19, 59, 281]]
theorem step5250 : FM06.SeedNumeric.valid 1160250 5250 13 allowed words5250 = true := by decide +kernel
def words68250 : List (List Nat) := [[11, 11, 29, 389]]
theorem step68250 : FM06.SeedNumeric.valid 1160250 68250 17 allowed words68250 = true := by decide +kernel
end Q1160250
namespace Q1154790
def allowed : List Nat := [11, 31, 61, 109, 157, 163, 271, 313]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1154790 389 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1154790 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1154790 2 27 allowed words2 = true := by decide +kernel
def words54 : List (List Nat) := [[109], [163]]
theorem step54 : FM06.SeedNumeric.valid 1154790 54 5 allowed words54 = true := by decide +kernel
def words270 : List (List Nat) := [[271]]
theorem step270 : FM06.SeedNumeric.valid 1154790 270 7 allowed words270 = true := by decide +kernel
def words1890 : List (List Nat) := [[31, 61]]
theorem step1890 : FM06.SeedNumeric.valid 1154790 1890 13 allowed words1890 = true := by decide +kernel
def words24570 : List (List Nat) := [[157, 313]]
theorem step24570 : FM06.SeedNumeric.valid 1154790 24570 47 allowed words24570 = true := by decide +kernel
end Q1154790
end FM06.Lower.C4
