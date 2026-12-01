import LowerSeedArithmetic
namespace FM06.Lower.C5
open Ankeny.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q2102100
def allowed : List Nat := [17, 19, 29, 37, 53, 61, 73, 109, 131, 137, 241, 419]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2102100 423 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 2102100 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 2102100 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 2102100 12 25 allowed words12 = true := by decide +kernel
def words300 : List (List Nat) := [[17, 53], [37, 73]]
theorem step300 : FM06.SeedNumeric.valid 2102100 300 49 allowed words300 = true := by decide +kernel
def words14700 : List (List Nat) := [[61, 241], [29, 37, 137]]
theorem step14700 : FM06.SeedNumeric.valid 2102100 14700 11 allowed words14700 = true := by decide +kernel
def words161700 : List (List Nat) := [[109, 131, 419]]
theorem step161700 : FM06.SeedNumeric.valid 2102100 161700 13 allowed words161700 = true := by decide +kernel
end Q2102100
namespace Q2106720
def allowed : List Nat := [13, 17, 23, 31, 37, 41, 43, 53, 67, 73, 97, 109, 167, 191, 227, 257, 281, 313, 353]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2106720 423 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [23]]
theorem step1 : FM06.SeedNumeric.valid 2106720 1 32 allowed words1 = true := by decide +kernel
def words32 : List (List Nat) := [[97], [257]]
theorem step32 : FM06.SeedNumeric.valid 2106720 32 9 allowed words32 = true := by decide +kernel
def words288 : List (List Nat) := [[17, 17], [37, 109]]
theorem step288 : FM06.SeedNumeric.valid 2106720 288 5 allowed words288 = true := by decide +kernel
def words1440 : List (List Nat) := [[43, 67], [41, 281]]
theorem step1440 : FM06.SeedNumeric.valid 2106720 1440 7 allowed words1440 = true := by decide +kernel
def words10080 : List (List Nat) := [[257, 353], [31, 53, 227]]
theorem step10080 : FM06.SeedNumeric.valid 2106720 10080 11 allowed words10080 = true := by decide +kernel
def words110880 : List (List Nat) := [[13, 109, 313], [73, 167, 191]]
theorem step110880 : FM06.SeedNumeric.valid 2106720 110880 19 allowed words110880 = true := by decide +kernel
end Q2106720
namespace Q2102730
def allowed : List Nat := [11, 13, 23, 37, 47, 61, 71, 109, 127, 149, 157, 193, 211, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2102730 423 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2102730 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 2102730 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 2102730 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[61]]
theorem step30 : FM06.SeedNumeric.valid 2102730 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2102730 210 17 allowed words210 = true := by decide +kernel
def words3570 : List (List Nat) := [[37, 193], [11, 23, 127]]
theorem step3570 : FM06.SeedNumeric.valid 2102730 3570 19 allowed words3570 = true := by decide +kernel
def words67830 : List (List Nat) := [[71, 109, 149], [47, 157, 239]]
theorem step67830 : FM06.SeedNumeric.valid 2102730 67830 31 allowed words67830 = true := by decide +kernel
end Q2102730
namespace Q2132130
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 97, 151, 211, 239, 277]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2132130 424 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2132130 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 2132130 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 2132130 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2132130 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2132130 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 2132130 2310 13 allowed words2310 = true := by decide +kernel
def words30030 : List (List Nat) := [[37, 43, 151], [19, 97, 277]]
theorem step30030 : FM06.SeedNumeric.valid 2132130 30030 71 allowed words30030 = true := by decide +kernel
end Q2132130
namespace Q2120580
def allowed : List Nat := [13, 19, 29, 53, 71, 89, 109, 151, 173, 193, 227, 229, 233, 251, 257, 277, 281, 349, 353, 409]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2120580 424 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 2120580 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[13], [29]]
theorem step4 : FM06.SeedNumeric.valid 2120580 4 81 allowed words4 = true := by decide +kernel
def words324 : List (List Nat) := [[13, 349]]
theorem step324 : FM06.SeedNumeric.valid 2120580 324 5 allowed words324 = true := by decide +kernel
def words1620 : List (List Nat) := [[71, 251], [193, 277]]
theorem step1620 : FM06.SeedNumeric.valid 2120580 1620 7 allowed words1620 = true := by decide +kernel
def words11340 : List (List Nat) := [[257, 353], [53, 53, 109]]
theorem step11340 : FM06.SeedNumeric.valid 2120580 11340 11 allowed words11340 = true := by decide +kernel
def words124740 : List (List Nat) := [[173, 229, 233], [89, 281, 409], [151, 227, 353]]
theorem step124740 : FM06.SeedNumeric.valid 2120580 124740 17 allowed words124740 = true := by decide +kernel
end Q2120580
namespace Q2125200
def allowed : List Nat := [13, 17, 19, 31, 37, 79, 97, 107, 113, 271, 277, 317]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2125200 424 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 2125200 1 16 allowed words1 = true := by decide +kernel
def words16 : List (List Nat) := [[17]]
theorem step16 : FM06.SeedNumeric.valid 2125200 16 3 allowed words16 = true := by decide +kernel
def words48 : List (List Nat) := [[97]]
theorem step48 : FM06.SeedNumeric.valid 2125200 48 25 allowed words48 = true := by decide +kernel
def words1200 : List (List Nat) := [[13, 277]]
theorem step1200 : FM06.SeedNumeric.valid 2125200 1200 7 allowed words1200 = true := by decide +kernel
def words8400 : List (List Nat) := [[31, 271]]
theorem step8400 : FM06.SeedNumeric.valid 2125200 8400 11 allowed words8400 = true := by decide +kernel
def words92400 : List (List Nat) := [[13, 17, 37, 113], [79, 107, 317]]
theorem step92400 : FM06.SeedNumeric.valid 2125200 92400 23 allowed words92400 = true := by decide +kernel
end Q2125200
namespace Q2134860
def allowed : List Nat := [11, 29, 37, 43, 47, 61, 67, 127, 157, 163, 239, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2134860 424 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 2134860 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 2134860 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 2134860 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 2134860 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [29, 29]]
theorem step420 : FM06.SeedNumeric.valid 2134860 420 13 allowed words420 = true := by decide +kernel
def words5460 : List (List Nat) := [[43, 127], [67, 163]]
theorem step5460 : FM06.SeedNumeric.valid 2134860 5460 17 allowed words5460 = true := by decide +kernel
def words92820 : List (List Nat) := [[47, 157, 239]]
theorem step92820 : FM06.SeedNumeric.valid 2134860 92820 23 allowed words92820 = true := by decide +kernel
end Q2134860
namespace Q2126670
def allowed : List Nat := [11, 31, 37, 43, 67, 127, 131, 163, 211, 281, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2126670 424 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2126670 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 2126670 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[37]]
theorem step6 : FM06.SeedNumeric.valid 2126670 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2126670 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 2126670 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem step2730 : FM06.SeedNumeric.valid 2126670 2730 19 allowed words2730 = true := by decide +kernel
def words51870 : List (List Nat) := [[31, 131, 281]]
theorem step51870 : FM06.SeedNumeric.valid 2126670 51870 41 allowed words51870 = true := by decide +kernel
end Q2126670
namespace Q2114970
def allowed : List Nat := [7, 19, 23, 31, 37, 47, 53, 61, 97, 109, 211, 277, 331, 401]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2114970 424 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2114970 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 2114970 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[7]]
theorem step6 : FM06.SeedNumeric.valid 2114970 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 2114970 30 11 allowed words30 = true := by decide +kernel
def words330 : List (List Nat) := [[331]]
theorem step330 : FM06.SeedNumeric.valid 2114970 330 13 allowed words330 = true := by decide +kernel
def words4290 : List (List Nat) := [[61, 211], [31, 47, 53]]
theorem step4290 : FM06.SeedNumeric.valid 2114970 4290 17 allowed words4290 = true := by decide +kernel
def words72930 : List (List Nat) := [[19, 97, 277], [7, 31, 37, 109], [7, 23, 61, 401]]
theorem step72930 : FM06.SeedNumeric.valid 2114970 72930 29 allowed words72930 = true := by decide +kernel
end Q2114970
namespace Q2162160
def allowed : List Nat := [17, 19, 23, 29, 41, 43, 71, 97, 137, 149, 157, 173, 269, 271, 293, 317]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2162160 425 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19], [23]]
theorem step1 : FM06.SeedNumeric.valid 2162160 1 16 allowed words1 = true := by decide +kernel
def words16 : List (List Nat) := [[17], [97]]
theorem step16 : FM06.SeedNumeric.valid 2162160 16 27 allowed words16 = true := by decide +kernel
def words432 : List (List Nat) := [[41, 137]]
theorem step432 : FM06.SeedNumeric.valid 2162160 432 5 allowed words432 = true := by decide +kernel
def words2160 : List (List Nat) := [[29, 149], [293, 317]]
theorem step2160 : FM06.SeedNumeric.valid 2162160 2160 7 allowed words2160 = true := by decide +kernel
def words15120 : List (List Nat) := [[19, 23, 173], [19, 71, 269]]
theorem step15120 : FM06.SeedNumeric.valid 2162160 15120 11 allowed words15120 = true := by decide +kernel
def words166320 : List (List Nat) := [[43, 157, 271], [17, 19, 19, 29, 157]]
theorem step166320 : FM06.SeedNumeric.valid 2162160 166320 13 allowed words166320 = true := by decide +kernel
end Q2162160
namespace Q2159850
def allowed : List Nat := [13, 19, 23, 29, 31, 79, 107, 109, 137, 151, 191, 271, 373]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2159850 425 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2159850 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 2159850 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 2159850 6 25 allowed words6 = true := by decide +kernel
def words150 : List (List Nat) := [[151], [19, 79]]
theorem step150 : FM06.SeedNumeric.valid 2159850 150 7 allowed words150 = true := by decide +kernel
def words1050 : List (List Nat) := [[23, 137], [31, 271]]
theorem step1050 : FM06.SeedNumeric.valid 2159850 1050 121 allowed words1050 = true := by decide +kernel
def words127050 : List (List Nat) := [[29, 29, 79, 109], [107, 191, 373]]
theorem step127050 : FM06.SeedNumeric.valid 2159850 127050 17 allowed words127050 = true := by decide +kernel
end Q2159850
namespace Q2150610
def allowed : List Nat := [13, 17, 31, 41, 43, 53, 61, 149, 251]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2150610 425 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2150610 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 2150610 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 2150610 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 2150610 30 343 allowed words30 = true := by decide +kernel
def words10290 : List (List Nat) := [[41, 251]]
theorem step10290 : FM06.SeedNumeric.valid 2150610 10290 11 allowed words10290 = true := by decide +kernel
def words113190 : List (List Nat) := [[43, 53, 149]]
theorem step113190 : FM06.SeedNumeric.valid 2150610 113190 19 allowed words113190 = true := by decide +kernel
end Q2150610
namespace Q2178330
def allowed : List Nat := [13, 17, 29, 31, 61, 67, 83, 137, 167, 211, 239, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2178330 425 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2178330 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 2178330 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 2178330 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2178330 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2178330 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem step2310 : FM06.SeedNumeric.valid 2178330 2310 23 allowed words2310 = true := by decide +kernel
def words53130 : List (List Nat) := [[13, 61, 67], [83, 137, 271]]
theorem step53130 : FM06.SeedNumeric.valid 2178330 53130 41 allowed words53130 = true := by decide +kernel
end Q2178330
namespace Q2192190
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 97, 151, 211, 239, 277]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2192190 426 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2192190 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 2192190 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 2192190 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2192190 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2192190 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 2192190 2310 13 allowed words2310 = true := by decide +kernel
def words30030 : List (List Nat) := [[37, 43, 151], [19, 97, 277]]
theorem step30030 : FM06.SeedNumeric.valid 2192190 30030 73 allowed words30030 = true := by decide +kernel
end Q2192190
namespace Q2199120
def allowed : List Nat := [13, 19, 31, 37, 47, 59, 73, 83, 97, 113, 167, 191, 241, 347, 349]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2199120 426 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 2199120 1 16 allowed words1 = true := by decide +kernel
def words16 : List (List Nat) := [[113]]
theorem step16 : FM06.SeedNumeric.valid 2199120 16 3 allowed words16 = true := by decide +kernel
def words48 : List (List Nat) := [[97]]
theorem step48 : FM06.SeedNumeric.valid 2199120 48 5 allowed words48 = true := by decide +kernel
def words240 : List (List Nat) := [[241]]
theorem step240 : FM06.SeedNumeric.valid 2199120 240 49 allowed words240 = true := by decide +kernel
def words11760 : List (List Nat) := [[31, 47, 113], [37, 59, 167]]
theorem step11760 : FM06.SeedNumeric.valid 2199120 11760 11 allowed words11760 = true := by decide +kernel
def words129360 : List (List Nat) := [[13, 13, 83, 83], [73, 167, 191], [47, 347, 349]]
theorem step129360 : FM06.SeedNumeric.valid 2199120 129360 17 allowed words129360 = true := by decide +kernel
end Q2199120
namespace Q2194500
def allowed : List Nat := [13, 17, 23, 37, 53, 101, 109, 113, 353, 379, 401]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2194500 426 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[23]]
theorem step1 : FM06.SeedNumeric.valid 2194500 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 2194500 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 2194500 12 125 allowed words12 = true := by decide +kernel
def words1500 : List (List Nat) := [[17, 353], [101, 401]]
theorem step1500 : FM06.SeedNumeric.valid 2194500 1500 7 allowed words1500 = true := by decide +kernel
def words10500 : List (List Nat) := [[17, 17, 109]]
theorem step10500 : FM06.SeedNumeric.valid 2194500 10500 11 allowed words10500 = true := by decide +kernel
def words115500 : List (List Nat) := [[23, 53, 379], [13, 17, 37, 113]]
theorem step115500 : FM06.SeedNumeric.valid 2194500 115500 19 allowed words115500 = true := by decide +kernel
end Q2194500
namespace Q2181270
def allowed : List Nat := [11, 19, 31, 37, 43, 53, 67, 71, 97, 127, 163, 211, 277, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2181270 426 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2181270 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 2181270 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 2181270 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2181270 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 2181270 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem step2730 : FM06.SeedNumeric.valid 2181270 2730 17 allowed words2730 = true := by decide +kernel
def words46410 : List (List Nat) := [[37, 53, 71], [19, 97, 277]]
theorem step46410 : FM06.SeedNumeric.valid 2181270 46410 47 allowed words46410 = true := by decide +kernel
end Q2181270
namespace Q2222220
def allowed : List Nat := [17, 19, 23, 31, 61, 73, 83, 131, 167, 199, 263, 281, 409, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2222220 427 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 2222220 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 2222220 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[73]]
theorem step12 : FM06.SeedNumeric.valid 2222220 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 2222220 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [19, 199]]
theorem step420 : FM06.SeedNumeric.valid 2222220 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem step4620 : FM06.SeedNumeric.valid 2222220 4620 13 allowed words4620 = true := by decide +kernel
def words60060 : List (List Nat) := [[23, 83, 409], [31, 131, 281]]
theorem step60060 : FM06.SeedNumeric.valid 2222220 60060 37 allowed words60060 = true := by decide +kernel
end Q2222220
namespace Q2252250
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 43, 71, 109, 157]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2252250 427 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2252250 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17], [23]]
theorem step2 : FM06.SeedNumeric.valid 2252250 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 2252250 18 125 allowed words18 = true := by decide +kernel
def words2250 : List (List Nat) := [[43, 157]]
theorem step2250 : FM06.SeedNumeric.valid 2252250 2250 7 allowed words2250 = true := by decide +kernel
def words15750 : List (List Nat) := [[17, 17, 109]]
theorem step15750 : FM06.SeedNumeric.valid 2252250 15750 11 allowed words15750 = true := by decide +kernel
def words173250 : List (List Nat) := [[19, 29, 31, 71]]
theorem step173250 : FM06.SeedNumeric.valid 2252250 173250 13 allowed words173250 = true := by decide +kernel
end Q2252250
namespace Q2238390
def allowed : List Nat := [13, 23, 29, 37, 47, 83, 97, 151, 181, 239, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2238390 427 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2238390 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [23]]
theorem step2 : FM06.SeedNumeric.valid 2238390 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[37]]
theorem step18 : FM06.SeedNumeric.valid 2238390 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 2238390 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[13, 97]]
theorem step630 : FM06.SeedNumeric.valid 2238390 630 11 allowed words630 = true := by decide +kernel
def words6930 : List (List Nat) := [[29, 239]]
theorem step6930 : FM06.SeedNumeric.valid 2238390 6930 17 allowed words6930 = true := by decide +kernel
def words117810 : List (List Nat) := [[47, 83, 151]]
theorem step117810 : FM06.SeedNumeric.valid 2238390 117810 19 allowed words117810 = true := by decide +kernel
end Q2238390
namespace Q2227680
def allowed : List Nat := [11, 23, 37, 43, 47, 67, 97, 109, 131, 167, 257, 353]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2227680 427 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [23]]
theorem step1 : FM06.SeedNumeric.valid 2227680 1 32 allowed words1 = true := by decide +kernel
def words32 : List (List Nat) := [[97], [257]]
theorem step32 : FM06.SeedNumeric.valid 2227680 32 9 allowed words32 = true := by decide +kernel
def words288 : List (List Nat) := [[37, 109]]
theorem step288 : FM06.SeedNumeric.valid 2227680 288 5 allowed words288 = true := by decide +kernel
def words1440 : List (List Nat) := [[11, 131], [43, 67]]
theorem step1440 : FM06.SeedNumeric.valid 2227680 1440 7 allowed words1440 = true := by decide +kernel
def words10080 : List (List Nat) := [[257, 353]]
theorem step10080 : FM06.SeedNumeric.valid 2227680 10080 13 allowed words10080 = true := by decide +kernel
def words131040 : List (List Nat) := [[37, 37, 47, 167]]
theorem step131040 : FM06.SeedNumeric.valid 2227680 131040 17 allowed words131040 = true := by decide +kernel
end Q2227680
namespace Q2230410
def allowed : List Nat := [11, 29, 31, 37, 41, 67, 131, 163, 211, 281, 349, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2230410 427 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2230410 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 2230410 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[37]]
theorem step6 : FM06.SeedNumeric.valid 2230410 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2230410 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 2230410 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[67, 163]]
theorem step2730 : FM06.SeedNumeric.valid 2230410 2730 19 allowed words2730 = true := by decide +kernel
def words51870 : List (List Nat) := [[29, 41, 349], [31, 131, 281]]
theorem step51870 : FM06.SeedNumeric.valid 2230410 51870 43 allowed words51870 = true := by decide +kernel
end Q2230410
namespace Q2282280
def allowed : List Nat := [17, 23, 29, 31, 37, 43, 73, 127, 137, 151, 241, 263, 271, 359, 419]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2282280 428 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[23], [29]]
theorem step1 : FM06.SeedNumeric.valid 2282280 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17]]
theorem step8 : FM06.SeedNumeric.valid 2282280 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 2282280 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[241]]
theorem step120 : FM06.SeedNumeric.valid 2282280 120 7 allowed words120 = true := by decide +kernel
def words840 : List (List Nat) := [[29, 29], [31, 271]]
theorem step840 : FM06.SeedNumeric.valid 2282280 840 11 allowed words840 = true := by decide +kernel
def words9240 : List (List Nat) := [[17, 31, 263], [419, 419]]
theorem step9240 : FM06.SeedNumeric.valid 2282280 9240 13 allowed words9240 = true := by decide +kernel
def words120120 : List (List Nat) := [[37, 43, 151], [127, 137, 359]]
theorem step120120 : FM06.SeedNumeric.valid 2282280 120120 19 allowed words120120 = true := by decide +kernel
end Q2282280
namespace Q2277660
def allowed : List Nat := [13, 19, 41, 59, 61, 79, 83, 97, 167, 263, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2277660 428 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 2277660 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[41]]
theorem step4 : FM06.SeedNumeric.valid 2277660 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 2277660 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 2277660 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 2277660 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167]]
theorem step4620 : FM06.SeedNumeric.valid 2277660 4620 17 allowed words4620 = true := by decide +kernel
def words78540 : List (List Nat) := [[19, 19, 59, 59], [13, 41, 79, 263]]
theorem step78540 : FM06.SeedNumeric.valid 2277660 78540 29 allowed words78540 = true := by decide +kernel
end Q2277660
namespace Q2284590
def allowed : List Nat := [13, 17, 29, 31, 61, 67, 83, 167, 211, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2284590 428 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2284590 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 2284590 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 2284590 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2284590 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2284590 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem step2310 : FM06.SeedNumeric.valid 2284590 2310 23 allowed words2310 = true := by decide +kernel
def words53130 : List (List Nat) := [[13, 61, 67]]
theorem step53130 : FM06.SeedNumeric.valid 2284590 53130 43 allowed words53130 = true := by decide +kernel
end Q2284590
namespace Q2260830
def allowed : List Nat := [7, 19, 23, 29, 61, 79, 97, 191, 211, 277, 317, 331]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2260830 428 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2260830 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 2260830 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[7]]
theorem step6 : FM06.SeedNumeric.valid 2260830 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[61]]
theorem step30 : FM06.SeedNumeric.valid 2260830 30 11 allowed words30 = true := by decide +kernel
def words330 : List (List Nat) := [[331]]
theorem step330 : FM06.SeedNumeric.valid 2260830 330 13 allowed words330 = true := by decide +kernel
def words4290 : List (List Nat) := [[61, 211], [7, 29, 317]]
theorem step4290 : FM06.SeedNumeric.valid 2260830 4290 17 allowed words4290 = true := by decide +kernel
def words72930 : List (List Nat) := [[29, 79, 191], [19, 97, 277]]
theorem step72930 : FM06.SeedNumeric.valid 2260830 72930 31 allowed words72930 = true := by decide +kernel
end Q2260830
namespace Q2312310
def allowed : List Nat := [17, 19, 31, 37, 41, 59, 61, 157, 173, 251, 277, 389, 409]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2312310 429 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2312310 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 2312310 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 2312310 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 2312310 30 49 allowed words30 = true := by decide +kernel
def words1470 : List (List Nat) := [[17, 173], [41, 251]]
theorem step1470 : FM06.SeedNumeric.valid 2312310 1470 121 allowed words1470 = true := by decide +kernel
def words177870 : List (List Nat) := [[31, 59, 389], [157, 277, 409]]
theorem step177870 : FM06.SeedNumeric.valid 2312310 177870 13 allowed words177870 = true := by decide +kernel
end Q2312310
namespace Q2316930
def allowed : List Nat := [13, 19, 23, 29, 31, 97, 173, 211, 227, 239, 277]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2316930 429 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2316930 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 2316930 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 2316930 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2316930 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2316930 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 2316930 2310 17 allowed words2310 = true := by decide +kernel
def words39270 : List (List Nat) := [[173, 227], [19, 97, 277]]
theorem step39270 : FM06.SeedNumeric.valid 2316930 39270 59 allowed words39270 = true := by decide +kernel
end Q2316930
namespace Q2326170
def allowed : List Nat := [13, 17, 29, 31, 43, 59, 173, 211, 239, 419]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2326170 429 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2326170 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 2326170 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 2326170 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2326170 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2326170 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 2326170 2310 19 allowed words2310 = true := by decide +kernel
def words43890 : List (List Nat) := [[419, 419], [43, 59, 173]]
theorem step43890 : FM06.SeedNumeric.valid 2326170 43890 53 allowed words43890 = true := by decide +kernel
end Q2326170
namespace Q2323230
def allowed : List Nat := [11, 19, 31, 41, 43, 127, 137, 211, 251, 313, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2323230 429 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2323230 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 2323230 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [43]]
theorem step6 : FM06.SeedNumeric.valid 2323230 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2323230 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 2323230 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127]]
theorem step2730 : FM06.SeedNumeric.valid 2323230 2730 23 allowed words2730 = true := by decide +kernel
def words62790 : List (List Nat) := [[41, 137, 313], [41, 251, 421]]
theorem step62790 : FM06.SeedNumeric.valid 2323230 62790 37 allowed words62790 = true := by decide +kernel
end Q2323230
namespace Q2372370
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 43, 83, 151, 211, 239, 409]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2372370 430 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2372370 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 2372370 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 2372370 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2372370 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2372370 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 2372370 2310 13 allowed words2310 = true := by decide +kernel
def words30030 : List (List Nat) := [[37, 43, 151], [23, 83, 409]]
theorem step30030 : FM06.SeedNumeric.valid 2372370 30030 79 allowed words30030 = true := by decide +kernel
end Q2372370
namespace Q2342340
def allowed : List Nat := [17, 19, 29, 31, 37, 83, 167, 181, 199, 263]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2342340 430 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 2342340 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17], [29]]
theorem step4 : FM06.SeedNumeric.valid 2342340 4 9 allowed words4 = true := by decide +kernel
def words36 : List (List Nat) := [[37]]
theorem step36 : FM06.SeedNumeric.valid 2342340 36 5 allowed words36 = true := by decide +kernel
def words180 : List (List Nat) := [[181], [19, 19]]
theorem step180 : FM06.SeedNumeric.valid 2342340 180 7 allowed words180 = true := by decide +kernel
def words1260 : List (List Nat) := [[19, 199]]
theorem step1260 : FM06.SeedNumeric.valid 2342340 1260 11 allowed words1260 = true := by decide +kernel
def words13860 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem step13860 : FM06.SeedNumeric.valid 2342340 13860 169 allowed words13860 = true := by decide +kernel
end Q2342340
namespace Q2356200
def allowed : List Nat := [13, 19, 31, 41, 43, 73, 83, 103, 109, 277, 367, 383, 397]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2356200 430 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 2356200 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[41]]
theorem step8 : FM06.SeedNumeric.valid 2356200 8 9 allowed words8 = true := by decide +kernel
def words72 : List (List Nat) := [[73]]
theorem step72 : FM06.SeedNumeric.valid 2356200 72 25 allowed words72 = true := by decide +kernel
def words1800 : List (List Nat) := [[13, 277]]
theorem step1800 : FM06.SeedNumeric.valid 2356200 1800 7 allowed words1800 = true := by decide +kernel
def words12600 : List (List Nat) := [[103, 367], [31, 43, 397]]
theorem step12600 : FM06.SeedNumeric.valid 2356200 12600 11 allowed words12600 = true := by decide +kernel
def words138600 : List (List Nat) := [[83, 109, 383]]
theorem step138600 : FM06.SeedNumeric.valid 2356200 138600 17 allowed words138600 = true := by decide +kernel
end Q2356200
namespace Q2370060
def allowed : List Nat := [13, 17, 23, 31, 53, 71, 83, 109, 173, 229, 233, 251, 257, 349, 353]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2370060 430 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[23]]
theorem step1 : FM06.SeedNumeric.valid 2370060 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[13], [17]]
theorem step4 : FM06.SeedNumeric.valid 2370060 4 81 allowed words4 = true := by decide +kernel
def words324 : List (List Nat) := [[13, 349]]
theorem step324 : FM06.SeedNumeric.valid 2370060 324 5 allowed words324 = true := by decide +kernel
def words1620 : List (List Nat) := [[71, 251], [17, 31, 83]]
theorem step1620 : FM06.SeedNumeric.valid 2370060 1620 7 allowed words1620 = true := by decide +kernel
def words11340 : List (List Nat) := [[257, 353], [53, 53, 109]]
theorem step11340 : FM06.SeedNumeric.valid 2370060 11340 11 allowed words11340 = true := by decide +kernel
def words124740 : List (List Nat) := [[173, 229, 233]]
theorem step124740 : FM06.SeedNumeric.valid 2370060 124740 19 allowed words124740 = true := by decide +kernel
end Q2370060
namespace Q2363790
def allowed : List Nat := [7, 17, 31, 61, 131, 181, 193, 211, 331]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2363790 430 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2363790 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 2363790 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[7]]
theorem step6 : FM06.SeedNumeric.valid 2363790 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 2363790 30 11 allowed words30 = true := by decide +kernel
def words330 : List (List Nat) := [[331]]
theorem step330 : FM06.SeedNumeric.valid 2363790 330 13 allowed words330 = true := by decide +kernel
def words4290 : List (List Nat) := [[61, 211], [131, 131]]
theorem step4290 : FM06.SeedNumeric.valid 2363790 4290 19 allowed words4290 = true := by decide +kernel
def words81510 : List (List Nat) := [[7, 181, 193]]
theorem step81510 : FM06.SeedNumeric.valid 2363790 81510 29 allowed words81510 = true := by decide +kernel
end Q2363790
namespace Q2348346
def allowed : List Nat := [5, 19, 37, 41, 43, 97, 127, 179, 277, 293, 397]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2348346 430 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2348346 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[5]]
theorem step2 : FM06.SeedNumeric.valid 2348346 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19]]
theorem step6 : FM06.SeedNumeric.valid 2348346 6 7 allowed words6 = true := by decide +kernel
def words42 : List (List Nat) := [[43], [127]]
theorem step42 : FM06.SeedNumeric.valid 2348346 42 11 allowed words42 = true := by decide +kernel
def words462 : List (List Nat) := [[5, 5, 37]]
theorem step462 : FM06.SeedNumeric.valid 2348346 462 13 allowed words462 = true := by decide +kernel
def words6006 : List (List Nat) := [[41, 293]]
theorem step6006 : FM06.SeedNumeric.valid 2348346 6006 17 allowed words6006 = true := by decide +kernel
def words102102 : List (List Nat) := [[19, 97, 277], [5, 5, 5, 179, 397]]
theorem step102102 : FM06.SeedNumeric.valid 2348346 102102 23 allowed words102102 = true := by decide +kernel
end Q2348346
namespace Q2402400
def allowed : List Nat := [17, 19, 23, 41, 53, 59, 67, 97, 257, 307, 317, 379]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2402400 431 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[17], [19], [23]]
theorem step1 : FM06.SeedNumeric.valid 2402400 1 32 allowed words1 = true := by decide +kernel
def words32 : List (List Nat) := [[257]]
theorem step32 : FM06.SeedNumeric.valid 2402400 32 3 allowed words32 = true := by decide +kernel
def words96 : List (List Nat) := [[97]]
theorem step96 : FM06.SeedNumeric.valid 2402400 96 25 allowed words96 = true := by decide +kernel
def words2400 : List (List Nat) := [[19, 379]]
theorem step2400 : FM06.SeedNumeric.valid 2402400 2400 7 allowed words2400 = true := by decide +kernel
def words16800 : List (List Nat) := [[53, 317], [17, 59, 67]]
theorem step16800 : FM06.SeedNumeric.valid 2402400 16800 11 allowed words16800 = true := by decide +kernel
def words184800 : List (List Nat) := [[17, 19, 41, 307]]
theorem step184800 : FM06.SeedNumeric.valid 2402400 184800 13 allowed words184800 = true := by decide +kernel
end Q2402400
namespace Q2395470
def allowed : List Nat := [13, 19, 23, 29, 31, 97, 173, 211, 227, 239, 277]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2395470 431 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2395470 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 2395470 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 2395470 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2395470 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2395470 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 2395470 2310 17 allowed words2310 = true := by decide +kernel
def words39270 : List (List Nat) := [[173, 227], [19, 97, 277]]
theorem step39270 : FM06.SeedNumeric.valid 2395470 39270 61 allowed words39270 = true := by decide +kernel
end Q2395470
namespace Q2413950
def allowed : List Nat := [13, 17, 23, 31, 53, 59, 107, 137, 151, 157, 191, 239, 271, 277, 373, 409]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2413950 431 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2413950 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 2413950 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 2413950 6 25 allowed words6 = true := by decide +kernel
def words150 : List (List Nat) := [[151], [17, 53]]
theorem step150 : FM06.SeedNumeric.valid 2413950 150 7 allowed words150 = true := by decide +kernel
def words1050 : List (List Nat) := [[23, 137], [31, 271]]
theorem step1050 : FM06.SeedNumeric.valid 2413950 1050 121 allowed words1050 = true := by decide +kernel
def words127050 : List (List Nat) := [[107, 191, 373], [17, 53, 59, 239], [157, 277, 409]]
theorem step127050 : FM06.SeedNumeric.valid 2413950 127050 19 allowed words127050 = true := by decide +kernel
end Q2413950
namespace Q2386020
def allowed : List Nat := [11, 17, 29, 31, 37, 41, 43, 61, 67, 127, 131, 163, 281, 349, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2386020 431 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 2386020 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 2386020 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 2386020 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 2386020 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [29, 29]]
theorem step420 : FM06.SeedNumeric.valid 2386020 420 13 allowed words420 = true := by decide +kernel
def words5460 : List (List Nat) := [[43, 127], [67, 163]]
theorem step5460 : FM06.SeedNumeric.valid 2386020 5460 19 allowed words5460 = true := by decide +kernel
def words103740 : List (List Nat) := [[29, 41, 349], [31, 131, 281]]
theorem step103740 : FM06.SeedNumeric.valid 2386020 103740 23 allowed words103740 = true := by decide +kernel
end Q2386020
namespace Q2381190
def allowed : List Nat := [11, 13, 31, 37, 61, 193, 211, 331]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2381190 431 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2381190 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 2381190 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 2381190 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2381190 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2381190 210 17 allowed words210 = true := by decide +kernel
def words3570 : List (List Nat) := [[37, 193]]
theorem step3570 : FM06.SeedNumeric.valid 2381190 3570 23 allowed words3570 = true := by decide +kernel
def words82110 : List (List Nat) := [[61, 61, 331]]
theorem step82110 : FM06.SeedNumeric.valid 2381190 82110 29 allowed words82110 = true := by decide +kernel
end Q2381190
namespace Q2432430
def allowed : List Nat := [17, 23, 29, 31, 41, 61, 73, 83, 131, 167, 211, 317, 347, 419]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2432430 432 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2432430 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17], [23]]
theorem step2 : FM06.SeedNumeric.valid 2432430 2 243 allowed words2 = true := by decide +kernel
def words486 : List (List Nat) := [[41, 83]]
theorem step486 : FM06.SeedNumeric.valid 2432430 486 5 allowed words486 = true := by decide +kernel
def words2430 : List (List Nat) := [[23, 317], [29, 419]]
theorem step2430 : FM06.SeedNumeric.valid 2432430 2430 7 allowed words2430 = true := by decide +kernel
def words17010 : List (List Nat) := [[23, 31, 167]]
theorem step17010 : FM06.SeedNumeric.valid 2432430 17010 11 allowed words17010 = true := by decide +kernel
def words187110 : List (List Nat) := [[23, 211, 347], [17, 61, 73, 131]]
theorem step187110 : FM06.SeedNumeric.valid 2432430 187110 13 allowed words187110 = true := by decide +kernel
end Q2432430
namespace Q2434740
def allowed : List Nat := [13, 19, 29, 41, 59, 61, 71, 83, 97, 167, 223, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2434740 432 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 2434740 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 2434740 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 2434740 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 2434740 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 2434740 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167]]
theorem step4620 : FM06.SeedNumeric.valid 2434740 4620 17 allowed words4620 = true := by decide +kernel
def words78540 : List (List Nat) := [[19, 19, 59, 59], [29, 29, 41, 41], [13, 29, 71, 223]]
theorem step78540 : FM06.SeedNumeric.valid 2434740 78540 31 allowed words78540 = true := by decide +kernel
end Q2434740
namespace Q2437890
def allowed : List Nat := [11, 29, 31, 37, 41, 43, 67, 127, 163, 211, 349, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2437890 432 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2437890 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 2437890 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[37]]
theorem step6 : FM06.SeedNumeric.valid 2437890 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2437890 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 2437890 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem step2730 : FM06.SeedNumeric.valid 2437890 2730 19 allowed words2730 = true := by decide +kernel
def words51870 : List (List Nat) := [[29, 41, 349]]
theorem step51870 : FM06.SeedNumeric.valid 2437890 51870 47 allowed words51870 = true := by decide +kernel
end Q2437890
namespace Q2454270
def allowed : List Nat := [11, 17, 19, 37, 43, 61, 67, 71, 127, 163, 211, 233, 269, 277, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2454270 432 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2454270 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 2454270 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 2454270 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[61]]
theorem step30 : FM06.SeedNumeric.valid 2454270 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 2454270 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem step2730 : FM06.SeedNumeric.valid 2454270 2730 29 allowed words2730 = true := by decide +kernel
def words79170 : List (List Nat) := [[67, 71, 233], [17, 269, 277]]
theorem step79170 : FM06.SeedNumeric.valid 2454270 79170 31 allowed words79170 = true := by decide +kernel
end Q2454270
namespace Q2451570
def allowed : List Nat := [7, 13, 29, 31, 43, 47, 53, 61, 97, 101, 109, 181, 239, 311, 331]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2451570 432 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2451570 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[29]]
theorem step2 : FM06.SeedNumeric.valid 2451570 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[7]]
theorem step6 : FM06.SeedNumeric.valid 2451570 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 2451570 30 11 allowed words30 = true := by decide +kernel
def words330 : List (List Nat) := [[331], [29, 239]]
theorem step330 : FM06.SeedNumeric.valid 2451570 330 17 allowed words330 = true := by decide +kernel
def words5610 : List (List Nat) := [[31, 181], [13, 47, 101]]
theorem step5610 : FM06.SeedNumeric.valid 2451570 5610 19 allowed words5610 = true := by decide +kernel
def words106590 : List (List Nat) := [[53, 97, 311], [7, 7, 43, 97, 109]]
theorem step106590 : FM06.SeedNumeric.valid 2451570 106590 23 allowed words106590 = true := by decide +kernel
end Q2451570
namespace Q2462460
def allowed : List Nat := [17, 19, 31, 37, 43, 61, 83, 151, 167, 199, 263, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2462460 433 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 2462460 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 2462460 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 2462460 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 2462460 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [19, 199]]
theorem step420 : FM06.SeedNumeric.valid 2462460 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem step4620 : FM06.SeedNumeric.valid 2462460 4620 13 allowed words4620 = true := by decide +kernel
def words60060 : List (List Nat) := [[37, 43, 151]]
theorem step60060 : FM06.SeedNumeric.valid 2462460 60060 41 allowed words60060 = true := by decide +kernel
end Q2462460
namespace Q2492490
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 151, 211, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2492490 433 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2492490 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 2492490 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 2492490 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2492490 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2492490 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 2492490 2310 13 allowed words2310 = true := by decide +kernel
def words30030 : List (List Nat) := [[37, 43, 151]]
theorem step30030 : FM06.SeedNumeric.valid 2492490 30030 83 allowed words30030 = true := by decide +kernel
end Q2492490
namespace Q2474010
def allowed : List Nat := [13, 23, 31, 73, 83, 101, 107, 109, 131, 137, 163, 167, 191, 271, 433]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2474010 433 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2474010 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [23]]
theorem step2 : FM06.SeedNumeric.valid 2474010 2 27 allowed words2 = true := by decide +kernel
def words54 : List (List Nat) := [[109], [163]]
theorem step54 : FM06.SeedNumeric.valid 2474010 54 5 allowed words54 = true := by decide +kernel
def words270 : List (List Nat) := [[271]]
theorem step270 : FM06.SeedNumeric.valid 2474010 270 49 allowed words270 = true := by decide +kernel
def words13230 : List (List Nat) := [[101, 131], [23, 31, 167]]
theorem step13230 : FM06.SeedNumeric.valid 2474010 13230 11 allowed words13230 = true := by decide +kernel
def words145530 : List (List Nat) := [[13, 13, 83, 83], [73, 167, 191], [13, 107, 137, 433]]
theorem step145530 : FM06.SeedNumeric.valid 2474010 145530 17 allowed words145530 = true := by decide +kernel
end Q2474010
namespace Q2497110
def allowed : List Nat := [13, 17, 29, 31, 61, 67, 83, 137, 167, 211, 239, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2497110 433 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2497110 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 2497110 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 2497110 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2497110 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2497110 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem step2310 : FM06.SeedNumeric.valid 2497110 2310 23 allowed words2310 = true := by decide +kernel
def words53130 : List (List Nat) := [[13, 61, 67], [83, 137, 271]]
theorem step53130 : FM06.SeedNumeric.valid 2497110 53130 47 allowed words53130 = true := by decide +kernel
end Q2497110
namespace Q2478630
def allowed : List Nat := [13, 17, 19, 31, 59, 61, 83, 89, 103, 157, 167, 211, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2478630 433 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2478630 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 2478630 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 2478630 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2478630 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2478630 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[83, 167], [103, 157]]
theorem step2310 : FM06.SeedNumeric.valid 2478630 2310 29 allowed words2310 = true := by decide +kernel
def words66990 : List (List Nat) := [[17, 17, 19, 61], [59, 89, 421]]
theorem step66990 : FM06.SeedNumeric.valid 2478630 66990 37 allowed words66990 = true := by decide +kernel
end Q2478630
namespace Q2459730
def allowed : List Nat := [11, 19, 23, 31, 37, 43, 67, 97, 127, 131, 163, 211, 277, 359, 383, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2459730 433 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2459730 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 2459730 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 2459730 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2459730 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 2459730 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem step2730 : FM06.SeedNumeric.valid 2459730 2730 17 allowed words2730 = true := by decide +kernel
def words46410 : List (List Nat) := [[19, 97, 277], [23, 163, 359], [37, 131, 383]]
theorem step46410 : FM06.SeedNumeric.valid 2459730 46410 53 allowed words46410 = true := by decide +kernel
end Q2459730
namespace Q2522520
def allowed : List Nat := [17, 19, 23, 41, 47, 67, 73, 97, 167, 191, 227, 239, 397]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2522520 434 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19], [23]]
theorem step1 : FM06.SeedNumeric.valid 2522520 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17], [41]]
theorem step8 : FM06.SeedNumeric.valid 2522520 8 9 allowed words8 = true := by decide +kernel
def words72 : List (List Nat) := [[73]]
theorem step72 : FM06.SeedNumeric.valid 2522520 72 5 allowed words72 = true := by decide +kernel
def words360 : List (List Nat) := [[19, 19], [23, 47]]
theorem step360 : FM06.SeedNumeric.valid 2522520 360 49 allowed words360 = true := by decide +kernel
def words17640 : List (List Nat) := [[19, 67, 97]]
theorem step17640 : FM06.SeedNumeric.valid 2522520 17640 11 allowed words17640 = true := by decide +kernel
def words194040 : List (List Nat) := [[73, 167, 191], [227, 239, 397]]
theorem step194040 : FM06.SeedNumeric.valid 2522520 194040 13 allowed words194040 = true := by decide +kernel
end Q2522520
namespace Q2513280
def allowed : List Nat := [13, 19, 23, 29, 31, 53, 71, 89, 97, 109, 137, 167, 257, 269, 313]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2513280 434 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 2513280 1 128 allowed words1 = true := by decide +kernel
def words128 : List (List Nat) := [[257]]
theorem step128 : FM06.SeedNumeric.valid 2513280 128 3 allowed words128 = true := by decide +kernel
def words384 : List (List Nat) := [[29, 53]]
theorem step384 : FM06.SeedNumeric.valid 2513280 384 5 allowed words384 = true := by decide +kernel
def words1920 : List (List Nat) := [[23, 167]]
theorem step1920 : FM06.SeedNumeric.valid 2513280 1920 7 allowed words1920 = true := by decide +kernel
def words13440 : List (List Nat) := [[13, 23, 29, 31], [19, 71, 269]]
theorem step13440 : FM06.SeedNumeric.valid 2513280 13440 11 allowed words13440 = true := by decide +kernel
def words147840 : List (List Nat) := [[13, 109, 313], [89, 97, 137]]
theorem step147840 : FM06.SeedNumeric.valid 2513280 147840 17 allowed words147840 = true := by decide +kernel
end Q2513280
namespace Q2509710
def allowed : List Nat := [11, 13, 23, 31, 47, 67, 71, 109, 127, 149, 157, 211, 239, 373]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2509710 434 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2509710 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 2509710 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 2509710 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2509710 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2509710 210 17 allowed words210 = true := by decide +kernel
def words3570 : List (List Nat) := [[67, 373], [11, 23, 127]]
theorem step3570 : FM06.SeedNumeric.valid 2509710 3570 19 allowed words3570 = true := by decide +kernel
def words67830 : List (List Nat) := [[71, 109, 149], [47, 157, 239]]
theorem step67830 : FM06.SeedNumeric.valid 2509710 67830 37 allowed words67830 = true := by decide +kernel
end Q2509710
namespace Q2526810
def allowed : List Nat := [7, 17, 61, 131, 181, 193, 211, 331]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2526810 434 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2526810 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 2526810 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[7]]
theorem step6 : FM06.SeedNumeric.valid 2526810 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[61]]
theorem step30 : FM06.SeedNumeric.valid 2526810 30 11 allowed words30 = true := by decide +kernel
def words330 : List (List Nat) := [[331]]
theorem step330 : FM06.SeedNumeric.valid 2526810 330 13 allowed words330 = true := by decide +kernel
def words4290 : List (List Nat) := [[61, 211], [131, 131]]
theorem step4290 : FM06.SeedNumeric.valid 2526810 4290 19 allowed words4290 = true := by decide +kernel
def words81510 : List (List Nat) := [[7, 181, 193]]
theorem step81510 : FM06.SeedNumeric.valid 2526810 81510 31 allowed words81510 = true := by decide +kernel
end Q2526810
namespace Q2552550
def allowed : List Nat := [19, 23, 29, 31, 37, 41, 67, 79, 107, 137, 151, 157, 233, 271, 347]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2552550 435 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2552550 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 2552550 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 2552550 6 25 allowed words6 = true := by decide +kernel
def words150 : List (List Nat) := [[151], [19, 79]]
theorem step150 : FM06.SeedNumeric.valid 2552550 150 7 allowed words150 = true := by decide +kernel
def words1050 : List (List Nat) := [[23, 137], [31, 271]]
theorem step1050 : FM06.SeedNumeric.valid 2552550 1050 11 allowed words1050 = true := by decide +kernel
def words11550 : List (List Nat) := [[233, 347], [29, 67, 107]]
theorem step11550 : FM06.SeedNumeric.valid 2552550 11550 13 allowed words11550 = true := by decide +kernel
def words150150 : List (List Nat) := [[29, 37, 41, 157]]
theorem step150150 : FM06.SeedNumeric.valid 2552550 150150 17 allowed words150150 = true := by decide +kernel
end Q2552550
namespace Q2582580
def allowed : List Nat := [17, 19, 23, 31, 37, 61, 83, 167, 199, 263, 409, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2582580 435 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 2582580 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 2582580 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 2582580 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 2582580 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [19, 199]]
theorem step420 : FM06.SeedNumeric.valid 2582580 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem step4620 : FM06.SeedNumeric.valid 2582580 4620 13 allowed words4620 = true := by decide +kernel
def words60060 : List (List Nat) := [[23, 83, 409]]
theorem step60060 : FM06.SeedNumeric.valid 2582580 60060 43 allowed words60060 = true := by decide +kernel
end Q2582580
namespace Q2545620
def allowed : List Nat := [13, 17, 23, 47, 61, 83, 97, 167, 419, 421, 431]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2545620 435 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[23]]
theorem step1 : FM06.SeedNumeric.valid 2545620 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 2545620 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 2545620 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 2545620 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 2545620 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167]]
theorem step4620 : FM06.SeedNumeric.valid 2545620 4620 19 allowed words4620 = true := by decide +kernel
def words87780 : List (List Nat) := [[419, 419], [13, 47, 431]]
theorem step87780 : FM06.SeedNumeric.valid 2545620 87780 29 allowed words87780 = true := by decide +kernel
end Q2545620
namespace Q2574390
def allowed : List Nat := [11, 19, 31, 37, 43, 127, 199, 211, 307, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2574390 435 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2574390 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 2574390 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 2574390 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2574390 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 2574390 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127]]
theorem step2730 : FM06.SeedNumeric.valid 2574390 2730 23 allowed words2730 = true := by decide +kernel
def words62790 : List (List Nat) := [[37, 199, 307]]
theorem step62790 : FM06.SeedNumeric.valid 2574390 62790 41 allowed words62790 = true := by decide +kernel
end Q2574390
namespace Q2545410
def allowed : List Nat := [11, 13, 37, 61, 193, 211, 331]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2545410 435 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2545410 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 2545410 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 2545410 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[61]]
theorem step30 : FM06.SeedNumeric.valid 2545410 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2545410 210 17 allowed words210 = true := by decide +kernel
def words3570 : List (List Nat) := [[37, 193]]
theorem step3570 : FM06.SeedNumeric.valid 2545410 3570 23 allowed words3570 = true := by decide +kernel
def words82110 : List (List Nat) := [[61, 61, 331]]
theorem step82110 : FM06.SeedNumeric.valid 2545410 82110 31 allowed words82110 = true := by decide +kernel
end Q2545410
namespace Q2612610
def allowed : List Nat := [17, 19, 23, 31, 37, 61, 83, 107, 127, 137, 139, 167, 179, 181, 271, 349]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2612610 436 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2612610 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17], [23]]
theorem step2 : FM06.SeedNumeric.valid 2612610 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 2612610 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 2612610 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[31, 61], [23, 137]]
theorem step630 : FM06.SeedNumeric.valid 2612610 630 11 allowed words630 = true := by decide +kernel
def words6930 : List (List Nat) := [[83, 167], [139, 349]]
theorem step6930 : FM06.SeedNumeric.valid 2612610 6930 13 allowed words6930 = true := by decide +kernel
def words90090 : List (List Nat) := [[107, 127, 179]]
theorem step90090 : FM06.SeedNumeric.valid 2612610 90090 29 allowed words90090 = true := by decide +kernel
end Q2612610
namespace Q2589510
def allowed : List Nat := [13, 17, 29, 31, 47, 211, 239, 419, 431]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2589510 436 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2589510 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 2589510 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 2589510 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2589510 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2589510 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 2589510 2310 19 allowed words2310 = true := by decide +kernel
def words43890 : List (List Nat) := [[419, 419], [13, 47, 431]]
theorem step43890 : FM06.SeedNumeric.valid 2589510 43890 59 allowed words43890 = true := by decide +kernel
end Q2589510
namespace Q2624622
def allowed : List Nat := [5, 17, 31, 37, 41, 43, 67, 131, 251, 281, 293]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2624622 436 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2624622 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[5]]
theorem step2 : FM06.SeedNumeric.valid 2624622 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[5, 5], [31]]
theorem step6 : FM06.SeedNumeric.valid 2624622 6 7 allowed words6 = true := by decide +kernel
def words42 : List (List Nat) := [[43], [5, 17]]
theorem step42 : FM06.SeedNumeric.valid 2624622 42 11 allowed words42 = true := by decide +kernel
def words462 : List (List Nat) := [[5, 5, 37]]
theorem step462 : FM06.SeedNumeric.valid 2624622 462 13 allowed words462 = true := by decide +kernel
def words6006 : List (List Nat) := [[41, 293], [5, 67, 251]]
theorem step6006 : FM06.SeedNumeric.valid 2624622 6006 19 allowed words6006 = true := by decide +kernel
def words114114 : List (List Nat) := [[31, 131, 281]]
theorem step114114 : FM06.SeedNumeric.valid 2624622 114114 23 allowed words114114 = true := by decide +kernel
end Q2624622
namespace Q2672670
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 151, 211, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2672670 437 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2672670 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 2672670 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 2672670 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2672670 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2672670 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 2672670 2310 13 allowed words2310 = true := by decide +kernel
def words30030 : List (List Nat) := [[37, 43, 151]]
theorem step30030 : FM06.SeedNumeric.valid 2672670 30030 89 allowed words30030 = true := by decide +kernel
end Q2672670
namespace Q2642640
def allowed : List Nat := [17, 19, 23, 31, 41, 43, 97, 157, 241, 271, 307]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2642640 437 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19], [23]]
theorem step1 : FM06.SeedNumeric.valid 2642640 1 16 allowed words1 = true := by decide +kernel
def words16 : List (List Nat) := [[17]]
theorem step16 : FM06.SeedNumeric.valid 2642640 16 3 allowed words16 = true := by decide +kernel
def words48 : List (List Nat) := [[97]]
theorem step48 : FM06.SeedNumeric.valid 2642640 48 5 allowed words48 = true := by decide +kernel
def words240 : List (List Nat) := [[241]]
theorem step240 : FM06.SeedNumeric.valid 2642640 240 7 allowed words240 = true := by decide +kernel
def words1680 : List (List Nat) := [[41, 41], [31, 271]]
theorem step1680 : FM06.SeedNumeric.valid 2642640 1680 121 allowed words1680 = true := by decide +kernel
def words203280 : List (List Nat) := [[43, 157, 271], [17, 19, 41, 307]]
theorem step203280 : FM06.SeedNumeric.valid 2642640 203280 13 allowed words203280 = true := by decide +kernel
end Q2642640
namespace Q2631090
def allowed : List Nat := [13, 19, 23, 29, 31, 97, 173, 211, 227, 239, 277]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2631090 437 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2631090 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 2631090 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 2631090 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2631090 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2631090 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 2631090 2310 17 allowed words2310 = true := by decide +kernel
def words39270 : List (List Nat) := [[173, 227], [19, 97, 277]]
theorem step39270 : FM06.SeedNumeric.valid 2631090 39270 67 allowed words39270 = true := by decide +kernel
end Q2631090
namespace Q2649570
def allowed : List Nat := [13, 17, 23, 29, 59, 61, 139, 149, 211, 239, 277, 281, 349]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2649570 437 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2649570 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 2649570 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 2649570 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[61]]
theorem step30 : FM06.SeedNumeric.valid 2649570 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2649570 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239], [139, 349]]
theorem step2310 : FM06.SeedNumeric.valid 2649570 2310 31 allowed words2310 = true := by decide +kernel
def words71610 : List (List Nat) := [[23, 277, 281], [17, 23, 59, 149]]
theorem step71610 : FM06.SeedNumeric.valid 2649570 71610 37 allowed words71610 = true := by decide +kernel
end Q2649570
namespace Q2645370
def allowed : List Nat := [11, 23, 31, 37, 53, 61, 67, 71, 157, 181, 271, 313]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2645370 437 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2645370 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 2645370 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[37]]
theorem step18 : FM06.SeedNumeric.valid 2645370 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 2645370 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[31, 61]]
theorem step630 : FM06.SeedNumeric.valid 2645370 630 13 allowed words630 = true := by decide +kernel
def words8190 : List (List Nat) := [[181, 181], [157, 313]]
theorem step8190 : FM06.SeedNumeric.valid 2645370 8190 17 allowed words8190 = true := by decide +kernel
def words139230 : List (List Nat) := [[37, 53, 71], [11, 23, 31, 31, 67]]
theorem step139230 : FM06.SeedNumeric.valid 2645370 139230 19 allowed words139230 = true := by decide +kernel
end Q2645370
namespace Q2661330
def allowed : List Nat := [11, 13, 31, 71, 83, 107, 211, 281, 307]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2661330 437 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2661330 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 2661330 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 2661330 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2661330 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2661330 210 19 allowed words210 = true := by decide +kernel
def words3990 : List (List Nat) := [[13, 307], [71, 281]]
theorem step3990 : FM06.SeedNumeric.valid 2661330 3990 23 allowed words3990 = true := by decide +kernel
def words91770 : List (List Nat) := [[31, 83, 107]]
theorem step91770 : FM06.SeedNumeric.valid 2661330 91770 29 allowed words91770 = true := by decide +kernel
end Q2661330
namespace Q2702700
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 43, 67, 73, 103, 107, 109, 197, 233, 263, 367, 397, 433]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2702700 438 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 2702700 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17], [29]]
theorem step4 : FM06.SeedNumeric.valid 2702700 4 27 allowed words4 = true := by decide +kernel
def words108 : List (List Nat) := [[109], [433]]
theorem step108 : FM06.SeedNumeric.valid 2702700 108 25 allowed words108 = true := by decide +kernel
def words2700 : List (List Nat) := [[37, 73], [197, 233]]
theorem step2700 : FM06.SeedNumeric.valid 2702700 2700 7 allowed words2700 = true := by decide +kernel
def words18900 : List (List Nat) := [[103, 367], [31, 43, 397]]
theorem step18900 : FM06.SeedNumeric.valid 2702700 18900 11 allowed words18900 = true := by decide +kernel
def words207900 : List (List Nat) := [[29, 67, 107], [23, 23, 263, 263]]
theorem step207900 : FM06.SeedNumeric.valid 2702700 207900 13 allowed words207900 = true := by decide +kernel
end Q2702700
namespace Q2709630
def allowed : List Nat := [13, 19, 29, 37, 47, 83, 97, 151, 181, 239, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2709630 438 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2709630 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [29]]
theorem step2 : FM06.SeedNumeric.valid 2709630 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 2709630 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 2709630 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[13, 97]]
theorem step630 : FM06.SeedNumeric.valid 2709630 630 11 allowed words630 = true := by decide +kernel
def words6930 : List (List Nat) := [[29, 239]]
theorem step6930 : FM06.SeedNumeric.valid 2709630 6930 17 allowed words6930 = true := by decide +kernel
def words117810 : List (List Nat) := [[47, 83, 151]]
theorem step117810 : FM06.SeedNumeric.valid 2709630 117810 23 allowed words117810 = true := by decide +kernel
end Q2709630
namespace Q2721180
def allowed : List Nat := [13, 17, 23, 43, 47, 59, 61, 83, 97, 167, 173, 419, 421, 431]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2721180 438 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[23]]
theorem step1 : FM06.SeedNumeric.valid 2721180 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 2721180 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 2721180 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 2721180 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 2721180 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167]]
theorem step4620 : FM06.SeedNumeric.valid 2721180 4620 19 allowed words4620 = true := by decide +kernel
def words87780 : List (List Nat) := [[419, 419], [13, 47, 431], [43, 59, 173]]
theorem step87780 : FM06.SeedNumeric.valid 2721180 87780 31 allowed words87780 = true := by decide +kernel
end Q2721180
namespace Q2677290
def allowed : List Nat := [13, 17, 29, 31, 43, 47, 59, 173, 211, 239, 419, 431]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2677290 438 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2677290 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 2677290 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 2677290 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2677290 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2677290 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 2677290 2310 19 allowed words2310 = true := by decide +kernel
def words43890 : List (List Nat) := [[419, 419], [13, 47, 431], [43, 59, 173]]
theorem step43890 : FM06.SeedNumeric.valid 2677290 43890 61 allowed words43890 = true := by decide +kernel
end Q2677290
namespace Q2691780
def allowed : List Nat := [11, 37, 41, 43, 47, 61, 67, 109, 127, 157, 163, 239, 349, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2691780 438 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 2691780 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[41]]
theorem step4 : FM06.SeedNumeric.valid 2691780 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 2691780 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 2691780 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [41, 41]]
theorem step420 : FM06.SeedNumeric.valid 2691780 420 13 allowed words420 = true := by decide +kernel
def words5460 : List (List Nat) := [[43, 127], [67, 163]]
theorem step5460 : FM06.SeedNumeric.valid 2691780 5460 17 allowed words5460 = true := by decide +kernel
def words92820 : List (List Nat) := [[47, 157, 239], [61, 109, 349]]
theorem step92820 : FM06.SeedNumeric.valid 2691780 92820 29 allowed words92820 = true := by decide +kernel
end Q2691780
namespace Q2699970
def allowed : List Nat := [11, 19, 31, 37, 41, 67, 137, 163, 211, 251, 313, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2699970 438 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2699970 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 2699970 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 2699970 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2699970 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 2699970 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[67, 163]]
theorem step2730 : FM06.SeedNumeric.valid 2699970 2730 23 allowed words2730 = true := by decide +kernel
def words62790 : List (List Nat) := [[41, 137, 313], [41, 251, 421]]
theorem step62790 : FM06.SeedNumeric.valid 2699970 62790 43 allowed words62790 = true := by decide +kernel
end Q2699970
namespace Q2698410
def allowed : List Nat := [7, 23, 29, 31, 61, 79, 191, 211, 317, 331]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2698410 438 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2698410 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 2698410 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[7]]
theorem step6 : FM06.SeedNumeric.valid 2698410 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 2698410 30 11 allowed words30 = true := by decide +kernel
def words330 : List (List Nat) := [[331]]
theorem step330 : FM06.SeedNumeric.valid 2698410 330 13 allowed words330 = true := by decide +kernel
def words4290 : List (List Nat) := [[61, 211], [7, 29, 317]]
theorem step4290 : FM06.SeedNumeric.valid 2698410 4290 17 allowed words4290 = true := by decide +kernel
def words72930 : List (List Nat) := [[29, 79, 191]]
theorem step72930 : FM06.SeedNumeric.valid 2698410 72930 37 allowed words72930 = true := by decide +kernel
end Q2698410
namespace Q2762760
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 71, 73, 79, 97, 151, 241, 263, 271, 419]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2762760 439 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19], [29]]
theorem step1 : FM06.SeedNumeric.valid 2762760 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17]]
theorem step8 : FM06.SeedNumeric.valid 2762760 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 2762760 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[241]]
theorem step120 : FM06.SeedNumeric.valid 2762760 120 7 allowed words120 = true := by decide +kernel
def words840 : List (List Nat) := [[29, 29], [31, 271]]
theorem step840 : FM06.SeedNumeric.valid 2762760 840 11 allowed words840 = true := by decide +kernel
def words9240 : List (List Nat) := [[17, 31, 263], [419, 419]]
theorem step9240 : FM06.SeedNumeric.valid 2762760 9240 13 allowed words9240 = true := by decide +kernel
def words120120 : List (List Nat) := [[37, 43, 151], [17, 71, 79, 97]]
theorem step120120 : FM06.SeedNumeric.valid 2762760 120120 23 allowed words120120 = true := by decide +kernel
end Q2762760
namespace Q2732730
def allowed : List Nat := [17, 19, 31, 37, 41, 61, 103, 139, 157, 173, 233, 251, 347, 349]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2732730 439 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2732730 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 2732730 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 2732730 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 2732730 30 49 allowed words30 = true := by decide +kernel
def words1470 : List (List Nat) := [[17, 173], [41, 251]]
theorem step1470 : FM06.SeedNumeric.valid 2732730 1470 11 allowed words1470 = true := by decide +kernel
def words16170 : List (List Nat) := [[103, 157], [139, 349], [233, 347]]
theorem step16170 : FM06.SeedNumeric.valid 2732730 16170 169 allowed words16170 = true := by decide +kernel
end Q2732730
namespace Q2746590
def allowed : List Nat := [13, 17, 19, 31, 61, 83, 103, 157, 167, 211]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2746590 439 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2746590 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 2746590 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 2746590 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2746590 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2746590 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[83, 167], [103, 157]]
theorem step2310 : FM06.SeedNumeric.valid 2746590 2310 29 allowed words2310 = true := by decide +kernel
def words66990 : List (List Nat) := [[17, 17, 19, 61]]
theorem step66990 : FM06.SeedNumeric.valid 2746590 66990 41 allowed words66990 = true := by decide +kernel
end Q2746590
namespace Q2738190
def allowed : List Nat := [11, 19, 31, 37, 43, 53, 67, 71, 127, 163, 211, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2738190 439 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2738190 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 2738190 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 2738190 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2738190 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 2738190 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem step2730 : FM06.SeedNumeric.valid 2738190 2730 17 allowed words2730 = true := by decide +kernel
def words46410 : List (List Nat) := [[37, 53, 71]]
theorem step46410 : FM06.SeedNumeric.valid 2738190 46410 59 allowed words46410 = true := by decide +kernel
end Q2738190
namespace Q2749110
def allowed : List Nat := [11, 29, 31, 37, 41, 43, 67, 127, 131, 163, 211, 281, 349, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2749110 439 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2749110 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 2749110 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[37]]
theorem step6 : FM06.SeedNumeric.valid 2749110 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2749110 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 2749110 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem step2730 : FM06.SeedNumeric.valid 2749110 2730 19 allowed words2730 = true := by decide +kernel
def words51870 : List (List Nat) := [[29, 41, 349], [31, 131, 281]]
theorem step51870 : FM06.SeedNumeric.valid 2749110 51870 53 allowed words51870 = true := by decide +kernel
end Q2749110
namespace Q2792790
def allowed : List Nat := [17, 19, 23, 29, 37, 73, 107, 127, 137, 179, 181, 199, 239, 271, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2792790 440 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2792790 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17], [23]]
theorem step2 : FM06.SeedNumeric.valid 2792790 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 2792790 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 2792790 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[23, 137], [19, 199]]
theorem step630 : FM06.SeedNumeric.valid 2792790 630 11 allowed words630 = true := by decide +kernel
def words6930 : List (List Nat) := [[29, 239]]
theorem step6930 : FM06.SeedNumeric.valid 2792790 6930 13 allowed words6930 = true := by decide +kernel
def words90090 : List (List Nat) := [[29, 73, 383], [107, 127, 179]]
theorem step90090 : FM06.SeedNumeric.valid 2792790 90090 31 allowed words90090 = true := by decide +kernel
end Q2792790
namespace Q2788170
def allowed : List Nat := [13, 19, 23, 29, 31, 97, 173, 211, 227, 239, 277]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2788170 440 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2788170 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 2788170 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 2788170 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2788170 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2788170 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 2788170 2310 17 allowed words2310 = true := by decide +kernel
def words39270 : List (List Nat) := [[173, 227], [19, 97, 277]]
theorem step39270 : FM06.SeedNumeric.valid 2788170 39270 71 allowed words39270 = true := by decide +kernel
end Q2788170
namespace Q2815890
def allowed : List Nat := [13, 17, 29, 31, 41, 61, 67, 83, 167, 197, 211, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2815890 440 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2815890 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 2815890 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 2815890 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2815890 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2815890 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem step2310 : FM06.SeedNumeric.valid 2815890 2310 23 allowed words2310 = true := by decide +kernel
def words53130 : List (List Nat) := [[13, 61, 67], [13, 41, 197, 211]]
theorem step53130 : FM06.SeedNumeric.valid 2815890 53130 53 allowed words53130 = true := by decide +kernel
end Q2815890
namespace Q2781030
def allowed : List Nat := [11, 13, 23, 31, 37, 47, 71, 109, 127, 149, 157, 193, 211, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2781030 440 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2781030 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 2781030 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 2781030 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2781030 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2781030 210 17 allowed words210 = true := by decide +kernel
def words3570 : List (List Nat) := [[37, 193], [11, 23, 127]]
theorem step3570 : FM06.SeedNumeric.valid 2781030 3570 19 allowed words3570 = true := by decide +kernel
def words67830 : List (List Nat) := [[71, 109, 149], [47, 157, 239]]
theorem step67830 : FM06.SeedNumeric.valid 2781030 67830 41 allowed words67830 = true := by decide +kernel
end Q2781030
namespace Q2771340
def allowed : List Nat := [7, 23, 29, 31, 37, 41, 47, 53, 61, 79, 109, 131, 191, 283]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2771340 440 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[7]]
theorem step1 : FM06.SeedNumeric.valid 2771340 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 2771340 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 2771340 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 2771340 60 11 allowed words60 = true := by decide +kernel
def words660 : List (List Nat) := [[7, 283], [7, 23, 41]]
theorem step660 : FM06.SeedNumeric.valid 2771340 660 13 allowed words660 = true := by decide +kernel
def words8580 : List (List Nat) := [[131, 131], [31, 47, 53]]
theorem step8580 : FM06.SeedNumeric.valid 2771340 8580 17 allowed words8580 = true := by decide +kernel
def words145860 : List (List Nat) := [[29, 79, 191], [7, 31, 37, 109]]
theorem step145860 : FM06.SeedNumeric.valid 2771340 145860 19 allowed words145860 = true := by decide +kernel
end Q2771340
namespace Q2852850
def allowed : List Nat := [17, 23, 29, 31, 37, 41, 53, 137, 151, 157, 233, 263, 271, 347]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2852850 441 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2852850 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 2852850 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[31], [37]]
theorem step6 : FM06.SeedNumeric.valid 2852850 6 25 allowed words6 = true := by decide +kernel
def words150 : List (List Nat) := [[151], [17, 53]]
theorem step150 : FM06.SeedNumeric.valid 2852850 150 7 allowed words150 = true := by decide +kernel
def words1050 : List (List Nat) := [[23, 137], [31, 271]]
theorem step1050 : FM06.SeedNumeric.valid 2852850 1050 11 allowed words1050 = true := by decide +kernel
def words11550 : List (List Nat) := [[233, 347], [17, 31, 263]]
theorem step11550 : FM06.SeedNumeric.valid 2852850 11550 13 allowed words11550 = true := by decide +kernel
def words150150 : List (List Nat) := [[29, 37, 41, 157]]
theorem step150150 : FM06.SeedNumeric.valid 2852850 150150 19 allowed words150150 = true := by decide +kernel
end Q2852850
namespace Q2822820
def allowed : List Nat := [17, 19, 31, 37, 43, 61, 83, 127, 137, 151, 167, 199, 263, 359, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2822820 441 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 2822820 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 2822820 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 2822820 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 2822820 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [19, 199]]
theorem step420 : FM06.SeedNumeric.valid 2822820 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem step4620 : FM06.SeedNumeric.valid 2822820 4620 13 allowed words4620 = true := by decide +kernel
def words60060 : List (List Nat) := [[37, 43, 151], [127, 137, 359]]
theorem step60060 : FM06.SeedNumeric.valid 2822820 60060 47 allowed words60060 = true := by decide +kernel
end Q2822820
namespace Q2831010
def allowed : List Nat := [11, 19, 31, 37, 43, 53, 67, 71, 97, 127, 163, 211, 277, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2831010 441 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2831010 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 2831010 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 2831010 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2831010 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 2831010 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem step2730 : FM06.SeedNumeric.valid 2831010 2730 17 allowed words2730 = true := by decide +kernel
def words46410 : List (List Nat) := [[37, 53, 71], [19, 97, 277]]
theorem step46410 : FM06.SeedNumeric.valid 2831010 46410 61 allowed words46410 = true := by decide +kernel
end Q2831010
namespace Q2844870
def allowed : List Nat := [11, 13, 17, 53, 61, 71, 151, 211, 233, 281, 307, 379]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2844870 441 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2844870 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 2844870 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 2844870 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[61]]
theorem step30 : FM06.SeedNumeric.valid 2844870 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2844870 210 19 allowed words210 = true := by decide +kernel
def words3990 : List (List Nat) := [[13, 307], [71, 281]]
theorem step3990 : FM06.SeedNumeric.valid 2844870 3990 23 allowed words3990 = true := by decide +kernel
def words91770 : List (List Nat) := [[11, 13, 17, 151], [53, 233, 379]]
theorem step91770 : FM06.SeedNumeric.valid 2844870 91770 31 allowed words91770 = true := by decide +kernel
end Q2844870
namespace Q2882880
def allowed : List Nat := [17, 19, 23, 29, 37, 41, 43, 67, 71, 101, 109, 131, 137, 157, 193, 257, 269, 281]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2882880 442 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[17], [19], [23]]
theorem step1 : FM06.SeedNumeric.valid 2882880 1 64 allowed words1 = true := by decide +kernel
def words64 : List (List Nat) := [[193], [257]]
theorem step64 : FM06.SeedNumeric.valid 2882880 64 9 allowed words64 = true := by decide +kernel
def words576 : List (List Nat) := [[37, 109]]
theorem step576 : FM06.SeedNumeric.valid 2882880 576 5 allowed words576 = true := by decide +kernel
def words2880 : List (List Nat) := [[43, 67], [41, 281]]
theorem step2880 : FM06.SeedNumeric.valid 2882880 2880 7 allowed words2880 = true := by decide +kernel
def words20160 : List (List Nat) := [[19, 71, 269]]
theorem step20160 : FM06.SeedNumeric.valid 2882880 20160 11 allowed words20160 = true := by decide +kernel
def words221760 : List (List Nat) := [[17, 19, 19, 29, 157], [23, 101, 131, 137]]
theorem step221760 : FM06.SeedNumeric.valid 2882880 221760 13 allowed words221760 = true := by decide +kernel
end Q2882880
namespace Q2905980
def allowed : List Nat := [13, 19, 29, 41, 59, 61, 83, 97, 167, 199, 233, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2905980 442 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 2905980 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 2905980 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 2905980 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 2905980 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 2905980 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167]]
theorem step4620 : FM06.SeedNumeric.valid 2905980 4620 17 allowed words4620 = true := by decide +kernel
def words78540 : List (List Nat) := [[19, 19, 59, 59], [29, 29, 41, 41], [83, 199, 233]]
theorem step78540 : FM06.SeedNumeric.valid 2905980 78540 37 allowed words78540 = true := by decide +kernel
end Q2905980
namespace Q2866710
def allowed : List Nat := [13, 19, 23, 29, 31, 47, 83, 97, 151, 173, 211, 227, 239, 277]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2866710 442 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2866710 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 2866710 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 2866710 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2866710 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2866710 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 2866710 2310 17 allowed words2310 = true := by decide +kernel
def words39270 : List (List Nat) := [[173, 227], [19, 97, 277], [47, 83, 151]]
theorem step39270 : FM06.SeedNumeric.valid 2866710 39270 73 allowed words39270 = true := by decide +kernel
end Q2866710
namespace Q2880570
def allowed : List Nat := [13, 17, 19, 31, 61, 83, 103, 137, 157, 167, 211, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2880570 442 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2880570 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 2880570 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 2880570 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2880570 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2880570 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[83, 167], [103, 157]]
theorem step2310 : FM06.SeedNumeric.valid 2880570 2310 29 allowed words2310 = true := by decide +kernel
def words66990 : List (List Nat) := [[17, 17, 19, 61], [83, 137, 271]]
theorem step66990 : FM06.SeedNumeric.valid 2880570 66990 43 allowed words66990 = true := by decide +kernel
end Q2880570
namespace Q2877420
def allowed : List Nat := [11, 29, 37, 43, 47, 61, 67, 127, 157, 163, 239, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2877420 442 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 2877420 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 2877420 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 2877420 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 2877420 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [29, 29]]
theorem step420 : FM06.SeedNumeric.valid 2877420 420 13 allowed words420 = true := by decide +kernel
def words5460 : List (List Nat) := [[43, 127], [67, 163]]
theorem step5460 : FM06.SeedNumeric.valid 2877420 5460 17 allowed words5460 = true := by decide +kernel
def words92820 : List (List Nat) := [[47, 157, 239]]
theorem step92820 : FM06.SeedNumeric.valid 2877420 92820 31 allowed words92820 = true := by decide +kernel
end Q2877420
namespace Q2861430
def allowed : List Nat := [7, 17, 31, 61, 211, 331, 439]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2861430 442 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2861430 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 2861430 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[7]]
theorem step6 : FM06.SeedNumeric.valid 2861430 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 2861430 30 11 allowed words30 = true := by decide +kernel
def words330 : List (List Nat) := [[331]]
theorem step330 : FM06.SeedNumeric.valid 2861430 330 13 allowed words330 = true := by decide +kernel
def words4290 : List (List Nat) := [[61, 211]]
theorem step4290 : FM06.SeedNumeric.valid 2861430 4290 23 allowed words4290 = true := by decide +kernel
def words98670 : List (List Nat) := [[7, 7, 211, 439]]
theorem step98670 : FM06.SeedNumeric.valid 2861430 98670 29 allowed words98670 = true := by decide +kernel
end Q2861430
namespace Q2897310
def allowed : List Nat := [7, 11, 29, 31, 47, 59, 61, 71, 89, 149, 157, 223, 239, 269, 419]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2897310 442 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2897310 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 2897310 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[7]]
theorem step6 : FM06.SeedNumeric.valid 2897310 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 2897310 30 13 allowed words30 = true := by decide +kernel
def words390 : List (List Nat) := [[11, 71], [7, 223]]
theorem step390 : FM06.SeedNumeric.valid 2897310 390 17 allowed words390 = true := by decide +kernel
def words6630 : List (List Nat) := [[89, 149], [29, 31, 59], [269, 419]]
theorem step6630 : FM06.SeedNumeric.valid 2897310 6630 19 allowed words6630 = true := by decide +kernel
def words125970 : List (List Nat) := [[47, 157, 239]]
theorem step125970 : FM06.SeedNumeric.valid 2897310 125970 23 allowed words125970 = true := by decide +kernel
end Q2897310
namespace Q2912910
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 151, 211, 239, 251, 373]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2912910 443 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2912910 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 2912910 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 2912910 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2912910 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2912910 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 2912910 2310 13 allowed words2310 = true := by decide +kernel
def words30030 : List (List Nat) := [[37, 43, 151], [17, 251, 373]]
theorem step30030 : FM06.SeedNumeric.valid 2912910 30030 97 allowed words30030 = true := by decide +kernel
end Q2912910
namespace Q2942940
def allowed : List Nat := [17, 19, 37, 61, 83, 191, 199, 233, 431]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2942940 443 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 2942940 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 2942940 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 2942940 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 2942940 60 343 allowed words60 = true := by decide +kernel
def words20580 : List (List Nat) := [[191, 431]]
theorem step20580 : FM06.SeedNumeric.valid 2942940 20580 11 allowed words20580 = true := by decide +kernel
def words226380 : List (List Nat) := [[83, 199, 233]]
theorem step226380 : FM06.SeedNumeric.valid 2942940 226380 13 allowed words226380 = true := by decide +kernel
end Q2942940
namespace Q2940630
def allowed : List Nat := [13, 17, 29, 31, 47, 211, 239, 419, 431]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2940630 443 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2940630 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 2940630 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 2940630 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2940630 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2940630 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 2940630 2310 19 allowed words2310 = true := by decide +kernel
def words43890 : List (List Nat) := [[419, 419], [13, 47, 431]]
theorem step43890 : FM06.SeedNumeric.valid 2940630 43890 67 allowed words43890 = true := by decide +kernel
end Q2940630
namespace Q2936010
def allowed : List Nat := [13, 17, 23, 29, 59, 61, 139, 149, 211, 239, 277, 281, 349]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2936010 443 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2936010 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 2936010 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 2936010 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[61]]
theorem step30 : FM06.SeedNumeric.valid 2936010 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2936010 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239], [139, 349]]
theorem step2310 : FM06.SeedNumeric.valid 2936010 2310 31 allowed words2310 = true := by decide +kernel
def words71610 : List (List Nat) := [[23, 277, 281], [17, 23, 59, 149]]
theorem step71610 : FM06.SeedNumeric.valid 2936010 71610 41 allowed words71610 = true := by decide +kernel
end Q2936010
namespace Q2951130
def allowed : List Nat := [11, 19, 31, 37, 41, 43, 127, 137, 211, 313, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2951130 443 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2951130 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 2951130 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 2951130 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2951130 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 2951130 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127]]
theorem step2730 : FM06.SeedNumeric.valid 2951130 2730 23 allowed words2730 = true := by decide +kernel
def words62790 : List (List Nat) := [[41, 137, 313]]
theorem step62790 : FM06.SeedNumeric.valid 2951130 62790 47 allowed words62790 = true := by decide +kernel
end Q2951130
namespace Q2929290
def allowed : List Nat := [11, 19, 31, 43, 67, 71, 127, 163, 211, 233, 353, 367, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2929290 443 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2929290 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 2929290 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [43]]
theorem step6 : FM06.SeedNumeric.valid 2929290 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2929290 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 2929290 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem step2730 : FM06.SeedNumeric.valid 2929290 2730 29 allowed words2730 = true := by decide +kernel
def words79170 : List (List Nat) := [[67, 71, 233], [11, 353, 367]]
theorem step79170 : FM06.SeedNumeric.valid 2929290 79170 37 allowed words79170 = true := by decide +kernel
end Q2929290
namespace Q2916690
def allowed : List Nat := [11, 13, 23, 31, 37, 47, 71, 109, 127, 149, 157, 193, 211, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2916690 443 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2916690 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 2916690 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 2916690 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2916690 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2916690 210 17 allowed words210 = true := by decide +kernel
def words3570 : List (List Nat) := [[37, 193], [11, 23, 127]]
theorem step3570 : FM06.SeedNumeric.valid 2916690 3570 19 allowed words3570 = true := by decide +kernel
def words67830 : List (List Nat) := [[71, 109, 149], [47, 157, 239]]
theorem step67830 : FM06.SeedNumeric.valid 2916690 67830 43 allowed words67830 = true := by decide +kernel
end Q2916690
namespace Q2972970
def allowed : List Nat := [17, 19, 23, 29, 31, 43, 47, 61, 109, 157, 163, 199, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2972970 444 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2972970 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17], [23]]
theorem step2 : FM06.SeedNumeric.valid 2972970 2 27 allowed words2 = true := by decide +kernel
def words54 : List (List Nat) := [[109], [163]]
theorem step54 : FM06.SeedNumeric.valid 2972970 54 5 allowed words54 = true := by decide +kernel
def words270 : List (List Nat) := [[271]]
theorem step270 : FM06.SeedNumeric.valid 2972970 270 7 allowed words270 = true := by decide +kernel
def words1890 : List (List Nat) := [[31, 61], [19, 199]]
theorem step1890 : FM06.SeedNumeric.valid 2972970 1890 121 allowed words1890 = true := by decide +kernel
def words228690 : List (List Nat) := [[43, 157, 271], [29, 43, 47, 199]]
theorem step228690 : FM06.SeedNumeric.valid 2972970 228690 13 allowed words228690 = true := by decide +kernel
end Q2972970
namespace Q3003000
def allowed : List Nat := [17, 19, 23, 29, 37, 53, 73, 97, 137, 179, 353, 379, 419, 433]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3003000 444 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19], [23]]
theorem step1 : FM06.SeedNumeric.valid 3003000 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17]]
theorem step8 : FM06.SeedNumeric.valid 3003000 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 3003000 24 125 allowed words24 = true := by decide +kernel
def words3000 : List (List Nat) := [[17, 353], [179, 419]]
theorem step3000 : FM06.SeedNumeric.valid 3003000 3000 7 allowed words3000 = true := by decide +kernel
def words21000 : List (List Nat) := [[97, 433], [29, 37, 137]]
theorem step21000 : FM06.SeedNumeric.valid 3003000 21000 11 allowed words21000 = true := by decide +kernel
def words231000 : List (List Nat) := [[23, 53, 379]]
theorem step231000 : FM06.SeedNumeric.valid 3003000 231000 13 allowed words231000 = true := by decide +kernel
end Q3003000
namespace Q2984520
def allowed : List Nat := [13, 23, 29, 31, 37, 41, 43, 47, 53, 61, 73, 97, 151, 241, 271, 281, 283, 419]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2984520 444 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [23]]
theorem step1 : FM06.SeedNumeric.valid 2984520 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[41]]
theorem step8 : FM06.SeedNumeric.valid 2984520 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 2984520 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[241]]
theorem step120 : FM06.SeedNumeric.valid 2984520 120 7 allowed words120 = true := by decide +kernel
def words840 : List (List Nat) := [[29, 29], [31, 271]]
theorem step840 : FM06.SeedNumeric.valid 2984520 840 11 allowed words840 = true := by decide +kernel
def words9240 : List (List Nat) := [[419, 419], [37, 43, 151]]
theorem step9240 : FM06.SeedNumeric.valid 2984520 9240 17 allowed words9240 = true := by decide +kernel
def words157080 : List (List Nat) := [[29, 29, 41, 41], [13, 13, 29, 47, 283], [53, 61, 97, 281]]
theorem step157080 : FM06.SeedNumeric.valid 2984520 157080 19 allowed words157080 = true := by decide +kernel
end Q2984520
namespace Q3008460
def allowed : List Nat := [11, 17, 23, 31, 37, 41, 43, 47, 61, 67, 109, 127, 131, 157, 163, 239, 281, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3008460 444 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 3008460 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 3008460 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 3008460 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 3008460 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [41, 41]]
theorem step420 : FM06.SeedNumeric.valid 3008460 420 13 allowed words420 = true := by decide +kernel
def words5460 : List (List Nat) := [[43, 127], [67, 163]]
theorem step5460 : FM06.SeedNumeric.valid 3008460 5460 19 allowed words5460 = true := by decide +kernel
def words103740 : List (List Nat) := [[31, 131, 281], [47, 157, 239], [23, 43, 109, 281]]
theorem step103740 : FM06.SeedNumeric.valid 3008460 103740 29 allowed words103740 = true := by decide +kernel
end Q3008460
namespace Q2990130
def allowed : List Nat := [7, 23, 29, 31, 61, 79, 191, 211, 317, 331]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2990130 444 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2990130 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 2990130 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[7]]
theorem step6 : FM06.SeedNumeric.valid 2990130 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 2990130 30 11 allowed words30 = true := by decide +kernel
def words330 : List (List Nat) := [[331]]
theorem step330 : FM06.SeedNumeric.valid 2990130 330 13 allowed words330 = true := by decide +kernel
def words4290 : List (List Nat) := [[61, 211], [7, 29, 317]]
theorem step4290 : FM06.SeedNumeric.valid 2990130 4290 17 allowed words4290 = true := by decide +kernel
def words72930 : List (List Nat) := [[29, 79, 191]]
theorem step72930 : FM06.SeedNumeric.valid 2990130 72930 41 allowed words72930 = true := by decide +kernel
end Q2990130
namespace Q2960958
def allowed : List Nat := [5, 19, 37, 41, 43, 97, 109, 127, 197, 277, 293]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2960958 444 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2960958 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[5]]
theorem step2 : FM06.SeedNumeric.valid 2960958 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19]]
theorem step6 : FM06.SeedNumeric.valid 2960958 6 7 allowed words6 = true := by decide +kernel
def words42 : List (List Nat) := [[43], [127]]
theorem step42 : FM06.SeedNumeric.valid 2960958 42 11 allowed words42 = true := by decide +kernel
def words462 : List (List Nat) := [[5, 5, 37]]
theorem step462 : FM06.SeedNumeric.valid 2960958 462 13 allowed words462 = true := by decide +kernel
def words6006 : List (List Nat) := [[41, 293]]
theorem step6006 : FM06.SeedNumeric.valid 2960958 6006 17 allowed words6006 = true := by decide +kernel
def words102102 : List (List Nat) := [[19, 97, 277], [5, 97, 109, 197]]
theorem step102102 : FM06.SeedNumeric.valid 2960958 102102 29 allowed words102102 = true := by decide +kernel
end Q2960958
namespace Q3033030
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 151, 211, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3033030 445 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3033030 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 3033030 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 3033030 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3033030 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3033030 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 3033030 2310 13 allowed words2310 = true := by decide +kernel
def words30030 : List (List Nat) := [[37, 43, 151]]
theorem step30030 : FM06.SeedNumeric.valid 3033030 30030 101 allowed words30030 = true := by decide +kernel
end Q3033030
namespace Q3028410
def allowed : List Nat := [13, 17, 29, 37, 47, 97, 181, 239, 271, 431]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3028410 445 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3028410 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [17]]
theorem step2 : FM06.SeedNumeric.valid 3028410 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[37]]
theorem step18 : FM06.SeedNumeric.valid 3028410 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 3028410 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[13, 97]]
theorem step630 : FM06.SeedNumeric.valid 3028410 630 11 allowed words630 = true := by decide +kernel
def words6930 : List (List Nat) := [[29, 239]]
theorem step6930 : FM06.SeedNumeric.valid 3028410 6930 19 allowed words6930 = true := by decide +kernel
def words131670 : List (List Nat) := [[13, 47, 431]]
theorem step131670 : FM06.SeedNumeric.valid 3028410 131670 23 allowed words131670 = true := by decide +kernel
end Q3028410
namespace Q3060330
def allowed : List Nat := [11, 29, 31, 37, 41, 43, 67, 127, 163, 211, 349, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3060330 445 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3060330 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 3060330 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[37]]
theorem step6 : FM06.SeedNumeric.valid 3060330 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3060330 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 3060330 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem step2730 : FM06.SeedNumeric.valid 3060330 2730 19 allowed words2730 = true := by decide +kernel
def words51870 : List (List Nat) := [[29, 41, 349]]
theorem step51870 : FM06.SeedNumeric.valid 3060330 51870 59 allowed words51870 = true := by decide +kernel
end Q3060330
namespace Q3038070
def allowed : List Nat := [11, 13, 31, 61, 67, 173, 211, 227, 331, 373]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3038070 445 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3038070 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 3038070 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3038070 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3038070 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3038070 210 17 allowed words210 = true := by decide +kernel
def words3570 : List (List Nat) := [[67, 373], [173, 227]]
theorem step3570 : FM06.SeedNumeric.valid 3038070 3570 23 allowed words3570 = true := by decide +kernel
def words82110 : List (List Nat) := [[61, 61, 331]]
theorem step82110 : FM06.SeedNumeric.valid 3038070 82110 37 allowed words82110 = true := by decide +kernel
end Q3038070
namespace Q3015870
def allowed : List Nat := [7, 17, 31, 61, 131, 181, 193, 211, 331]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3015870 445 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3015870 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 3015870 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[7]]
theorem step6 : FM06.SeedNumeric.valid 3015870 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 3015870 30 11 allowed words30 = true := by decide +kernel
def words330 : List (List Nat) := [[331]]
theorem step330 : FM06.SeedNumeric.valid 3015870 330 13 allowed words330 = true := by decide +kernel
def words4290 : List (List Nat) := [[61, 211], [131, 131]]
theorem step4290 : FM06.SeedNumeric.valid 3015870 4290 19 allowed words4290 = true := by decide +kernel
def words81510 : List (List Nat) := [[7, 181, 193]]
theorem step81510 : FM06.SeedNumeric.valid 3015870 81510 37 allowed words81510 = true := by decide +kernel
end Q3015870
namespace Q3058770
def allowed : List Nat := [7, 17, 61, 83, 107, 211, 331, 439]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3058770 445 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3058770 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 3058770 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[7]]
theorem step6 : FM06.SeedNumeric.valid 3058770 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[61]]
theorem step30 : FM06.SeedNumeric.valid 3058770 30 11 allowed words30 = true := by decide +kernel
def words330 : List (List Nat) := [[331]]
theorem step330 : FM06.SeedNumeric.valid 3058770 330 13 allowed words330 = true := by decide +kernel
def words4290 : List (List Nat) := [[61, 211]]
theorem step4290 : FM06.SeedNumeric.valid 3058770 4290 23 allowed words4290 = true := by decide +kernel
def words98670 : List (List Nat) := [[7, 7, 211, 439], [17, 83, 83, 107]]
theorem step98670 : FM06.SeedNumeric.valid 3058770 98670 31 allowed words98670 = true := by decide +kernel
end Q3058770
namespace Q3063060
def allowed : List Nat := [19, 23, 29, 37, 43, 67, 83, 107, 127, 163, 167, 181, 199, 211, 241, 257, 383, 439]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3063060 446 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 3063060 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 3063060 4 9 allowed words4 = true := by decide +kernel
def words36 : List (List Nat) := [[37]]
theorem step36 : FM06.SeedNumeric.valid 3063060 36 5 allowed words36 = true := by decide +kernel
def words180 : List (List Nat) := [[181], [19, 19]]
theorem step180 : FM06.SeedNumeric.valid 3063060 180 7 allowed words180 = true := by decide +kernel
def words1260 : List (List Nat) := [[19, 199]]
theorem step1260 : FM06.SeedNumeric.valid 3063060 1260 11 allowed words1260 = true := by decide +kernel
def words13860 : List (List Nat) := [[83, 167], [29, 67, 107]]
theorem step13860 : FM06.SeedNumeric.valid 3063060 13860 13 allowed words13860 = true := by decide +kernel
def words180180 : List (List Nat) := [[19, 37, 67, 241], [107, 257, 439], [19, 23, 211, 383], [43, 67, 127, 163]]
theorem step180180 : FM06.SeedNumeric.valid 3063060 180180 17 allowed words180180 = true := by decide +kernel
end Q3063060
namespace Q3093090
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 151, 211, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3093090 446 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3093090 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 3093090 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 3093090 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3093090 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3093090 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 3093090 2310 13 allowed words2310 = true := by decide +kernel
def words30030 : List (List Nat) := [[37, 43, 151]]
theorem step30030 : FM06.SeedNumeric.valid 3093090 30030 103 allowed words30030 = true := by decide +kernel
end Q3093090
namespace Q3102330
def allowed : List Nat := [13, 19, 23, 29, 31, 47, 83, 97, 151, 173, 211, 227, 239, 277]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3102330 446 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3102330 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 3102330 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3102330 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3102330 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3102330 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 3102330 2310 17 allowed words2310 = true := by decide +kernel
def words39270 : List (List Nat) := [[173, 227], [19, 97, 277], [47, 83, 151]]
theorem step39270 : FM06.SeedNumeric.valid 3102330 39270 79 allowed words39270 = true := by decide +kernel
end Q3102330
namespace Q3081540
def allowed : List Nat := [13, 17, 19, 31, 43, 47, 61, 79, 83, 97, 139, 167, 223, 269, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3081540 446 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 3081540 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 3081540 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 3081540 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 3081540 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 3081540 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167]]
theorem step4620 : FM06.SeedNumeric.valid 3081540 4620 23 allowed words4620 = true := by decide +kernel
def words106260 : List (List Nat) := [[13, 47, 139, 269], [31, 43, 79, 223]]
theorem step106260 : FM06.SeedNumeric.valid 3081540 106260 29 allowed words106260 = true := by decide +kernel
end Q3081540
namespace Q3079230
def allowed : List Nat := [13, 17, 23, 29, 59, 61, 139, 149, 211, 239, 277, 281, 349]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3079230 446 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3079230 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 3079230 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3079230 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[61]]
theorem step30 : FM06.SeedNumeric.valid 3079230 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3079230 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239], [139, 349]]
theorem step2310 : FM06.SeedNumeric.valid 3079230 2310 31 allowed words2310 = true := by decide +kernel
def words71610 : List (List Nat) := [[23, 277, 281], [17, 23, 59, 149]]
theorem step71610 : FM06.SeedNumeric.valid 3079230 71610 43 allowed words71610 = true := by decide +kernel
end Q3079230
namespace Q3109470
def allowed : List Nat := [11, 19, 31, 37, 43, 53, 71, 97, 127, 157, 181, 211, 277, 313, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3109470 446 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3109470 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 3109470 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 3109470 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3109470 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 3109470 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [181, 181], [157, 313]]
theorem step2730 : FM06.SeedNumeric.valid 3109470 2730 17 allowed words2730 = true := by decide +kernel
def words46410 : List (List Nat) := [[37, 53, 71], [19, 97, 277]]
theorem step46410 : FM06.SeedNumeric.valid 3109470 46410 67 allowed words46410 = true := by decide +kernel
end Q3109470
namespace Q3091110
def allowed : List Nat := [7, 13, 23, 31, 41, 47, 61, 101, 103, 173, 181, 211, 331, 433]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3091110 446 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3091110 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 3091110 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[7]]
theorem step6 : FM06.SeedNumeric.valid 3091110 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 3091110 30 11 allowed words30 = true := by decide +kernel
def words330 : List (List Nat) := [[331], [7, 23, 41]]
theorem step330 : FM06.SeedNumeric.valid 3091110 330 17 allowed words330 = true := by decide +kernel
def words5610 : List (List Nat) := [[31, 181], [13, 47, 101]]
theorem step5610 : FM06.SeedNumeric.valid 3091110 5610 19 allowed words5610 = true := by decide +kernel
def words106590 : List (List Nat) := [[7, 211, 433], [7, 47, 103, 173]]
theorem step106590 : FM06.SeedNumeric.valid 3091110 106590 29 allowed words106590 = true := by decide +kernel
end Q3091110
namespace Q3116190
def allowed : List Nat := [13, 17, 29, 31, 127, 211, 233, 239, 419]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3116190 447 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3116190 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 3116190 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3116190 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3116190 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3116190 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 3116190 2310 19 allowed words2310 = true := by decide +kernel
def words43890 : List (List Nat) := [[419, 419], [13, 17, 127, 233]]
theorem step43890 : FM06.SeedNumeric.valid 3116190 43890 71 allowed words43890 = true := by decide +kernel
end Q3116190
namespace Q3134670
def allowed : List Nat := [13, 17, 29, 31, 61, 67, 83, 167, 211, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3134670 447 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3134670 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 3134670 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3134670 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3134670 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3134670 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem step2310 : FM06.SeedNumeric.valid 3134670 2310 23 allowed words2310 = true := by decide +kernel
def words53130 : List (List Nat) := [[13, 61, 67]]
theorem step53130 : FM06.SeedNumeric.valid 3134670 53130 59 allowed words53130 = true := by decide +kernel
end Q3134670
namespace Q3131310
def allowed : List Nat := [11, 17, 19, 23, 43, 47, 59, 61, 67, 71, 73, 83, 127, 139, 163, 211, 281, 421, 439]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3131310 447 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3131310 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 3131310 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [43]]
theorem step6 : FM06.SeedNumeric.valid 3131310 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[61]]
theorem step30 : FM06.SeedNumeric.valid 3131310 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 3131310 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [67, 163], [11, 17, 73]]
theorem step2730 : FM06.SeedNumeric.valid 3131310 2730 31 allowed words2730 = true := by decide +kernel
def words84630 : List (List Nat) := [[11, 47, 71, 83], [23, 23, 61, 139], [59, 281, 439]]
theorem step84630 : FM06.SeedNumeric.valid 3131310 84630 37 allowed words84630 = true := by decide +kernel
end Q3131310
namespace Q3120180
def allowed : List Nat := [11, 13, 29, 37, 47, 61, 97, 157, 179, 193, 239, 359, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3120180 447 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 3120180 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 3120180 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 3120180 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 3120180 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [29, 29], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 3120180 420 17 allowed words420 = true := by decide +kernel
def words7140 : List (List Nat) := [[37, 193], [179, 359]]
theorem step7140 : FM06.SeedNumeric.valid 3120180 7140 19 allowed words7140 = true := by decide +kernel
def words135660 : List (List Nat) := [[47, 157, 239]]
theorem step135660 : FM06.SeedNumeric.valid 3120180 135660 23 allowed words135660 = true := by decide +kernel
end Q3120180
namespace Q3135990
def allowed : List Nat := [7, 23, 29, 31, 37, 61, 79, 83, 127, 191, 211, 317, 331]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3135990 447 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3135990 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 3135990 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[7]]
theorem step6 : FM06.SeedNumeric.valid 3135990 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 3135990 30 11 allowed words30 = true := by decide +kernel
def words330 : List (List Nat) := [[331]]
theorem step330 : FM06.SeedNumeric.valid 3135990 330 13 allowed words330 = true := by decide +kernel
def words4290 : List (List Nat) := [[61, 211], [7, 29, 317]]
theorem step4290 : FM06.SeedNumeric.valid 3135990 4290 17 allowed words4290 = true := by decide +kernel
def words72930 : List (List Nat) := [[29, 79, 191], [23, 37, 83, 127]]
theorem step72930 : FM06.SeedNumeric.valid 3135990 72930 43 allowed words72930 = true := by decide +kernel
end Q3135990
end FM06.Lower.C5
