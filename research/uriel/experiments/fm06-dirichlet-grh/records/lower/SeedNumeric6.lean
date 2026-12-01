import LowerSeedArithmetic
namespace FM06.Lower.C6
open Ankeny.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q3148530
def allowed : List Nat := [13, 17, 19, 31, 61, 83, 103, 157, 167, 211]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3148530 447 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3148530 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 3148530 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3148530 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3148530 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3148530 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[83, 167], [103, 157]]
theorem step2310 : FM06.SeedNumeric.valid 3148530 2310 29 allowed words2310 = true := by decide +kernel
def words66990 : List (List Nat) := [[17, 17, 19, 61]]
theorem step66990 : FM06.SeedNumeric.valid 3148530 66990 47 allowed words66990 = true := by decide +kernel
end Q3148530
namespace Q3164070
def allowed : List Nat := [11, 29, 31, 37, 41, 43, 47, 67, 127, 157, 163, 211, 239, 349, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3164070 447 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3164070 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 3164070 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[37]]
theorem step6 : FM06.SeedNumeric.valid 3164070 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3164070 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 3164070 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem step2730 : FM06.SeedNumeric.valid 3164070 2730 19 allowed words2730 = true := by decide +kernel
def words51870 : List (List Nat) := [[29, 41, 349], [47, 157, 239]]
theorem step51870 : FM06.SeedNumeric.valid 3164070 51870 61 allowed words51870 = true := by decide +kernel
end Q3164070
namespace Q3183180
def allowed : List Nat := [17, 19, 31, 37, 43, 61, 83, 151, 167, 199, 263, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3183180 448 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 3183180 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 3183180 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 3183180 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 3183180 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [19, 199]]
theorem step420 : FM06.SeedNumeric.valid 3183180 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem step4620 : FM06.SeedNumeric.valid 3183180 4620 13 allowed words4620 = true := by decide +kernel
def words60060 : List (List Nat) := [[37, 43, 151]]
theorem step60060 : FM06.SeedNumeric.valid 3183180 60060 53 allowed words60060 = true := by decide +kernel
end Q3183180
namespace Q3213210
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 151, 211, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3213210 448 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3213210 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 3213210 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 3213210 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3213210 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3213210 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 3213210 2310 13 allowed words2310 = true := by decide +kernel
def words30030 : List (List Nat) := [[37, 43, 151]]
theorem step30030 : FM06.SeedNumeric.valid 3213210 30030 107 allowed words30030 = true := by decide +kernel
end Q3213210
namespace Q3203970
def allowed : List Nat := [13, 17, 29, 31, 47, 211, 239, 419, 431]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3203970 448 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3203970 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 3203970 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3203970 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3203970 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3203970 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 3203970 2310 19 allowed words2310 = true := by decide +kernel
def words43890 : List (List Nat) := [[419, 419], [13, 47, 431]]
theorem step43890 : FM06.SeedNumeric.valid 3203970 43890 73 allowed words43890 = true := by decide +kernel
end Q3203970
namespace Q3202290
def allowed : List Nat := [11, 19, 29, 31, 37, 53, 61, 71, 97, 107, 157, 181, 241, 271, 313]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3202290 448 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3202290 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 3202290 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 3202290 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 3202290 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[31, 61]]
theorem step630 : FM06.SeedNumeric.valid 3202290 630 13 allowed words630 = true := by decide +kernel
def words8190 : List (List Nat) := [[181, 181], [157, 313]]
theorem step8190 : FM06.SeedNumeric.valid 3202290 8190 17 allowed words8190 = true := by decide +kernel
def words139230 : List (List Nat) := [[37, 53, 71], [29, 97, 107, 241]]
theorem step139230 : FM06.SeedNumeric.valid 3202290 139230 23 allowed words139230 = true := by decide +kernel
end Q3202290
namespace Q3215940
def allowed : List Nat := [11, 17, 29, 37, 41, 43, 47, 61, 67, 127, 157, 163, 239, 349, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3215940 448 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 3215940 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 3215940 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 3215940 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 3215940 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [29, 29]]
theorem step420 : FM06.SeedNumeric.valid 3215940 420 13 allowed words420 = true := by decide +kernel
def words5460 : List (List Nat) := [[43, 127], [67, 163]]
theorem step5460 : FM06.SeedNumeric.valid 3215940 5460 19 allowed words5460 = true := by decide +kernel
def words103740 : List (List Nat) := [[29, 41, 349], [47, 157, 239]]
theorem step103740 : FM06.SeedNumeric.valid 3215940 103740 31 allowed words103740 = true := by decide +kernel
end Q3215940
namespace Q3188010
def allowed : List Nat := [11, 13, 23, 31, 37, 71, 109, 127, 149, 193, 211]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3188010 448 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3188010 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 3188010 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3188010 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3188010 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3188010 210 17 allowed words210 = true := by decide +kernel
def words3570 : List (List Nat) := [[37, 193], [11, 23, 127]]
theorem step3570 : FM06.SeedNumeric.valid 3188010 3570 19 allowed words3570 = true := by decide +kernel
def words67830 : List (List Nat) := [[71, 109, 149]]
theorem step67830 : FM06.SeedNumeric.valid 3188010 67830 47 allowed words67830 = true := by decide +kernel
end Q3188010
namespace Q3209430
def allowed : List Nat := [11, 13, 37, 61, 67, 149, 151, 193, 211, 331, 373, 379]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3209430 448 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3209430 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 3209430 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3209430 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[61]]
theorem step30 : FM06.SeedNumeric.valid 3209430 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3209430 210 17 allowed words210 = true := by decide +kernel
def words3570 : List (List Nat) := [[37, 193], [67, 373], [151, 331]]
theorem step3570 : FM06.SeedNumeric.valid 3209430 3570 29 allowed words3570 = true := by decide +kernel
def words103530 : List (List Nat) := [[11, 149, 379]]
theorem step103530 : FM06.SeedNumeric.valid 3209430 103530 31 allowed words103530 = true := by decide +kernel
end Q3209430
namespace Q3220140
def allowed : List Nat := [13, 19, 29, 59, 61, 71, 83, 97, 167, 199, 223, 233, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3220140 449 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 3220140 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 3220140 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 3220140 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 3220140 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 3220140 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167]]
theorem step4620 : FM06.SeedNumeric.valid 3220140 4620 17 allowed words4620 = true := by decide +kernel
def words78540 : List (List Nat) := [[19, 19, 59, 59], [83, 199, 233], [13, 29, 71, 223]]
theorem step78540 : FM06.SeedNumeric.valid 3220140 78540 41 allowed words78540 = true := by decide +kernel
end Q3220140
namespace Q3259410
def allowed : List Nat := [13, 23, 29, 31, 71, 173, 211, 223, 227, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3259410 449 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3259410 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 3259410 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3259410 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3259410 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3259410 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 3259410 2310 17 allowed words2310 = true := by decide +kernel
def words39270 : List (List Nat) := [[173, 227], [13, 29, 71, 223]]
theorem step39270 : FM06.SeedNumeric.valid 3259410 39270 83 allowed words39270 = true := by decide +kernel
end Q3259410
namespace Q3247860
def allowed : List Nat := [13, 17, 23, 31, 61, 83, 97, 131, 167, 281, 419, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3247860 449 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[23]]
theorem step1 : FM06.SeedNumeric.valid 3247860 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 3247860 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 3247860 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 3247860 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 3247860 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167]]
theorem step4620 : FM06.SeedNumeric.valid 3247860 4620 19 allowed words4620 = true := by decide +kernel
def words87780 : List (List Nat) := [[419, 419], [31, 131, 281]]
theorem step87780 : FM06.SeedNumeric.valid 3247860 87780 37 allowed words87780 = true := by decide +kernel
end Q3247860
namespace Q3240930
def allowed : List Nat := [13, 17, 29, 31, 41, 47, 83, 167, 193, 211, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3240930 449 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3240930 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 3240930 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3240930 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3240930 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3240930 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem step2310 : FM06.SeedNumeric.valid 3240930 2310 23 allowed words2310 = true := by decide +kernel
def words53130 : List (List Nat) := [[41, 47, 193]]
theorem step53130 : FM06.SeedNumeric.valid 3240930 53130 61 allowed words53130 = true := by decide +kernel
end Q3240930
namespace Q3245970
def allowed : List Nat := [11, 19, 31, 37, 43, 67, 71, 127, 163, 211, 233, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3245970 449 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3245970 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 3245970 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 3245970 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3245970 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 3245970 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem step2730 : FM06.SeedNumeric.valid 3245970 2730 29 allowed words2730 = true := by decide +kernel
def words79170 : List (List Nat) := [[67, 71, 233]]
theorem step79170 : FM06.SeedNumeric.valid 3245970 79170 41 allowed words79170 = true := by decide +kernel
end Q3245970
namespace Q3273270
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 43, 83, 97, 151, 211, 239, 277, 409]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3273270 450 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3273270 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 3273270 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 3273270 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3273270 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3273270 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 3273270 2310 13 allowed words2310 = true := by decide +kernel
def words30030 : List (List Nat) := [[37, 43, 151], [19, 97, 277], [23, 83, 409]]
theorem step30030 : FM06.SeedNumeric.valid 3273270 30030 109 allowed words30030 = true := by decide +kernel
end Q3273270
namespace Q3294060
def allowed : List Nat := [13, 17, 19, 61, 83, 97, 137, 167, 271, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3294060 450 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 3294060 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 3294060 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 3294060 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 3294060 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 3294060 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167]]
theorem step4620 : FM06.SeedNumeric.valid 3294060 4620 23 allowed words4620 = true := by decide +kernel
def words106260 : List (List Nat) := [[83, 137, 271]]
theorem step106260 : FM06.SeedNumeric.valid 3294060 106260 31 allowed words106260 = true := by decide +kernel
end Q3294060
namespace Q3295110
def allowed : List Nat := [11, 19, 31, 37, 43, 67, 97, 127, 163, 211, 277, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3295110 450 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3295110 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 3295110 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 3295110 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3295110 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 3295110 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem step2730 : FM06.SeedNumeric.valid 3295110 2730 17 allowed words2730 = true := by decide +kernel
def words46410 : List (List Nat) := [[19, 97, 277]]
theorem step46410 : FM06.SeedNumeric.valid 3295110 46410 71 allowed words46410 = true := by decide +kernel
end Q3295110
namespace Q3304290
def allowed : List Nat := [7, 13, 23, 41, 47, 61, 101, 173, 211, 227, 229, 331, 433]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3304290 450 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3304290 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 3304290 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[7]]
theorem step6 : FM06.SeedNumeric.valid 3304290 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[61]]
theorem step30 : FM06.SeedNumeric.valid 3304290 30 11 allowed words30 = true := by decide +kernel
def words330 : List (List Nat) := [[331], [7, 23, 41]]
theorem step330 : FM06.SeedNumeric.valid 3304290 330 17 allowed words330 = true := by decide +kernel
def words5610 : List (List Nat) := [[7, 7, 229], [173, 227], [13, 47, 101]]
theorem step5610 : FM06.SeedNumeric.valid 3304290 5610 19 allowed words5610 = true := by decide +kernel
def words106590 : List (List Nat) := [[7, 211, 433]]
theorem step106590 : FM06.SeedNumeric.valid 3304290 106590 31 allowed words106590 = true := by decide +kernel
end Q3304290
namespace Q3333330
def allowed : List Nat := [17, 19, 23, 29, 31, 61, 73, 107, 127, 137, 179, 181, 239, 271, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3333330 451 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3333330 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17], [23]]
theorem step2 : FM06.SeedNumeric.valid 3333330 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [73]]
theorem step18 : FM06.SeedNumeric.valid 3333330 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 3333330 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[31, 61], [23, 137]]
theorem step630 : FM06.SeedNumeric.valid 3333330 630 11 allowed words630 = true := by decide +kernel
def words6930 : List (List Nat) := [[29, 239]]
theorem step6930 : FM06.SeedNumeric.valid 3333330 6930 13 allowed words6930 = true := by decide +kernel
def words90090 : List (List Nat) := [[29, 73, 383], [107, 127, 179]]
theorem step90090 : FM06.SeedNumeric.valid 3333330 90090 37 allowed words90090 = true := by decide +kernel
end Q3333330
namespace Q3377220
def allowed : List Nat := [13, 19, 29, 59, 61, 71, 83, 97, 167, 223, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3377220 451 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 3377220 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 3377220 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 3377220 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 3377220 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 3377220 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167]]
theorem step4620 : FM06.SeedNumeric.valid 3377220 4620 17 allowed words4620 = true := by decide +kernel
def words78540 : List (List Nat) := [[19, 19, 59, 59], [13, 29, 71, 223]]
theorem step78540 : FM06.SeedNumeric.valid 3377220 78540 43 allowed words78540 = true := by decide +kernel
end Q3377220
namespace Q3365670
def allowed : List Nat := [13, 17, 23, 29, 59, 61, 139, 149, 211, 239, 277, 281, 349]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3365670 451 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3365670 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 3365670 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3365670 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[61]]
theorem step30 : FM06.SeedNumeric.valid 3365670 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3365670 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239], [139, 349]]
theorem step2310 : FM06.SeedNumeric.valid 3365670 2310 31 allowed words2310 = true := by decide +kernel
def words71610 : List (List Nat) := [[23, 277, 281], [17, 23, 59, 149]]
theorem step71610 : FM06.SeedNumeric.valid 3365670 71610 47 allowed words71610 = true := by decide +kernel
end Q3365670
namespace Q3327870
def allowed : List Nat := [11, 19, 31, 37, 41, 43, 127, 137, 211, 313, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3327870 451 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3327870 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 3327870 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 3327870 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3327870 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 3327870 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127]]
theorem step2730 : FM06.SeedNumeric.valid 3327870 2730 23 allowed words2730 = true := by decide +kernel
def words62790 : List (List Nat) := [[41, 137, 313]]
theorem step62790 : FM06.SeedNumeric.valid 3327870 62790 53 allowed words62790 = true := by decide +kernel
end Q3327870
namespace Q3366510
def allowed : List Nat := [11, 13, 31, 37, 61, 193, 211, 331]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3366510 451 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3366510 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 3366510 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3366510 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3366510 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3366510 210 17 allowed words210 = true := by decide +kernel
def words3570 : List (List Nat) := [[37, 193]]
theorem step3570 : FM06.SeedNumeric.valid 3366510 3570 23 allowed words3570 = true := by decide +kernel
def words82110 : List (List Nat) := [[61, 61, 331]]
theorem step82110 : FM06.SeedNumeric.valid 3366510 82110 41 allowed words82110 = true := by decide +kernel
end Q3366510
namespace Q3354780
def allowed : List Nat := [7, 19, 29, 31, 37, 47, 53, 61, 79, 109, 131, 139, 191, 283]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3354780 451 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[7]]
theorem step1 : FM06.SeedNumeric.valid 3354780 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 3354780 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 3354780 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 3354780 60 11 allowed words60 = true := by decide +kernel
def words660 : List (List Nat) := [[7, 283], [19, 139]]
theorem step660 : FM06.SeedNumeric.valid 3354780 660 13 allowed words660 = true := by decide +kernel
def words8580 : List (List Nat) := [[131, 131], [31, 47, 53]]
theorem step8580 : FM06.SeedNumeric.valid 3354780 8580 17 allowed words8580 = true := by decide +kernel
def words145860 : List (List Nat) := [[29, 79, 191], [7, 31, 37, 109]]
theorem step145860 : FM06.SeedNumeric.valid 3354780 145860 23 allowed words145860 = true := by decide +kernel
end Q3354780
namespace Q3341910
def allowed : List Nat := [7, 17, 31, 61, 131, 181, 193, 211, 331]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3341910 451 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3341910 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 3341910 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[7]]
theorem step6 : FM06.SeedNumeric.valid 3341910 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 3341910 30 11 allowed words30 = true := by decide +kernel
def words330 : List (List Nat) := [[331]]
theorem step330 : FM06.SeedNumeric.valid 3341910 330 13 allowed words330 = true := by decide +kernel
def words4290 : List (List Nat) := [[61, 211], [131, 131]]
theorem step4290 : FM06.SeedNumeric.valid 3341910 4290 19 allowed words4290 = true := by decide +kernel
def words81510 : List (List Nat) := [[7, 181, 193]]
theorem step81510 : FM06.SeedNumeric.valid 3341910 81510 41 allowed words81510 = true := by decide +kernel
end Q3341910
namespace Q3423420
def allowed : List Nat := [17, 23, 29, 31, 37, 43, 53, 67, 71, 73, 83, 107, 127, 163, 167, 181, 257, 263, 397, 439]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3423420 452 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[23]]
theorem step1 : FM06.SeedNumeric.valid 3423420 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17], [29]]
theorem step4 : FM06.SeedNumeric.valid 3423420 4 9 allowed words4 = true := by decide +kernel
def words36 : List (List Nat) := [[37]]
theorem step36 : FM06.SeedNumeric.valid 3423420 36 5 allowed words36 = true := by decide +kernel
def words180 : List (List Nat) := [[181], [17, 53]]
theorem step180 : FM06.SeedNumeric.valid 3423420 180 7 allowed words180 = true := by decide +kernel
def words1260 : List (List Nat) := [[71, 71], [73, 397]]
theorem step1260 : FM06.SeedNumeric.valid 3423420 1260 11 allowed words1260 = true := by decide +kernel
def words13860 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem step13860 : FM06.SeedNumeric.valid 3423420 13860 13 allowed words13860 = true := by decide +kernel
def words180180 : List (List Nat) := [[107, 257, 439], [43, 67, 127, 163]]
theorem step180180 : FM06.SeedNumeric.valid 3423420 180180 19 allowed words180180 = true := by decide +kernel
end Q3423420
namespace Q3393390
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 151, 211, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3393390 452 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3393390 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 3393390 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 3393390 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3393390 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3393390 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 3393390 2310 13 allowed words2310 = true := by decide +kernel
def words30030 : List (List Nat) := [[37, 43, 151]]
theorem step30030 : FM06.SeedNumeric.valid 3393390 30030 113 allowed words30030 = true := by decide +kernel
end Q3393390
namespace Q3416490
def allowed : List Nat := [13, 19, 23, 37, 47, 83, 97, 151, 167, 181, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3416490 452 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3416490 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [23]]
theorem step2 : FM06.SeedNumeric.valid 3416490 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 3416490 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 3416490 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[13, 97]]
theorem step630 : FM06.SeedNumeric.valid 3416490 630 11 allowed words630 = true := by decide +kernel
def words6930 : List (List Nat) := [[83, 167]]
theorem step6930 : FM06.SeedNumeric.valid 3416490 6930 17 allowed words6930 = true := by decide +kernel
def words117810 : List (List Nat) := [[47, 83, 151]]
theorem step117810 : FM06.SeedNumeric.valid 3416490 117810 29 allowed words117810 = true := by decide +kernel
end Q3416490
namespace Q3434340
def allowed : List Nat := [11, 29, 43, 47, 61, 67, 73, 127, 157, 163, 239, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3434340 452 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 3434340 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 3434340 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[73]]
theorem step12 : FM06.SeedNumeric.valid 3434340 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 3434340 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [29, 29]]
theorem step420 : FM06.SeedNumeric.valid 3434340 420 13 allowed words420 = true := by decide +kernel
def words5460 : List (List Nat) := [[43, 127], [67, 163]]
theorem step5460 : FM06.SeedNumeric.valid 3434340 5460 17 allowed words5460 = true := by decide +kernel
def words92820 : List (List Nat) := [[47, 157, 239]]
theorem step92820 : FM06.SeedNumeric.valid 3434340 92820 37 allowed words92820 = true := by decide +kernel
end Q3434340
namespace Q3387930
def allowed : List Nat := [11, 19, 31, 37, 43, 53, 67, 71, 127, 163, 211, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3387930 452 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3387930 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 3387930 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 3387930 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3387930 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 3387930 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem step2730 : FM06.SeedNumeric.valid 3387930 2730 17 allowed words2730 = true := by decide +kernel
def words46410 : List (List Nat) := [[37, 53, 71]]
theorem step46410 : FM06.SeedNumeric.valid 3387930 46410 73 allowed words46410 = true := by decide +kernel
end Q3387930
namespace Q3404310
def allowed : List Nat := [11, 17, 19, 31, 37, 67, 71, 73, 163, 211, 233, 269, 277, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3404310 452 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3404310 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 3404310 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 3404310 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3404310 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 3404310 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[67, 163], [11, 17, 73]]
theorem step2730 : FM06.SeedNumeric.valid 3404310 2730 29 allowed words2730 = true := by decide +kernel
def words79170 : List (List Nat) := [[67, 71, 233], [17, 269, 277]]
theorem step79170 : FM06.SeedNumeric.valid 3404310 79170 43 allowed words79170 = true := by decide +kernel
end Q3404310
namespace Q3395490
def allowed : List Nat := [11, 13, 17, 31, 71, 83, 107, 151, 211, 281, 307]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3395490 452 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3395490 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 3395490 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3395490 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3395490 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3395490 210 19 allowed words210 = true := by decide +kernel
def words3990 : List (List Nat) := [[13, 307], [71, 281]]
theorem step3990 : FM06.SeedNumeric.valid 3395490 3990 23 allowed words3990 = true := by decide +kernel
def words91770 : List (List Nat) := [[31, 83, 107], [11, 13, 17, 151]]
theorem step91770 : FM06.SeedNumeric.valid 3395490 91770 37 allowed words91770 = true := by decide +kernel
end Q3395490
namespace Q3427710
def allowed : List Nat := [7, 23, 29, 31, 61, 79, 191, 211, 317, 331]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3427710 452 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3427710 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 3427710 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[7]]
theorem step6 : FM06.SeedNumeric.valid 3427710 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 3427710 30 11 allowed words30 = true := by decide +kernel
def words330 : List (List Nat) := [[331]]
theorem step330 : FM06.SeedNumeric.valid 3427710 330 13 allowed words330 = true := by decide +kernel
def words4290 : List (List Nat) := [[61, 211], [7, 29, 317]]
theorem step4290 : FM06.SeedNumeric.valid 3427710 4290 17 allowed words4290 = true := by decide +kernel
def words72930 : List (List Nat) := [[29, 79, 191]]
theorem step72930 : FM06.SeedNumeric.valid 3427710 72930 47 allowed words72930 = true := by decide +kernel
end Q3427710
namespace Q3453450
def allowed : List Nat := [17, 19, 31, 37, 53, 59, 61, 89, 151, 233, 263, 271, 347, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3453450 453 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3453450 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 3453450 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 3453450 6 25 allowed words6 = true := by decide +kernel
def words150 : List (List Nat) := [[151], [17, 53]]
theorem step150 : FM06.SeedNumeric.valid 3453450 150 7 allowed words150 = true := by decide +kernel
def words1050 : List (List Nat) := [[59, 89], [31, 271]]
theorem step1050 : FM06.SeedNumeric.valid 3453450 1050 11 allowed words1050 = true := by decide +kernel
def words11550 : List (List Nat) := [[233, 347], [17, 31, 263]]
theorem step11550 : FM06.SeedNumeric.valid 3453450 11550 13 allowed words11550 = true := by decide +kernel
def words150150 : List (List Nat) := [[17, 31, 61, 383]]
theorem step150150 : FM06.SeedNumeric.valid 3453450 150150 23 allowed words150150 = true := by decide +kernel
end Q3453450
namespace Q3483480
def allowed : List Nat := [17, 19, 23, 31, 37, 41, 43, 73, 127, 137, 151, 241, 263, 271, 359, 419]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3483480 453 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19], [23]]
theorem step1 : FM06.SeedNumeric.valid 3483480 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17]]
theorem step8 : FM06.SeedNumeric.valid 3483480 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 3483480 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[241]]
theorem step120 : FM06.SeedNumeric.valid 3483480 120 7 allowed words120 = true := by decide +kernel
def words840 : List (List Nat) := [[41, 41], [31, 271]]
theorem step840 : FM06.SeedNumeric.valid 3483480 840 11 allowed words840 = true := by decide +kernel
def words9240 : List (List Nat) := [[17, 31, 263], [419, 419]]
theorem step9240 : FM06.SeedNumeric.valid 3483480 9240 13 allowed words9240 = true := by decide +kernel
def words120120 : List (List Nat) := [[37, 43, 151], [127, 137, 359]]
theorem step120120 : FM06.SeedNumeric.valid 3483480 120120 29 allowed words120120 = true := by decide +kernel
end Q3483480
namespace Q3495030
def allowed : List Nat := [13, 19, 23, 29, 31, 97, 173, 211, 227, 239, 277]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3495030 453 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3495030 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 3495030 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3495030 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3495030 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3495030 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 3495030 2310 17 allowed words2310 = true := by decide +kernel
def words39270 : List (List Nat) := [[173, 227], [19, 97, 277]]
theorem step39270 : FM06.SeedNumeric.valid 3495030 39270 89 allowed words39270 = true := by decide +kernel
end Q3495030
namespace Q3467310
def allowed : List Nat := [13, 17, 29, 31, 47, 211, 239, 419, 431]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3467310 453 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3467310 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 3467310 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3467310 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3467310 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3467310 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 3467310 2310 19 allowed words2310 = true := by decide +kernel
def words43890 : List (List Nat) := [[419, 419], [13, 47, 431]]
theorem step43890 : FM06.SeedNumeric.valid 3467310 43890 79 allowed words43890 = true := by decide +kernel
end Q3467310
namespace Q3475290
def allowed : List Nat := [11, 17, 29, 31, 37, 41, 43, 73, 127, 131, 211, 281, 349, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3475290 453 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3475290 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 3475290 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[37]]
theorem step6 : FM06.SeedNumeric.valid 3475290 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3475290 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 3475290 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [11, 17, 73]]
theorem step2730 : FM06.SeedNumeric.valid 3475290 2730 19 allowed words2730 = true := by decide +kernel
def words51870 : List (List Nat) := [[29, 41, 349], [31, 131, 281]]
theorem step51870 : FM06.SeedNumeric.valid 3475290 51870 67 allowed words51870 = true := by decide +kernel
end Q3475290
namespace Q3469830
def allowed : List Nat := [11, 17, 19, 37, 43, 47, 61, 67, 71, 73, 83, 89, 127, 163, 211, 257, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3469830 453 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3469830 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 3469830 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 3469830 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[61]]
theorem step30 : FM06.SeedNumeric.valid 3469830 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 3469830 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [67, 163], [11, 17, 73]]
theorem step2730 : FM06.SeedNumeric.valid 3469830 2730 31 allowed words2730 = true := by decide +kernel
def words84630 : List (List Nat) := [[37, 89, 257], [11, 47, 71, 83]]
theorem step84630 : FM06.SeedNumeric.valid 3469830 84630 41 allowed words84630 = true := by decide +kernel
end Q3469830
namespace Q3543540
def allowed : List Nat := [17, 19, 31, 37, 43, 61, 83, 151, 167, 199, 263, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3543540 454 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 3543540 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 3543540 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 3543540 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 3543540 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [19, 199]]
theorem step420 : FM06.SeedNumeric.valid 3543540 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem step4620 : FM06.SeedNumeric.valid 3543540 4620 13 allowed words4620 = true := by decide +kernel
def words60060 : List (List Nat) := [[37, 43, 151]]
theorem step60060 : FM06.SeedNumeric.valid 3543540 60060 59 allowed words60060 = true := by decide +kernel
end Q3543540
namespace Q3550470
def allowed : List Nat := [13, 17, 19, 31, 59, 61, 83, 89, 103, 157, 167, 211, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3550470 454 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3550470 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 3550470 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3550470 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3550470 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3550470 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[83, 167], [103, 157]]
theorem step2310 : FM06.SeedNumeric.valid 3550470 2310 29 allowed words2310 = true := by decide +kernel
def words66990 : List (List Nat) := [[17, 17, 19, 61], [59, 89, 421]]
theorem step66990 : FM06.SeedNumeric.valid 3550470 66990 53 allowed words66990 = true := by decide +kernel
end Q3550470
namespace Q3504270
def allowed : List Nat := [13, 17, 29, 31, 79, 83, 149, 167, 211, 239, 349, 353]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3504270 454 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3504270 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 3504270 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3504270 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3504270 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3504270 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem step2310 : FM06.SeedNumeric.valid 3504270 2310 37 allowed words2310 = true := by decide +kernel
def words85470 : List (List Nat) := [[13, 149, 353], [31, 79, 349]]
theorem step85470 : FM06.SeedNumeric.valid 3504270 85470 41 allowed words85470 = true := by decide +kernel
end Q3504270
namespace Q3527160
def allowed : List Nat := [11, 23, 29, 37, 41, 53, 67, 73, 107, 131, 163, 211, 241, 317, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3527160 454 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [23]]
theorem step1 : FM06.SeedNumeric.valid 3527160 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[41]]
theorem step8 : FM06.SeedNumeric.valid 3527160 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 3527160 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[11, 11], [241]]
theorem step120 : FM06.SeedNumeric.valid 3527160 120 7 allowed words120 = true := by decide +kernel
def words840 : List (List Nat) := [[29, 29], [41, 41], [53, 317]]
theorem step840 : FM06.SeedNumeric.valid 3527160 840 13 allowed words840 = true := by decide +kernel
def words10920 : List (List Nat) := [[67, 163]]
theorem step10920 : FM06.SeedNumeric.valid 3527160 10920 17 allowed words10920 = true := by decide +kernel
def words185640 : List (List Nat) := [[37, 131, 383], [41, 73, 107, 211]]
theorem step185640 : FM06.SeedNumeric.valid 3527160 185640 19 allowed words185640 = true := by decide +kernel
end Q3527160
namespace Q3530730
def allowed : List Nat := [11, 13, 31, 37, 61, 193, 211, 331, 337, 443]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3530730 454 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3530730 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 3530730 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3530730 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3530730 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3530730 210 17 allowed words210 = true := by decide +kernel
def words3570 : List (List Nat) := [[37, 193]]
theorem step3570 : FM06.SeedNumeric.valid 3530730 3570 23 allowed words3570 = true := by decide +kernel
def words82110 : List (List Nat) := [[61, 61, 331], [11, 337, 443]]
theorem step82110 : FM06.SeedNumeric.valid 3530730 82110 43 allowed words82110 = true := by decide +kernel
end Q3530730
namespace Q3504930
def allowed : List Nat := [7, 17, 31, 61, 131, 181, 193, 211, 331]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3504930 454 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3504930 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 3504930 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[7]]
theorem step6 : FM06.SeedNumeric.valid 3504930 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 3504930 30 11 allowed words30 = true := by decide +kernel
def words330 : List (List Nat) := [[331]]
theorem step330 : FM06.SeedNumeric.valid 3504930 330 13 allowed words330 = true := by decide +kernel
def words4290 : List (List Nat) := [[61, 211], [131, 131]]
theorem step4290 : FM06.SeedNumeric.valid 3504930 4290 19 allowed words4290 = true := by decide +kernel
def words81510 : List (List Nat) := [[7, 181, 193]]
theorem step81510 : FM06.SeedNumeric.valid 3504930 81510 43 allowed words81510 = true := by decide +kernel
end Q3504930
namespace Q3573570
def allowed : List Nat := [19, 23, 31, 37, 41, 47, 59, 61, 67, 73, 103, 139, 157, 193, 233, 241, 251, 347, 349]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3573570 455 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3573570 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 3573570 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 3573570 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 3573570 30 49 allowed words30 = true := by decide +kernel
def words1470 : List (List Nat) := [[41, 251]]
theorem step1470 : FM06.SeedNumeric.valid 3573570 1470 11 allowed words1470 = true := by decide +kernel
def words16170 : List (List Nat) := [[103, 157], [139, 349], [233, 347]]
theorem step16170 : FM06.SeedNumeric.valid 3573570 16170 13 allowed words16170 = true := by decide +kernel
def words210210 : List (List Nat) := [[19, 37, 67, 241], [47, 47, 73, 73], [23, 59, 61, 193]]
theorem step210210 : FM06.SeedNumeric.valid 3573570 210210 17 allowed words210210 = true := by decide +kernel
end Q3573570
namespace Q3612840
def allowed : List Nat := [13, 19, 29, 31, 37, 41, 43, 47, 59, 73, 151, 241, 271, 283, 419]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3612840 455 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 3612840 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[41]]
theorem step8 : FM06.SeedNumeric.valid 3612840 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 3612840 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[241]]
theorem step120 : FM06.SeedNumeric.valid 3612840 120 7 allowed words120 = true := by decide +kernel
def words840 : List (List Nat) := [[29, 29], [31, 271]]
theorem step840 : FM06.SeedNumeric.valid 3612840 840 11 allowed words840 = true := by decide +kernel
def words9240 : List (List Nat) := [[419, 419], [37, 43, 151]]
theorem step9240 : FM06.SeedNumeric.valid 3612840 9240 17 allowed words9240 = true := by decide +kernel
def words157080 : List (List Nat) := [[19, 19, 59, 59], [13, 13, 29, 47, 283]]
theorem step157080 : FM06.SeedNumeric.valid 3612840 157080 23 allowed words157080 = true := by decide +kernel
end Q3612840
namespace Q3598980
def allowed : List Nat := [13, 17, 23, 31, 47, 61, 83, 97, 131, 167, 281, 419, 421, 431]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3598980 455 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[23]]
theorem step1 : FM06.SeedNumeric.valid 3598980 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 3598980 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 3598980 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 3598980 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 3598980 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167]]
theorem step4620 : FM06.SeedNumeric.valid 3598980 4620 19 allowed words4620 = true := by decide +kernel
def words87780 : List (List Nat) := [[419, 419], [13, 47, 431], [31, 131, 281]]
theorem step87780 : FM06.SeedNumeric.valid 3598980 87780 41 allowed words87780 = true := by decide +kernel
end Q3598980
namespace Q3559710
def allowed : List Nat := [13, 17, 29, 31, 41, 47, 83, 167, 193, 211, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3559710 455 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3559710 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 3559710 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3559710 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3559710 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3559710 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem step2310 : FM06.SeedNumeric.valid 3559710 2310 23 allowed words2310 = true := by decide +kernel
def words53130 : List (List Nat) := [[41, 47, 193]]
theorem step53130 : FM06.SeedNumeric.valid 3559710 53130 67 allowed words53130 = true := by decide +kernel
end Q3559710
namespace Q3579030
def allowed : List Nat := [11, 29, 31, 37, 43, 53, 61, 67, 71, 109, 149, 181, 271, 277]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3579030 455 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3579030 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 3579030 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[37]]
theorem step18 : FM06.SeedNumeric.valid 3579030 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 3579030 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[31, 61]]
theorem step630 : FM06.SeedNumeric.valid 3579030 630 13 allowed words630 = true := by decide +kernel
def words8190 : List (List Nat) := [[181, 181], [37, 53, 71]]
theorem step8190 : FM06.SeedNumeric.valid 3579030 8190 19 allowed words8190 = true := by decide +kernel
def words155610 : List (List Nat) := [[67, 109, 277], [29, 43, 67, 149]]
theorem step155610 : FM06.SeedNumeric.valid 3579030 155610 23 allowed words155610 = true := by decide +kernel
end Q3579030
namespace Q3594990
def allowed : List Nat := [11, 13, 23, 31, 37, 71, 89, 109, 127, 149, 163, 173, 193, 211]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3594990 455 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3594990 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 3594990 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3594990 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3594990 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3594990 210 17 allowed words210 = true := by decide +kernel
def words3570 : List (List Nat) := [[37, 193], [11, 23, 127]]
theorem step3570 : FM06.SeedNumeric.valid 3594990 3570 19 allowed words3570 = true := by decide +kernel
def words67830 : List (List Nat) := [[71, 109, 149], [89, 163, 173]]
theorem step67830 : FM06.SeedNumeric.valid 3594990 67830 53 allowed words67830 = true := by decide +kernel
end Q3594990
namespace Q3587010
def allowed : List Nat := [11, 13, 23, 41, 61, 103, 137, 167, 211, 241, 307]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3587010 455 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3587010 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 3587010 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3587010 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[61]]
theorem step30 : FM06.SeedNumeric.valid 3587010 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3587010 210 19 allowed words210 = true := by decide +kernel
def words3990 : List (List Nat) := [[13, 307]]
theorem step3990 : FM06.SeedNumeric.valid 3587010 3990 29 allowed words3990 = true := by decide +kernel
def words115710 : List (List Nat) := [[41, 103, 137], [23, 167, 241]]
theorem step115710 : FM06.SeedNumeric.valid 3587010 115710 31 allowed words115710 = true := by decide +kernel
end Q3587010
namespace Q3663660
def allowed : List Nat := [17, 19, 23, 31, 37, 43, 83, 151, 167, 181, 199, 241, 263, 409, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3663660 456 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 3663660 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 3663660 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 3663660 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[181], [241]]
theorem step60 : FM06.SeedNumeric.valid 3663660 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [19, 199]]
theorem step420 : FM06.SeedNumeric.valid 3663660 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem step4620 : FM06.SeedNumeric.valid 3663660 4620 13 allowed words4620 = true := by decide +kernel
def words60060 : List (List Nat) := [[37, 43, 151], [23, 83, 409]]
theorem step60060 : FM06.SeedNumeric.valid 3663660 60060 61 allowed words60060 = true := by decide +kernel
end Q3663660
namespace Q3652110
def allowed : List Nat := [13, 19, 23, 29, 37, 47, 83, 97, 127, 151, 173, 181, 239, 271, 311]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3652110 456 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3652110 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [23]]
theorem step2 : FM06.SeedNumeric.valid 3652110 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 3652110 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 3652110 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[13, 97]]
theorem step630 : FM06.SeedNumeric.valid 3652110 630 11 allowed words630 = true := by decide +kernel
def words6930 : List (List Nat) := [[29, 239]]
theorem step6930 : FM06.SeedNumeric.valid 3652110 6930 17 allowed words6930 = true := by decide +kernel
def words117810 : List (List Nat) := [[47, 83, 151], [127, 173, 311]]
theorem step117810 : FM06.SeedNumeric.valid 3652110 117810 31 allowed words117810 = true := by decide +kernel
end Q3652110
namespace Q3642870
def allowed : List Nat := [13, 17, 29, 31, 43, 59, 173, 211, 239, 419]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3642870 456 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3642870 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 3642870 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3642870 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3642870 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3642870 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 3642870 2310 19 allowed words2310 = true := by decide +kernel
def words43890 : List (List Nat) := [[419, 419], [43, 59, 173]]
theorem step43890 : FM06.SeedNumeric.valid 3642870 43890 83 allowed words43890 = true := by decide +kernel
end Q3642870
namespace Q3666390
def allowed : List Nat := [11, 19, 31, 37, 43, 53, 67, 71, 97, 127, 163, 211, 277, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3666390 456 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3666390 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 3666390 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 3666390 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3666390 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 3666390 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem step2730 : FM06.SeedNumeric.valid 3666390 2730 17 allowed words2730 = true := by decide +kernel
def words46410 : List (List Nat) := [[37, 53, 71], [19, 97, 277]]
theorem step46410 : FM06.SeedNumeric.valid 3666390 46410 79 allowed words46410 = true := by decide +kernel
end Q3666390
namespace Q3641820
def allowed : List Nat := [11, 17, 31, 37, 41, 43, 61, 79, 127, 137, 223, 257, 313, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3641820 456 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 3641820 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 3641820 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 3641820 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 3641820 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [41, 41]]
theorem step420 : FM06.SeedNumeric.valid 3641820 420 13 allowed words420 = true := by decide +kernel
def words5460 : List (List Nat) := [[43, 127]]
theorem step5460 : FM06.SeedNumeric.valid 3641820 5460 23 allowed words5460 = true := by decide +kernel
def words125580 : List (List Nat) := [[41, 137, 313], [17, 17, 257, 257], [31, 43, 79, 223]]
theorem step125580 : FM06.SeedNumeric.valid 3641820 125580 29 allowed words125580 = true := by decide +kernel
end Q3641820
namespace Q3639090
def allowed : List Nat := [11, 17, 19, 37, 61, 67, 73, 89, 163, 211, 257, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3639090 456 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3639090 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 3639090 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 3639090 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[61]]
theorem step30 : FM06.SeedNumeric.valid 3639090 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 3639090 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[67, 163], [11, 17, 73]]
theorem step2730 : FM06.SeedNumeric.valid 3639090 2730 31 allowed words2730 = true := by decide +kernel
def words84630 : List (List Nat) := [[37, 89, 257]]
theorem step84630 : FM06.SeedNumeric.valid 3639090 84630 43 allowed words84630 = true := by decide +kernel
end Q3639090
namespace Q3723720
def allowed : List Nat := [17, 19, 23, 29, 37, 43, 73, 127, 137, 151, 157, 233, 241, 419]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3723720 457 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19], [23]]
theorem step1 : FM06.SeedNumeric.valid 3723720 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17]]
theorem step8 : FM06.SeedNumeric.valid 3723720 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 3723720 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[241]]
theorem step120 : FM06.SeedNumeric.valid 3723720 120 7 allowed words120 = true := by decide +kernel
def words840 : List (List Nat) := [[29, 29], [137, 233]]
theorem step840 : FM06.SeedNumeric.valid 3723720 840 11 allowed words840 = true := by decide +kernel
def words9240 : List (List Nat) := [[419, 419], [19, 127, 157]]
theorem step9240 : FM06.SeedNumeric.valid 3723720 9240 13 allowed words9240 = true := by decide +kernel
def words120120 : List (List Nat) := [[37, 43, 151]]
theorem step120120 : FM06.SeedNumeric.valid 3723720 120120 31 allowed words120120 = true := by decide +kernel
end Q3723720
namespace Q3693690
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 61, 73, 107, 127, 137, 179, 181, 239, 271, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3693690 457 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3693690 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17], [23]]
theorem step2 : FM06.SeedNumeric.valid 3693690 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 3693690 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 3693690 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[31, 61], [23, 137]]
theorem step630 : FM06.SeedNumeric.valid 3693690 630 11 allowed words630 = true := by decide +kernel
def words6930 : List (List Nat) := [[29, 239]]
theorem step6930 : FM06.SeedNumeric.valid 3693690 6930 13 allowed words6930 = true := by decide +kernel
def words90090 : List (List Nat) := [[29, 73, 383], [107, 127, 179]]
theorem step90090 : FM06.SeedNumeric.valid 3693690 90090 41 allowed words90090 = true := by decide +kernel
end Q3693690
namespace Q3730650
def allowed : List Nat := [13, 23, 29, 31, 43, 47, 59, 67, 83, 107, 127, 137, 151, 173, 233, 271, 347]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3730650 457 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3730650 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 3730650 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3730650 6 25 allowed words6 = true := by decide +kernel
def words150 : List (List Nat) := [[151], [13, 127]]
theorem step150 : FM06.SeedNumeric.valid 3730650 150 7 allowed words150 = true := by decide +kernel
def words1050 : List (List Nat) := [[23, 137], [31, 271]]
theorem step1050 : FM06.SeedNumeric.valid 3730650 1050 11 allowed words1050 = true := by decide +kernel
def words11550 : List (List Nat) := [[233, 347], [29, 67, 107], [43, 59, 173]]
theorem step11550 : FM06.SeedNumeric.valid 3730650 11550 17 allowed words11550 = true := by decide +kernel
def words196350 : List (List Nat) := [[47, 83, 151]]
theorem step196350 : FM06.SeedNumeric.valid 3730650 196350 19 allowed words196350 = true := by decide +kernel
end Q3730650
namespace Q3691380
def allowed : List Nat := [13, 19, 29, 59, 61, 71, 83, 97, 167, 223, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3691380 457 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 3691380 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 3691380 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 3691380 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 3691380 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 3691380 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167]]
theorem step4620 : FM06.SeedNumeric.valid 3691380 4620 17 allowed words4620 = true := by decide +kernel
def words78540 : List (List Nat) := [[19, 19, 59, 59], [13, 29, 71, 223]]
theorem step78540 : FM06.SeedNumeric.valid 3691380 78540 47 allowed words78540 = true := by decide +kernel
end Q3691380
namespace Q3675210
def allowed : List Nat := [13, 17, 29, 31, 83, 149, 167, 211, 239, 353]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3675210 457 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3675210 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 3675210 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3675210 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3675210 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3675210 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem step2310 : FM06.SeedNumeric.valid 3675210 2310 37 allowed words2310 = true := by decide +kernel
def words85470 : List (List Nat) := [[13, 149, 353]]
theorem step85470 : FM06.SeedNumeric.valid 3675210 85470 43 allowed words85470 = true := by decide +kernel
end Q3675210
namespace Q3682770
def allowed : List Nat := [11, 29, 31, 37, 41, 43, 67, 109, 127, 131, 163, 211, 277, 281, 349, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3682770 457 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3682770 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 3682770 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[37]]
theorem step6 : FM06.SeedNumeric.valid 3682770 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3682770 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 3682770 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem step2730 : FM06.SeedNumeric.valid 3682770 2730 19 allowed words2730 = true := by decide +kernel
def words51870 : List (List Nat) := [[29, 41, 349], [31, 131, 281], [67, 109, 277]]
theorem step51870 : FM06.SeedNumeric.valid 3682770 51870 71 allowed words51870 = true := by decide +kernel
end Q3682770
namespace Q3704610
def allowed : List Nat := [11, 19, 31, 37, 41, 43, 127, 137, 211, 313, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3704610 457 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3704610 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 3704610 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 3704610 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3704610 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 3704610 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127]]
theorem step2730 : FM06.SeedNumeric.valid 3704610 2730 23 allowed words2730 = true := by decide +kernel
def words62790 : List (List Nat) := [[41, 137, 313]]
theorem step62790 : FM06.SeedNumeric.valid 3704610 62790 59 allowed words62790 = true := by decide +kernel
end Q3704610
namespace Q3720990
def allowed : List Nat := [11, 19, 23, 31, 37, 43, 67, 71, 127, 163, 211, 233, 359, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3720990 457 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3720990 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 3720990 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 3720990 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3720990 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 3720990 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem step2730 : FM06.SeedNumeric.valid 3720990 2730 29 allowed words2730 = true := by decide +kernel
def words79170 : List (List Nat) := [[67, 71, 233], [23, 163, 359]]
theorem step79170 : FM06.SeedNumeric.valid 3720990 79170 47 allowed words79170 = true := by decide +kernel
end Q3720990
namespace Q3774540
def allowed : List Nat := [13, 17, 23, 31, 47, 61, 83, 97, 131, 167, 281, 419, 421, 431]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3774540 458 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[23]]
theorem step1 : FM06.SeedNumeric.valid 3774540 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 3774540 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 3774540 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 3774540 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 3774540 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167]]
theorem step4620 : FM06.SeedNumeric.valid 3774540 4620 19 allowed words4620 = true := by decide +kernel
def words87780 : List (List Nat) := [[419, 419], [13, 47, 431], [31, 131, 281]]
theorem step87780 : FM06.SeedNumeric.valid 3774540 87780 43 allowed words87780 = true := by decide +kernel
end Q3774540
namespace Q3772230
def allowed : List Nat := [13, 17, 29, 31, 41, 47, 61, 67, 83, 167, 193, 211, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3772230 458 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3772230 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 3772230 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3772230 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3772230 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3772230 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem step2310 : FM06.SeedNumeric.valid 3772230 2310 23 allowed words2310 = true := by decide +kernel
def words53130 : List (List Nat) := [[13, 61, 67], [41, 47, 193]]
theorem step53130 : FM06.SeedNumeric.valid 3772230 53130 71 allowed words53130 = true := by decide +kernel
end Q3772230
namespace Q3795330
def allowed : List Nat := [13, 17, 23, 29, 59, 61, 139, 149, 211, 239, 277, 281, 349]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3795330 458 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3795330 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 3795330 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3795330 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[61]]
theorem step30 : FM06.SeedNumeric.valid 3795330 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3795330 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239], [139, 349]]
theorem step2310 : FM06.SeedNumeric.valid 3795330 2310 31 allowed words2310 = true := by decide +kernel
def words71610 : List (List Nat) := [[23, 277, 281], [17, 23, 59, 149]]
theorem step71610 : FM06.SeedNumeric.valid 3795330 71610 53 allowed words71610 = true := by decide +kernel
end Q3795330
namespace Q3786510
def allowed : List Nat := [11, 29, 31, 37, 41, 43, 67, 127, 163, 211, 349, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3786510 458 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3786510 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 3786510 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[37]]
theorem step6 : FM06.SeedNumeric.valid 3786510 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3786510 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 3786510 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem step2730 : FM06.SeedNumeric.valid 3786510 2730 19 allowed words2730 = true := by decide +kernel
def words51870 : List (List Nat) := [[29, 41, 349]]
theorem step51870 : FM06.SeedNumeric.valid 3786510 51870 73 allowed words51870 = true := by decide +kernel
end Q3786510
namespace Q3762570
def allowed : List Nat := [11, 13, 17, 31, 71, 73, 83, 89, 107, 113, 151, 211, 281, 307]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3762570 458 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3762570 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 3762570 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3762570 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3762570 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3762570 210 19 allowed words210 = true := by decide +kernel
def words3990 : List (List Nat) := [[13, 307], [71, 281]]
theorem step3990 : FM06.SeedNumeric.valid 3762570 3990 23 allowed words3990 = true := by decide +kernel
def words91770 : List (List Nat) := [[31, 83, 107], [11, 13, 17, 151], [73, 89, 113]]
theorem step91770 : FM06.SeedNumeric.valid 3762570 91770 41 allowed words91770 = true := by decide +kernel
end Q3762570
namespace Q3749460
def allowed : List Nat := [7, 17, 31, 37, 61, 97, 131, 139, 233, 281, 283]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3749460 458 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[7]]
theorem step1 : FM06.SeedNumeric.valid 3749460 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 3749460 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 3749460 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 3749460 60 11 allowed words60 = true := by decide +kernel
def words660 : List (List Nat) := [[7, 283], [17, 233]]
theorem step660 : FM06.SeedNumeric.valid 3749460 660 13 allowed words660 = true := by decide +kernel
def words8580 : List (List Nat) := [[131, 131], [7, 97, 139]]
theorem step8580 : FM06.SeedNumeric.valid 3749460 8580 19 allowed words8580 = true := by decide +kernel
def words163020 : List (List Nat) := [[31, 131, 281]]
theorem step163020 : FM06.SeedNumeric.valid 3749460 163020 23 allowed words163020 = true := by decide +kernel
end Q3749460
namespace Q3813810
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 43, 83, 151, 211, 239, 409]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3813810 459 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3813810 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 3813810 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 3813810 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3813810 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3813810 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 3813810 2310 13 allowed words2310 = true := by decide +kernel
def words30030 : List (List Nat) := [[37, 43, 151], [23, 83, 409]]
theorem step30030 : FM06.SeedNumeric.valid 3813810 30030 127 allowed words30030 = true := by decide +kernel
end Q3813810
namespace Q3809190
def allowed : List Nat := [13, 23, 29, 31, 173, 211, 227, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3809190 459 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3809190 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 3809190 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3809190 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3809190 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3809190 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 3809190 2310 17 allowed words2310 = true := by decide +kernel
def words39270 : List (List Nat) := [[173, 227]]
theorem step39270 : FM06.SeedNumeric.valid 3809190 39270 97 allowed words39270 = true := by decide +kernel
end Q3809190
namespace Q3818430
def allowed : List Nat := [13, 17, 37, 47, 83, 97, 167, 181, 271, 431]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3818430 459 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3818430 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [17]]
theorem step2 : FM06.SeedNumeric.valid 3818430 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[37]]
theorem step18 : FM06.SeedNumeric.valid 3818430 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 3818430 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[13, 97]]
theorem step630 : FM06.SeedNumeric.valid 3818430 630 11 allowed words630 = true := by decide +kernel
def words6930 : List (List Nat) := [[83, 167]]
theorem step6930 : FM06.SeedNumeric.valid 3818430 6930 19 allowed words6930 = true := by decide +kernel
def words131670 : List (List Nat) := [[13, 47, 431]]
theorem step131670 : FM06.SeedNumeric.valid 3818430 131670 29 allowed words131670 = true := by decide +kernel
end Q3818430
namespace Q3805620
def allowed : List Nat := [11, 29, 37, 43, 47, 61, 67, 127, 157, 163, 239, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3805620 459 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 3805620 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 3805620 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 3805620 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 3805620 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [29, 29]]
theorem step420 : FM06.SeedNumeric.valid 3805620 420 13 allowed words420 = true := by decide +kernel
def words5460 : List (List Nat) := [[43, 127], [67, 163]]
theorem step5460 : FM06.SeedNumeric.valid 3805620 5460 17 allowed words5460 = true := by decide +kernel
def words92820 : List (List Nat) := [[47, 157, 239]]
theorem step92820 : FM06.SeedNumeric.valid 3805620 92820 41 allowed words92820 = true := by decide +kernel
end Q3805620
namespace Q3852030
def allowed : List Nat := [11, 19, 23, 31, 37, 43, 53, 67, 71, 127, 163, 211, 359, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3852030 459 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3852030 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 3852030 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 3852030 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3852030 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 3852030 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem step2730 : FM06.SeedNumeric.valid 3852030 2730 17 allowed words2730 = true := by decide +kernel
def words46410 : List (List Nat) := [[37, 53, 71], [23, 163, 359]]
theorem step46410 : FM06.SeedNumeric.valid 3852030 46410 83 allowed words46410 = true := by decide +kernel
end Q3852030
namespace Q3838380
def allowed : List Nat := [11, 17, 29, 31, 41, 43, 61, 67, 73, 127, 131, 163, 281, 349, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3838380 459 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 3838380 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 3838380 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[73]]
theorem step12 : FM06.SeedNumeric.valid 3838380 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 3838380 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [29, 29]]
theorem step420 : FM06.SeedNumeric.valid 3838380 420 13 allowed words420 = true := by decide +kernel
def words5460 : List (List Nat) := [[43, 127], [67, 163]]
theorem step5460 : FM06.SeedNumeric.valid 3838380 5460 19 allowed words5460 = true := by decide +kernel
def words103740 : List (List Nat) := [[29, 41, 349], [31, 131, 281]]
theorem step103740 : FM06.SeedNumeric.valid 3838380 103740 37 allowed words103740 = true := by decide +kernel
end Q3838380
namespace Q3830190
def allowed : List Nat := [11, 19, 31, 37, 41, 43, 127, 137, 199, 211, 307, 313, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3830190 459 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3830190 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 3830190 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 3830190 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3830190 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 3830190 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127]]
theorem step2730 : FM06.SeedNumeric.valid 3830190 2730 23 allowed words2730 = true := by decide +kernel
def words62790 : List (List Nat) := [[41, 137, 313], [37, 199, 307]]
theorem step62790 : FM06.SeedNumeric.valid 3830190 62790 61 allowed words62790 = true := by decide +kernel
end Q3830190
namespace Q3859170
def allowed : List Nat := [11, 13, 31, 37, 43, 61, 127, 193, 211, 331, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3859170 459 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3859170 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 3859170 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3859170 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3859170 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3859170 210 17 allowed words210 = true := by decide +kernel
def words3570 : List (List Nat) := [[37, 193]]
theorem step3570 : FM06.SeedNumeric.valid 3859170 3570 23 allowed words3570 = true := by decide +kernel
def words82110 : List (List Nat) := [[61, 61, 331], [43, 127, 421]]
theorem step82110 : FM06.SeedNumeric.valid 3859170 82110 47 allowed words82110 = true := by decide +kernel
end Q3859170
namespace Q3873870
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 61, 73, 137, 181, 239, 271, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3873870 460 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3873870 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17], [23]]
theorem step2 : FM06.SeedNumeric.valid 3873870 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 3873870 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 3873870 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[31, 61], [23, 137]]
theorem step630 : FM06.SeedNumeric.valid 3873870 630 11 allowed words630 = true := by decide +kernel
def words6930 : List (List Nat) := [[29, 239]]
theorem step6930 : FM06.SeedNumeric.valid 3873870 6930 13 allowed words6930 = true := by decide +kernel
def words90090 : List (List Nat) := [[29, 73, 383]]
theorem step90090 : FM06.SeedNumeric.valid 3873870 90090 43 allowed words90090 = true := by decide +kernel
end Q3873870
namespace Q3906210
def allowed : List Nat := [13, 17, 29, 31, 41, 191, 211, 239, 241, 419]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3906210 460 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3906210 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 3906210 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3906210 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3906210 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3906210 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 3906210 2310 19 allowed words2310 = true := by decide +kernel
def words43890 : List (List Nat) := [[419, 419], [41, 191, 241]]
theorem step43890 : FM06.SeedNumeric.valid 3906210 43890 89 allowed words43890 = true := by decide +kernel
end Q3906210
namespace Q3878490
def allowed : List Nat := [13, 17, 29, 31, 61, 67, 83, 167, 211, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3878490 460 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3878490 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 3878490 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3878490 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3878490 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3878490 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem step2310 : FM06.SeedNumeric.valid 3878490 2310 23 allowed words2310 = true := by decide +kernel
def words53130 : List (List Nat) := [[13, 61, 67]]
theorem step53130 : FM06.SeedNumeric.valid 3878490 53130 73 allowed words53130 = true := by decide +kernel
end Q3878490
namespace Q3892980
def allowed : List Nat := [11, 17, 19, 29, 37, 41, 43, 61, 127, 137, 149, 313, 421, 439]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3892980 460 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 3892980 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 3892980 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 3892980 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 3892980 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [29, 29]]
theorem step420 : FM06.SeedNumeric.valid 3892980 420 13 allowed words420 = true := by decide +kernel
def words5460 : List (List Nat) := [[43, 127]]
theorem step5460 : FM06.SeedNumeric.valid 3892980 5460 23 allowed words5460 = true := by decide +kernel
def words125580 : List (List Nat) := [[41, 137, 313], [19, 29, 149, 439]]
theorem step125580 : FM06.SeedNumeric.valid 3892980 125580 31 allowed words125580 = true := by decide +kernel
end Q3892980
namespace Q3879876
def allowed : List Nat := [5, 23, 31, 37, 41, 43, 61, 79, 97, 109, 163, 197, 223, 293, 311, 337]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3879876 460 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[23]]
theorem step1 : FM06.SeedNumeric.valid 3879876 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[5]]
theorem step4 : FM06.SeedNumeric.valid 3879876 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[5, 5], [61]]
theorem step12 : FM06.SeedNumeric.valid 3879876 12 7 allowed words12 = true := by decide +kernel
def words84 : List (List Nat) := [[337]]
theorem step84 : FM06.SeedNumeric.valid 3879876 84 11 allowed words84 = true := by decide +kernel
def words924 : List (List Nat) := [[5, 5, 37]]
theorem step924 : FM06.SeedNumeric.valid 3879876 924 13 allowed words924 = true := by decide +kernel
def words12012 : List (List Nat) := [[41, 293]]
theorem step12012 : FM06.SeedNumeric.valid 3879876 12012 17 allowed words12012 = true := by decide +kernel
def words204204 : List (List Nat) := [[5, 97, 109, 197], [31, 43, 79, 223], [23, 31, 163, 311]]
theorem step204204 : FM06.SeedNumeric.valid 3879876 204204 19 allowed words204204 = true := by decide +kernel
end Q3879876
namespace Q3933930
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 151, 211, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3933930 461 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3933930 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 3933930 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 3933930 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3933930 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3933930 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 3933930 2310 13 allowed words2310 = true := by decide +kernel
def words30030 : List (List Nat) := [[37, 43, 151]]
theorem step30030 : FM06.SeedNumeric.valid 3933930 30030 131 allowed words30030 = true := by decide +kernel
end Q3933930
namespace Q3966270
def allowed : List Nat := [13, 23, 29, 31, 173, 211, 227, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3966270 461 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3966270 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 3966270 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3966270 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3966270 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3966270 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 3966270 2310 17 allowed words2310 = true := by decide +kernel
def words39270 : List (List Nat) := [[173, 227]]
theorem step39270 : FM06.SeedNumeric.valid 3966270 39270 101 allowed words39270 = true := by decide +kernel
end Q3966270
namespace Q3931620
def allowed : List Nat := [13, 17, 19, 47, 61, 83, 97, 139, 167, 269, 421, 461]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3931620 461 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 3931620 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 3931620 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 3931620 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 3931620 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 3931620 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167]]
theorem step4620 : FM06.SeedNumeric.valid 3931620 4620 23 allowed words4620 = true := by decide +kernel
def words106260 : List (List Nat) := [[461, 461], [13, 47, 139, 269]]
theorem step106260 : FM06.SeedNumeric.valid 3931620 106260 37 allowed words106260 = true := by decide +kernel
end Q3931620
namespace Q3952410
def allowed : List Nat := [13, 17, 19, 31, 61, 83, 103, 157, 167, 211]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3952410 461 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3952410 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 3952410 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 3952410 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 3952410 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 3952410 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[83, 167], [103, 157]]
theorem step2310 : FM06.SeedNumeric.valid 3952410 2310 29 allowed words2310 = true := by decide +kernel
def words66990 : List (List Nat) := [[17, 17, 19, 61]]
theorem step66990 : FM06.SeedNumeric.valid 3952410 66990 59 allowed words66990 = true := by decide +kernel
end Q3952410
namespace Q3991260
def allowed : List Nat := [11, 29, 37, 47, 61, 67, 131, 157, 163, 239, 383, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3991260 461 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 3991260 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 3991260 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 3991260 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 3991260 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [29, 29]]
theorem step420 : FM06.SeedNumeric.valid 3991260 420 13 allowed words420 = true := by decide +kernel
def words5460 : List (List Nat) := [[67, 163]]
theorem step5460 : FM06.SeedNumeric.valid 3991260 5460 17 allowed words5460 = true := by decide +kernel
def words92820 : List (List Nat) := [[47, 157, 239], [37, 131, 383]]
theorem step92820 : FM06.SeedNumeric.valid 3991260 92820 43 allowed words92820 = true := by decide +kernel
end Q3991260
namespace Q3977610
def allowed : List Nat := [11, 17, 19, 37, 43, 61, 67, 73, 89, 127, 163, 211, 257, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3977610 461 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3977610 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 3977610 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 3977610 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[61]]
theorem step30 : FM06.SeedNumeric.valid 3977610 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 3977610 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [67, 163], [11, 17, 73]]
theorem step2730 : FM06.SeedNumeric.valid 3977610 2730 31 allowed words2730 = true := by decide +kernel
def words84630 : List (List Nat) := [[37, 89, 257]]
theorem step84630 : FM06.SeedNumeric.valid 3977610 84630 47 allowed words84630 = true := by decide +kernel
end Q3977610
namespace Q3934140
def allowed : List Nat := [11, 13, 37, 41, 47, 61, 83, 97, 157, 179, 193, 239, 359, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3934140 461 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 3934140 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[41]]
theorem step4 : FM06.SeedNumeric.valid 3934140 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 3934140 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 3934140 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 3934140 420 17 allowed words420 = true := by decide +kernel
def words7140 : List (List Nat) := [[37, 193], [179, 359]]
theorem step7140 : FM06.SeedNumeric.valid 3934140 7140 19 allowed words7140 = true := by decide +kernel
def words135660 : List (List Nat) := [[47, 157, 239], [47, 61, 61, 83]]
theorem step135660 : FM06.SeedNumeric.valid 3934140 135660 29 allowed words135660 = true := by decide +kernel
end Q3934140
namespace Q3993990
def allowed : List Nat := [17, 31, 37, 41, 61, 71, 79, 97, 103, 139, 157, 173, 233, 251, 347, 349]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 3993990 462 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 3993990 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 3993990 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[37]]
theorem step6 : FM06.SeedNumeric.valid 3993990 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 3993990 30 49 allowed words30 = true := by decide +kernel
def words1470 : List (List Nat) := [[17, 173], [41, 251]]
theorem step1470 : FM06.SeedNumeric.valid 3993990 1470 11 allowed words1470 = true := by decide +kernel
def words16170 : List (List Nat) := [[103, 157], [139, 349], [233, 347]]
theorem step16170 : FM06.SeedNumeric.valid 3993990 16170 13 allowed words16170 = true := by decide +kernel
def words210210 : List (List Nat) := [[17, 71, 79, 97]]
theorem step210210 : FM06.SeedNumeric.valid 3993990 210210 19 allowed words210210 = true := by decide +kernel
end Q3993990
namespace Q4024020
def allowed : List Nat := [17, 19, 31, 37, 43, 61, 83, 151, 167, 199, 263, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4024020 462 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 4024020 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 4024020 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 4024020 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 4024020 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [19, 199]]
theorem step420 : FM06.SeedNumeric.valid 4024020 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem step4620 : FM06.SeedNumeric.valid 4024020 4620 13 allowed words4620 = true := by decide +kernel
def words60060 : List (List Nat) := [[37, 43, 151]]
theorem step60060 : FM06.SeedNumeric.valid 4024020 60060 67 allowed words60060 = true := by decide +kernel
end Q4024020
namespace Q4044810
def allowed : List Nat := [13, 19, 23, 29, 31, 97, 173, 211, 227, 239, 277]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4044810 462 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4044810 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 4044810 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 4044810 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 4044810 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 4044810 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 4044810 2310 17 allowed words2310 = true := by decide +kernel
def words39270 : List (List Nat) := [[173, 227], [19, 97, 277]]
theorem step39270 : FM06.SeedNumeric.valid 4044810 39270 103 allowed words39270 = true := by decide +kernel
end Q4044810
namespace Q4037880
def allowed : List Nat := [13, 17, 29, 31, 73, 157, 241, 263, 271, 397, 419]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4037880 462 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [31]]
theorem step1 : FM06.SeedNumeric.valid 4037880 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17]]
theorem step8 : FM06.SeedNumeric.valid 4037880 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 4037880 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[241]]
theorem step120 : FM06.SeedNumeric.valid 4037880 120 7 allowed words120 = true := by decide +kernel
def words840 : List (List Nat) := [[29, 29], [31, 271]]
theorem step840 : FM06.SeedNumeric.valid 4037880 840 11 allowed words840 = true := by decide +kernel
def words9240 : List (List Nat) := [[17, 31, 263]]
theorem step9240 : FM06.SeedNumeric.valid 4037880 9240 19 allowed words9240 = true := by decide +kernel
def words175560 : List (List Nat) := [[419, 419], [13, 13, 157, 397]]
theorem step175560 : FM06.SeedNumeric.valid 4037880 175560 23 allowed words175560 = true := by decide +kernel
end Q4037880
namespace Q4017090
def allowed : List Nat := [13, 17, 29, 31, 83, 149, 167, 211, 239, 353]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4017090 462 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4017090 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 4017090 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 4017090 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 4017090 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 4017090 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem step2310 : FM06.SeedNumeric.valid 4017090 2310 37 allowed words2310 = true := by decide +kernel
def words85470 : List (List Nat) := [[13, 149, 353]]
theorem step85470 : FM06.SeedNumeric.valid 4017090 85470 47 allowed words85470 = true := by decide +kernel
end Q4017090
namespace Q4037670
def allowed : List Nat := [11, 19, 31, 37, 53, 61, 71, 157, 181, 271, 313]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4037670 462 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4037670 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 4037670 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 4037670 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 4037670 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[31, 61]]
theorem step630 : FM06.SeedNumeric.valid 4037670 630 13 allowed words630 = true := by decide +kernel
def words8190 : List (List Nat) := [[181, 181], [157, 313]]
theorem step8190 : FM06.SeedNumeric.valid 4037670 8190 17 allowed words8190 = true := by decide +kernel
def words139230 : List (List Nat) := [[37, 53, 71]]
theorem step139230 : FM06.SeedNumeric.valid 4037670 139230 29 allowed words139230 = true := by decide +kernel
end Q4037670
namespace Q4084080
def allowed : List Nat := [19, 23, 31, 37, 41, 43, 53, 97, 113, 151, 241, 271, 379]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4084080 463 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19], [23]]
theorem step1 : FM06.SeedNumeric.valid 4084080 1 16 allowed words1 = true := by decide +kernel
def words16 : List (List Nat) := [[113]]
theorem step16 : FM06.SeedNumeric.valid 4084080 16 3 allowed words16 = true := by decide +kernel
def words48 : List (List Nat) := [[97]]
theorem step48 : FM06.SeedNumeric.valid 4084080 48 5 allowed words48 = true := by decide +kernel
def words240 : List (List Nat) := [[241]]
theorem step240 : FM06.SeedNumeric.valid 4084080 240 7 allowed words240 = true := by decide +kernel
def words1680 : List (List Nat) := [[41, 41], [31, 271]]
theorem step1680 : FM06.SeedNumeric.valid 4084080 1680 11 allowed words1680 = true := by decide +kernel
def words18480 : List (List Nat) := [[23, 53, 379]]
theorem step18480 : FM06.SeedNumeric.valid 4084080 18480 13 allowed words18480 = true := by decide +kernel
def words240240 : List (List Nat) := [[37, 43, 151]]
theorem step240240 : FM06.SeedNumeric.valid 4084080 240240 17 allowed words240240 = true := by decide +kernel
end Q4084080
namespace Q4114110
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 151, 211, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4114110 463 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4114110 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 4114110 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 4114110 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 4114110 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 4114110 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 4114110 2310 13 allowed words2310 = true := by decide +kernel
def words30030 : List (List Nat) := [[37, 43, 151]]
theorem step30030 : FM06.SeedNumeric.valid 4114110 30030 137 allowed words30030 = true := by decide +kernel
end Q4114110
namespace Q4081770
def allowed : List Nat := [13, 17, 29, 37, 47, 79, 97, 109, 181, 239, 271, 431]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4081770 463 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4081770 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [17]]
theorem step2 : FM06.SeedNumeric.valid 4081770 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[37]]
theorem step18 : FM06.SeedNumeric.valid 4081770 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 4081770 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[13, 97]]
theorem step630 : FM06.SeedNumeric.valid 4081770 630 11 allowed words630 = true := by decide +kernel
def words6930 : List (List Nat) := [[29, 239]]
theorem step6930 : FM06.SeedNumeric.valid 4081770 6930 19 allowed words6930 = true := by decide +kernel
def words131670 : List (List Nat) := [[13, 47, 431], [29, 29, 79, 109]]
theorem step131670 : FM06.SeedNumeric.valid 4081770 131670 31 allowed words131670 = true := by decide +kernel
end Q4081770
namespace Q4086390
def allowed : List Nat := [13, 17, 31, 59, 83, 89, 103, 157, 167, 211, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4086390 463 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4086390 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 4086390 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 4086390 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 4086390 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 4086390 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[83, 167], [103, 157]]
theorem step2310 : FM06.SeedNumeric.valid 4086390 2310 29 allowed words2310 = true := by decide +kernel
def words66990 : List (List Nat) := [[59, 89, 421]]
theorem step66990 : FM06.SeedNumeric.valid 4086390 66990 61 allowed words66990 = true := by decide +kernel
end Q4086390
namespace Q4072530
def allowed : List Nat := [13, 17, 19, 29, 31, 83, 89, 127, 139, 157, 167, 197, 211, 239, 281, 409]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4072530 463 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4072530 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 4072530 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 4072530 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 4072530 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 4072530 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem step2310 : FM06.SeedNumeric.valid 4072530 2310 41 allowed words2310 = true := by decide +kernel
def words94710 : List (List Nat) := [[19, 127, 157], [89, 281, 409], [13, 29, 139, 197]]
theorem step94710 : FM06.SeedNumeric.valid 4072530 94710 43 allowed words94710 = true := by decide +kernel
end Q4072530
namespace Q4097730
def allowed : List Nat := [11, 29, 31, 37, 41, 43, 67, 127, 163, 211, 349, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4097730 463 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4097730 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 4097730 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[37]]
theorem step6 : FM06.SeedNumeric.valid 4097730 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 4097730 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 4097730 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem step2730 : FM06.SeedNumeric.valid 4097730 2730 19 allowed words2730 = true := by decide +kernel
def words51870 : List (List Nat) := [[29, 41, 349]]
theorem step51870 : FM06.SeedNumeric.valid 4097730 51870 79 allowed words51870 = true := by decide +kernel
end Q4097730
namespace Q4144140
def allowed : List Nat := [17, 19, 29, 31, 37, 67, 83, 107, 167, 181, 199, 241, 257, 263, 439]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4144140 464 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 4144140 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17], [29]]
theorem step4 : FM06.SeedNumeric.valid 4144140 4 9 allowed words4 = true := by decide +kernel
def words36 : List (List Nat) := [[37]]
theorem step36 : FM06.SeedNumeric.valid 4144140 36 5 allowed words36 = true := by decide +kernel
def words180 : List (List Nat) := [[181], [19, 19]]
theorem step180 : FM06.SeedNumeric.valid 4144140 180 7 allowed words180 = true := by decide +kernel
def words1260 : List (List Nat) := [[19, 199]]
theorem step1260 : FM06.SeedNumeric.valid 4144140 1260 11 allowed words1260 = true := by decide +kernel
def words13860 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem step13860 : FM06.SeedNumeric.valid 4144140 13860 13 allowed words13860 = true := by decide +kernel
def words180180 : List (List Nat) := [[19, 37, 67, 241], [107, 257, 439]]
theorem step180180 : FM06.SeedNumeric.valid 4144140 180180 23 allowed words180180 = true := by decide +kernel
end Q4144140
namespace Q4174170
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 97, 151, 211, 239, 277]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4174170 464 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4174170 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 4174170 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 4174170 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 4174170 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 4174170 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 4174170 2310 13 allowed words2310 = true := by decide +kernel
def words30030 : List (List Nat) := [[37, 43, 151], [19, 97, 277]]
theorem step30030 : FM06.SeedNumeric.valid 4174170 30030 139 allowed words30030 = true := by decide +kernel
end Q4174170
namespace Q4162620
def allowed : List Nat := [13, 19, 29, 59, 61, 71, 83, 97, 167, 223, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4162620 464 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 4162620 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 4162620 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 4162620 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 4162620 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 4162620 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167]]
theorem step4620 : FM06.SeedNumeric.valid 4162620 4620 17 allowed words4620 = true := by decide +kernel
def words78540 : List (List Nat) := [[19, 19, 59, 59], [13, 29, 71, 223]]
theorem step78540 : FM06.SeedNumeric.valid 4162620 78540 53 allowed words78540 = true := by decide +kernel
end Q4162620
namespace Q4125660
def allowed : List Nat := [13, 17, 23, 43, 59, 61, 83, 97, 167, 173, 419, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4125660 464 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[23]]
theorem step1 : FM06.SeedNumeric.valid 4125660 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 4125660 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 4125660 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 4125660 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 4125660 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167]]
theorem step4620 : FM06.SeedNumeric.valid 4125660 4620 19 allowed words4620 = true := by decide +kernel
def words87780 : List (List Nat) := [[419, 419], [43, 59, 173]]
theorem step87780 : FM06.SeedNumeric.valid 4125660 87780 47 allowed words87780 = true := by decide +kernel
end Q4125660
namespace Q4153380
def allowed : List Nat := [13, 17, 19, 53, 61, 79, 83, 97, 107, 137, 167, 241, 271, 317, 419, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4153380 464 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 4153380 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 4153380 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 4153380 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 4153380 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 4153380 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167], [419, 419], [17, 53, 241]]
theorem step4620 : FM06.SeedNumeric.valid 4153380 4620 29 allowed words4620 = true := by decide +kernel
def words133980 : List (List Nat) := [[79, 107, 317], [83, 137, 271]]
theorem step133980 : FM06.SeedNumeric.valid 4153380 133980 31 allowed words133980 = true := by decide +kernel
end Q4153380
namespace Q4130490
def allowed : List Nat := [11, 19, 31, 37, 43, 53, 67, 71, 127, 163, 211, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4130490 464 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4130490 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 4130490 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 4130490 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 4130490 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [421]]
theorem step210 : FM06.SeedNumeric.valid 4130490 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem step2730 : FM06.SeedNumeric.valid 4130490 2730 17 allowed words2730 = true := by decide +kernel
def words46410 : List (List Nat) := [[37, 53, 71]]
theorem step46410 : FM06.SeedNumeric.valid 4130490 46410 89 allowed words46410 = true := by decide +kernel
end Q4130490
namespace Q4157010
def allowed : List Nat := [7, 23, 29, 31, 37, 61, 79, 109, 181, 191, 211, 239, 271, 283, 317]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4157010 464 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4157010 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[7], [23]]
theorem step2 : FM06.SeedNumeric.valid 4157010 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[37]]
theorem step18 : FM06.SeedNumeric.valid 4157010 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 4157010 90 11 allowed words90 = true := by decide +kernel
def words990 : List (List Nat) := [[7, 283], [29, 239]]
theorem step990 : FM06.SeedNumeric.valid 4157010 990 13 allowed words990 = true := by decide +kernel
def words12870 : List (List Nat) := [[61, 211], [7, 29, 317]]
theorem step12870 : FM06.SeedNumeric.valid 4157010 12870 17 allowed words12870 = true := by decide +kernel
def words218790 : List (List Nat) := [[29, 79, 191], [7, 31, 37, 109]]
theorem step218790 : FM06.SeedNumeric.valid 4157010 218790 19 allowed words218790 = true := by decide +kernel
end Q4157010
end FM06.Lower.C6
