import LowerSeedArithmetic
namespace FM06.Lower.C7
open Ankeny.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q4234230
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 61, 73, 107, 127, 137, 179, 181, 239, 271, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4234230 465 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4234230 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17], [23]]
theorem step2 : FM06.SeedNumeric.valid 4234230 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 4234230 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 4234230 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[31, 61], [23, 137]]
theorem step630 : FM06.SeedNumeric.valid 4234230 630 11 allowed words630 = true := by decide +kernel
def words6930 : List (List Nat) := [[29, 239]]
theorem step6930 : FM06.SeedNumeric.valid 4234230 6930 13 allowed words6930 = true := by decide +kernel
def words90090 : List (List Nat) := [[29, 73, 383], [107, 127, 179]]
theorem step90090 : FM06.SeedNumeric.valid 4234230 90090 47 allowed words90090 = true := by decide +kernel
end Q4234230
namespace Q4201890
def allowed : List Nat := [13, 23, 29, 31, 173, 211, 227, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4201890 465 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4201890 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 4201890 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 4201890 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 4201890 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 4201890 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 4201890 2310 17 allowed words2310 = true := by decide +kernel
def words39270 : List (List Nat) := [[173, 227]]
theorem step39270 : FM06.SeedNumeric.valid 4201890 39270 107 allowed words39270 = true := by decide +kernel
end Q4201890
namespace Q4257330
def allowed : List Nat := [13, 17, 29, 31, 47, 211, 239, 419, 431]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4257330 465 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4257330 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 4257330 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 4257330 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 4257330 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 4257330 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 4257330 2310 19 allowed words2310 = true := by decide +kernel
def words43890 : List (List Nat) := [[419, 419], [13, 47, 431]]
theorem step43890 : FM06.SeedNumeric.valid 4257330 43890 97 allowed words43890 = true := by decide +kernel
end Q4257330
namespace Q4197270
def allowed : List Nat := [13, 17, 29, 31, 61, 67, 83, 167, 211, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4197270 465 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4197270 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 4197270 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 4197270 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 4197270 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 4197270 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem step2310 : FM06.SeedNumeric.valid 4197270 2310 23 allowed words2310 = true := by decide +kernel
def words53130 : List (List Nat) := [[13, 61, 67]]
theorem step53130 : FM06.SeedNumeric.valid 4197270 53130 79 allowed words53130 = true := by decide +kernel
end Q4197270
namespace Q4253340
def allowed : List Nat := [11, 17, 29, 31, 37, 43, 61, 67, 127, 131, 163, 281, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4253340 465 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 4253340 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 4253340 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 4253340 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 4253340 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [29, 29]]
theorem step420 : FM06.SeedNumeric.valid 4253340 420 13 allowed words420 = true := by decide +kernel
def words5460 : List (List Nat) := [[43, 127], [67, 163]]
theorem step5460 : FM06.SeedNumeric.valid 4253340 5460 19 allowed words5460 = true := by decide +kernel
def words103740 : List (List Nat) := [[31, 131, 281]]
theorem step103740 : FM06.SeedNumeric.valid 4253340 103740 41 allowed words103740 = true := by decide +kernel
end Q4253340
namespace Q4205460
def allowed : List Nat := [11, 13, 29, 37, 47, 61, 97, 157, 179, 193, 239, 359, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4205460 465 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 4205460 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 4205460 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 4205460 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 4205460 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [29, 29], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 4205460 420 17 allowed words420 = true := by decide +kernel
def words7140 : List (List Nat) := [[37, 193], [179, 359]]
theorem step7140 : FM06.SeedNumeric.valid 4205460 7140 19 allowed words7140 = true := by decide +kernel
def words135660 : List (List Nat) := [[47, 157, 239]]
theorem step135660 : FM06.SeedNumeric.valid 4205460 135660 31 allowed words135660 = true := by decide +kernel
end Q4205460
namespace Q4229940
def allowed : List Nat := [7, 19, 23, 31, 37, 41, 47, 53, 61, 109, 131, 139, 269, 283, 401]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4229940 465 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[7]]
theorem step1 : FM06.SeedNumeric.valid 4229940 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[41]]
theorem step4 : FM06.SeedNumeric.valid 4229940 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 4229940 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 4229940 60 11 allowed words60 = true := by decide +kernel
def words660 : List (List Nat) := [[7, 283], [19, 139]]
theorem step660 : FM06.SeedNumeric.valid 4229940 660 13 allowed words660 = true := by decide +kernel
def words8580 : List (List Nat) := [[131, 131], [31, 47, 53]]
theorem step8580 : FM06.SeedNumeric.valid 4229940 8580 17 allowed words8580 = true := by decide +kernel
def words145860 : List (List Nat) := [[7, 31, 37, 109], [7, 19, 53, 269], [7, 23, 61, 401]]
theorem step145860 : FM06.SeedNumeric.valid 4229940 145860 29 allowed words145860 = true := by decide +kernel
end Q4229940
namespace Q4264260
def allowed : List Nat := [17, 19, 23, 31, 37, 43, 61, 83, 151, 167, 199, 263, 409, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4264260 466 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 4264260 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 4264260 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 4264260 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 4264260 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [19, 199]]
theorem step420 : FM06.SeedNumeric.valid 4264260 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem step4620 : FM06.SeedNumeric.valid 4264260 4620 13 allowed words4620 = true := by decide +kernel
def words60060 : List (List Nat) := [[37, 43, 151], [23, 83, 409]]
theorem step60060 : FM06.SeedNumeric.valid 4264260 60060 71 allowed words60060 = true := by decide +kernel
end Q4264260
namespace Q4280430
def allowed : List Nat := [13, 23, 29, 31, 83, 173, 199, 211, 227, 233, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4280430 466 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4280430 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 4280430 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 4280430 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 4280430 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 4280430 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 4280430 2310 17 allowed words2310 = true := by decide +kernel
def words39270 : List (List Nat) := [[173, 227], [83, 199, 233]]
theorem step39270 : FM06.SeedNumeric.valid 4280430 39270 109 allowed words39270 = true := by decide +kernel
end Q4280430
namespace Q4269720
def allowed : List Nat := [11, 19, 29, 37, 41, 53, 67, 73, 79, 131, 157, 163, 193, 241, 317, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4269720 466 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [29]]
theorem step1 : FM06.SeedNumeric.valid 4269720 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[41]]
theorem step8 : FM06.SeedNumeric.valid 4269720 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 4269720 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[11, 11], [241]]
theorem step120 : FM06.SeedNumeric.valid 4269720 120 7 allowed words120 = true := by decide +kernel
def words840 : List (List Nat) := [[29, 29], [41, 41], [53, 317]]
theorem step840 : FM06.SeedNumeric.valid 4269720 840 13 allowed words840 = true := by decide +kernel
def words10920 : List (List Nat) := [[67, 163]]
theorem step10920 : FM06.SeedNumeric.valid 4269720 10920 17 allowed words10920 = true := by decide +kernel
def words185640 : List (List Nat) := [[37, 131, 383], [19, 79, 157, 193]]
theorem step185640 : FM06.SeedNumeric.valid 4269720 185640 23 allowed words185640 = true := by decide +kernel
end Q4269720
namespace Q4316130
def allowed : List Nat := [11, 19, 23, 37, 41, 53, 71, 137, 157, 181, 199, 271, 313, 373]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4316130 466 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4316130 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 4316130 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 4316130 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 4316130 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[23, 137], [19, 199]]
theorem step630 : FM06.SeedNumeric.valid 4316130 630 13 allowed words630 = true := by decide +kernel
def words8190 : List (List Nat) := [[181, 181], [157, 313]]
theorem step8190 : FM06.SeedNumeric.valid 4316130 8190 17 allowed words8190 = true := by decide +kernel
def words139230 : List (List Nat) := [[37, 53, 71], [19, 23, 41, 373]]
theorem step139230 : FM06.SeedNumeric.valid 4316130 139230 31 allowed words139230 = true := by decide +kernel
end Q4316130
namespace Q4354350
def allowed : List Nat := [17, 19, 23, 31, 37, 53, 61, 109, 137, 151, 229, 233, 263, 271, 347, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4354350 467 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4354350 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 4354350 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 4354350 6 25 allowed words6 = true := by decide +kernel
def words150 : List (List Nat) := [[151], [17, 53]]
theorem step150 : FM06.SeedNumeric.valid 4354350 150 7 allowed words150 = true := by decide +kernel
def words1050 : List (List Nat) := [[23, 137], [31, 271]]
theorem step1050 : FM06.SeedNumeric.valid 4354350 1050 11 allowed words1050 = true := by decide +kernel
def words11550 : List (List Nat) := [[233, 347], [17, 31, 263]]
theorem step11550 : FM06.SeedNumeric.valid 4354350 11550 13 allowed words11550 = true := by decide +kernel
def words150150 : List (List Nat) := [[17, 23, 109, 229], [17, 31, 61, 383]]
theorem step150150 : FM06.SeedNumeric.valid 4354350 150150 29 allowed words150150 = true := by decide +kernel
end Q4354350
namespace Q4384380
def allowed : List Nat := [17, 19, 23, 31, 37, 43, 61, 83, 131, 151, 167, 199, 263, 281, 409, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4384380 467 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 4384380 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 4384380 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 4384380 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 4384380 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [19, 199]]
theorem step420 : FM06.SeedNumeric.valid 4384380 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem step4620 : FM06.SeedNumeric.valid 4384380 4620 13 allowed words4620 = true := by decide +kernel
def words60060 : List (List Nat) := [[37, 43, 151], [23, 83, 409], [31, 131, 281]]
theorem step60060 : FM06.SeedNumeric.valid 4384380 60060 73 allowed words60060 = true := by decide +kernel
end Q4384380
namespace Q4358970
def allowed : List Nat := [13, 19, 23, 29, 41, 47, 73, 83, 97, 127, 151, 173, 181, 239, 271, 311]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4358970 467 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4358970 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [23]]
theorem step2 : FM06.SeedNumeric.valid 4358970 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [73]]
theorem step18 : FM06.SeedNumeric.valid 4358970 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 4358970 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[13, 97]]
theorem step630 : FM06.SeedNumeric.valid 4358970 630 11 allowed words630 = true := by decide +kernel
def words6930 : List (List Nat) := [[29, 239]]
theorem step6930 : FM06.SeedNumeric.valid 4358970 6930 17 allowed words6930 = true := by decide +kernel
def words117810 : List (List Nat) := [[47, 83, 151], [29, 29, 41, 41], [127, 173, 311]]
theorem step117810 : FM06.SeedNumeric.valid 4358970 117810 37 allowed words117810 = true := by decide +kernel
end Q4358970
namespace Q4356660
def allowed : List Nat := [13, 17, 19, 61, 83, 97, 137, 167, 271, 421, 461]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4356660 467 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 4356660 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 4356660 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 4356660 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 4356660 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 4356660 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167]]
theorem step4620 : FM06.SeedNumeric.valid 4356660 4620 23 allowed words4620 = true := by decide +kernel
def words106260 : List (List Nat) := [[461, 461], [83, 137, 271]]
theorem step106260 : FM06.SeedNumeric.valid 4356660 106260 41 allowed words106260 = true := by decide +kernel
end Q4356660
namespace Q4362540
def allowed : List Nat := [11, 29, 37, 43, 61, 67, 73, 127, 131, 163, 283, 383, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4362540 467 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 4362540 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 4362540 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 4362540 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 4362540 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [29, 29]]
theorem step420 : FM06.SeedNumeric.valid 4362540 420 13 allowed words420 = true := by decide +kernel
def words5460 : List (List Nat) := [[43, 127], [67, 163]]
theorem step5460 : FM06.SeedNumeric.valid 4362540 5460 17 allowed words5460 = true := by decide +kernel
def words92820 : List (List Nat) := [[37, 131, 383], [11, 29, 73, 283]]
theorem step92820 : FM06.SeedNumeric.valid 4362540 92820 47 allowed words92820 = true := by decide +kernel
end Q4362540
namespace Q4444440
def allowed : List Nat := [17, 19, 23, 29, 31, 71, 73, 79, 97, 127, 137, 241, 263, 271, 359, 419]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4444440 468 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19], [23]]
theorem step1 : FM06.SeedNumeric.valid 4444440 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17]]
theorem step8 : FM06.SeedNumeric.valid 4444440 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 4444440 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[241]]
theorem step120 : FM06.SeedNumeric.valid 4444440 120 7 allowed words120 = true := by decide +kernel
def words840 : List (List Nat) := [[29, 29], [31, 271]]
theorem step840 : FM06.SeedNumeric.valid 4444440 840 11 allowed words840 = true := by decide +kernel
def words9240 : List (List Nat) := [[17, 31, 263], [419, 419]]
theorem step9240 : FM06.SeedNumeric.valid 4444440 9240 13 allowed words9240 = true := by decide +kernel
def words120120 : List (List Nat) := [[127, 137, 359], [17, 71, 79, 97]]
theorem step120120 : FM06.SeedNumeric.valid 4444440 120120 37 allowed words120120 = true := by decide +kernel
end Q4444440
namespace Q4437510
def allowed : List Nat := [13, 19, 23, 29, 31, 97, 173, 211, 227, 239, 277]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4437510 468 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4437510 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 4437510 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 4437510 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 4437510 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 4437510 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 4437510 2310 17 allowed words2310 = true := by decide +kernel
def words39270 : List (List Nat) := [[173, 227], [19, 97, 277]]
theorem step39270 : FM06.SeedNumeric.valid 4437510 39270 113 allowed words39270 = true := by decide +kernel
end Q4437510
namespace Q4432890
def allowed : List Nat := [13, 17, 29, 31, 47, 211, 239, 419, 431]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4432890 468 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4432890 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 4432890 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 4432890 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 4432890 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 4432890 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 4432890 2310 19 allowed words2310 = true := by decide +kernel
def words43890 : List (List Nat) := [[419, 419], [13, 47, 431]]
theorem step43890 : FM06.SeedNumeric.valid 4432890 43890 101 allowed words43890 = true := by decide +kernel
end Q4432890
namespace Q4408950
def allowed : List Nat := [11, 29, 31, 37, 41, 61, 109, 131, 151, 191, 211, 271, 349, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4408950 468 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4408950 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 4408950 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[31], [37]]
theorem step6 : FM06.SeedNumeric.valid 4408950 6 25 allowed words6 = true := by decide +kernel
def words150 : List (List Nat) := [[151], [11, 41]]
theorem step150 : FM06.SeedNumeric.valid 4408950 150 7 allowed words150 = true := by decide +kernel
def words1050 : List (List Nat) := [[11, 191], [31, 271]]
theorem step1050 : FM06.SeedNumeric.valid 4408950 1050 13 allowed words1050 = true := by decide +kernel
def words13650 : List (List Nat) := [[29, 29, 211]]
theorem step13650 : FM06.SeedNumeric.valid 4408950 13650 17 allowed words13650 = true := by decide +kernel
def words232050 : List (List Nat) := [[37, 131, 383], [61, 109, 349]]
theorem step232050 : FM06.SeedNumeric.valid 4408950 232050 19 allowed words232050 = true := by decide +kernel
end Q4408950
namespace Q4460820
def allowed : List Nat := [11, 17, 29, 31, 37, 41, 61, 67, 131, 163, 281, 349, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4460820 468 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 4460820 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 4460820 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 4460820 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 4460820 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [29, 29]]
theorem step420 : FM06.SeedNumeric.valid 4460820 420 13 allowed words420 = true := by decide +kernel
def words5460 : List (List Nat) := [[67, 163]]
theorem step5460 : FM06.SeedNumeric.valid 4460820 5460 19 allowed words5460 = true := by decide +kernel
def words103740 : List (List Nat) := [[29, 41, 349], [31, 131, 281]]
theorem step103740 : FM06.SeedNumeric.valid 4460820 103740 43 allowed words103740 = true := by decide +kernel
end Q4460820
namespace Q4474470
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 43, 83, 151, 211, 239, 409]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4474470 469 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4474470 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 4474470 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 4474470 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 4474470 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 4474470 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 4474470 2310 13 allowed words2310 = true := by decide +kernel
def words30030 : List (List Nat) := [[37, 43, 151], [23, 83, 409]]
theorem step30030 : FM06.SeedNumeric.valid 4474470 30030 149 allowed words30030 = true := by decide +kernel
end Q4474470
namespace Q4534530
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 83, 97, 211, 239, 277, 409]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4534530 469 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4534530 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 4534530 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 4534530 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 4534530 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 4534530 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 4534530 2310 13 allowed words2310 = true := by decide +kernel
def words30030 : List (List Nat) := [[19, 97, 277], [23, 83, 409]]
theorem step30030 : FM06.SeedNumeric.valid 4534530 30030 151 allowed words30030 = true := by decide +kernel
end Q4534530
namespace Q4476780
def allowed : List Nat := [13, 23, 29, 37, 41, 47, 79, 83, 97, 167, 181, 263]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4476780 469 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[23]]
theorem step1 : FM06.SeedNumeric.valid 4476780 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[13], [29]]
theorem step4 : FM06.SeedNumeric.valid 4476780 4 9 allowed words4 = true := by decide +kernel
def words36 : List (List Nat) := [[37]]
theorem step36 : FM06.SeedNumeric.valid 4476780 36 5 allowed words36 = true := by decide +kernel
def words180 : List (List Nat) := [[181], [23, 47]]
theorem step180 : FM06.SeedNumeric.valid 4476780 180 7 allowed words180 = true := by decide +kernel
def words1260 : List (List Nat) := [[13, 97]]
theorem step1260 : FM06.SeedNumeric.valid 4476780 1260 11 allowed words1260 = true := by decide +kernel
def words13860 : List (List Nat) := [[83, 167]]
theorem step13860 : FM06.SeedNumeric.valid 4476780 13860 17 allowed words13860 = true := by decide +kernel
def words235620 : List (List Nat) := [[29, 29, 41, 41], [13, 41, 79, 263]]
theorem step235620 : FM06.SeedNumeric.valid 4476780 235620 19 allowed words235620 = true := by decide +kernel
end Q4476780
namespace Q4516050
def allowed : List Nat := [13, 19, 29, 31, 43, 47, 59, 67, 79, 83, 89, 107, 151, 173, 233, 271, 347]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4516050 469 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4516050 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[29]]
theorem step2 : FM06.SeedNumeric.valid 4516050 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 4516050 6 25 allowed words6 = true := by decide +kernel
def words150 : List (List Nat) := [[151], [19, 79]]
theorem step150 : FM06.SeedNumeric.valid 4516050 150 7 allowed words150 = true := by decide +kernel
def words1050 : List (List Nat) := [[59, 89], [31, 271]]
theorem step1050 : FM06.SeedNumeric.valid 4516050 1050 11 allowed words1050 = true := by decide +kernel
def words11550 : List (List Nat) := [[233, 347], [29, 67, 107], [43, 59, 173]]
theorem step11550 : FM06.SeedNumeric.valid 4516050 11550 17 allowed words11550 = true := by decide +kernel
def words196350 : List (List Nat) := [[47, 83, 151]]
theorem step196350 : FM06.SeedNumeric.valid 4516050 196350 23 allowed words196350 = true := by decide +kernel
end Q4516050
namespace Q4520670
def allowed : List Nat := [13, 17, 29, 31, 47, 211, 239, 419, 431]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4520670 469 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4520670 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 4520670 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 4520670 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 4520670 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 4520670 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 4520670 2310 19 allowed words2310 = true := by decide +kernel
def words43890 : List (List Nat) := [[419, 419], [13, 47, 431]]
theorem step43890 : FM06.SeedNumeric.valid 4520670 43890 103 allowed words43890 = true := by decide +kernel
end Q4520670
namespace Q4512690
def allowed : List Nat := [11, 31, 37, 53, 61, 67, 71, 109, 113, 173, 181, 199, 271, 277]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4512690 469 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4512690 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 4512690 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[37]]
theorem step18 : FM06.SeedNumeric.valid 4512690 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 4512690 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[31, 61]]
theorem step630 : FM06.SeedNumeric.valid 4512690 630 13 allowed words630 = true := by decide +kernel
def words8190 : List (List Nat) := [[181, 181], [37, 53, 71]]
theorem step8190 : FM06.SeedNumeric.valid 4512690 8190 19 allowed words8190 = true := by decide +kernel
def words155610 : List (List Nat) := [[67, 109, 277], [113, 173, 199]]
theorem step155610 : FM06.SeedNumeric.valid 4512690 155610 29 allowed words155610 = true := by decide +kernel
end Q4512690
namespace Q4594590
def allowed : List Nat := [19, 23, 29, 31, 41, 61, 67, 73, 107, 109, 127, 163, 179, 199, 271, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4594590 470 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4594590 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[19], [23]]
theorem step2 : FM06.SeedNumeric.valid 4594590 2 27 allowed words2 = true := by decide +kernel
def words54 : List (List Nat) := [[109], [163]]
theorem step54 : FM06.SeedNumeric.valid 4594590 54 5 allowed words54 = true := by decide +kernel
def words270 : List (List Nat) := [[271]]
theorem step270 : FM06.SeedNumeric.valid 4594590 270 7 allowed words270 = true := by decide +kernel
def words1890 : List (List Nat) := [[31, 61], [19, 199]]
theorem step1890 : FM06.SeedNumeric.valid 4594590 1890 11 allowed words1890 = true := by decide +kernel
def words20790 : List (List Nat) := [[29, 67, 107], [29, 29, 41, 41]]
theorem step20790 : FM06.SeedNumeric.valid 4594590 20790 13 allowed words20790 = true := by decide +kernel
def words270270 : List (List Nat) := [[29, 73, 383], [107, 127, 179]]
theorem step270270 : FM06.SeedNumeric.valid 4594590 270270 17 allowed words270270 = true := by decide +kernel
end Q4594590
namespace Q4564560
def allowed : List Nat := [17, 23, 29, 31, 37, 41, 43, 53, 97, 127, 137, 151, 241, 271, 359, 379]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4564560 470 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[23], [29]]
theorem step1 : FM06.SeedNumeric.valid 4564560 1 16 allowed words1 = true := by decide +kernel
def words16 : List (List Nat) := [[17]]
theorem step16 : FM06.SeedNumeric.valid 4564560 16 3 allowed words16 = true := by decide +kernel
def words48 : List (List Nat) := [[97]]
theorem step48 : FM06.SeedNumeric.valid 4564560 48 5 allowed words48 = true := by decide +kernel
def words240 : List (List Nat) := [[241]]
theorem step240 : FM06.SeedNumeric.valid 4564560 240 7 allowed words240 = true := by decide +kernel
def words1680 : List (List Nat) := [[41, 41], [31, 271]]
theorem step1680 : FM06.SeedNumeric.valid 4564560 1680 11 allowed words1680 = true := by decide +kernel
def words18480 : List (List Nat) := [[23, 53, 379]]
theorem step18480 : FM06.SeedNumeric.valid 4564560 18480 13 allowed words18480 = true := by decide +kernel
def words240240 : List (List Nat) := [[37, 43, 151], [127, 137, 359]]
theorem step240240 : FM06.SeedNumeric.valid 4564560 240240 19 allowed words240240 = true := by decide +kernel
end Q4564560
namespace Q4555320
def allowed : List Nat := [13, 19, 31, 37, 41, 43, 47, 59, 71, 73, 151, 229, 241, 271, 419]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4555320 470 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 4555320 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[41]]
theorem step8 : FM06.SeedNumeric.valid 4555320 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 4555320 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[241]]
theorem step120 : FM06.SeedNumeric.valid 4555320 120 7 allowed words120 = true := by decide +kernel
def words840 : List (List Nat) := [[41, 41], [31, 271]]
theorem step840 : FM06.SeedNumeric.valid 4555320 840 11 allowed words840 = true := by decide +kernel
def words9240 : List (List Nat) := [[419, 419], [37, 43, 151]]
theorem step9240 : FM06.SeedNumeric.valid 4555320 9240 17 allowed words9240 = true := by decide +kernel
def words157080 : List (List Nat) := [[19, 19, 59, 59], [37, 47, 71, 229]]
theorem step157080 : FM06.SeedNumeric.valid 4555320 157080 29 allowed words157080 = true := by decide +kernel
end Q4555320
namespace Q4622310
def allowed : List Nat := [13, 17, 19, 37, 41, 83, 97, 167, 181, 197, 211, 271, 463]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4622310 470 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4622310 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [17]]
theorem step2 : FM06.SeedNumeric.valid 4622310 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 4622310 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 4622310 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[13, 97]]
theorem step630 : FM06.SeedNumeric.valid 4622310 630 11 allowed words630 = true := by decide +kernel
def words6930 : List (List Nat) := [[83, 167]]
theorem step6930 : FM06.SeedNumeric.valid 4622310 6930 23 allowed words6930 = true := by decide +kernel
def words159390 : List (List Nat) := [[97, 181, 463], [13, 41, 197, 211]]
theorem step159390 : FM06.SeedNumeric.valid 4622310 159390 29 allowed words159390 = true := by decide +kernel
end Q4622310
namespace Q4569180
def allowed : List Nat := [13, 17, 19, 61, 83, 97, 137, 167, 271, 421, 461]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4569180 470 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 4569180 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 4569180 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 4569180 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 4569180 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 4569180 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167]]
theorem step4620 : FM06.SeedNumeric.valid 4569180 4620 23 allowed words4620 = true := by decide +kernel
def words106260 : List (List Nat) := [[461, 461], [83, 137, 271]]
theorem step106260 : FM06.SeedNumeric.valid 4569180 106260 43 allowed words106260 = true := by decide +kernel
end Q4569180
namespace Q4654650
def allowed : List Nat := [17, 19, 23, 29, 37, 41, 53, 67, 71, 107, 109, 137, 151, 157, 229, 233, 281, 347]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4654650 471 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4654650 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 4654650 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 4654650 6 25 allowed words6 = true := by decide +kernel
def words150 : List (List Nat) := [[151], [17, 53]]
theorem step150 : FM06.SeedNumeric.valid 4654650 150 7 allowed words150 = true := by decide +kernel
def words1050 : List (List Nat) := [[23, 137], [71, 281]]
theorem step1050 : FM06.SeedNumeric.valid 4654650 1050 11 allowed words1050 = true := by decide +kernel
def words11550 : List (List Nat) := [[233, 347], [29, 67, 107]]
theorem step11550 : FM06.SeedNumeric.valid 4654650 11550 13 allowed words11550 = true := by decide +kernel
def words150150 : List (List Nat) := [[29, 37, 41, 157], [17, 23, 109, 229]]
theorem step150150 : FM06.SeedNumeric.valid 4654650 150150 31 allowed words150150 = true := by decide +kernel
end Q4654650
namespace Q4633860
def allowed : List Nat := [13, 19, 29, 41, 61, 71, 83, 97, 167, 223, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4633860 471 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 4633860 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 4633860 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 4633860 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 4633860 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 4633860 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167]]
theorem step4620 : FM06.SeedNumeric.valid 4633860 4620 17 allowed words4620 = true := by decide +kernel
def words78540 : List (List Nat) := [[29, 29, 41, 41], [13, 29, 71, 223]]
theorem step78540 : FM06.SeedNumeric.valid 4633860 78540 59 allowed words78540 = true := by decide +kernel
end Q4633860
namespace Q4652340
def allowed : List Nat := [13, 17, 23, 43, 59, 61, 83, 97, 167, 173, 419, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4652340 471 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[23]]
theorem step1 : FM06.SeedNumeric.valid 4652340 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 4652340 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 4652340 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 4652340 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 4652340 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167]]
theorem step4620 : FM06.SeedNumeric.valid 4652340 4620 19 allowed words4620 = true := by decide +kernel
def words87780 : List (List Nat) := [[419, 419], [43, 59, 173]]
theorem step87780 : FM06.SeedNumeric.valid 4652340 87780 53 allowed words87780 = true := by decide +kernel
end Q4652340
namespace Q4646460
def allowed : List Nat := [11, 17, 29, 41, 43, 61, 73, 127, 137, 257, 313, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4646460 471 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 4646460 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 4646460 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[73]]
theorem step12 : FM06.SeedNumeric.valid 4646460 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 4646460 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [29, 29]]
theorem step420 : FM06.SeedNumeric.valid 4646460 420 13 allowed words420 = true := by decide +kernel
def words5460 : List (List Nat) := [[43, 127]]
theorem step5460 : FM06.SeedNumeric.valid 4646460 5460 23 allowed words5460 = true := by decide +kernel
def words125580 : List (List Nat) := [[41, 137, 313], [17, 17, 257, 257]]
theorem step125580 : FM06.SeedNumeric.valid 4646460 125580 37 allowed words125580 = true := by decide +kernel
end Q4646460
namespace Q4680270
def allowed : List Nat := [11, 13, 37, 47, 73, 89, 97, 179, 181, 271, 283, 359, 373]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4680270 471 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4680270 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 4680270 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[37]]
theorem step18 : FM06.SeedNumeric.valid 4680270 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 4680270 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[13, 97]]
theorem step630 : FM06.SeedNumeric.valid 4680270 630 17 allowed words630 = true := by decide +kernel
def words10710 : List (List Nat) := [[179, 359]]
theorem step10710 : FM06.SeedNumeric.valid 4680270 10710 19 allowed words10710 = true := by decide +kernel
def words203490 : List (List Nat) := [[11, 11, 11, 47, 283], [11, 73, 89, 373]]
theorem step203490 : FM06.SeedNumeric.valid 4680270 203490 23 allowed words203490 = true := by decide +kernel
end Q4680270
namespace Q4774770
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 61, 73, 107, 137, 181, 239, 257, 271, 383, 439]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4774770 472 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4774770 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17], [23]]
theorem step2 : FM06.SeedNumeric.valid 4774770 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 4774770 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 4774770 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[31, 61], [23, 137]]
theorem step630 : FM06.SeedNumeric.valid 4774770 630 11 allowed words630 = true := by decide +kernel
def words6930 : List (List Nat) := [[29, 239]]
theorem step6930 : FM06.SeedNumeric.valid 4774770 6930 13 allowed words6930 = true := by decide +kernel
def words90090 : List (List Nat) := [[29, 73, 383], [107, 257, 439]]
theorem step90090 : FM06.SeedNumeric.valid 4774770 90090 53 allowed words90090 = true := by decide +kernel
end Q4774770
namespace Q4744740
def allowed : List Nat := [17, 19, 23, 31, 37, 43, 61, 83, 151, 167, 199, 263, 409, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4744740 472 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 4744740 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 4744740 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 4744740 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 4744740 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [19, 199]]
theorem step420 : FM06.SeedNumeric.valid 4744740 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem step4620 : FM06.SeedNumeric.valid 4744740 4620 13 allowed words4620 = true := by decide +kernel
def words60060 : List (List Nat) := [[37, 43, 151], [23, 83, 409]]
theorem step60060 : FM06.SeedNumeric.valid 4744740 60060 79 allowed words60060 = true := by decide +kernel
end Q4744740
namespace Q4714710
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 97, 151, 211, 239, 277]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4714710 472 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4714710 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 4714710 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 4714710 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 4714710 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 4714710 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 4714710 2310 13 allowed words2310 = true := by decide +kernel
def words30030 : List (List Nat) := [[37, 43, 151], [19, 97, 277]]
theorem step30030 : FM06.SeedNumeric.valid 4714710 30030 157 allowed words30030 = true := by decide +kernel
end Q4714710
namespace Q4772040
def allowed : List Nat := [11, 17, 29, 41, 43, 53, 67, 73, 149, 163, 241, 317, 349]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4772040 472 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [29]]
theorem step1 : FM06.SeedNumeric.valid 4772040 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17]]
theorem step8 : FM06.SeedNumeric.valid 4772040 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 4772040 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[11, 11], [241]]
theorem step120 : FM06.SeedNumeric.valid 4772040 120 7 allowed words120 = true := by decide +kernel
def words840 : List (List Nat) := [[29, 29], [41, 41], [53, 317]]
theorem step840 : FM06.SeedNumeric.valid 4772040 840 13 allowed words840 = true := by decide +kernel
def words10920 : List (List Nat) := [[67, 163]]
theorem step10920 : FM06.SeedNumeric.valid 4772040 10920 19 allowed words10920 = true := by decide +kernel
def words207480 : List (List Nat) := [[29, 41, 349], [29, 43, 67, 149]]
theorem step207480 : FM06.SeedNumeric.valid 4772040 207480 23 allowed words207480 = true := by decide +kernel
end Q4772040
namespace Q4834830
def allowed : List Nat := [17, 19, 31, 37, 41, 61, 71, 79, 97, 103, 139, 157, 173, 233, 251, 347, 349]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4834830 473 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4834830 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 4834830 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 4834830 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 4834830 30 49 allowed words30 = true := by decide +kernel
def words1470 : List (List Nat) := [[17, 173], [41, 251]]
theorem step1470 : FM06.SeedNumeric.valid 4834830 1470 11 allowed words1470 = true := by decide +kernel
def words16170 : List (List Nat) := [[103, 157], [139, 349], [233, 347]]
theorem step16170 : FM06.SeedNumeric.valid 4834830 16170 13 allowed words16170 = true := by decide +kernel
def words210210 : List (List Nat) := [[17, 71, 79, 97]]
theorem step210210 : FM06.SeedNumeric.valid 4834830 210210 23 allowed words210210 = true := by decide +kernel
end Q4834830
namespace Q4830210
def allowed : List Nat := [13, 19, 23, 29, 37, 47, 83, 97, 127, 151, 173, 181, 239, 271, 311]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4830210 473 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4830210 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [23]]
theorem step2 : FM06.SeedNumeric.valid 4830210 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 4830210 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 4830210 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[13, 97]]
theorem step630 : FM06.SeedNumeric.valid 4830210 630 11 allowed words630 = true := by decide +kernel
def words6930 : List (List Nat) := [[29, 239]]
theorem step6930 : FM06.SeedNumeric.valid 4830210 6930 17 allowed words6930 = true := by decide +kernel
def words117810 : List (List Nat) := [[47, 83, 151], [127, 173, 311]]
theorem step117810 : FM06.SeedNumeric.valid 4830210 117810 41 allowed words117810 = true := by decide +kernel
end Q4830210
namespace Q4790940
def allowed : List Nat := [13, 19, 29, 41, 59, 83, 97, 167, 181, 199, 233, 241, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4790940 473 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 4790940 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 4790940 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 4790940 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[181], [241]]
theorem step60 : FM06.SeedNumeric.valid 4790940 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 4790940 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167]]
theorem step4620 : FM06.SeedNumeric.valid 4790940 4620 17 allowed words4620 = true := by decide +kernel
def words78540 : List (List Nat) := [[19, 19, 59, 59], [29, 29, 41, 41], [83, 199, 233]]
theorem step78540 : FM06.SeedNumeric.valid 4790940 78540 61 allowed words78540 = true := by decide +kernel
end Q4790940
namespace Q4823910
def allowed : List Nat := [11, 23, 29, 37, 43, 53, 67, 71, 109, 137, 149, 181, 271, 277, 401]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4823910 473 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4823910 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 4823910 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[37]]
theorem step18 : FM06.SeedNumeric.valid 4823910 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 4823910 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[23, 137], [11, 401]]
theorem step630 : FM06.SeedNumeric.valid 4823910 630 13 allowed words630 = true := by decide +kernel
def words8190 : List (List Nat) := [[181, 181], [37, 53, 71]]
theorem step8190 : FM06.SeedNumeric.valid 4823910 8190 19 allowed words8190 = true := by decide +kernel
def words155610 : List (List Nat) := [[67, 109, 277], [29, 43, 67, 149]]
theorem step155610 : FM06.SeedNumeric.valid 4823910 155610 31 allowed words155610 = true := by decide +kernel
end Q4823910
namespace Q4924920
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 43, 73, 151, 241, 263, 271, 419]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4924920 474 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19], [23]]
theorem step1 : FM06.SeedNumeric.valid 4924920 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17]]
theorem step8 : FM06.SeedNumeric.valid 4924920 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 4924920 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[241]]
theorem step120 : FM06.SeedNumeric.valid 4924920 120 7 allowed words120 = true := by decide +kernel
def words840 : List (List Nat) := [[29, 29], [31, 271]]
theorem step840 : FM06.SeedNumeric.valid 4924920 840 11 allowed words840 = true := by decide +kernel
def words9240 : List (List Nat) := [[17, 31, 263], [419, 419]]
theorem step9240 : FM06.SeedNumeric.valid 4924920 9240 13 allowed words9240 = true := by decide +kernel
def words120120 : List (List Nat) := [[37, 43, 151]]
theorem step120120 : FM06.SeedNumeric.valid 4924920 120120 41 allowed words120120 = true := by decide +kernel
end Q4924920
namespace Q4894890
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 43, 83, 151, 211, 239, 409]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4894890 474 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4894890 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 4894890 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 4894890 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 4894890 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 4894890 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 4894890 2310 13 allowed words2310 = true := by decide +kernel
def words30030 : List (List Nat) := [[37, 43, 151], [23, 83, 409]]
theorem step30030 : FM06.SeedNumeric.valid 4894890 30030 163 allowed words30030 = true := by decide +kernel
end Q4894890
namespace Q4869480
def allowed : List Nat := [13, 19, 23, 29, 37, 41, 43, 59, 71, 73, 151, 223, 241, 419]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4869480 474 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 4869480 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[41]]
theorem step8 : FM06.SeedNumeric.valid 4869480 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 4869480 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[241]]
theorem step120 : FM06.SeedNumeric.valid 4869480 120 7 allowed words120 = true := by decide +kernel
def words840 : List (List Nat) := [[29, 29], [13, 23, 59]]
theorem step840 : FM06.SeedNumeric.valid 4869480 840 11 allowed words840 = true := by decide +kernel
def words9240 : List (List Nat) := [[419, 419], [37, 43, 151]]
theorem step9240 : FM06.SeedNumeric.valid 4869480 9240 17 allowed words9240 = true := by decide +kernel
def words157080 : List (List Nat) := [[19, 19, 59, 59], [29, 29, 41, 41], [13, 29, 71, 223]]
theorem step157080 : FM06.SeedNumeric.valid 4869480 157080 31 allowed words157080 = true := by decide +kernel
end Q4869480
namespace Q4871790
def allowed : List Nat := [13, 17, 23, 29, 47, 73, 97, 181, 239, 271, 283, 431]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4871790 474 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4871790 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [17]]
theorem step2 : FM06.SeedNumeric.valid 4871790 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[73]]
theorem step18 : FM06.SeedNumeric.valid 4871790 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 4871790 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[13, 97]]
theorem step630 : FM06.SeedNumeric.valid 4871790 630 11 allowed words630 = true := by decide +kernel
def words6930 : List (List Nat) := [[29, 239]]
theorem step6930 : FM06.SeedNumeric.valid 4871790 6930 19 allowed words6930 = true := by decide +kernel
def words131670 : List (List Nat) := [[13, 47, 431], [23, 23, 73, 283]]
theorem step131670 : FM06.SeedNumeric.valid 4871790 131670 37 allowed words131670 = true := by decide +kernel
end Q4871790
namespace Q4919460
def allowed : List Nat := [11, 29, 37, 43, 47, 61, 67, 127, 131, 157, 163, 239, 383, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4919460 474 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 4919460 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 4919460 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 4919460 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 4919460 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [29, 29]]
theorem step420 : FM06.SeedNumeric.valid 4919460 420 13 allowed words420 = true := by decide +kernel
def words5460 : List (List Nat) := [[43, 127], [67, 163]]
theorem step5460 : FM06.SeedNumeric.valid 4919460 5460 17 allowed words5460 = true := by decide +kernel
def words92820 : List (List Nat) := [[47, 157, 239], [37, 131, 383]]
theorem step92820 : FM06.SeedNumeric.valid 4919460 92820 53 allowed words92820 = true := by decide +kernel
end Q4919460
namespace Q4875780
def allowed : List Nat := [11, 17, 29, 37, 41, 43, 61, 67, 127, 163, 349, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4875780 474 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 4875780 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 4875780 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 4875780 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 4875780 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [29, 29]]
theorem step420 : FM06.SeedNumeric.valid 4875780 420 13 allowed words420 = true := by decide +kernel
def words5460 : List (List Nat) := [[43, 127], [67, 163]]
theorem step5460 : FM06.SeedNumeric.valid 4875780 5460 19 allowed words5460 = true := by decide +kernel
def words103740 : List (List Nat) := [[29, 41, 349]]
theorem step103740 : FM06.SeedNumeric.valid 4875780 103740 47 allowed words103740 = true := by decide +kernel
end Q4875780
namespace Q4984980
def allowed : List Nat := [17, 19, 31, 37, 43, 61, 151, 199, 263, 419, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4984980 475 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 4984980 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 4984980 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 4984980 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 4984980 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [19, 199]]
theorem step420 : FM06.SeedNumeric.valid 4984980 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[17, 31, 263], [419, 419]]
theorem step4620 : FM06.SeedNumeric.valid 4984980 4620 13 allowed words4620 = true := by decide +kernel
def words60060 : List (List Nat) := [[37, 43, 151]]
theorem step60060 : FM06.SeedNumeric.valid 4984980 60060 83 allowed words60060 = true := by decide +kernel
end Q4984980
namespace Q4941090
def allowed : List Nat := [13, 17, 19, 29, 37, 43, 83, 97, 157, 167, 181, 239, 271, 379, 463]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4941090 475 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 4941090 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [17]]
theorem step2 : FM06.SeedNumeric.valid 4941090 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 4941090 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 4941090 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[13, 97]]
theorem step630 : FM06.SeedNumeric.valid 4941090 630 11 allowed words630 = true := by decide +kernel
def words6930 : List (List Nat) := [[29, 239], [83, 167]]
theorem step6930 : FM06.SeedNumeric.valid 4941090 6930 23 allowed words6930 = true := by decide +kernel
def words159390 : List (List Nat) := [[97, 181, 463], [19, 43, 157, 379]]
theorem step159390 : FM06.SeedNumeric.valid 4941090 159390 31 allowed words159390 = true := by decide +kernel
end Q4941090
namespace Q4994220
def allowed : List Nat := [13, 17, 19, 61, 83, 97, 137, 167, 271, 421, 461]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4994220 475 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 4994220 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 4994220 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 4994220 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 4994220 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 4994220 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167]]
theorem step4620 : FM06.SeedNumeric.valid 4994220 4620 23 allowed words4620 = true := by decide +kernel
def words106260 : List (List Nat) := [[461, 461], [83, 137, 271]]
theorem step106260 : FM06.SeedNumeric.valid 4994220 106260 47 allowed words106260 = true := by decide +kernel
end Q4994220
namespace Q4957260
def allowed : List Nat := [13, 17, 19, 31, 61, 79, 83, 97, 107, 167, 263, 317, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 4957260 475 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 4957260 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 4957260 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 4957260 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 4957260 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 4957260 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem step4620 : FM06.SeedNumeric.valid 4957260 4620 29 allowed words4620 = true := by decide +kernel
def words133980 : List (List Nat) := [[79, 107, 317]]
theorem step133980 : FM06.SeedNumeric.valid 4957260 133980 37 allowed words133980 = true := by decide +kernel
end Q4957260
namespace Q5015010
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 151, 211, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5015010 476 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 5015010 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 5015010 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 5015010 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 5015010 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 5015010 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 5015010 2310 13 allowed words2310 = true := by decide +kernel
def words30030 : List (List Nat) := [[37, 43, 151]]
theorem step30030 : FM06.SeedNumeric.valid 5015010 30030 167 allowed words30030 = true := by decide +kernel
end Q5015010
namespace Q5065830
def allowed : List Nat := [13, 19, 23, 29, 37, 41, 47, 83, 97, 151, 181, 239, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5065830 476 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 5065830 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [23]]
theorem step2 : FM06.SeedNumeric.valid 5065830 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 5065830 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 5065830 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[13, 97]]
theorem step630 : FM06.SeedNumeric.valid 5065830 630 11 allowed words630 = true := by decide +kernel
def words6930 : List (List Nat) := [[29, 239]]
theorem step6930 : FM06.SeedNumeric.valid 5065830 6930 17 allowed words6930 = true := by decide +kernel
def words117810 : List (List Nat) := [[47, 83, 151], [29, 29, 41, 41]]
theorem step117810 : FM06.SeedNumeric.valid 5065830 117810 43 allowed words117810 = true := by decide +kernel
end Q5065830
namespace Q5047350
def allowed : List Nat := [13, 17, 31, 43, 53, 59, 89, 151, 173, 233, 263, 271, 347]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5047350 476 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 5047350 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 5047350 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 5047350 6 25 allowed words6 = true := by decide +kernel
def words150 : List (List Nat) := [[151], [17, 53]]
theorem step150 : FM06.SeedNumeric.valid 5047350 150 7 allowed words150 = true := by decide +kernel
def words1050 : List (List Nat) := [[59, 89], [31, 271]]
theorem step1050 : FM06.SeedNumeric.valid 5047350 1050 11 allowed words1050 = true := by decide +kernel
def words11550 : List (List Nat) := [[233, 347], [17, 31, 263]]
theorem step11550 : FM06.SeedNumeric.valid 5047350 11550 19 allowed words11550 = true := by decide +kernel
def words219450 : List (List Nat) := [[43, 59, 173]]
theorem step219450 : FM06.SeedNumeric.valid 5047350 219450 23 allowed words219450 = true := by decide +kernel
end Q5047350
namespace Q5091240
def allowed : List Nat := [13, 17, 23, 31, 41, 53, 73, 83, 157, 241, 263, 271, 397, 419, 439]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5091240 476 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [23]]
theorem step1 : FM06.SeedNumeric.valid 5091240 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17]]
theorem step8 : FM06.SeedNumeric.valid 5091240 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 5091240 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[241]]
theorem step120 : FM06.SeedNumeric.valid 5091240 120 7 allowed words120 = true := by decide +kernel
def words840 : List (List Nat) := [[41, 41], [31, 271]]
theorem step840 : FM06.SeedNumeric.valid 5091240 840 11 allowed words840 = true := by decide +kernel
def words9240 : List (List Nat) := [[17, 31, 263]]
theorem step9240 : FM06.SeedNumeric.valid 5091240 9240 19 allowed words9240 = true := by decide +kernel
def words175560 : List (List Nat) := [[419, 419], [53, 83, 439], [13, 13, 157, 397]]
theorem step175560 : FM06.SeedNumeric.valid 5091240 175560 29 allowed words175560 = true := by decide +kernel
end Q5091240
namespace Q5032170
def allowed : List Nat := [7, 19, 29, 31, 37, 61, 79, 109, 181, 191, 211, 239, 271, 283, 317]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5032170 476 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 5032170 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[7], [29]]
theorem step2 : FM06.SeedNumeric.valid 5032170 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 5032170 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 5032170 90 11 allowed words90 = true := by decide +kernel
def words990 : List (List Nat) := [[7, 283], [29, 239]]
theorem step990 : FM06.SeedNumeric.valid 5032170 990 13 allowed words990 = true := by decide +kernel
def words12870 : List (List Nat) := [[61, 211], [7, 29, 317]]
theorem step12870 : FM06.SeedNumeric.valid 5032170 12870 17 allowed words12870 = true := by decide +kernel
def words218790 : List (List Nat) := [[29, 79, 191], [7, 31, 37, 109]]
theorem step218790 : FM06.SeedNumeric.valid 5032170 218790 23 allowed words218790 = true := by decide +kernel
end Q5032170
namespace Q5105100
def allowed : List Nat := [19, 23, 29, 31, 37, 41, 53, 67, 79, 107, 157, 271, 379]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5105100 477 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 5105100 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 5105100 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 5105100 12 25 allowed words12 = true := by decide +kernel
def words300 : List (List Nat) := [[19, 79]]
theorem step300 : FM06.SeedNumeric.valid 5105100 300 7 allowed words300 = true := by decide +kernel
def words2100 : List (List Nat) := [[31, 271]]
theorem step2100 : FM06.SeedNumeric.valid 5105100 2100 11 allowed words2100 = true := by decide +kernel
def words23100 : List (List Nat) := [[29, 67, 107], [23, 53, 379]]
theorem step23100 : FM06.SeedNumeric.valid 5105100 23100 13 allowed words23100 = true := by decide +kernel
def words300300 : List (List Nat) := [[29, 37, 41, 157]]
theorem step300300 : FM06.SeedNumeric.valid 5105100 300300 17 allowed words300300 = true := by decide +kernel
end Q5105100
namespace Q5135130
def allowed : List Nat := [17, 23, 29, 31, 41, 53, 61, 67, 73, 107, 109, 127, 163, 179, 271, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5135130 477 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 5135130 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17], [23]]
theorem step2 : FM06.SeedNumeric.valid 5135130 2 27 allowed words2 = true := by decide +kernel
def words54 : List (List Nat) := [[109], [163]]
theorem step54 : FM06.SeedNumeric.valid 5135130 54 5 allowed words54 = true := by decide +kernel
def words270 : List (List Nat) := [[271]]
theorem step270 : FM06.SeedNumeric.valid 5135130 270 7 allowed words270 = true := by decide +kernel
def words1890 : List (List Nat) := [[31, 61], [53, 107]]
theorem step1890 : FM06.SeedNumeric.valid 5135130 1890 11 allowed words1890 = true := by decide +kernel
def words20790 : List (List Nat) := [[29, 67, 107], [29, 29, 41, 41]]
theorem step20790 : FM06.SeedNumeric.valid 5135130 20790 13 allowed words20790 = true := by decide +kernel
def words270270 : List (List Nat) := [[29, 73, 383], [107, 127, 179]]
theorem step270270 : FM06.SeedNumeric.valid 5135130 270270 19 allowed words270270 = true := by decide +kernel
end Q5135130
namespace Q5165160
def allowed : List Nat := [17, 19, 23, 29, 31, 73, 127, 137, 241, 263, 271, 359, 419]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5165160 477 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19], [23]]
theorem step1 : FM06.SeedNumeric.valid 5165160 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17]]
theorem step8 : FM06.SeedNumeric.valid 5165160 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 5165160 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[241]]
theorem step120 : FM06.SeedNumeric.valid 5165160 120 7 allowed words120 = true := by decide +kernel
def words840 : List (List Nat) := [[29, 29], [31, 271]]
theorem step840 : FM06.SeedNumeric.valid 5165160 840 11 allowed words840 = true := by decide +kernel
def words9240 : List (List Nat) := [[17, 31, 263], [419, 419]]
theorem step9240 : FM06.SeedNumeric.valid 5165160 9240 13 allowed words9240 = true := by decide +kernel
def words120120 : List (List Nat) := [[127, 137, 359]]
theorem step120120 : FM06.SeedNumeric.valid 5165160 120120 43 allowed words120120 = true := by decide +kernel
end Q5165160
namespace Q5151510
def allowed : List Nat := [11, 19, 23, 31, 41, 61, 67, 73, 157, 181, 271, 313, 373]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5151510 477 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 5151510 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 5151510 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [73]]
theorem step18 : FM06.SeedNumeric.valid 5151510 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 5151510 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[31, 61]]
theorem step630 : FM06.SeedNumeric.valid 5151510 630 13 allowed words630 = true := by decide +kernel
def words8190 : List (List Nat) := [[181, 181], [157, 313]]
theorem step8190 : FM06.SeedNumeric.valid 5151510 8190 17 allowed words8190 = true := by decide +kernel
def words139230 : List (List Nat) := [[19, 23, 41, 373], [11, 23, 31, 31, 67]]
theorem step139230 : FM06.SeedNumeric.valid 5151510 139230 37 allowed words139230 = true := by decide +kernel
end Q5151510
namespace Q5225220
def allowed : List Nat := [17, 19, 31, 37, 41, 43, 67, 83, 107, 127, 163, 167, 181, 199, 241, 257, 263, 439]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5225220 478 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 5225220 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17], [41]]
theorem step4 : FM06.SeedNumeric.valid 5225220 4 9 allowed words4 = true := by decide +kernel
def words36 : List (List Nat) := [[37]]
theorem step36 : FM06.SeedNumeric.valid 5225220 36 5 allowed words36 = true := by decide +kernel
def words180 : List (List Nat) := [[181], [19, 19]]
theorem step180 : FM06.SeedNumeric.valid 5225220 180 7 allowed words180 = true := by decide +kernel
def words1260 : List (List Nat) := [[19, 199]]
theorem step1260 : FM06.SeedNumeric.valid 5225220 1260 11 allowed words1260 = true := by decide +kernel
def words13860 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem step13860 : FM06.SeedNumeric.valid 5225220 13860 13 allowed words13860 = true := by decide +kernel
def words180180 : List (List Nat) := [[19, 37, 67, 241], [107, 257, 439], [43, 67, 127, 163]]
theorem step180180 : FM06.SeedNumeric.valid 5225220 180180 29 allowed words180180 = true := by decide +kernel
end Q5225220
namespace Q5222910
def allowed : List Nat := [13, 23, 31, 41, 61, 83, 103, 139, 157, 199, 233, 251, 349, 379, 419]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5222910 478 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 5222910 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 5222910 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 5222910 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 5222910 30 49 allowed words30 = true := by decide +kernel
def words1470 : List (List Nat) := [[41, 251]]
theorem step1470 : FM06.SeedNumeric.valid 5222910 1470 11 allowed words1470 = true := by decide +kernel
def words16170 : List (List Nat) := [[103, 157], [139, 349]]
theorem step16170 : FM06.SeedNumeric.valid 5222910 16170 17 allowed words16170 = true := by decide +kernel
def words274890 : List (List Nat) := [[83, 199, 233], [251, 379, 419]]
theorem step274890 : FM06.SeedNumeric.valid 5222910 274890 19 allowed words274890 = true := by decide +kernel
end Q5222910
namespace Q5262180
def allowed : List Nat := [13, 19, 29, 59, 61, 83, 97, 167, 199, 233, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5262180 478 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 5262180 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 5262180 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 5262180 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 5262180 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 5262180 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167]]
theorem step4620 : FM06.SeedNumeric.valid 5262180 4620 17 allowed words4620 = true := by decide +kernel
def words78540 : List (List Nat) := [[19, 19, 59, 59], [83, 199, 233]]
theorem step78540 : FM06.SeedNumeric.valid 5262180 78540 67 allowed words78540 = true := by decide +kernel
end Q5262180
namespace Q5179020
def allowed : List Nat := [13, 17, 23, 47, 61, 83, 97, 167, 419, 421, 431]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5179020 478 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[23]]
theorem step1 : FM06.SeedNumeric.valid 5179020 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 5179020 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 5179020 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 5179020 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 5179020 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167]]
theorem step4620 : FM06.SeedNumeric.valid 5179020 4620 19 allowed words4620 = true := by decide +kernel
def words87780 : List (List Nat) := [[419, 419], [13, 47, 431]]
theorem step87780 : FM06.SeedNumeric.valid 5179020 87780 59 allowed words87780 = true := by decide +kernel
end Q5179020
namespace Q5315310
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 61, 73, 137, 181, 239, 271, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5315310 479 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 5315310 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17], [23]]
theorem step2 : FM06.SeedNumeric.valid 5315310 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 5315310 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 5315310 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[31, 61], [23, 137]]
theorem step630 : FM06.SeedNumeric.valid 5315310 630 11 allowed words630 = true := by decide +kernel
def words6930 : List (List Nat) := [[29, 239]]
theorem step6930 : FM06.SeedNumeric.valid 5315310 6930 13 allowed words6930 = true := by decide +kernel
def words90090 : List (List Nat) := [[29, 73, 383]]
theorem step90090 : FM06.SeedNumeric.valid 5315310 90090 59 allowed words90090 = true := by decide +kernel
end Q5315310
namespace Q5345340
def allowed : List Nat := [17, 19, 31, 37, 43, 61, 83, 151, 167, 199, 263, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5345340 479 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 5345340 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 5345340 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 5345340 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 5345340 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [19, 199]]
theorem step420 : FM06.SeedNumeric.valid 5345340 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem step4620 : FM06.SeedNumeric.valid 5345340 4620 13 allowed words4620 = true := by decide +kernel
def words60060 : List (List Nat) := [[37, 43, 151]]
theorem step60060 : FM06.SeedNumeric.valid 5345340 60060 89 allowed words60060 = true := by decide +kernel
end Q5345340
namespace Q5290740
def allowed : List Nat := [11, 23, 29, 37, 47, 71, 83, 89, 157, 181, 269, 313, 397, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5290740 479 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 5290740 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 5290740 4 9 allowed words4 = true := by decide +kernel
def words36 : List (List Nat) := [[37]]
theorem step36 : FM06.SeedNumeric.valid 5290740 36 5 allowed words36 = true := by decide +kernel
def words180 : List (List Nat) := [[181], [23, 47]]
theorem step180 : FM06.SeedNumeric.valid 5290740 180 7 allowed words180 = true := by decide +kernel
def words1260 : List (List Nat) := [[71, 71], [89, 269]]
theorem step1260 : FM06.SeedNumeric.valid 5290740 1260 13 allowed words1260 = true := by decide +kernel
def words16380 : List (List Nat) := [[181, 181], [157, 313]]
theorem step16380 : FM06.SeedNumeric.valid 5290740 16380 17 allowed words16380 = true := by decide +kernel
def words278460 : List (List Nat) := [[11, 83, 397, 421]]
theorem step278460 : FM06.SeedNumeric.valid 5290740 278460 19 allowed words278460 = true := by decide +kernel
end Q5290740
namespace Q5337150
def allowed : List Nat := [11, 19, 31, 37, 41, 47, 107, 131, 151, 191, 233, 271, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5337150 479 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 5337150 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 5337150 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 5337150 6 25 allowed words6 = true := by decide +kernel
def words150 : List (List Nat) := [[151], [11, 41]]
theorem step150 : FM06.SeedNumeric.valid 5337150 150 7 allowed words150 = true := by decide +kernel
def words1050 : List (List Nat) := [[11, 191], [31, 271]]
theorem step1050 : FM06.SeedNumeric.valid 5337150 1050 13 allowed words1050 = true := by decide +kernel
def words13650 : List (List Nat) := [[19, 47, 107]]
theorem step13650 : FM06.SeedNumeric.valid 5337150 13650 17 allowed words13650 = true := by decide +kernel
def words232050 : List (List Nat) := [[37, 131, 383], [11, 11, 107, 233]]
theorem step232050 : FM06.SeedNumeric.valid 5337150 232050 23 allowed words232050 = true := by decide +kernel
end Q5337150
namespace Q5419260
def allowed : List Nat := [13, 19, 29, 37, 41, 47, 59, 67, 83, 97, 167, 181, 331]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5419260 480 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 5419260 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[13], [29]]
theorem step4 : FM06.SeedNumeric.valid 5419260 4 9 allowed words4 = true := by decide +kernel
def words36 : List (List Nat) := [[37]]
theorem step36 : FM06.SeedNumeric.valid 5419260 36 5 allowed words36 = true := by decide +kernel
def words180 : List (List Nat) := [[181], [19, 19]]
theorem step180 : FM06.SeedNumeric.valid 5419260 180 7 allowed words180 = true := by decide +kernel
def words1260 : List (List Nat) := [[13, 97]]
theorem step1260 : FM06.SeedNumeric.valid 5419260 1260 11 allowed words1260 = true := by decide +kernel
def words13860 : List (List Nat) := [[83, 167]]
theorem step13860 : FM06.SeedNumeric.valid 5419260 13860 17 allowed words13860 = true := by decide +kernel
def words235620 : List (List Nat) := [[29, 29, 41, 41], [47, 59, 67, 331]]
theorem step235620 : FM06.SeedNumeric.valid 5419260 235620 23 allowed words235620 = true := by decide +kernel
end Q5419260
namespace Q5398470
def allowed : List Nat := [13, 17, 29, 37, 47, 83, 97, 181, 239, 271, 293, 379, 431]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5398470 480 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 5398470 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [17]]
theorem step2 : FM06.SeedNumeric.valid 5398470 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[37]]
theorem step18 : FM06.SeedNumeric.valid 5398470 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 5398470 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[13, 97]]
theorem step630 : FM06.SeedNumeric.valid 5398470 630 11 allowed words630 = true := by decide +kernel
def words6930 : List (List Nat) := [[29, 239]]
theorem step6930 : FM06.SeedNumeric.valid 5398470 6930 19 allowed words6930 = true := by decide +kernel
def words131670 : List (List Nat) := [[13, 47, 431], [83, 293, 379]]
theorem step131670 : FM06.SeedNumeric.valid 5398470 131670 41 allowed words131670 = true := by decide +kernel
end Q5398470
namespace Q5383560
def allowed : List Nat := [11, 23, 37, 41, 53, 67, 73, 107, 131, 163, 211, 241, 317, 331, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5383560 480 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [23]]
theorem step1 : FM06.SeedNumeric.valid 5383560 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[41]]
theorem step8 : FM06.SeedNumeric.valid 5383560 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 5383560 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[11, 11], [241]]
theorem step120 : FM06.SeedNumeric.valid 5383560 120 7 allowed words120 = true := by decide +kernel
def words840 : List (List Nat) := [[41, 41], [53, 317]]
theorem step840 : FM06.SeedNumeric.valid 5383560 840 13 allowed words840 = true := by decide +kernel
def words10920 : List (List Nat) := [[67, 163]]
theorem step10920 : FM06.SeedNumeric.valid 5383560 10920 17 allowed words10920 = true := by decide +kernel
def words185640 : List (List Nat) := [[37, 131, 383], [23, 317, 331], [41, 73, 107, 211]]
theorem step185640 : FM06.SeedNumeric.valid 5383560 185640 29 allowed words185640 = true := by decide +kernel
end Q5383560
namespace Q5525520
def allowed : List Nat := [17, 19, 29, 31, 37, 41, 43, 61, 89, 97, 127, 137, 151, 241, 271, 457]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5525520 481 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19], [29]]
theorem step1 : FM06.SeedNumeric.valid 5525520 1 16 allowed words1 = true := by decide +kernel
def words16 : List (List Nat) := [[17]]
theorem step16 : FM06.SeedNumeric.valid 5525520 16 3 allowed words16 = true := by decide +kernel
def words48 : List (List Nat) := [[97]]
theorem step48 : FM06.SeedNumeric.valid 5525520 48 5 allowed words48 = true := by decide +kernel
def words240 : List (List Nat) := [[241]]
theorem step240 : FM06.SeedNumeric.valid 5525520 240 7 allowed words240 = true := by decide +kernel
def words1680 : List (List Nat) := [[41, 41], [31, 271]]
theorem step1680 : FM06.SeedNumeric.valid 5525520 1680 11 allowed words1680 = true := by decide +kernel
def words18480 : List (List Nat) := [[89, 97, 137]]
theorem step18480 : FM06.SeedNumeric.valid 5525520 18480 13 allowed words18480 = true := by decide +kernel
def words240240 : List (List Nat) := [[37, 43, 151], [19, 61, 127, 457]]
theorem step240240 : FM06.SeedNumeric.valid 5525520 240240 23 allowed words240240 = true := by decide +kernel
end Q5525520
namespace Q5495490
def allowed : List Nat := [17, 19, 23, 29, 37, 41, 73, 107, 127, 137, 179, 181, 199, 239, 271, 383, 409]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5495490 481 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 5495490 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17], [23]]
theorem step2 : FM06.SeedNumeric.valid 5495490 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 5495490 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 5495490 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[23, 137], [19, 199]]
theorem step630 : FM06.SeedNumeric.valid 5495490 630 11 allowed words630 = true := by decide +kernel
def words6930 : List (List Nat) := [[29, 239]]
theorem step6930 : FM06.SeedNumeric.valid 5495490 6930 13 allowed words6930 = true := by decide +kernel
def words90090 : List (List Nat) := [[29, 73, 383], [107, 127, 179], [19, 41, 41, 409]]
theorem step90090 : FM06.SeedNumeric.valid 5495490 90090 61 allowed words90090 = true := by decide +kernel
end Q5495490
namespace Q5442360
def allowed : List Nat := [13, 17, 23, 29, 59, 71, 73, 149, 223, 241, 353, 419, 461]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5442360 481 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [23]]
theorem step1 : FM06.SeedNumeric.valid 5442360 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17]]
theorem step8 : FM06.SeedNumeric.valid 5442360 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 5442360 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[241]]
theorem step120 : FM06.SeedNumeric.valid 5442360 120 7 allowed words120 = true := by decide +kernel
def words840 : List (List Nat) := [[29, 29], [13, 23, 59]]
theorem step840 : FM06.SeedNumeric.valid 5442360 840 11 allowed words840 = true := by decide +kernel
def words9240 : List (List Nat) := [[461, 461], [13, 149, 353]]
theorem step9240 : FM06.SeedNumeric.valid 5442360 9240 19 allowed words9240 = true := by decide +kernel
def words175560 : List (List Nat) := [[419, 419], [13, 29, 71, 223]]
theorem step175560 : FM06.SeedNumeric.valid 5442360 175560 31 allowed words175560 = true := by decide +kernel
end Q5442360
namespace Q5462730
def allowed : List Nat := [11, 17, 19, 31, 37, 41, 61, 97, 149, 181, 199, 251, 271, 307, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5462730 481 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 5462730 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 5462730 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 5462730 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 5462730 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[31, 61]]
theorem step630 : FM06.SeedNumeric.valid 5462730 630 13 allowed words630 = true := by decide +kernel
def words8190 : List (List Nat) := [[181, 181], [17, 97, 149]]
theorem step8190 : FM06.SeedNumeric.valid 5462730 8190 23 allowed words8190 = true := by decide +kernel
def words188370 : List (List Nat) := [[37, 199, 307], [41, 251, 421]]
theorem step188370 : FM06.SeedNumeric.valid 5462730 188370 29 allowed words188370 = true := by decide +kernel
end Q5462730
namespace Q5585580
def allowed : List Nat := [17, 19, 29, 37, 59, 67, 83, 107, 167, 181, 199, 227, 241]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5585580 482 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 5585580 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17], [29]]
theorem step4 : FM06.SeedNumeric.valid 5585580 4 9 allowed words4 = true := by decide +kernel
def words36 : List (List Nat) := [[37]]
theorem step36 : FM06.SeedNumeric.valid 5585580 36 5 allowed words36 = true := by decide +kernel
def words180 : List (List Nat) := [[181], [19, 19]]
theorem step180 : FM06.SeedNumeric.valid 5585580 180 7 allowed words180 = true := by decide +kernel
def words1260 : List (List Nat) := [[19, 199]]
theorem step1260 : FM06.SeedNumeric.valid 5585580 1260 11 allowed words1260 = true := by decide +kernel
def words13860 : List (List Nat) := [[83, 167], [29, 67, 107]]
theorem step13860 : FM06.SeedNumeric.valid 5585580 13860 13 allowed words13860 = true := by decide +kernel
def words180180 : List (List Nat) := [[19, 37, 67, 241], [59, 59, 83, 227]]
theorem step180180 : FM06.SeedNumeric.valid 5585580 180180 31 allowed words180180 = true := by decide +kernel
end Q5585580
namespace Q5555550
def allowed : List Nat := [17, 19, 23, 31, 43, 53, 109, 137, 151, 229, 233, 263, 271, 347]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5555550 482 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 5555550 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 5555550 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [43]]
theorem step6 : FM06.SeedNumeric.valid 5555550 6 25 allowed words6 = true := by decide +kernel
def words150 : List (List Nat) := [[151], [17, 53]]
theorem step150 : FM06.SeedNumeric.valid 5555550 150 7 allowed words150 = true := by decide +kernel
def words1050 : List (List Nat) := [[23, 137], [31, 271]]
theorem step1050 : FM06.SeedNumeric.valid 5555550 1050 11 allowed words1050 = true := by decide +kernel
def words11550 : List (List Nat) := [[233, 347], [17, 31, 263]]
theorem step11550 : FM06.SeedNumeric.valid 5555550 11550 13 allowed words11550 = true := by decide +kernel
def words150150 : List (List Nat) := [[17, 23, 109, 229]]
theorem step150150 : FM06.SeedNumeric.valid 5555550 150150 37 allowed words150150 = true := by decide +kernel
end Q5555550
namespace Q5537070
def allowed : List Nat := [13, 19, 23, 29, 37, 41, 97, 181, 239, 271, 409]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5537070 482 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 5537070 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [23]]
theorem step2 : FM06.SeedNumeric.valid 5537070 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 5537070 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 5537070 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[13, 97]]
theorem step630 : FM06.SeedNumeric.valid 5537070 630 11 allowed words630 = true := by decide +kernel
def words6930 : List (List Nat) := [[29, 239]]
theorem step6930 : FM06.SeedNumeric.valid 5537070 6930 17 allowed words6930 = true := by decide +kernel
def words117810 : List (List Nat) := [[29, 29, 41, 41], [13, 13, 271, 409]]
theorem step117810 : FM06.SeedNumeric.valid 5537070 117810 47 allowed words117810 = true := by decide +kernel
end Q5537070
namespace Q5542680
def allowed : List Nat := [7, 23, 29, 31, 37, 41, 59, 73, 103, 109, 131, 179, 241, 283]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5542680 482 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[7], [29]]
theorem step1 : FM06.SeedNumeric.valid 5542680 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[41]]
theorem step8 : FM06.SeedNumeric.valid 5542680 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[7, 7], [73]]
theorem step24 : FM06.SeedNumeric.valid 5542680 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[241], [7, 103]]
theorem step120 : FM06.SeedNumeric.valid 5542680 120 11 allowed words120 = true := by decide +kernel
def words1320 : List (List Nat) := [[7, 23, 41], [59, 179]]
theorem step1320 : FM06.SeedNumeric.valid 5542680 1320 13 allowed words1320 = true := by decide +kernel
def words17160 : List (List Nat) := [[131, 131], [23, 29, 283]]
theorem step17160 : FM06.SeedNumeric.valid 5542680 17160 17 allowed words17160 = true := by decide +kernel
def words291720 : List (List Nat) := [[7, 31, 37, 109]]
theorem step291720 : FM06.SeedNumeric.valid 5542680 291720 19 allowed words291720 = true := by decide +kernel
end Q5542680
namespace Q5615610
def allowed : List Nat := [19, 23, 31, 37, 59, 73, 131, 173, 211, 281, 389, 467]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5615610 483 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 5615610 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 5615610 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 5615610 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 5615610 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 5615610 210 121 allowed words210 = true := by decide +kernel
def words25410 : List (List Nat) := [[31, 59, 389], [37, 131, 173]]
theorem step25410 : FM06.SeedNumeric.valid 5615610 25410 13 allowed words25410 = true := by decide +kernel
def words330330 : List (List Nat) := [[73, 281, 467]]
theorem step330330 : FM06.SeedNumeric.valid 5615610 330330 17 allowed words330330 = true := by decide +kernel
end Q5615610
namespace Q5645640
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 43, 73, 127, 137, 151, 241, 263, 271, 359, 419]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5645640 483 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19], [23]]
theorem step1 : FM06.SeedNumeric.valid 5645640 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17]]
theorem step8 : FM06.SeedNumeric.valid 5645640 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 5645640 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[241]]
theorem step120 : FM06.SeedNumeric.valid 5645640 120 7 allowed words120 = true := by decide +kernel
def words840 : List (List Nat) := [[29, 29], [31, 271]]
theorem step840 : FM06.SeedNumeric.valid 5645640 840 11 allowed words840 = true := by decide +kernel
def words9240 : List (List Nat) := [[17, 31, 263], [419, 419]]
theorem step9240 : FM06.SeedNumeric.valid 5645640 9240 13 allowed words9240 = true := by decide +kernel
def words120120 : List (List Nat) := [[37, 43, 151], [127, 137, 359]]
theorem step120120 : FM06.SeedNumeric.valid 5645640 120120 47 allowed words120120 = true := by decide +kernel
end Q5645640
namespace Q5694150
def allowed : List Nat := [13, 19, 23, 31, 43, 47, 59, 79, 83, 137, 151, 173, 233, 271, 347]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5694150 483 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 5694150 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 5694150 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 5694150 6 25 allowed words6 = true := by decide +kernel
def words150 : List (List Nat) := [[151], [19, 79]]
theorem step150 : FM06.SeedNumeric.valid 5694150 150 7 allowed words150 = true := by decide +kernel
def words1050 : List (List Nat) := [[23, 137], [31, 271]]
theorem step1050 : FM06.SeedNumeric.valid 5694150 1050 11 allowed words1050 = true := by decide +kernel
def words11550 : List (List Nat) := [[233, 347], [43, 59, 173]]
theorem step11550 : FM06.SeedNumeric.valid 5694150 11550 17 allowed words11550 = true := by decide +kernel
def words196350 : List (List Nat) := [[47, 83, 151]]
theorem step196350 : FM06.SeedNumeric.valid 5694150 196350 29 allowed words196350 = true := by decide +kernel
end Q5694150
namespace Q5661810
def allowed : List Nat := [13, 17, 29, 37, 47, 97, 157, 181, 239, 271, 397, 431]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5661810 483 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 5661810 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [17]]
theorem step2 : FM06.SeedNumeric.valid 5661810 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[37]]
theorem step18 : FM06.SeedNumeric.valid 5661810 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 5661810 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[13, 97]]
theorem step630 : FM06.SeedNumeric.valid 5661810 630 11 allowed words630 = true := by decide +kernel
def words6930 : List (List Nat) := [[29, 239]]
theorem step6930 : FM06.SeedNumeric.valid 5661810 6930 19 allowed words6930 = true := by decide +kernel
def words131670 : List (List Nat) := [[13, 47, 431], [13, 13, 157, 397]]
theorem step131670 : FM06.SeedNumeric.valid 5661810 131670 43 allowed words131670 = true := by decide +kernel
end Q5661810
namespace Q5705700
def allowed : List Nat := [17, 23, 29, 31, 37, 41, 53, 157, 263, 271, 379]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5705700 484 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[23]]
theorem step1 : FM06.SeedNumeric.valid 5705700 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 5705700 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 5705700 12 25 allowed words12 = true := by decide +kernel
def words300 : List (List Nat) := [[17, 53]]
theorem step300 : FM06.SeedNumeric.valid 5705700 300 7 allowed words300 = true := by decide +kernel
def words2100 : List (List Nat) := [[31, 271]]
theorem step2100 : FM06.SeedNumeric.valid 5705700 2100 11 allowed words2100 = true := by decide +kernel
def words23100 : List (List Nat) := [[17, 31, 263], [23, 53, 379]]
theorem step23100 : FM06.SeedNumeric.valid 5705700 23100 13 allowed words23100 = true := by decide +kernel
def words300300 : List (List Nat) := [[29, 37, 41, 157]]
theorem step300300 : FM06.SeedNumeric.valid 5705700 300300 19 allowed words300300 = true := by decide +kernel
end Q5705700
namespace Q5754840
def allowed : List Nat := [11, 19, 23, 29, 37, 41, 53, 67, 73, 131, 163, 241, 317, 373, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5754840 484 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [23]]
theorem step1 : FM06.SeedNumeric.valid 5754840 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[41]]
theorem step8 : FM06.SeedNumeric.valid 5754840 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 5754840 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[11, 11], [241]]
theorem step120 : FM06.SeedNumeric.valid 5754840 120 7 allowed words120 = true := by decide +kernel
def words840 : List (List Nat) := [[29, 29], [41, 41], [53, 317]]
theorem step840 : FM06.SeedNumeric.valid 5754840 840 13 allowed words840 = true := by decide +kernel
def words10920 : List (List Nat) := [[67, 163]]
theorem step10920 : FM06.SeedNumeric.valid 5754840 10920 17 allowed words10920 = true := by decide +kernel
def words185640 : List (List Nat) := [[37, 131, 383], [19, 23, 41, 373]]
theorem step185640 : FM06.SeedNumeric.valid 5754840 185640 31 allowed words185640 = true := by decide +kernel
end Q5754840
namespace Q5825820
def allowed : List Nat := [17, 19, 31, 37, 43, 61, 83, 127, 137, 151, 167, 199, 263, 359, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5825820 485 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 5825820 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 5825820 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 5825820 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 5825820 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [19, 199]]
theorem step420 : FM06.SeedNumeric.valid 5825820 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem step4620 : FM06.SeedNumeric.valid 5825820 4620 13 allowed words4620 = true := by decide +kernel
def words60060 : List (List Nat) := [[37, 43, 151], [127, 137, 359]]
theorem step60060 : FM06.SeedNumeric.valid 5825820 60060 97 allowed words60060 = true := by decide +kernel
end Q5825820
namespace Q5811960
def allowed : List Nat := [13, 19, 29, 31, 41, 53, 59, 61, 73, 97, 191, 227, 241, 271, 281, 419]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5811960 485 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 5811960 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[41]]
theorem step8 : FM06.SeedNumeric.valid 5811960 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 5811960 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[241]]
theorem step120 : FM06.SeedNumeric.valid 5811960 120 7 allowed words120 = true := by decide +kernel
def words840 : List (List Nat) := [[29, 29], [31, 271]]
theorem step840 : FM06.SeedNumeric.valid 5811960 840 11 allowed words840 = true := by decide +kernel
def words9240 : List (List Nat) := [[419, 419], [13, 191, 227]]
theorem step9240 : FM06.SeedNumeric.valid 5811960 9240 17 allowed words9240 = true := by decide +kernel
def words157080 : List (List Nat) := [[19, 19, 59, 59], [29, 29, 41, 41], [53, 61, 97, 281]]
theorem step157080 : FM06.SeedNumeric.valid 5811960 157080 37 allowed words157080 = true := by decide +kernel
end Q5811960
namespace Q5969040
def allowed : List Nat := [13, 23, 31, 37, 41, 43, 47, 59, 71, 97, 109, 113, 151, 191, 229, 241, 257, 271, 397]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5969040 486 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [23]]
theorem step1 : FM06.SeedNumeric.valid 5969040 1 16 allowed words1 = true := by decide +kernel
def words16 : List (List Nat) := [[113]]
theorem step16 : FM06.SeedNumeric.valid 5969040 16 3 allowed words16 = true := by decide +kernel
def words48 : List (List Nat) := [[97]]
theorem step48 : FM06.SeedNumeric.valid 5969040 48 5 allowed words48 = true := by decide +kernel
def words240 : List (List Nat) := [[241]]
theorem step240 : FM06.SeedNumeric.valid 5969040 240 7 allowed words240 = true := by decide +kernel
def words1680 : List (List Nat) := [[41, 41], [31, 271]]
theorem step1680 : FM06.SeedNumeric.valid 5969040 1680 11 allowed words1680 = true := by decide +kernel
def words18480 : List (List Nat) := [[37, 43, 151]]
theorem step18480 : FM06.SeedNumeric.valid 5969040 18480 17 allowed words18480 = true := by decide +kernel
def words314160 : List (List Nat) := [[37, 47, 71, 229], [43, 109, 113, 191], [31, 59, 257, 397]]
theorem step314160 : FM06.SeedNumeric.valid 5969040 314160 19 allowed words314160 = true := by decide +kernel
end Q5969040
namespace Q5965050
def allowed : List Nat := [11, 17, 29, 31, 37, 41, 43, 67, 73, 149, 151, 191, 211, 271, 293, 311]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 5965050 486 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 5965050 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 5965050 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[31], [37]]
theorem step6 : FM06.SeedNumeric.valid 5965050 6 25 allowed words6 = true := by decide +kernel
def words150 : List (List Nat) := [[151], [11, 41]]
theorem step150 : FM06.SeedNumeric.valid 5965050 150 7 allowed words150 = true := by decide +kernel
def words1050 : List (List Nat) := [[11, 191], [31, 271]]
theorem step1050 : FM06.SeedNumeric.valid 5965050 1050 13 allowed words1050 = true := by decide +kernel
def words13650 : List (List Nat) := [[11, 17, 73], [29, 29, 211]]
theorem step13650 : FM06.SeedNumeric.valid 5965050 13650 19 allowed words13650 = true := by decide +kernel
def words259350 : List (List Nat) := [[37, 293, 311], [29, 43, 67, 149]]
theorem step259350 : FM06.SeedNumeric.valid 5965050 259350 23 allowed words259350 = true := by decide +kernel
end Q5965050
namespace Q6036030
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 61, 73, 137, 181, 239, 271, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 6036030 487 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 6036030 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17], [23]]
theorem step2 : FM06.SeedNumeric.valid 6036030 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 6036030 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 6036030 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[31, 61], [23, 137]]
theorem step630 : FM06.SeedNumeric.valid 6036030 630 11 allowed words630 = true := by decide +kernel
def words6930 : List (List Nat) := [[29, 239]]
theorem step6930 : FM06.SeedNumeric.valid 6036030 6930 13 allowed words6930 = true := by decide +kernel
def words90090 : List (List Nat) := [[29, 73, 383]]
theorem step90090 : FM06.SeedNumeric.valid 6036030 90090 67 allowed words90090 = true := by decide +kernel
end Q6036030
namespace Q6056820
def allowed : List Nat := [13, 17, 31, 37, 47, 53, 83, 97, 167, 181, 431]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 6056820 487 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[31]]
theorem step1 : FM06.SeedNumeric.valid 6056820 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[13], [17]]
theorem step4 : FM06.SeedNumeric.valid 6056820 4 9 allowed words4 = true := by decide +kernel
def words36 : List (List Nat) := [[37]]
theorem step36 : FM06.SeedNumeric.valid 6056820 36 5 allowed words36 = true := by decide +kernel
def words180 : List (List Nat) := [[181], [17, 53]]
theorem step180 : FM06.SeedNumeric.valid 6056820 180 7 allowed words180 = true := by decide +kernel
def words1260 : List (List Nat) := [[13, 97]]
theorem step1260 : FM06.SeedNumeric.valid 6056820 1260 11 allowed words1260 = true := by decide +kernel
def words13860 : List (List Nat) := [[83, 167]]
theorem step13860 : FM06.SeedNumeric.valid 6056820 13860 19 allowed words13860 = true := by decide +kernel
def words263340 : List (List Nat) := [[13, 47, 431]]
theorem step263340 : FM06.SeedNumeric.valid 6056820 263340 23 allowed words263340 = true := by decide +kernel
end Q6056820
namespace Q6016920
def allowed : List Nat := [11, 17, 23, 41, 53, 59, 61, 67, 73, 163, 181, 193, 241, 307, 317, 463]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 6016920 487 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [23]]
theorem step1 : FM06.SeedNumeric.valid 6016920 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17]]
theorem step8 : FM06.SeedNumeric.valid 6016920 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 6016920 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[11, 11], [241]]
theorem step120 : FM06.SeedNumeric.valid 6016920 120 7 allowed words120 = true := by decide +kernel
def words840 : List (List Nat) := [[41, 41], [53, 317]]
theorem step840 : FM06.SeedNumeric.valid 6016920 840 13 allowed words840 = true := by decide +kernel
def words10920 : List (List Nat) := [[67, 163]]
theorem step10920 : FM06.SeedNumeric.valid 6016920 10920 19 allowed words10920 = true := by decide +kernel
def words207480 : List (List Nat) := [[23, 59, 61, 193], [181, 307, 463]]
theorem step207480 : FM06.SeedNumeric.valid 6016920 207480 29 allowed words207480 = true := by decide +kernel
end Q6016920
namespace Q6126120
def allowed : List Nat := [19, 23, 29, 41, 43, 47, 59, 71, 73, 83, 149, 157, 211, 227, 271, 383, 389]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 6126120 488 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19], [23]]
theorem step1 : FM06.SeedNumeric.valid 6126120 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[41]]
theorem step8 : FM06.SeedNumeric.valid 6126120 8 9 allowed words8 = true := by decide +kernel
def words72 : List (List Nat) := [[73]]
theorem step72 : FM06.SeedNumeric.valid 6126120 72 5 allowed words72 = true := by decide +kernel
def words360 : List (List Nat) := [[19, 19], [23, 47]]
theorem step360 : FM06.SeedNumeric.valid 6126120 360 7 allowed words360 = true := by decide +kernel
def words2520 : List (List Nat) := [[71, 71], [149, 389]]
theorem step2520 : FM06.SeedNumeric.valid 6126120 2520 11 allowed words2520 = true := by decide +kernel
def words27720 : List (List Nat) := [[29, 29, 41, 41], [43, 157, 271]]
theorem step27720 : FM06.SeedNumeric.valid 6126120 27720 13 allowed words27720 = true := by decide +kernel
def words360360 : List (List Nat) := [[19, 23, 211, 383], [59, 59, 83, 227]]
theorem step360360 : FM06.SeedNumeric.valid 6126120 360360 17 allowed words360360 = true := by decide +kernel
end Q6126120
namespace Q6096090
def allowed : List Nat := [17, 19, 31, 37, 41, 61, 71, 79, 97, 103, 139, 157, 173, 233, 251, 347, 349, 479]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 6096090 488 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 6096090 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 6096090 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 6096090 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 6096090 30 49 allowed words30 = true := by decide +kernel
def words1470 : List (List Nat) := [[17, 173], [41, 251]]
theorem step1470 : FM06.SeedNumeric.valid 6096090 1470 11 allowed words1470 = true := by decide +kernel
def words16170 : List (List Nat) := [[103, 157], [139, 349], [233, 347]]
theorem step16170 : FM06.SeedNumeric.valid 6096090 16170 13 allowed words16170 = true := by decide +kernel
def words210210 : List (List Nat) := [[17, 17, 41, 479], [17, 71, 79, 97]]
theorem step210210 : FM06.SeedNumeric.valid 6096090 210210 29 allowed words210210 = true := by decide +kernel
end Q6096090
namespace Q6156150
def allowed : List Nat := [17, 19, 23, 31, 37, 53, 109, 137, 151, 229, 233, 263, 271, 347]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 6156150 488 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 6156150 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 6156150 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 6156150 6 25 allowed words6 = true := by decide +kernel
def words150 : List (List Nat) := [[151], [17, 53]]
theorem step150 : FM06.SeedNumeric.valid 6156150 150 7 allowed words150 = true := by decide +kernel
def words1050 : List (List Nat) := [[23, 137], [31, 271]]
theorem step1050 : FM06.SeedNumeric.valid 6156150 1050 11 allowed words1050 = true := by decide +kernel
def words11550 : List (List Nat) := [[233, 347], [17, 31, 263]]
theorem step11550 : FM06.SeedNumeric.valid 6156150 11550 13 allowed words11550 = true := by decide +kernel
def words150150 : List (List Nat) := [[17, 23, 109, 229]]
theorem step150150 : FM06.SeedNumeric.valid 6156150 150150 41 allowed words150150 = true := by decide +kernel
end Q6156150
namespace Q6086850
def allowed : List Nat := [13, 19, 23, 29, 43, 47, 59, 67, 71, 79, 83, 107, 127, 137, 151, 173, 233, 281, 307, 347]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 6086850 488 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 6086850 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 6086850 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 6086850 6 25 allowed words6 = true := by decide +kernel
def words150 : List (List Nat) := [[151], [19, 79]]
theorem step150 : FM06.SeedNumeric.valid 6086850 150 7 allowed words150 = true := by decide +kernel
def words1050 : List (List Nat) := [[23, 137], [71, 281]]
theorem step1050 : FM06.SeedNumeric.valid 6086850 1050 11 allowed words1050 = true := by decide +kernel
def words11550 : List (List Nat) := [[233, 347], [29, 67, 107], [43, 59, 173]]
theorem step11550 : FM06.SeedNumeric.valid 6086850 11550 17 allowed words11550 = true := by decide +kernel
def words196350 : List (List Nat) := [[47, 83, 151], [13, 43, 127, 307]]
theorem step196350 : FM06.SeedNumeric.valid 6086850 196350 31 allowed words196350 = true := by decide +kernel
end Q6086850
namespace Q6163080
def allowed : List Nat := [13, 17, 19, 31, 41, 73, 109, 149, 167, 241, 263, 271, 353, 461, 467]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 6163080 488 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 6163080 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17]]
theorem step8 : FM06.SeedNumeric.valid 6163080 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 6163080 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[241]]
theorem step120 : FM06.SeedNumeric.valid 6163080 120 7 allowed words120 = true := by decide +kernel
def words840 : List (List Nat) := [[41, 41], [31, 271]]
theorem step840 : FM06.SeedNumeric.valid 6163080 840 11 allowed words840 = true := by decide +kernel
def words9240 : List (List Nat) := [[17, 31, 263], [13, 149, 353]]
theorem step9240 : FM06.SeedNumeric.valid 6163080 9240 23 allowed words9240 = true := by decide +kernel
def words212520 : List (List Nat) := [[461, 461], [109, 167, 467]]
theorem step212520 : FM06.SeedNumeric.valid 6163080 212520 29 allowed words212520 = true := by decide +kernel
end Q6163080
namespace Q6172530
def allowed : List Nat := [11, 29, 31, 37, 41, 53, 59, 61, 79, 151, 251, 257, 293, 373, 401]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 6172530 488 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 6172530 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 6172530 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[37]]
theorem step6 : FM06.SeedNumeric.valid 6172530 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 6172530 30 49 allowed words30 = true := by decide +kernel
def words1470 : List (List Nat) := [[11, 401], [41, 251]]
theorem step1470 : FM06.SeedNumeric.valid 6172530 1470 13 allowed words1470 = true := by decide +kernel
def words19110 : List (List Nat) := [[41, 59, 79], [29, 53, 373]]
theorem step19110 : FM06.SeedNumeric.valid 6172530 19110 17 allowed words19110 = true := by decide +kernel
def words324870 : List (List Nat) := [[151, 257, 293]]
theorem step324870 : FM06.SeedNumeric.valid 6172530 324870 19 allowed words324870 = true := by decide +kernel
end Q6172530
namespace Q6276270
def allowed : List Nat := [17, 31, 37, 59, 71, 79, 97, 131, 173, 211, 389]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 6276270 489 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 6276270 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 6276270 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[37]]
theorem step6 : FM06.SeedNumeric.valid 6276270 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 6276270 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 6276270 210 121 allowed words210 = true := by decide +kernel
def words25410 : List (List Nat) := [[31, 59, 389], [37, 131, 173]]
theorem step25410 : FM06.SeedNumeric.valid 6276270 25410 13 allowed words25410 = true := by decide +kernel
def words330330 : List (List Nat) := [[17, 71, 79, 97]]
theorem step330330 : FM06.SeedNumeric.valid 6276270 330330 19 allowed words330330 = true := by decide +kernel
end Q6276270
namespace Q6216210
def allowed : List Nat := [17, 19, 29, 31, 41, 61, 67, 73, 107, 109, 163, 199, 271, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 6216210 489 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 6216210 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17], [29]]
theorem step2 : FM06.SeedNumeric.valid 6216210 2 27 allowed words2 = true := by decide +kernel
def words54 : List (List Nat) := [[109], [163]]
theorem step54 : FM06.SeedNumeric.valid 6216210 54 5 allowed words54 = true := by decide +kernel
def words270 : List (List Nat) := [[271]]
theorem step270 : FM06.SeedNumeric.valid 6216210 270 7 allowed words270 = true := by decide +kernel
def words1890 : List (List Nat) := [[31, 61], [19, 199]]
theorem step1890 : FM06.SeedNumeric.valid 6216210 1890 11 allowed words1890 = true := by decide +kernel
def words20790 : List (List Nat) := [[29, 67, 107], [29, 29, 41, 41]]
theorem step20790 : FM06.SeedNumeric.valid 6216210 20790 13 allowed words20790 = true := by decide +kernel
def words270270 : List (List Nat) := [[29, 73, 383]]
theorem step270270 : FM06.SeedNumeric.valid 6216210 270270 23 allowed words270270 = true := by decide +kernel
end Q6216210
end FM06.Lower.C7
