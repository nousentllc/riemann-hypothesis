import LowerSeedArithmetic
namespace FM06.Lower.C4
open Ankeny.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q2012010
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 151, 211, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2012010 421 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2012010 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 2012010 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 2012010 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2012010 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2012010 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 2012010 2310 13 allowed words2310 = true := by decide +kernel
def words30030 : List (List Nat) := [[37, 43, 151]]
theorem step30030 : FM06.SeedNumeric.valid 2012010 30030 67 allowed words30030 = true := by decide +kernel
end Q2012010
namespace Q2002770
def allowed : List Nat := [13, 19, 23, 29, 37, 97, 181, 239, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2002770 421 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2002770 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [23]]
theorem step2 : FM06.SeedNumeric.valid 2002770 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 2002770 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 2002770 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[13, 97]]
theorem step630 : FM06.SeedNumeric.valid 2002770 630 11 allowed words630 = true := by decide +kernel
def words6930 : List (List Nat) := [[29, 239]]
theorem step6930 : FM06.SeedNumeric.valid 2002770 6930 289 allowed words6930 = true := by decide +kernel
end Q2002770
namespace Q2018940
def allowed : List Nat := [13, 17, 31, 43, 59, 61, 83, 97, 167, 173, 419, 421]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2018940 421 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[31]]
theorem step1 : FM06.SeedNumeric.valid 2018940 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 2018940 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 2018940 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 2018940 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[421], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 2018940 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167]]
theorem step4620 : FM06.SeedNumeric.valid 2018940 4620 19 allowed words4620 = true := by decide +kernel
def words87780 : List (List Nat) := [[419, 419], [43, 59, 173]]
theorem step87780 : FM06.SeedNumeric.valid 2018940 87780 23 allowed words87780 = true := by decide +kernel
end Q2018940
namespace Q2022930
def allowed : List Nat := [11, 23, 29, 31, 37, 43, 61, 67, 163, 181, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2022930 421 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2022930 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 2022930 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[37]]
theorem step18 : FM06.SeedNumeric.valid 2022930 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 2022930 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[31, 61]]
theorem step630 : FM06.SeedNumeric.valid 2022930 630 169 allowed words630 = true := by decide +kernel
def words106470 : List (List Nat) := [[11, 29, 43, 163], [11, 23, 31, 31, 67]]
theorem step106470 : FM06.SeedNumeric.valid 2022930 106470 19 allowed words106470 = true := by decide +kernel
end Q2022930
namespace Q2042040
def allowed : List Nat := [19, 23, 29, 31, 37, 41, 43, 73, 127, 151, 157, 241, 271, 419]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2042040 422 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19], [23]]
theorem step1 : FM06.SeedNumeric.valid 2042040 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[41]]
theorem step8 : FM06.SeedNumeric.valid 2042040 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 2042040 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[241]]
theorem step120 : FM06.SeedNumeric.valid 2042040 120 7 allowed words120 = true := by decide +kernel
def words840 : List (List Nat) := [[29, 29], [31, 271]]
theorem step840 : FM06.SeedNumeric.valid 2042040 840 11 allowed words840 = true := by decide +kernel
def words9240 : List (List Nat) := [[419, 419], [19, 127, 157]]
theorem step9240 : FM06.SeedNumeric.valid 2042040 9240 13 allowed words9240 = true := by decide +kernel
def words120120 : List (List Nat) := [[37, 43, 151]]
theorem step120120 : FM06.SeedNumeric.valid 2042040 120120 17 allowed words120120 = true := by decide +kernel
end Q2042040
namespace Q2062830
def allowed : List Nat := [13, 17, 29, 31, 43, 59, 173, 211, 239, 419]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2062830 422 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2062830 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 2062830 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 2062830 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2062830 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2062830 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 2062830 2310 19 allowed words2310 = true := by decide +kernel
def words43890 : List (List Nat) := [[419, 419], [43, 59, 173]]
theorem step43890 : FM06.SeedNumeric.valid 2062830 43890 47 allowed words43890 = true := by decide +kernel
end Q2062830
namespace Q2072070
def allowed : List Nat := [17, 19, 29, 31, 37, 61, 73, 181, 199, 239, 271, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2072070 423 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2072070 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17], [29]]
theorem step2 : FM06.SeedNumeric.valid 2072070 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 2072070 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 2072070 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[31, 61], [19, 199]]
theorem step630 : FM06.SeedNumeric.valid 2072070 630 11 allowed words630 = true := by decide +kernel
def words6930 : List (List Nat) := [[29, 239]]
theorem step6930 : FM06.SeedNumeric.valid 2072070 6930 13 allowed words6930 = true := by decide +kernel
def words90090 : List (List Nat) := [[29, 73, 383]]
theorem step90090 : FM06.SeedNumeric.valid 2072070 90090 23 allowed words90090 = true := by decide +kernel
end Q2072070
namespace Q2081310
def allowed : List Nat := [13, 23, 29, 31, 173, 211, 227, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2081310 423 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2081310 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 2081310 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 2081310 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 2081310 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2081310 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 2081310 2310 17 allowed words2310 = true := by decide +kernel
def words39270 : List (List Nat) := [[173, 227]]
theorem step39270 : FM06.SeedNumeric.valid 2081310 39270 53 allowed words39270 = true := by decide +kernel
end Q2081310
namespace Q2076690
def allowed : List Nat := [13, 17, 19, 61, 83, 103, 137, 157, 167, 211, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2076690 423 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2076690 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 2076690 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 2076690 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[61]]
theorem step30 : FM06.SeedNumeric.valid 2076690 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 2076690 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[83, 167], [103, 157]]
theorem step2310 : FM06.SeedNumeric.valid 2076690 2310 29 allowed words2310 = true := by decide +kernel
def words66990 : List (List Nat) := [[17, 17, 19, 61], [83, 137, 271]]
theorem step66990 : FM06.SeedNumeric.valid 2076690 66990 31 allowed words66990 = true := by decide +kernel
end Q2076690
namespace Q2088450
def allowed : List Nat := [11, 19, 23, 37, 43, 73, 79, 103, 109, 157, 163, 173, 313, 367]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2088450 423 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 2088450 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 2088450 2 27 allowed words2 = true := by decide +kernel
def words54 : List (List Nat) := [[109], [163]]
theorem step54 : FM06.SeedNumeric.valid 2088450 54 25 allowed words54 = true := by decide +kernel
def words1350 : List (List Nat) := [[37, 73], [43, 157]]
theorem step1350 : FM06.SeedNumeric.valid 2088450 1350 7 allowed words1350 = true := by decide +kernel
def words9450 : List (List Nat) := [[103, 367], [19, 23, 173]]
theorem step9450 : FM06.SeedNumeric.valid 2088450 9450 13 allowed words9450 = true := by decide +kernel
def words122850 : List (List Nat) := [[79, 313, 313]]
theorem step122850 : FM06.SeedNumeric.valid 2088450 122850 17 allowed words122850 = true := by decide +kernel
end Q2088450
namespace Q2074800
def allowed : List Nat := [11, 17, 23, 31, 37, 43, 53, 79, 97, 131, 271, 307, 317, 353, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 2074800 423 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [23]]
theorem step1 : FM06.SeedNumeric.valid 2074800 1 16 allowed words1 = true := by decide +kernel
def words16 : List (List Nat) := [[17]]
theorem step16 : FM06.SeedNumeric.valid 2074800 16 3 allowed words16 = true := by decide +kernel
def words48 : List (List Nat) := [[97]]
theorem step48 : FM06.SeedNumeric.valid 2074800 48 25 allowed words48 = true := by decide +kernel
def words1200 : List (List Nat) := [[17, 353], [43, 307]]
theorem step1200 : FM06.SeedNumeric.valid 2074800 1200 7 allowed words1200 = true := by decide +kernel
def words8400 : List (List Nat) := [[31, 271], [53, 317]]
theorem step8400 : FM06.SeedNumeric.valid 2074800 8400 13 allowed words8400 = true := by decide +kernel
def words109200 : List (List Nat) := [[37, 131, 383], [11, 23, 37, 79, 79]]
theorem step109200 : FM06.SeedNumeric.valid 2074800 109200 19 allowed words109200 = true := by decide +kernel
end Q2074800
end FM06.Lower.C4
