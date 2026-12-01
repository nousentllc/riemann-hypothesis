import LowerSeedArithmetic
namespace FM06.Lower.C4
open Ankeny.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q1662570
def allowed : List Nat := [11, 19, 37, 79, 101, 139, 181, 239, 271, 313, 349, 401]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1662570 410 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1662570 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1662570 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 1662570 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 1662570 90 49 allowed words90 = true := by decide +kernel
def words4410 : List (List Nat) := [[11, 401], [139, 349]]
theorem step4410 : FM06.SeedNumeric.valid 1662570 4410 13 allowed words4410 = true := by decide +kernel
def words57330 : List (List Nat) := [[19, 101, 239], [79, 313, 313]]
theorem step57330 : FM06.SeedNumeric.valid 1662570 57330 29 allowed words57330 = true := by decide +kernel
end Q1662570
namespace Q1677390
def allowed : List Nat := [7, 29, 31, 37, 61, 79, 109, 191, 211, 317, 331]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1677390 410 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1677390 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[29]]
theorem step2 : FM06.SeedNumeric.valid 1677390 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[7]]
theorem step6 : FM06.SeedNumeric.valid 1677390 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 1677390 30 11 allowed words30 = true := by decide +kernel
def words330 : List (List Nat) := [[331]]
theorem step330 : FM06.SeedNumeric.valid 1677390 330 13 allowed words330 = true := by decide +kernel
def words4290 : List (List Nat) := [[61, 211], [7, 29, 317]]
theorem step4290 : FM06.SeedNumeric.valid 1677390 4290 17 allowed words4290 = true := by decide +kernel
def words72930 : List (List Nat) := [[29, 79, 191], [7, 31, 37, 109]]
theorem step72930 : FM06.SeedNumeric.valid 1677390 72930 23 allowed words72930 = true := by decide +kernel
end Q1677390
namespace Q1711710
def allowed : List Nat := [17, 23, 29, 31, 37, 61, 73, 107, 127, 137, 179, 181, 239, 271, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1711710 411 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1711710 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17], [23]]
theorem step2 : FM06.SeedNumeric.valid 1711710 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[37]]
theorem step18 : FM06.SeedNumeric.valid 1711710 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 1711710 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[31, 61], [23, 137]]
theorem step630 : FM06.SeedNumeric.valid 1711710 630 11 allowed words630 = true := by decide +kernel
def words6930 : List (List Nat) := [[29, 239]]
theorem step6930 : FM06.SeedNumeric.valid 1711710 6930 13 allowed words6930 = true := by decide +kernel
def words90090 : List (List Nat) := [[29, 73, 383], [107, 127, 179]]
theorem step90090 : FM06.SeedNumeric.valid 1711710 90090 19 allowed words90090 = true := by decide +kernel
end Q1711710
namespace Q1688610
def allowed : List Nat := [13, 23, 29, 31, 173, 211, 227, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1688610 411 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1688610 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 1688610 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1688610 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1688610 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 1688610 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 1688610 2310 17 allowed words2310 = true := by decide +kernel
def words39270 : List (List Nat) := [[173, 227]]
theorem step39270 : FM06.SeedNumeric.valid 1688610 39270 43 allowed words39270 = true := by decide +kernel
end Q1688610
namespace Q1700160
def allowed : List Nat := [13, 17, 19, 31, 59, 67, 89, 97, 109, 113, 137, 193, 257, 313]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1700160 411 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 1700160 1 64 allowed words1 = true := by decide +kernel
def words64 : List (List Nat) := [[257]]
theorem step64 : FM06.SeedNumeric.valid 1700160 64 3 allowed words64 = true := by decide +kernel
def words192 : List (List Nat) := [[193]]
theorem step192 : FM06.SeedNumeric.valid 1700160 192 5 allowed words192 = true := by decide +kernel
def words960 : List (List Nat) := [[31, 31], [17, 113]]
theorem step960 : FM06.SeedNumeric.valid 1700160 960 7 allowed words960 = true := by decide +kernel
def words6720 : List (List Nat) := [[17, 59, 67]]
theorem step6720 : FM06.SeedNumeric.valid 1700160 6720 11 allowed words6720 = true := by decide +kernel
def words73920 : List (List Nat) := [[13, 109, 313], [89, 97, 137]]
theorem step73920 : FM06.SeedNumeric.valid 1700160 73920 23 allowed words73920 = true := by decide +kernel
end Q1700160
namespace Q1709400
def allowed : List Nat := [13, 17, 19, 23, 31, 53, 73, 263, 271, 277, 379]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1709400 411 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 1709400 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17]]
theorem step8 : FM06.SeedNumeric.valid 1709400 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 1709400 24 25 allowed words24 = true := by decide +kernel
def words600 : List (List Nat) := [[13, 277]]
theorem step600 : FM06.SeedNumeric.valid 1709400 600 7 allowed words600 = true := by decide +kernel
def words4200 : List (List Nat) := [[31, 271]]
theorem step4200 : FM06.SeedNumeric.valid 1709400 4200 11 allowed words4200 = true := by decide +kernel
def words46200 : List (List Nat) := [[17, 31, 263], [23, 53, 379]]
theorem step46200 : FM06.SeedNumeric.valid 1709400 46200 37 allowed words46200 = true := by decide +kernel
end Q1709400
namespace Q1695330
def allowed : List Nat := [11, 29, 47, 53, 71, 73, 107, 163, 251, 257, 293, 353, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1695330 411 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1695330 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1695330 2 81 allowed words2 = true := by decide +kernel
def words162 : List (List Nat) := [[163]]
theorem step162 : FM06.SeedNumeric.valid 1695330 162 5 allowed words162 = true := by decide +kernel
def words810 : List (List Nat) := [[47, 293], [71, 251]]
theorem step810 : FM06.SeedNumeric.valid 1695330 810 7 allowed words810 = true := by decide +kernel
def words5670 : List (List Nat) := [[53, 107], [257, 353]]
theorem step5670 : FM06.SeedNumeric.valid 1695330 5670 13 allowed words5670 = true := by decide +kernel
def words73710 : List (List Nat) := [[29, 73, 383]]
theorem step73710 : FM06.SeedNumeric.valid 1695330 73710 23 allowed words73710 = true := by decide +kernel
end Q1695330
namespace Q1695750
def allowed : List Nat := [11, 13, 31, 43, 59, 89, 101, 157, 241, 257]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1695750 411 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1695750 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1695750 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1695750 6 125 allowed words6 = true := by decide +kernel
def words750 : List (List Nat) := [[11, 11, 31], [43, 157]]
theorem step750 : FM06.SeedNumeric.valid 1695750 750 7 allowed words750 = true := by decide +kernel
def words5250 : List (List Nat) := [[59, 89], [11, 13, 257]]
theorem step5250 : FM06.SeedNumeric.valid 1695750 5250 17 allowed words5250 = true := by decide +kernel
def words89250 : List (List Nat) := [[11, 101, 241]]
theorem step89250 : FM06.SeedNumeric.valid 1695750 89250 19 allowed words89250 = true := by decide +kernel
end Q1695750
namespace Q1741740
def allowed : List Nat := [17, 19, 23, 31, 37, 41, 43, 61, 83, 151, 167, 199, 263, 409]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1741740 412 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 1741740 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 1741740 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 1741740 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 1741740 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[41, 41], [19, 199]]
theorem step420 : FM06.SeedNumeric.valid 1741740 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem step4620 : FM06.SeedNumeric.valid 1741740 4620 13 allowed words4620 = true := by decide +kernel
def words60060 : List (List Nat) := [[37, 43, 151], [23, 83, 409]]
theorem step60060 : FM06.SeedNumeric.valid 1741740 60060 29 allowed words60060 = true := by decide +kernel
end Q1741740
namespace Q1727880
def allowed : List Nat := [13, 19, 29, 31, 41, 59, 73, 241, 271, 389]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1727880 412 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 1727880 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[41]]
theorem step8 : FM06.SeedNumeric.valid 1727880 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 1727880 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[241]]
theorem step120 : FM06.SeedNumeric.valid 1727880 120 7 allowed words120 = true := by decide +kernel
def words840 : List (List Nat) := [[29, 29], [31, 271]]
theorem step840 : FM06.SeedNumeric.valid 1727880 840 121 allowed words840 = true := by decide +kernel
def words101640 : List (List Nat) := [[31, 59, 389]]
theorem step101640 : FM06.SeedNumeric.valid 1727880 101640 17 allowed words101640 = true := by decide +kernel
end Q1727880
namespace Q1718640
def allowed : List Nat := [13, 17, 19, 37, 43, 67, 71, 83, 97, 109, 113, 131, 277, 283, 313]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1718640 412 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 1718640 1 16 allowed words1 = true := by decide +kernel
def words16 : List (List Nat) := [[17], [97]]
theorem step16 : FM06.SeedNumeric.valid 1718640 16 9 allowed words16 = true := by decide +kernel
def words144 : List (List Nat) := [[17, 17], [37, 109]]
theorem step144 : FM06.SeedNumeric.valid 1718640 144 5 allowed words144 = true := by decide +kernel
def words720 : List (List Nat) := [[43, 67], [13, 277]]
theorem step720 : FM06.SeedNumeric.valid 1718640 720 7 allowed words720 = true := by decide +kernel
def words5040 : List (List Nat) := [[71, 71], [17, 43, 131]]
theorem step5040 : FM06.SeedNumeric.valid 1718640 5040 11 allowed words5040 = true := by decide +kernel
def words55440 : List (List Nat) := [[13, 109, 313], [13, 13, 83, 83], [17, 67, 113, 283]]
theorem step55440 : FM06.SeedNumeric.valid 1718640 55440 31 allowed words55440 = true := by decide +kernel
end Q1718640
namespace Q1717170
def allowed : List Nat := [11, 19, 31, 41, 43, 61, 67, 97, 127, 163, 211, 277]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1717170 412 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1717170 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1717170 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [43]]
theorem step6 : FM06.SeedNumeric.valid 1717170 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1717170 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [41, 41], [31, 61]]
theorem step210 : FM06.SeedNumeric.valid 1717170 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem step2730 : FM06.SeedNumeric.valid 1717170 2730 17 allowed words2730 = true := by decide +kernel
def words46410 : List (List Nat) := [[19, 97, 277]]
theorem step46410 : FM06.SeedNumeric.valid 1717170 46410 37 allowed words46410 = true := by decide +kernel
end Q1717170
namespace Q1771770
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 151, 211, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1771770 413 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1771770 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1771770 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 1771770 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1771770 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 1771770 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 1771770 2310 13 allowed words2310 = true := by decide +kernel
def words30030 : List (List Nat) := [[37, 43, 151]]
theorem step30030 : FM06.SeedNumeric.valid 1771770 30030 59 allowed words30030 = true := by decide +kernel
end Q1771770
namespace Q1767150
def allowed : List Nat := [13, 19, 23, 29, 37, 43, 47, 59, 67, 73, 103, 107, 109, 157, 163, 271, 367]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1767150 413 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1767150 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [23]]
theorem step2 : FM06.SeedNumeric.valid 1767150 2 27 allowed words2 = true := by decide +kernel
def words54 : List (List Nat) := [[109], [163]]
theorem step54 : FM06.SeedNumeric.valid 1767150 54 25 allowed words54 = true := by decide +kernel
def words1350 : List (List Nat) := [[37, 73], [43, 157]]
theorem step1350 : FM06.SeedNumeric.valid 1767150 1350 7 allowed words1350 = true := by decide +kernel
def words9450 : List (List Nat) := [[103, 367], [23, 47, 271]]
theorem step9450 : FM06.SeedNumeric.valid 1767150 9450 11 allowed words9450 = true := by decide +kernel
def words103950 : List (List Nat) := [[29, 67, 107], [19, 47, 59, 73]]
theorem step103950 : FM06.SeedNumeric.valid 1767150 103950 17 allowed words103950 = true := by decide +kernel
end Q1767150
namespace Q1755600
def allowed : List Nat := [13, 17, 23, 31, 37, 53, 97, 113, 271, 277, 379]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1755600 413 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [23]]
theorem step1 : FM06.SeedNumeric.valid 1755600 1 16 allowed words1 = true := by decide +kernel
def words16 : List (List Nat) := [[17]]
theorem step16 : FM06.SeedNumeric.valid 1755600 16 3 allowed words16 = true := by decide +kernel
def words48 : List (List Nat) := [[97]]
theorem step48 : FM06.SeedNumeric.valid 1755600 48 25 allowed words48 = true := by decide +kernel
def words1200 : List (List Nat) := [[13, 277]]
theorem step1200 : FM06.SeedNumeric.valid 1755600 1200 7 allowed words1200 = true := by decide +kernel
def words8400 : List (List Nat) := [[31, 271]]
theorem step8400 : FM06.SeedNumeric.valid 1755600 8400 11 allowed words8400 = true := by decide +kernel
def words92400 : List (List Nat) := [[23, 53, 379], [13, 17, 37, 113]]
theorem step92400 : FM06.SeedNumeric.valid 1755600 92400 19 allowed words92400 = true := by decide +kernel
end Q1755600
namespace Q1753290
def allowed : List Nat := [13, 17, 19, 37, 97, 131, 173, 181, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1753290 413 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1753290 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [17]]
theorem step2 : FM06.SeedNumeric.valid 1753290 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 1753290 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 1753290 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[13, 97]]
theorem step630 : FM06.SeedNumeric.valid 1753290 630 121 allowed words630 = true := by decide +kernel
def words76230 : List (List Nat) := [[37, 131, 173]]
theorem step76230 : FM06.SeedNumeric.valid 1753290 76230 23 allowed words76230 = true := by decide +kernel
end Q1753290
namespace Q1763580
def allowed : List Nat := [11, 29, 37, 41, 43, 61, 67, 109, 127, 131, 163, 191, 349, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1763580 413 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 1763580 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 1763580 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 1763580 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 1763580 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[29, 29], [41, 41], [11, 191]]
theorem step420 : FM06.SeedNumeric.valid 1763580 420 13 allowed words420 = true := by decide +kernel
def words5460 : List (List Nat) := [[43, 127], [67, 163]]
theorem step5460 : FM06.SeedNumeric.valid 1763580 5460 17 allowed words5460 = true := by decide +kernel
def words92820 : List (List Nat) := [[37, 131, 383], [61, 109, 349]]
theorem step92820 : FM06.SeedNumeric.valid 1763580 92820 19 allowed words92820 = true := by decide +kernel
end Q1763580
namespace Q1758120
def allowed : List Nat := [11, 17, 19, 29, 73, 101, 239, 241, 283]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1758120 413 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [29]]
theorem step1 : FM06.SeedNumeric.valid 1758120 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17]]
theorem step8 : FM06.SeedNumeric.valid 1758120 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 1758120 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[11, 11], [241]]
theorem step120 : FM06.SeedNumeric.valid 1758120 120 49 allowed words120 = true := by decide +kernel
def words5880 : List (List Nat) := [[11, 17, 283]]
theorem step5880 : FM06.SeedNumeric.valid 1758120 5880 13 allowed words5880 = true := by decide +kernel
def words76440 : List (List Nat) := [[19, 101, 239]]
theorem step76440 : FM06.SeedNumeric.valid 1758120 76440 23 allowed words76440 = true := by decide +kernel
end Q1758120
namespace Q1801800
def allowed : List Nat := [17, 19, 23, 31, 41, 43, 73, 83, 103, 109, 263, 367, 379, 383, 397]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1801800 414 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19], [23]]
theorem step1 : FM06.SeedNumeric.valid 1801800 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17], [41]]
theorem step8 : FM06.SeedNumeric.valid 1801800 8 9 allowed words8 = true := by decide +kernel
def words72 : List (List Nat) := [[73]]
theorem step72 : FM06.SeedNumeric.valid 1801800 72 25 allowed words72 = true := by decide +kernel
def words1800 : List (List Nat) := [[19, 379]]
theorem step1800 : FM06.SeedNumeric.valid 1801800 1800 7 allowed words1800 = true := by decide +kernel
def words12600 : List (List Nat) := [[103, 367], [31, 43, 397]]
theorem step12600 : FM06.SeedNumeric.valid 1801800 12600 11 allowed words12600 = true := by decide +kernel
def words138600 : List (List Nat) := [[17, 31, 263], [83, 109, 383]]
theorem step138600 : FM06.SeedNumeric.valid 1801800 138600 13 allowed words138600 = true := by decide +kernel
end Q1801800
namespace Q1799490
def allowed : List Nat := [13, 17, 29, 31, 43, 59, 131, 173, 211, 239, 281]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1799490 414 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1799490 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1799490 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1799490 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1799490 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 1799490 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 1799490 2310 19 allowed words2310 = true := by decide +kernel
def words43890 : List (List Nat) := [[43, 59, 173], [31, 131, 281]]
theorem step43890 : FM06.SeedNumeric.valid 1799490 43890 41 allowed words43890 = true := by decide +kernel
end Q1799490
namespace Q1790250
def allowed : List Nat := [13, 17, 19, 23, 37, 53, 59, 79, 89, 103, 107, 109, 113, 131, 379]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1790250 414 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1790250 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1790250 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1790250 6 125 allowed words6 = true := by decide +kernel
def words750 : List (List Nat) := [[19, 79]]
theorem step750 : FM06.SeedNumeric.valid 1790250 750 7 allowed words750 = true := by decide +kernel
def words5250 : List (List Nat) := [[59, 89], [17, 17, 109]]
theorem step5250 : FM06.SeedNumeric.valid 1790250 5250 11 allowed words5250 = true := by decide +kernel
def words57750 : List (List Nat) := [[23, 53, 379], [13, 17, 37, 113], [103, 107, 131]]
theorem step57750 : FM06.SeedNumeric.valid 1790250 57750 31 allowed words57750 = true := by decide +kernel
end Q1790250
namespace Q1831830
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 97, 151, 211, 239, 277]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1831830 415 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1831830 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1831830 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 1831830 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1831830 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 1831830 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 1831830 2310 13 allowed words2310 = true := by decide +kernel
def words30030 : List (List Nat) := [[37, 43, 151], [19, 97, 277]]
theorem step30030 : FM06.SeedNumeric.valid 1831830 30030 61 allowed words30030 = true := by decide +kernel
end Q1831830
namespace Q1806420
def allowed : List Nat := [13, 19, 29, 41, 59, 61, 71, 83, 97, 101, 167, 191]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1806420 415 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 1806420 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 1806420 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 1806420 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 1806420 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[29, 29], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 1806420 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167]]
theorem step4620 : FM06.SeedNumeric.valid 1806420 4620 17 allowed words4620 = true := by decide +kernel
def words78540 : List (List Nat) := [[19, 19, 59, 59], [41, 71, 101, 191]]
theorem step78540 : FM06.SeedNumeric.valid 1806420 78540 23 allowed words78540 = true := by decide +kernel
end Q1806420
namespace Q1808730
def allowed : List Nat := [13, 17, 23, 53, 71, 107, 163, 211, 251, 317, 347]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1808730 415 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1808730 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [17]]
theorem step2 : FM06.SeedNumeric.valid 1808730 2 81 allowed words2 = true := by decide +kernel
def words162 : List (List Nat) := [[163]]
theorem step162 : FM06.SeedNumeric.valid 1808730 162 5 allowed words162 = true := by decide +kernel
def words810 : List (List Nat) := [[23, 317], [71, 251]]
theorem step810 : FM06.SeedNumeric.valid 1808730 810 7 allowed words810 = true := by decide +kernel
def words5670 : List (List Nat) := [[53, 107]]
theorem step5670 : FM06.SeedNumeric.valid 1808730 5670 11 allowed words5670 = true := by decide +kernel
def words62370 : List (List Nat) := [[23, 211, 347]]
theorem step62370 : FM06.SeedNumeric.valid 1808730 62370 29 allowed words62370 = true := by decide +kernel
end Q1808730
namespace Q1809990
def allowed : List Nat := [11, 19, 29, 31, 37, 43, 61, 67, 109, 163, 181, 271, 277]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1809990 415 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1809990 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1809990 2 9 allowed words2 = true := by decide +kernel
def words18 : List (List Nat) := [[19], [37]]
theorem step18 : FM06.SeedNumeric.valid 1809990 18 5 allowed words18 = true := by decide +kernel
def words90 : List (List Nat) := [[181], [271]]
theorem step90 : FM06.SeedNumeric.valid 1809990 90 7 allowed words90 = true := by decide +kernel
def words630 : List (List Nat) := [[31, 61]]
theorem step630 : FM06.SeedNumeric.valid 1809990 630 169 allowed words630 = true := by decide +kernel
def words106470 : List (List Nat) := [[67, 109, 277], [11, 29, 43, 163]]
theorem step106470 : FM06.SeedNumeric.valid 1809990 106470 17 allowed words106470 = true := by decide +kernel
end Q1809990
namespace Q1815450
def allowed : List Nat := [11, 17, 31, 37, 41, 59, 61, 79, 151, 157, 179, 241]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1815450 415 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1815450 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1815450 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[31], [37]]
theorem step6 : FM06.SeedNumeric.valid 1815450 6 25 allowed words6 = true := by decide +kernel
def words150 : List (List Nat) := [[151], [11, 41]]
theorem step150 : FM06.SeedNumeric.valid 1815450 150 49 allowed words150 = true := by decide +kernel
def words7350 : List (List Nat) := [[61, 241]]
theorem step7350 : FM06.SeedNumeric.valid 1815450 7350 13 allowed words7350 = true := by decide +kernel
def words95550 : List (List Nat) := [[41, 59, 79], [17, 157, 179]]
theorem step95550 : FM06.SeedNumeric.valid 1815450 95550 19 allowed words95550 = true := by decide +kernel
end Q1815450
namespace Q1820910
def allowed : List Nat := [11, 19, 31, 37, 41, 43, 61, 67, 127, 137, 211, 313]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1820910 415 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1820910 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1820910 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 1820910 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1820910 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [41, 41], [31, 61]]
theorem step210 : FM06.SeedNumeric.valid 1820910 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127]]
theorem step2730 : FM06.SeedNumeric.valid 1820910 2730 23 allowed words2730 = true := by decide +kernel
def words62790 : List (List Nat) := [[41, 137, 313], [37, 43, 43, 67]]
theorem step62790 : FM06.SeedNumeric.valid 1820910 62790 29 allowed words62790 = true := by decide +kernel
end Q1820910
namespace Q1861860
def allowed : List Nat := [17, 19, 29, 37, 43, 61, 67, 83, 107, 151, 167, 199]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1861860 416 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 1861860 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 1861860 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 1861860 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 1861860 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[29, 29], [19, 199]]
theorem step420 : FM06.SeedNumeric.valid 1861860 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167], [29, 67, 107]]
theorem step4620 : FM06.SeedNumeric.valid 1861860 4620 13 allowed words4620 = true := by decide +kernel
def words60060 : List (List Nat) := [[37, 43, 151]]
theorem step60060 : FM06.SeedNumeric.valid 1861860 60060 31 allowed words60060 = true := by decide +kernel
end Q1861860
end FM06.Lower.C4
