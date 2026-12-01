import LowerSeedArithmetic
namespace FM06.Lower.C4
open Ankeny.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q1845690
def allowed : List Nat := [13, 23, 29, 31, 173, 211, 227, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1845690 416 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1845690 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 1845690 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1845690 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1845690 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 1845690 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 1845690 2310 17 allowed words2310 = true := by decide +kernel
def words39270 : List (List Nat) := [[173, 227]]
theorem step39270 : FM06.SeedNumeric.valid 1845690 39270 47 allowed words39270 = true := by decide +kernel
end Q1845690
namespace Q1843380
def allowed : List Nat := [13, 17, 23, 37, 53, 59, 73, 83, 167, 181, 191]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1843380 416 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[23]]
theorem step1 : FM06.SeedNumeric.valid 1843380 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[13], [17]]
theorem step4 : FM06.SeedNumeric.valid 1843380 4 9 allowed words4 = true := by decide +kernel
def words36 : List (List Nat) := [[37]]
theorem step36 : FM06.SeedNumeric.valid 1843380 36 5 allowed words36 = true := by decide +kernel
def words180 : List (List Nat) := [[181], [17, 53]]
theorem step180 : FM06.SeedNumeric.valid 1843380 180 49 allowed words180 = true := by decide +kernel
def words8820 : List (List Nat) := [[13, 23, 59]]
theorem step8820 : FM06.SeedNumeric.valid 1843380 8820 11 allowed words8820 = true := by decide +kernel
def words97020 : List (List Nat) := [[13, 13, 83, 83], [73, 167, 191]]
theorem step97020 : FM06.SeedNumeric.valid 1843380 97020 19 allowed words97020 = true := by decide +kernel
end Q1843380
namespace Q1859550
def allowed : List Nat := [13, 17, 19, 29, 31, 53, 61, 71, 151, 233, 241, 347, 359, 389]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1859550 416 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1859550 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1859550 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1859550 6 25 allowed words6 = true := by decide +kernel
def words150 : List (List Nat) := [[151], [17, 53]]
theorem step150 : FM06.SeedNumeric.valid 1859550 150 49 allowed words150 = true := by decide +kernel
def words7350 : List (List Nat) := [[61, 241], [359, 389]]
theorem step7350 : FM06.SeedNumeric.valid 1859550 7350 11 allowed words7350 = true := by decide +kernel
def words80850 : List (List Nat) := [[233, 347], [19, 29, 31, 71]]
theorem step80850 : FM06.SeedNumeric.valid 1859550 80850 23 allowed words80850 = true := by decide +kernel
end Q1859550
namespace Q1856400
def allowed : List Nat := [11, 19, 23, 29, 31, 43, 53, 67, 97, 113, 149, 211, 271, 317, 337, 379]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1856400 416 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [23]]
theorem step1 : FM06.SeedNumeric.valid 1856400 1 16 allowed words1 = true := by decide +kernel
def words16 : List (List Nat) := [[113]]
theorem step16 : FM06.SeedNumeric.valid 1856400 16 3 allowed words16 = true := by decide +kernel
def words48 : List (List Nat) := [[97]]
theorem step48 : FM06.SeedNumeric.valid 1856400 48 25 allowed words48 = true := by decide +kernel
def words1200 : List (List Nat) := [[19, 379]]
theorem step1200 : FM06.SeedNumeric.valid 1856400 1200 7 allowed words1200 = true := by decide +kernel
def words8400 : List (List Nat) := [[31, 271], [53, 317]]
theorem step8400 : FM06.SeedNumeric.valid 1856400 8400 13 allowed words8400 = true := by decide +kernel
def words109200 : List (List Nat) := [[43, 211, 337], [29, 43, 67, 149]]
theorem step109200 : FM06.SeedNumeric.valid 1856400 109200 17 allowed words109200 = true := by decide +kernel
end Q1856400
namespace Q1867320
def allowed : List Nat := [11, 17, 23, 37, 41, 47, 59, 71, 83, 89, 103, 199, 283, 307, 367, 397]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1867320 416 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [23]]
theorem step1 : FM06.SeedNumeric.valid 1867320 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17], [41]]
theorem step8 : FM06.SeedNumeric.valid 1867320 8 27 allowed words8 = true := by decide +kernel
def words216 : List (List Nat) := [[11, 59], [17, 89]]
theorem step216 : FM06.SeedNumeric.valid 1867320 216 5 allowed words216 = true := by decide +kernel
def words1080 : List (List Nat) := [[23, 47]]
theorem step1080 : FM06.SeedNumeric.valid 1867320 1080 7 allowed words1080 = true := by decide +kernel
def words7560 : List (List Nat) := [[103, 367], [11, 17, 283]]
theorem step7560 : FM06.SeedNumeric.valid 1867320 7560 13 allowed words7560 = true := by decide +kernel
def words98280 : List (List Nat) := [[37, 199, 307], [11, 47, 71, 83], [11, 37, 59, 397]]
theorem step98280 : FM06.SeedNumeric.valid 1867320 98280 19 allowed words98280 = true := by decide +kernel
end Q1867320
namespace Q1891890
def allowed : List Nat := [17, 23, 31, 73, 101, 109, 131, 163, 167, 191, 227, 239, 271, 397]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1891890 417 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1891890 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17], [23]]
theorem step2 : FM06.SeedNumeric.valid 1891890 2 27 allowed words2 = true := by decide +kernel
def words54 : List (List Nat) := [[109], [163]]
theorem step54 : FM06.SeedNumeric.valid 1891890 54 5 allowed words54 = true := by decide +kernel
def words270 : List (List Nat) := [[271]]
theorem step270 : FM06.SeedNumeric.valid 1891890 270 49 allowed words270 = true := by decide +kernel
def words13230 : List (List Nat) := [[101, 131], [23, 31, 167]]
theorem step13230 : FM06.SeedNumeric.valid 1891890 13230 11 allowed words13230 = true := by decide +kernel
def words145530 : List (List Nat) := [[73, 167, 191], [227, 239, 397]]
theorem step145530 : FM06.SeedNumeric.valid 1891890 145530 13 allowed words145530 = true := by decide +kernel
end Q1891890
namespace Q1884960
def allowed : List Nat := [13, 19, 37, 43, 67, 71, 97, 109, 157, 257, 269, 313, 353, 379, 397]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1884960 417 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 1884960 1 32 allowed words1 = true := by decide +kernel
def words32 : List (List Nat) := [[97], [257]]
theorem step32 : FM06.SeedNumeric.valid 1884960 32 9 allowed words32 = true := by decide +kernel
def words288 : List (List Nat) := [[37, 109]]
theorem step288 : FM06.SeedNumeric.valid 1884960 288 5 allowed words288 = true := by decide +kernel
def words1440 : List (List Nat) := [[43, 67], [19, 379]]
theorem step1440 : FM06.SeedNumeric.valid 1884960 1440 7 allowed words1440 = true := by decide +kernel
def words10080 : List (List Nat) := [[257, 353], [19, 71, 269]]
theorem step10080 : FM06.SeedNumeric.valid 1884960 10080 11 allowed words10080 = true := by decide +kernel
def words110880 : List (List Nat) := [[13, 109, 313], [13, 13, 157, 397]]
theorem step110880 : FM06.SeedNumeric.valid 1884960 110880 17 allowed words110880 = true := by decide +kernel
end Q1884960
namespace Q1887270
def allowed : List Nat := [13, 17, 29, 31, 37, 53, 131, 167, 211, 239, 281]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1887270 417 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1887270 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1887270 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1887270 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1887270 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 1887270 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 1887270 2310 19 allowed words2310 = true := by decide +kernel
def words43890 : List (List Nat) := [[31, 131, 281], [13, 37, 53, 167]]
theorem step43890 : FM06.SeedNumeric.valid 1887270 43890 43 allowed words43890 = true := by decide +kernel
end Q1887270
namespace Q1875720
def allowed : List Nat := [13, 17, 19, 23, 31, 47, 59, 73, 167, 191, 241, 347, 349, 389]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1875720 417 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 1875720 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17]]
theorem step8 : FM06.SeedNumeric.valid 1875720 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 1875720 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[241]]
theorem step120 : FM06.SeedNumeric.valid 1875720 120 49 allowed words120 = true := by decide +kernel
def words5880 : List (List Nat) := [[13, 23, 59]]
theorem step5880 : FM06.SeedNumeric.valid 1875720 5880 11 allowed words5880 = true := by decide +kernel
def words64680 : List (List Nat) := [[31, 59, 389], [73, 167, 191], [47, 347, 349]]
theorem step64680 : FM06.SeedNumeric.valid 1875720 64680 29 allowed words64680 = true := by decide +kernel
end Q1875720
namespace Q1883700
def allowed : List Nat := [11, 17, 29, 37, 53, 79, 97, 149]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1883700 417 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 1883700 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17], [29]]
theorem step4 : FM06.SeedNumeric.valid 1883700 4 9 allowed words4 = true := by decide +kernel
def words36 : List (List Nat) := [[37]]
theorem step36 : FM06.SeedNumeric.valid 1883700 36 25 allowed words36 = true := by decide +kernel
def words900 : List (List Nat) := [[17, 53]]
theorem step900 : FM06.SeedNumeric.valid 1883700 900 7 allowed words900 = true := by decide +kernel
def words6300 : List (List Nat) := [[11, 29, 79]]
theorem step6300 : FM06.SeedNumeric.valid 1883700 6300 13 allowed words6300 = true := by decide +kernel
def words81900 : List (List Nat) := [[17, 97, 149]]
theorem step81900 : FM06.SeedNumeric.valid 1883700 81900 23 allowed words81900 = true := by decide +kernel
end Q1883700
namespace Q1874730
def allowed : List Nat := [7, 17, 31, 61, 131, 181, 193, 211, 281, 331]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1874730 417 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1874730 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1874730 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[7]]
theorem step6 : FM06.SeedNumeric.valid 1874730 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 1874730 30 11 allowed words30 = true := by decide +kernel
def words330 : List (List Nat) := [[331]]
theorem step330 : FM06.SeedNumeric.valid 1874730 330 13 allowed words330 = true := by decide +kernel
def words4290 : List (List Nat) := [[61, 211], [131, 131]]
theorem step4290 : FM06.SeedNumeric.valid 1874730 4290 19 allowed words4290 = true := by decide +kernel
def words81510 : List (List Nat) := [[7, 181, 193], [31, 131, 281]]
theorem step81510 : FM06.SeedNumeric.valid 1874730 81510 23 allowed words81510 = true := by decide +kernel
end Q1874730
namespace Q1921920
def allowed : List Nat := [17, 19, 23, 29, 53, 59, 67, 89, 97, 113, 137, 257]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1921920 418 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[17], [19], [23]]
theorem step1 : FM06.SeedNumeric.valid 1921920 1 128 allowed words1 = true := by decide +kernel
def words128 : List (List Nat) := [[257]]
theorem step128 : FM06.SeedNumeric.valid 1921920 128 3 allowed words128 = true := by decide +kernel
def words384 : List (List Nat) := [[29, 53]]
theorem step384 : FM06.SeedNumeric.valid 1921920 384 5 allowed words384 = true := by decide +kernel
def words1920 : List (List Nat) := [[17, 113]]
theorem step1920 : FM06.SeedNumeric.valid 1921920 1920 7 allowed words1920 = true := by decide +kernel
def words13440 : List (List Nat) := [[17, 59, 67]]
theorem step13440 : FM06.SeedNumeric.valid 1921920 13440 11 allowed words13440 = true := by decide +kernel
def words147840 : List (List Nat) := [[89, 97, 137]]
theorem step147840 : FM06.SeedNumeric.valid 1921920 147840 13 allowed words147840 = true := by decide +kernel
end Q1921920
namespace Q1924230
def allowed : List Nat := [13, 23, 31, 41, 43, 47, 53, 61, 73, 97, 149, 163, 251]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1924230 418 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1924230 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 1924230 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1924230 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31], [61]]
theorem step30 : FM06.SeedNumeric.valid 1924230 30 343 allowed words30 = true := by decide +kernel
def words10290 : List (List Nat) := [[41, 251]]
theorem step10290 : FM06.SeedNumeric.valid 1924230 10290 11 allowed words10290 = true := by decide +kernel
def words113190 : List (List Nat) := [[43, 53, 149], [47, 47, 73, 73], [23, 47, 97, 163]]
theorem step113190 : FM06.SeedNumeric.valid 1924230 113190 17 allowed words113190 = true := by decide +kernel
end Q1924230
namespace Q1931160
def allowed : List Nat := [13, 17, 23, 29, 31, 59, 71, 73, 79, 97, 241, 271, 389]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1931160 418 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [23]]
theorem step1 : FM06.SeedNumeric.valid 1931160 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17]]
theorem step8 : FM06.SeedNumeric.valid 1931160 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 1931160 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[241]]
theorem step120 : FM06.SeedNumeric.valid 1931160 120 7 allowed words120 = true := by decide +kernel
def words840 : List (List Nat) := [[29, 29], [31, 271]]
theorem step840 : FM06.SeedNumeric.valid 1931160 840 121 allowed words840 = true := by decide +kernel
def words101640 : List (List Nat) := [[31, 59, 389], [17, 71, 79, 97]]
theorem step101640 : FM06.SeedNumeric.valid 1931160 101640 19 allowed words101640 = true := by decide +kernel
end Q1931160
namespace Q1912680
def allowed : List Nat := [13, 17, 19, 29, 41, 71, 73, 83, 89, 103, 149, 167, 191, 223, 269, 367]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1912680 418 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 1912680 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17], [41]]
theorem step8 : FM06.SeedNumeric.valid 1912680 8 27 allowed words8 = true := by decide +kernel
def words216 : List (List Nat) := [[17, 89]]
theorem step216 : FM06.SeedNumeric.valid 1912680 216 5 allowed words216 = true := by decide +kernel
def words1080 : List (List Nat) := [[29, 149], [13, 19, 223]]
theorem step1080 : FM06.SeedNumeric.valid 1912680 1080 7 allowed words1080 = true := by decide +kernel
def words7560 : List (List Nat) := [[103, 367], [19, 71, 269]]
theorem step7560 : FM06.SeedNumeric.valid 1912680 7560 11 allowed words7560 = true := by decide +kernel
def words83160 : List (List Nat) := [[13, 13, 83, 83], [73, 167, 191]]
theorem step83160 : FM06.SeedNumeric.valid 1912680 83160 23 allowed words83160 = true := by decide +kernel
end Q1912680
namespace Q1902810
def allowed : List Nat := [11, 19, 31, 37, 43, 47, 53, 61, 67, 71, 127, 157, 163, 211, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1902810 418 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1902810 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1902810 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 1902810 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1902810 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [31, 61]]
theorem step210 : FM06.SeedNumeric.valid 1902810 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem step2730 : FM06.SeedNumeric.valid 1902810 2730 17 allowed words2730 = true := by decide +kernel
def words46410 : List (List Nat) := [[37, 53, 71], [47, 157, 239]]
theorem step46410 : FM06.SeedNumeric.valid 1902810 46410 41 allowed words46410 = true := by decide +kernel
end Q1902810
namespace Q1919190
def allowed : List Nat := [11, 29, 31, 41, 43, 61, 67, 127, 131, 163, 211, 281, 349]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1919190 418 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1919190 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1919190 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[43]]
theorem step6 : FM06.SeedNumeric.valid 1919190 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1919190 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [41, 41], [31, 61]]
theorem step210 : FM06.SeedNumeric.valid 1919190 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem step2730 : FM06.SeedNumeric.valid 1919190 2730 19 allowed words2730 = true := by decide +kernel
def words51870 : List (List Nat) := [[29, 41, 349], [31, 131, 281]]
theorem step51870 : FM06.SeedNumeric.valid 1919190 51870 37 allowed words51870 = true := by decide +kernel
end Q1919190
namespace Q1951950
def allowed : List Nat := [17, 19, 23, 31, 37, 53, 137, 151, 233, 263, 271, 347]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1951950 419 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1951950 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1951950 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 1951950 6 25 allowed words6 = true := by decide +kernel
def words150 : List (List Nat) := [[151], [17, 53]]
theorem step150 : FM06.SeedNumeric.valid 1951950 150 7 allowed words150 = true := by decide +kernel
def words1050 : List (List Nat) := [[23, 137], [31, 271]]
theorem step1050 : FM06.SeedNumeric.valid 1951950 1050 11 allowed words1050 = true := by decide +kernel
def words11550 : List (List Nat) := [[233, 347], [17, 31, 263]]
theorem step11550 : FM06.SeedNumeric.valid 1951950 11550 169 allowed words11550 = true := by decide +kernel
end Q1951950
namespace Q1963500
def allowed : List Nat := [13, 19, 23, 29, 41, 53, 79, 83, 109, 197, 251, 379, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1963500 419 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 1963500 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 1963500 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 1963500 12 125 allowed words12 = true := by decide +kernel
def words1500 : List (List Nat) := [[19, 79]]
theorem step1500 : FM06.SeedNumeric.valid 1963500 1500 7 allowed words1500 = true := by decide +kernel
def words10500 : List (List Nat) := [[251, 251], [13, 41, 197]]
theorem step10500 : FM06.SeedNumeric.valid 1963500 10500 11 allowed words10500 = true := by decide +kernel
def words115500 : List (List Nat) := [[23, 53, 379], [83, 109, 383]]
theorem step115500 : FM06.SeedNumeric.valid 1963500 115500 17 allowed words115500 = true := by decide +kernel
end Q1963500
namespace Q1965810
def allowed : List Nat := [13, 17, 29, 31, 41, 47, 61, 67, 83, 167, 193, 211, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1965810 419 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1965810 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1965810 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1965810 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1965810 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 1965810 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem step2310 : FM06.SeedNumeric.valid 1965810 2310 23 allowed words2310 = true := by decide +kernel
def words53130 : List (List Nat) := [[13, 61, 67], [41, 47, 193]]
theorem step53130 : FM06.SeedNumeric.valid 1965810 53130 37 allowed words53130 = true := by decide +kernel
end Q1965810
namespace Q1949220
def allowed : List Nat := [11, 19, 29, 37, 53, 67, 97, 101, 181, 239, 373]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1949220 419 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 1949220 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 1949220 4 9 allowed words4 = true := by decide +kernel
def words36 : List (List Nat) := [[37]]
theorem step36 : FM06.SeedNumeric.valid 1949220 36 5 allowed words36 = true := by decide +kernel
def words180 : List (List Nat) := [[181], [19, 19]]
theorem step180 : FM06.SeedNumeric.valid 1949220 180 49 allowed words180 = true := by decide +kernel
def words8820 : List (List Nat) := [[19, 67, 97]]
theorem step8820 : FM06.SeedNumeric.valid 1949220 8820 13 allowed words8820 = true := by decide +kernel
def words114660 : List (List Nat) := [[19, 101, 239], [29, 53, 373]]
theorem step114660 : FM06.SeedNumeric.valid 1949220 114660 17 allowed words114660 = true := by decide +kernel
end Q1949220
namespace Q1946490
def allowed : List Nat := [11, 19, 37, 41, 43, 61, 67, 127, 137, 191, 211, 313]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1946490 419 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1946490 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1946490 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 1946490 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[61]]
theorem step30 : FM06.SeedNumeric.valid 1946490 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [41, 41], [11, 191]]
theorem step210 : FM06.SeedNumeric.valid 1946490 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127]]
theorem step2730 : FM06.SeedNumeric.valid 1946490 2730 23 allowed words2730 = true := by decide +kernel
def words62790 : List (List Nat) := [[41, 137, 313], [37, 43, 43, 67]]
theorem step62790 : FM06.SeedNumeric.valid 1946490 62790 31 allowed words62790 = true := by decide +kernel
end Q1946490
namespace Q1967070
def allowed : List Nat := [11, 13, 23, 31, 37, 53, 71, 109, 127, 149, 193, 211, 233, 379]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1967070 419 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1967070 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1967070 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1967070 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1967070 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 1967070 210 17 allowed words210 = true := by decide +kernel
def words3570 : List (List Nat) := [[37, 193], [11, 23, 127]]
theorem step3570 : FM06.SeedNumeric.valid 1967070 3570 19 allowed words3570 = true := by decide +kernel
def words67830 : List (List Nat) := [[71, 109, 149], [53, 233, 379]]
theorem step67830 : FM06.SeedNumeric.valid 1967070 67830 29 allowed words67830 = true := by decide +kernel
end Q1967070
namespace Q1939938
def allowed : List Nat := [5, 31, 37, 41, 43, 71, 127, 179, 199, 293, 383, 397]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1939938 419 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1939938 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[5]]
theorem step2 : FM06.SeedNumeric.valid 1939938 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[5, 5], [31]]
theorem step6 : FM06.SeedNumeric.valid 1939938 6 7 allowed words6 = true := by decide +kernel
def words42 : List (List Nat) := [[43], [127]]
theorem step42 : FM06.SeedNumeric.valid 1939938 42 11 allowed words42 = true := by decide +kernel
def words462 : List (List Nat) := [[5, 5, 37]]
theorem step462 : FM06.SeedNumeric.valid 1939938 462 13 allowed words462 = true := by decide +kernel
def words6006 : List (List Nat) := [[41, 293]]
theorem step6006 : FM06.SeedNumeric.valid 1939938 6006 17 allowed words6006 = true := by decide +kernel
def words102102 : List (List Nat) := [[71, 199, 383], [5, 5, 5, 179, 397]]
theorem step102102 : FM06.SeedNumeric.valid 1939938 102102 19 allowed words102102 = true := by decide +kernel
end Q1939938
namespace Q1981980
def allowed : List Nat := [17, 19, 29, 37, 43, 107, 157, 181, 191, 199, 271, 373]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1981980 420 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 1981980 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17], [29]]
theorem step4 : FM06.SeedNumeric.valid 1981980 4 9 allowed words4 = true := by decide +kernel
def words36 : List (List Nat) := [[37]]
theorem step36 : FM06.SeedNumeric.valid 1981980 36 5 allowed words36 = true := by decide +kernel
def words180 : List (List Nat) := [[181], [19, 19]]
theorem step180 : FM06.SeedNumeric.valid 1981980 180 7 allowed words180 = true := by decide +kernel
def words1260 : List (List Nat) := [[19, 199]]
theorem step1260 : FM06.SeedNumeric.valid 1981980 1260 121 allowed words1260 = true := by decide +kernel
def words152460 : List (List Nat) := [[43, 157, 271], [107, 191, 373]]
theorem step152460 : FM06.SeedNumeric.valid 1981980 152460 13 allowed words152460 = true := by decide +kernel
end Q1981980
namespace Q1975050
def allowed : List Nat := [13, 17, 23, 29, 37, 43, 47, 67, 73, 103, 107, 109, 157, 163, 271, 367]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1975050 420 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1975050 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[13], [17]]
theorem step2 : FM06.SeedNumeric.valid 1975050 2 27 allowed words2 = true := by decide +kernel
def words54 : List (List Nat) := [[109], [163]]
theorem step54 : FM06.SeedNumeric.valid 1975050 54 25 allowed words54 = true := by decide +kernel
def words1350 : List (List Nat) := [[37, 73], [43, 157]]
theorem step1350 : FM06.SeedNumeric.valid 1975050 1350 7 allowed words1350 = true := by decide +kernel
def words9450 : List (List Nat) := [[103, 367], [23, 47, 271]]
theorem step9450 : FM06.SeedNumeric.valid 1975050 9450 11 allowed words9450 = true := by decide +kernel
def words103950 : List (List Nat) := [[29, 67, 107]]
theorem step103950 : FM06.SeedNumeric.valid 1975050 103950 19 allowed words103950 = true := by decide +kernel
end Q1975050
namespace Q1995630
def allowed : List Nat := [11, 19, 23, 31, 37, 41, 53, 61, 67, 71, 163, 211, 359]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1995630 420 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1995630 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1995630 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 1995630 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1995630 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [41, 41], [31, 61]]
theorem step210 : FM06.SeedNumeric.valid 1995630 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[67, 163]]
theorem step2730 : FM06.SeedNumeric.valid 1995630 2730 17 allowed words2730 = true := by decide +kernel
def words46410 : List (List Nat) := [[37, 53, 71], [23, 163, 359]]
theorem step46410 : FM06.SeedNumeric.valid 1995630 46410 43 allowed words46410 = true := by decide +kernel
end Q1995630
namespace Q1971060
def allowed : List Nat := [11, 17, 29, 37, 41, 43, 61, 67, 127, 163, 191]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1971060 420 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 1971060 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 1971060 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 1971060 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 1971060 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[29, 29], [41, 41], [11, 191]]
theorem step420 : FM06.SeedNumeric.valid 1971060 420 13 allowed words420 = true := by decide +kernel
def words5460 : List (List Nat) := [[43, 127], [67, 163]]
theorem step5460 : FM06.SeedNumeric.valid 1971060 5460 361 allowed words5460 = true := by decide +kernel
end Q1971060
end FM06.Lower.C4
