import LowerSeedArithmetic
namespace FM06.Lower.C4
open Ankeny.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q1561560
def allowed : List Nat := [17, 19, 23, 29, 31, 53, 73, 241, 263, 271, 379]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1561560 406 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19], [23]]
theorem step1 : FM06.SeedNumeric.valid 1561560 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17]]
theorem step8 : FM06.SeedNumeric.valid 1561560 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 1561560 24 5 allowed words24 = true := by decide +kernel
def words120 : List (List Nat) := [[241]]
theorem step120 : FM06.SeedNumeric.valid 1561560 120 7 allowed words120 = true := by decide +kernel
def words840 : List (List Nat) := [[29, 29], [31, 271]]
theorem step840 : FM06.SeedNumeric.valid 1561560 840 11 allowed words840 = true := by decide +kernel
def words9240 : List (List Nat) := [[17, 31, 263], [23, 53, 379]]
theorem step9240 : FM06.SeedNumeric.valid 1561560 9240 169 allowed words9240 = true := by decide +kernel
end Q1561560
namespace Q1556100
def allowed : List Nat := [11, 17, 29, 37, 53, 79, 97, 149, 373]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1556100 406 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 1556100 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17], [29]]
theorem step4 : FM06.SeedNumeric.valid 1556100 4 9 allowed words4 = true := by decide +kernel
def words36 : List (List Nat) := [[37]]
theorem step36 : FM06.SeedNumeric.valid 1556100 36 25 allowed words36 = true := by decide +kernel
def words900 : List (List Nat) := [[17, 53]]
theorem step900 : FM06.SeedNumeric.valid 1556100 900 7 allowed words900 = true := by decide +kernel
def words6300 : List (List Nat) := [[11, 29, 79]]
theorem step6300 : FM06.SeedNumeric.valid 1556100 6300 13 allowed words6300 = true := by decide +kernel
def words81900 : List (List Nat) := [[17, 97, 149], [29, 53, 373]]
theorem step81900 : FM06.SeedNumeric.valid 1556100 81900 19 allowed words81900 = true := by decide +kernel
end Q1556100
namespace Q1560090
def allowed : List Nat := [11, 13, 31, 37, 47, 71, 109, 149, 157, 179, 193, 211, 239, 359]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1560090 406 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1560090 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1560090 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1560090 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1560090 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 1560090 210 17 allowed words210 = true := by decide +kernel
def words3570 : List (List Nat) := [[37, 193], [179, 359]]
theorem step3570 : FM06.SeedNumeric.valid 1560090 3570 19 allowed words3570 = true := by decide +kernel
def words67830 : List (List Nat) := [[71, 109, 149], [47, 157, 239]]
theorem step67830 : FM06.SeedNumeric.valid 1560090 67830 23 allowed words67830 = true := by decide +kernel
end Q1560090
namespace Q1591590
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 151, 211, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1591590 407 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1591590 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1591590 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 1591590 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1591590 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 1591590 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 1591590 2310 13 allowed words2310 = true := by decide +kernel
def words30030 : List (List Nat) := [[37, 43, 151]]
theorem step30030 : FM06.SeedNumeric.valid 1591590 30030 53 allowed words30030 = true := by decide +kernel
end Q1591590
namespace Q1570800
def allowed : List Nat := [13, 19, 23, 31, 53, 79, 97, 107, 113, 271, 277, 317, 379]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1570800 407 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 1570800 1 16 allowed words1 = true := by decide +kernel
def words16 : List (List Nat) := [[113]]
theorem step16 : FM06.SeedNumeric.valid 1570800 16 3 allowed words16 = true := by decide +kernel
def words48 : List (List Nat) := [[97]]
theorem step48 : FM06.SeedNumeric.valid 1570800 48 25 allowed words48 = true := by decide +kernel
def words1200 : List (List Nat) := [[13, 277]]
theorem step1200 : FM06.SeedNumeric.valid 1570800 1200 7 allowed words1200 = true := by decide +kernel
def words8400 : List (List Nat) := [[31, 271]]
theorem step8400 : FM06.SeedNumeric.valid 1570800 8400 11 allowed words8400 = true := by decide +kernel
def words92400 : List (List Nat) := [[23, 53, 379], [79, 107, 317]]
theorem step92400 : FM06.SeedNumeric.valid 1570800 92400 17 allowed words92400 = true := by decide +kernel
end Q1570800
namespace Q1580040
def allowed : List Nat := [13, 17, 23, 31, 41, 43, 47, 73, 83, 89, 103, 167, 191, 367, 397]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1580040 407 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [23]]
theorem step1 : FM06.SeedNumeric.valid 1580040 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17], [41]]
theorem step8 : FM06.SeedNumeric.valid 1580040 8 27 allowed words8 = true := by decide +kernel
def words216 : List (List Nat) := [[17, 89]]
theorem step216 : FM06.SeedNumeric.valid 1580040 216 5 allowed words216 = true := by decide +kernel
def words1080 : List (List Nat) := [[23, 47]]
theorem step1080 : FM06.SeedNumeric.valid 1580040 1080 7 allowed words1080 = true := by decide +kernel
def words7560 : List (List Nat) := [[103, 367], [31, 43, 397]]
theorem step7560 : FM06.SeedNumeric.valid 1580040 7560 11 allowed words7560 = true := by decide +kernel
def words83160 : List (List Nat) := [[13, 13, 83, 83], [73, 167, 191]]
theorem step83160 : FM06.SeedNumeric.valid 1580040 83160 19 allowed words83160 = true := by decide +kernel
end Q1580040
namespace Q1593900
def allowed : List Nat := [13, 17, 19, 31, 37, 53, 83, 109, 263, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1593900 407 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 1593900 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[13], [17]]
theorem step4 : FM06.SeedNumeric.valid 1593900 4 9 allowed words4 = true := by decide +kernel
def words36 : List (List Nat) := [[37]]
theorem step36 : FM06.SeedNumeric.valid 1593900 36 25 allowed words36 = true := by decide +kernel
def words900 : List (List Nat) := [[17, 53]]
theorem step900 : FM06.SeedNumeric.valid 1593900 900 7 allowed words900 = true := by decide +kernel
def words6300 : List (List Nat) := [[17, 17, 109]]
theorem step6300 : FM06.SeedNumeric.valid 1593900 6300 11 allowed words6300 = true := by decide +kernel
def words69300 : List (List Nat) := [[17, 31, 263], [83, 109, 383]]
theorem step69300 : FM06.SeedNumeric.valid 1593900 69300 23 allowed words69300 = true := by decide +kernel
end Q1593900
namespace Q1575420
def allowed : List Nat := [13, 17, 19, 29, 43, 59, 61, 97, 157, 227, 271, 277]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1575420 407 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 1575420 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 1575420 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 1575420 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 1575420 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[29, 29], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 1575420 420 121 allowed words420 = true := by decide +kernel
def words50820 : List (List Nat) := [[43, 157, 271], [59, 227, 277]]
theorem step50820 : FM06.SeedNumeric.valid 1575420 50820 31 allowed words50820 = true := by decide +kernel
end Q1575420
namespace Q1589280
def allowed : List Nat := [13, 17, 19, 37, 53, 59, 67, 97, 109, 257, 313, 317]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1589280 407 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 1589280 1 32 allowed words1 = true := by decide +kernel
def words32 : List (List Nat) := [[257]]
theorem step32 : FM06.SeedNumeric.valid 1589280 32 3 allowed words32 = true := by decide +kernel
def words96 : List (List Nat) := [[97]]
theorem step96 : FM06.SeedNumeric.valid 1589280 96 5 allowed words96 = true := by decide +kernel
def words480 : List (List Nat) := [[13, 37]]
theorem step480 : FM06.SeedNumeric.valid 1589280 480 7 allowed words480 = true := by decide +kernel
def words3360 : List (List Nat) := [[53, 317], [17, 59, 67]]
theorem step3360 : FM06.SeedNumeric.valid 1589280 3360 11 allowed words3360 = true := by decide +kernel
def words36960 : List (List Nat) := [[13, 109, 313]]
theorem step36960 : FM06.SeedNumeric.valid 1589280 36960 43 allowed words36960 = true := by decide +kernel
end Q1589280
namespace Q1577940
def allowed : List Nat := [11, 29, 37, 41, 43, 61, 67, 127, 163, 191]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1577940 407 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 1577940 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[29]]
theorem step4 : FM06.SeedNumeric.valid 1577940 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 1577940 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 1577940 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[29, 29], [41, 41], [11, 191]]
theorem step420 : FM06.SeedNumeric.valid 1577940 420 13 allowed words420 = true := by decide +kernel
def words5460 : List (List Nat) := [[43, 127], [67, 163]]
theorem step5460 : FM06.SeedNumeric.valid 1577940 5460 289 allowed words5460 = true := by decide +kernel
end Q1577940
namespace Q1569750
def allowed : List Nat := [11, 17, 19, 29, 37, 59, 79, 89, 109, 157, 179, 389]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1569750 407 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1569750 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1569750 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 1569750 6 125 allowed words6 = true := by decide +kernel
def words750 : List (List Nat) := [[19, 79]]
theorem step750 : FM06.SeedNumeric.valid 1569750 750 7 allowed words750 = true := by decide +kernel
def words5250 : List (List Nat) := [[59, 89], [17, 17, 109]]
theorem step5250 : FM06.SeedNumeric.valid 1569750 5250 13 allowed words5250 = true := by decide +kernel
def words68250 : List (List Nat) := [[17, 157, 179], [11, 11, 29, 389]]
theorem step68250 : FM06.SeedNumeric.valid 1569750 68250 23 allowed words68250 = true := by decide +kernel
end Q1569750
namespace Q1583400
def allowed : List Nat := [11, 17, 19, 23, 31, 37, 53, 73, 79, 113, 131, 263, 271, 317, 353, 379, 383]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1583400 407 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [23]]
theorem step1 : FM06.SeedNumeric.valid 1583400 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[17]]
theorem step8 : FM06.SeedNumeric.valid 1583400 8 3 allowed words8 = true := by decide +kernel
def words24 : List (List Nat) := [[73]]
theorem step24 : FM06.SeedNumeric.valid 1583400 24 25 allowed words24 = true := by decide +kernel
def words600 : List (List Nat) := [[17, 353], [19, 379]]
theorem step600 : FM06.SeedNumeric.valid 1583400 600 7 allowed words600 = true := by decide +kernel
def words4200 : List (List Nat) := [[31, 271], [53, 317]]
theorem step4200 : FM06.SeedNumeric.valid 1583400 4200 13 allowed words4200 = true := by decide +kernel
def words54600 : List (List Nat) := [[37, 131, 383], [79, 113, 263]]
theorem step54600 : FM06.SeedNumeric.valid 1583400 54600 29 allowed words54600 = true := by decide +kernel
end Q1583400
namespace Q1621620
def allowed : List Nat := [17, 19, 29, 31, 53, 71, 83, 109, 173, 229, 233, 251, 257, 307, 353]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1621620 408 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 1621620 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17], [29]]
theorem step4 : FM06.SeedNumeric.valid 1621620 4 81 allowed words4 = true := by decide +kernel
def words324 : List (List Nat) := [[19, 307]]
theorem step324 : FM06.SeedNumeric.valid 1621620 324 5 allowed words324 = true := by decide +kernel
def words1620 : List (List Nat) := [[71, 251], [17, 31, 83]]
theorem step1620 : FM06.SeedNumeric.valid 1621620 1620 7 allowed words1620 = true := by decide +kernel
def words11340 : List (List Nat) := [[257, 353], [53, 53, 109]]
theorem step11340 : FM06.SeedNumeric.valid 1621620 11340 11 allowed words11340 = true := by decide +kernel
def words124740 : List (List Nat) := [[173, 229, 233]]
theorem step124740 : FM06.SeedNumeric.valid 1621620 124740 13 allowed words124740 = true := by decide +kernel
end Q1621620
namespace Q1610070
def allowed : List Nat := [13, 23, 29, 31, 173, 211, 227, 239]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1610070 408 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1610070 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[23]]
theorem step2 : FM06.SeedNumeric.valid 1610070 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1610070 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1610070 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 1610070 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 1610070 2310 17 allowed words2310 = true := by decide +kernel
def words39270 : List (List Nat) := [[173, 227]]
theorem step39270 : FM06.SeedNumeric.valid 1610070 39270 41 allowed words39270 = true := by decide +kernel
end Q1610070
namespace Q1623930
def allowed : List Nat := [13, 17, 29, 31, 43, 59, 131, 173, 211, 239, 281]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1623930 408 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1623930 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1623930 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1623930 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[31]]
theorem step30 : FM06.SeedNumeric.valid 1623930 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 1623930 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239]]
theorem step2310 : FM06.SeedNumeric.valid 1623930 2310 19 allowed words2310 = true := by decide +kernel
def words43890 : List (List Nat) := [[43, 59, 173], [31, 131, 281]]
theorem step43890 : FM06.SeedNumeric.valid 1623930 43890 37 allowed words43890 = true := by decide +kernel
end Q1623930
namespace Q1607760
def allowed : List Nat := [13, 17, 19, 37, 43, 67, 71, 97, 109, 131, 157, 271, 277, 313]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1607760 408 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[13], [19]]
theorem step1 : FM06.SeedNumeric.valid 1607760 1 16 allowed words1 = true := by decide +kernel
def words16 : List (List Nat) := [[17], [97]]
theorem step16 : FM06.SeedNumeric.valid 1607760 16 9 allowed words16 = true := by decide +kernel
def words144 : List (List Nat) := [[17, 17], [37, 109]]
theorem step144 : FM06.SeedNumeric.valid 1607760 144 5 allowed words144 = true := by decide +kernel
def words720 : List (List Nat) := [[43, 67], [13, 277]]
theorem step720 : FM06.SeedNumeric.valid 1607760 720 7 allowed words720 = true := by decide +kernel
def words5040 : List (List Nat) := [[71, 71], [17, 43, 131]]
theorem step5040 : FM06.SeedNumeric.valid 1607760 5040 11 allowed words5040 = true := by decide +kernel
def words55440 : List (List Nat) := [[13, 109, 313], [43, 157, 271]]
theorem step55440 : FM06.SeedNumeric.valid 1607760 55440 29 allowed words55440 = true := by decide +kernel
end Q1607760
namespace Q1624350
def allowed : List Nat := [11, 19, 37, 41, 47, 61, 107, 151, 241]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1624350 408 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1624350 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1624350 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 1624350 6 25 allowed words6 = true := by decide +kernel
def words150 : List (List Nat) := [[151], [11, 41]]
theorem step150 : FM06.SeedNumeric.valid 1624350 150 49 allowed words150 = true := by decide +kernel
def words7350 : List (List Nat) := [[61, 241]]
theorem step7350 : FM06.SeedNumeric.valid 1624350 7350 13 allowed words7350 = true := by decide +kernel
def words95550 : List (List Nat) := [[19, 47, 107]]
theorem step95550 : FM06.SeedNumeric.valid 1624350 95550 17 allowed words95550 = true := by decide +kernel
end Q1624350
namespace Q1607970
def allowed : List Nat := [11, 29, 37, 41, 43, 47, 61, 67, 127, 157, 163, 191, 211, 239, 349]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1607970 408 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1607970 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[11]]
theorem step2 : FM06.SeedNumeric.valid 1607970 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[37]]
theorem step6 : FM06.SeedNumeric.valid 1607970 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[61]]
theorem step30 : FM06.SeedNumeric.valid 1607970 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211], [41, 41], [11, 191]]
theorem step210 : FM06.SeedNumeric.valid 1607970 210 13 allowed words210 = true := by decide +kernel
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem step2730 : FM06.SeedNumeric.valid 1607970 2730 19 allowed words2730 = true := by decide +kernel
def words51870 : List (List Nat) := [[29, 41, 349], [47, 157, 239]]
theorem step51870 : FM06.SeedNumeric.valid 1607970 51870 31 allowed words51870 = true := by decide +kernel
end Q1607970
namespace Q1651650
def allowed : List Nat := [17, 19, 23, 31, 37, 41, 53, 137, 151, 271, 307]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1651650 409 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1651650 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1651650 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[19], [37]]
theorem step6 : FM06.SeedNumeric.valid 1651650 6 25 allowed words6 = true := by decide +kernel
def words150 : List (List Nat) := [[151], [17, 53]]
theorem step150 : FM06.SeedNumeric.valid 1651650 150 7 allowed words150 = true := by decide +kernel
def words1050 : List (List Nat) := [[23, 137], [31, 271]]
theorem step1050 : FM06.SeedNumeric.valid 1651650 1050 121 allowed words1050 = true := by decide +kernel
def words127050 : List (List Nat) := [[17, 19, 41, 307]]
theorem step127050 : FM06.SeedNumeric.valid 1651650 127050 13 allowed words127050 = true := by decide +kernel
end Q1651650
namespace Q1649340
def allowed : List Nat := [13, 19, 23, 29, 37, 59, 73, 83, 167, 181, 191, 293, 379]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1649340 409 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19]]
theorem step1 : FM06.SeedNumeric.valid 1649340 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[13], [29]]
theorem step4 : FM06.SeedNumeric.valid 1649340 4 9 allowed words4 = true := by decide +kernel
def words36 : List (List Nat) := [[37]]
theorem step36 : FM06.SeedNumeric.valid 1649340 36 5 allowed words36 = true := by decide +kernel
def words180 : List (List Nat) := [[181], [19, 19]]
theorem step180 : FM06.SeedNumeric.valid 1649340 180 49 allowed words180 = true := by decide +kernel
def words8820 : List (List Nat) := [[13, 23, 59]]
theorem step8820 : FM06.SeedNumeric.valid 1649340 8820 11 allowed words8820 = true := by decide +kernel
def words97020 : List (List Nat) := [[13, 13, 83, 83], [73, 167, 191], [83, 293, 379]]
theorem step97020 : FM06.SeedNumeric.valid 1649340 97020 17 allowed words97020 = true := by decide +kernel
end Q1649340
namespace Q1647030
def allowed : List Nat := [13, 17, 29, 61, 67, 83, 137, 167, 211, 239, 271]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1647030 409 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1647030 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1647030 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1647030 6 5 allowed words6 = true := by decide +kernel
def words30 : List (List Nat) := [[61]]
theorem step30 : FM06.SeedNumeric.valid 1647030 30 7 allowed words30 = true := by decide +kernel
def words210 : List (List Nat) := [[211]]
theorem step210 : FM06.SeedNumeric.valid 1647030 210 11 allowed words210 = true := by decide +kernel
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem step2310 : FM06.SeedNumeric.valid 1647030 2310 23 allowed words2310 = true := by decide +kernel
def words53130 : List (List Nat) := [[13, 61, 67], [83, 137, 271]]
theorem step53130 : FM06.SeedNumeric.valid 1647030 53130 31 allowed words53130 = true := by decide +kernel
end Q1647030
namespace Q1632540
def allowed : List Nat := [11, 17, 19, 29, 31, 37, 41, 61, 127, 137, 191, 359]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1632540 409 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11]]
theorem step1 : FM06.SeedNumeric.valid 1632540 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 1632540 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[37]]
theorem step12 : FM06.SeedNumeric.valid 1632540 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 1632540 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[29, 29], [41, 41], [11, 191]]
theorem step420 : FM06.SeedNumeric.valid 1632540 420 169 allowed words420 = true := by decide +kernel
def words70980 : List (List Nat) := [[127, 137, 359], [17, 19, 31, 37, 41]]
theorem step70980 : FM06.SeedNumeric.valid 1632540 70980 23 allowed words70980 = true := by decide +kernel
end Q1632540
namespace Q1627920
def allowed : List Nat := [11, 13, 29, 31, 37, 43, 67, 71, 73, 79, 97, 109, 113, 131]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1627920 409 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [13]]
theorem step1 : FM06.SeedNumeric.valid 1627920 1 16 allowed words1 = true := by decide +kernel
def words16 : List (List Nat) := [[97], [113]]
theorem step16 : FM06.SeedNumeric.valid 1627920 16 9 allowed words16 = true := by decide +kernel
def words144 : List (List Nat) := [[31, 79], [37, 109]]
theorem step144 : FM06.SeedNumeric.valid 1627920 144 5 allowed words144 = true := by decide +kernel
def words720 : List (List Nat) := [[11, 131], [43, 67]]
theorem step720 : FM06.SeedNumeric.valid 1627920 720 7 allowed words720 = true := by decide +kernel
def words5040 : List (List Nat) := [[71, 71], [11, 29, 79]]
theorem step5040 : FM06.SeedNumeric.valid 1627920 5040 17 allowed words5040 = true := by decide +kernel
def words85680 : List (List Nat) := [[11, 11, 73, 97]]
theorem step85680 : FM06.SeedNumeric.valid 1627920 85680 19 allowed words85680 = true := by decide +kernel
end Q1627920
namespace Q1681680
def allowed : List Nat := [17, 19, 23, 37, 59, 73, 97, 157, 167, 173, 191, 241, 281]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1681680 410 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[19], [23]]
theorem step1 : FM06.SeedNumeric.valid 1681680 1 16 allowed words1 = true := by decide +kernel
def words16 : List (List Nat) := [[17]]
theorem step16 : FM06.SeedNumeric.valid 1681680 16 3 allowed words16 = true := by decide +kernel
def words48 : List (List Nat) := [[97]]
theorem step48 : FM06.SeedNumeric.valid 1681680 48 5 allowed words48 = true := by decide +kernel
def words240 : List (List Nat) := [[241]]
theorem step240 : FM06.SeedNumeric.valid 1681680 240 49 allowed words240 = true := by decide +kernel
def words11760 : List (List Nat) := [[17, 17, 23, 23], [37, 59, 167]]
theorem step11760 : FM06.SeedNumeric.valid 1681680 11760 11 allowed words11760 = true := by decide +kernel
def words129360 : List (List Nat) := [[73, 167, 191], [157, 173, 281]]
theorem step129360 : FM06.SeedNumeric.valid 1681680 129360 13 allowed words129360 = true := by decide +kernel
end Q1681680
namespace Q1667820
def allowed : List Nat := [13, 17, 23, 29, 61, 83, 97, 167]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1667820 410 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[23]]
theorem step1 : FM06.SeedNumeric.valid 1667820 1 4 allowed words1 = true := by decide +kernel
def words4 : List (List Nat) := [[17]]
theorem step4 : FM06.SeedNumeric.valid 1667820 4 3 allowed words4 = true := by decide +kernel
def words12 : List (List Nat) := [[13]]
theorem step12 : FM06.SeedNumeric.valid 1667820 12 5 allowed words12 = true := by decide +kernel
def words60 : List (List Nat) := [[61]]
theorem step60 : FM06.SeedNumeric.valid 1667820 60 7 allowed words60 = true := by decide +kernel
def words420 : List (List Nat) := [[29, 29], [13, 97]]
theorem step420 : FM06.SeedNumeric.valid 1667820 420 11 allowed words420 = true := by decide +kernel
def words4620 : List (List Nat) := [[83, 167]]
theorem step4620 : FM06.SeedNumeric.valid 1667820 4620 361 allowed words4620 = true := by decide +kernel
end Q1667820
namespace Q1674750
def allowed : List Nat := [13, 17, 19, 23, 53, 59, 79, 89, 109, 379]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1674750 410 allowed = true := by decide +kernel
def words1 : List (List Nat) := []
theorem step1 : FM06.SeedNumeric.valid 1674750 1 2 allowed words1 = true := by decide +kernel
def words2 : List (List Nat) := [[17]]
theorem step2 : FM06.SeedNumeric.valid 1674750 2 3 allowed words2 = true := by decide +kernel
def words6 : List (List Nat) := [[13]]
theorem step6 : FM06.SeedNumeric.valid 1674750 6 125 allowed words6 = true := by decide +kernel
def words750 : List (List Nat) := [[19, 79]]
theorem step750 : FM06.SeedNumeric.valid 1674750 750 7 allowed words750 = true := by decide +kernel
def words5250 : List (List Nat) := [[59, 89], [17, 17, 109]]
theorem step5250 : FM06.SeedNumeric.valid 1674750 5250 11 allowed words5250 = true := by decide +kernel
def words57750 : List (List Nat) := [[23, 53, 379]]
theorem step57750 : FM06.SeedNumeric.valid 1674750 57750 29 allowed words57750 = true := by decide +kernel
end Q1674750
namespace Q1670760
def allowed : List Nat := [11, 19, 23, 37, 41, 47, 59, 103, 137, 173, 199, 307, 367, 397]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1670760 410 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [23]]
theorem step1 : FM06.SeedNumeric.valid 1670760 1 8 allowed words1 = true := by decide +kernel
def words8 : List (List Nat) := [[41]]
theorem step8 : FM06.SeedNumeric.valid 1670760 8 27 allowed words8 = true := by decide +kernel
def words216 : List (List Nat) := [[11, 59], [41, 137]]
theorem step216 : FM06.SeedNumeric.valid 1670760 216 5 allowed words216 = true := by decide +kernel
def words1080 : List (List Nat) := [[23, 47]]
theorem step1080 : FM06.SeedNumeric.valid 1670760 1080 7 allowed words1080 = true := by decide +kernel
def words7560 : List (List Nat) := [[103, 367], [19, 23, 173]]
theorem step7560 : FM06.SeedNumeric.valid 1670760 7560 13 allowed words7560 = true := by decide +kernel
def words98280 : List (List Nat) := [[37, 199, 307], [11, 37, 59, 397]]
theorem step98280 : FM06.SeedNumeric.valid 1670760 98280 17 allowed words98280 = true := by decide +kernel
end Q1670760
namespace Q1659840
def allowed : List Nat := [11, 17, 23, 31, 43, 47, 59, 67, 79, 109, 113, 139, 193, 211, 257, 271, 337]
theorem allowedCheck : FM06.SeedNumeric.allowedOK 1659840 410 allowed = true := by decide +kernel
def words1 : List (List Nat) := [[11], [23]]
theorem step1 : FM06.SeedNumeric.valid 1659840 1 64 allowed words1 = true := by decide +kernel
def words64 : List (List Nat) := [[257]]
theorem step64 : FM06.SeedNumeric.valid 1659840 64 3 allowed words64 = true := by decide +kernel
def words192 : List (List Nat) := [[193]]
theorem step192 : FM06.SeedNumeric.valid 1659840 192 5 allowed words192 = true := by decide +kernel
def words960 : List (List Nat) := [[31, 31], [17, 113]]
theorem step960 : FM06.SeedNumeric.valid 1659840 960 7 allowed words960 = true := by decide +kernel
def words6720 : List (List Nat) := [[17, 59, 67], [47, 79, 257]]
theorem step6720 : FM06.SeedNumeric.valid 1659840 6720 13 allowed words6720 = true := by decide +kernel
def words87360 : List (List Nat) := [[43, 211, 337], [109, 139, 271]]
theorem step87360 : FM06.SeedNumeric.valid 1659840 87360 19 allowed words87360 = true := by decide +kernel
end Q1659840
end FM06.Lower.C4
