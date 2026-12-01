import SeedLift
import SeedNumeric4_07
namespace FM06.Lower.C4
open FM06.Search Ankeny.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q1561560
abbrev gs := gensFor 1561560 406 1561560
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1561560 gs 1 := initial_cover _ _
theorem level8 : Covers 1561560 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 1561560 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 1561560 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level840 : Covers 1561560 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level9240 : Covers 1561560 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) step840
theorem level1561560 : Covers 1561560 gs 1561560 :=
  enlarge_seeds (n:=169) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) step9240
theorem fallback : checkGen 1561560 406 = true := check_of_cover (by decide) level1561560
#print axioms fallback
end Q1561560
namespace Q1556100
abbrev gs := gensFor 1556100 406 1556100
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1556100 gs 1 := initial_cover _ _
theorem level4 : Covers 1556100 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level36 : Covers 1556100 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level900 : Covers 1556100 gs 900 :=
  enlarge_seeds (n:=25) (ws:=words36) level36 ok (by decide) (by decide) (by decide) step36
theorem level6300 : Covers 1556100 gs 6300 :=
  enlarge_seeds (n:=7) (ws:=words900) level900 ok (by decide) (by decide) (by decide) step900
theorem level81900 : Covers 1556100 gs 81900 :=
  enlarge_seeds (n:=13) (ws:=words6300) level6300 ok (by decide) (by decide) (by decide) step6300
theorem level1556100 : Covers 1556100 gs 1556100 :=
  enlarge_seeds (n:=19) (ws:=words81900) level81900 ok (by decide) (by decide) (by decide) step81900
theorem fallback : checkGen 1556100 406 = true := check_of_cover (by decide) level1556100
#print axioms fallback
end Q1556100
namespace Q1560090
abbrev gs := gensFor 1560090 406 1560090
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1560090 gs 1 := initial_cover _ _
theorem level2 : Covers 1560090 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1560090 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1560090 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1560090 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level3570 : Covers 1560090 gs 3570 :=
  enlarge_seeds (n:=17) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level67830 : Covers 1560090 gs 67830 :=
  enlarge_seeds (n:=19) (ws:=words3570) level3570 ok (by decide) (by decide) (by decide) step3570
theorem level1560090 : Covers 1560090 gs 1560090 :=
  enlarge_seeds (n:=23) (ws:=words67830) level67830 ok (by decide) (by decide) (by decide) step67830
theorem fallback : checkGen 1560090 406 = true := check_of_cover (by decide) level1560090
#print axioms fallback
end Q1560090
namespace Q1591590
abbrev gs := gensFor 1591590 407 1591590
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1591590 gs 1 := initial_cover _ _
theorem level2 : Covers 1591590 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1591590 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1591590 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1591590 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 1591590 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level30030 : Covers 1591590 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level1591590 : Covers 1591590 gs 1591590 :=
  enlarge_seeds (n:=53) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) step30030
theorem fallback : checkGen 1591590 407 = true := check_of_cover (by decide) level1591590
#print axioms fallback
end Q1591590
namespace Q1570800
abbrev gs := gensFor 1570800 407 1570800
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1570800 gs 1 := initial_cover _ _
theorem level16 : Covers 1570800 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level48 : Covers 1570800 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) step16
theorem level1200 : Covers 1570800 gs 1200 :=
  enlarge_seeds (n:=25) (ws:=words48) level48 ok (by decide) (by decide) (by decide) step48
theorem level8400 : Covers 1570800 gs 8400 :=
  enlarge_seeds (n:=7) (ws:=words1200) level1200 ok (by decide) (by decide) (by decide) step1200
theorem level92400 : Covers 1570800 gs 92400 :=
  enlarge_seeds (n:=11) (ws:=words8400) level8400 ok (by decide) (by decide) (by decide) step8400
theorem level1570800 : Covers 1570800 gs 1570800 :=
  enlarge_seeds (n:=17) (ws:=words92400) level92400 ok (by decide) (by decide) (by decide) step92400
theorem fallback : checkGen 1570800 407 = true := check_of_cover (by decide) level1570800
#print axioms fallback
end Q1570800
namespace Q1580040
abbrev gs := gensFor 1580040 407 1580040
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1580040 gs 1 := initial_cover _ _
theorem level8 : Covers 1580040 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level216 : Covers 1580040 gs 216 :=
  enlarge_seeds (n:=27) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level1080 : Covers 1580040 gs 1080 :=
  enlarge_seeds (n:=5) (ws:=words216) level216 ok (by decide) (by decide) (by decide) step216
theorem level7560 : Covers 1580040 gs 7560 :=
  enlarge_seeds (n:=7) (ws:=words1080) level1080 ok (by decide) (by decide) (by decide) step1080
theorem level83160 : Covers 1580040 gs 83160 :=
  enlarge_seeds (n:=11) (ws:=words7560) level7560 ok (by decide) (by decide) (by decide) step7560
theorem level1580040 : Covers 1580040 gs 1580040 :=
  enlarge_seeds (n:=19) (ws:=words83160) level83160 ok (by decide) (by decide) (by decide) step83160
theorem fallback : checkGen 1580040 407 = true := check_of_cover (by decide) level1580040
#print axioms fallback
end Q1580040
namespace Q1593900
abbrev gs := gensFor 1593900 407 1593900
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1593900 gs 1 := initial_cover _ _
theorem level4 : Covers 1593900 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level36 : Covers 1593900 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level900 : Covers 1593900 gs 900 :=
  enlarge_seeds (n:=25) (ws:=words36) level36 ok (by decide) (by decide) (by decide) step36
theorem level6300 : Covers 1593900 gs 6300 :=
  enlarge_seeds (n:=7) (ws:=words900) level900 ok (by decide) (by decide) (by decide) step900
theorem level69300 : Covers 1593900 gs 69300 :=
  enlarge_seeds (n:=11) (ws:=words6300) level6300 ok (by decide) (by decide) (by decide) step6300
theorem level1593900 : Covers 1593900 gs 1593900 :=
  enlarge_seeds (n:=23) (ws:=words69300) level69300 ok (by decide) (by decide) (by decide) step69300
theorem fallback : checkGen 1593900 407 = true := check_of_cover (by decide) level1593900
#print axioms fallback
end Q1593900
namespace Q1575420
abbrev gs := gensFor 1575420 407 1575420
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1575420 gs 1 := initial_cover _ _
theorem level4 : Covers 1575420 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1575420 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 1575420 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 1575420 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level50820 : Covers 1575420 gs 50820 :=
  enlarge_seeds (n:=121) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level1575420 : Covers 1575420 gs 1575420 :=
  enlarge_seeds (n:=31) (ws:=words50820) level50820 ok (by decide) (by decide) (by decide) step50820
theorem fallback : checkGen 1575420 407 = true := check_of_cover (by decide) level1575420
#print axioms fallback
end Q1575420
namespace Q1589280
abbrev gs := gensFor 1589280 407 1589280
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1589280 gs 1 := initial_cover _ _
theorem level32 : Covers 1589280 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level96 : Covers 1589280 gs 96 :=
  enlarge_seeds (n:=3) (ws:=words32) level32 ok (by decide) (by decide) (by decide) step32
theorem level480 : Covers 1589280 gs 480 :=
  enlarge_seeds (n:=5) (ws:=words96) level96 ok (by decide) (by decide) (by decide) step96
theorem level3360 : Covers 1589280 gs 3360 :=
  enlarge_seeds (n:=7) (ws:=words480) level480 ok (by decide) (by decide) (by decide) step480
theorem level36960 : Covers 1589280 gs 36960 :=
  enlarge_seeds (n:=11) (ws:=words3360) level3360 ok (by decide) (by decide) (by decide) step3360
theorem level1589280 : Covers 1589280 gs 1589280 :=
  enlarge_seeds (n:=43) (ws:=words36960) level36960 ok (by decide) (by decide) (by decide) step36960
theorem fallback : checkGen 1589280 407 = true := check_of_cover (by decide) level1589280
#print axioms fallback
end Q1589280
namespace Q1577940
abbrev gs := gensFor 1577940 407 1577940
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1577940 gs 1 := initial_cover _ _
theorem level4 : Covers 1577940 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1577940 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 1577940 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 1577940 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level5460 : Covers 1577940 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level1577940 : Covers 1577940 gs 1577940 :=
  enlarge_seeds (n:=289) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) step5460
theorem fallback : checkGen 1577940 407 = true := check_of_cover (by decide) level1577940
#print axioms fallback
end Q1577940
namespace Q1569750
abbrev gs := gensFor 1569750 407 1569750
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1569750 gs 1 := initial_cover _ _
theorem level2 : Covers 1569750 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1569750 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level750 : Covers 1569750 gs 750 :=
  enlarge_seeds (n:=125) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level5250 : Covers 1569750 gs 5250 :=
  enlarge_seeds (n:=7) (ws:=words750) level750 ok (by decide) (by decide) (by decide) step750
theorem level68250 : Covers 1569750 gs 68250 :=
  enlarge_seeds (n:=13) (ws:=words5250) level5250 ok (by decide) (by decide) (by decide) step5250
theorem level1569750 : Covers 1569750 gs 1569750 :=
  enlarge_seeds (n:=23) (ws:=words68250) level68250 ok (by decide) (by decide) (by decide) step68250
theorem fallback : checkGen 1569750 407 = true := check_of_cover (by decide) level1569750
#print axioms fallback
end Q1569750
namespace Q1583400
abbrev gs := gensFor 1583400 407 1583400
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1583400 gs 1 := initial_cover _ _
theorem level8 : Covers 1583400 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 1583400 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level600 : Covers 1583400 gs 600 :=
  enlarge_seeds (n:=25) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level4200 : Covers 1583400 gs 4200 :=
  enlarge_seeds (n:=7) (ws:=words600) level600 ok (by decide) (by decide) (by decide) step600
theorem level54600 : Covers 1583400 gs 54600 :=
  enlarge_seeds (n:=13) (ws:=words4200) level4200 ok (by decide) (by decide) (by decide) step4200
theorem level1583400 : Covers 1583400 gs 1583400 :=
  enlarge_seeds (n:=29) (ws:=words54600) level54600 ok (by decide) (by decide) (by decide) step54600
theorem fallback : checkGen 1583400 407 = true := check_of_cover (by decide) level1583400
#print axioms fallback
end Q1583400
namespace Q1621620
abbrev gs := gensFor 1621620 408 1621620
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1621620 gs 1 := initial_cover _ _
theorem level4 : Covers 1621620 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level324 : Covers 1621620 gs 324 :=
  enlarge_seeds (n:=81) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level1620 : Covers 1621620 gs 1620 :=
  enlarge_seeds (n:=5) (ws:=words324) level324 ok (by decide) (by decide) (by decide) step324
theorem level11340 : Covers 1621620 gs 11340 :=
  enlarge_seeds (n:=7) (ws:=words1620) level1620 ok (by decide) (by decide) (by decide) step1620
theorem level124740 : Covers 1621620 gs 124740 :=
  enlarge_seeds (n:=11) (ws:=words11340) level11340 ok (by decide) (by decide) (by decide) step11340
theorem level1621620 : Covers 1621620 gs 1621620 :=
  enlarge_seeds (n:=13) (ws:=words124740) level124740 ok (by decide) (by decide) (by decide) step124740
theorem fallback : checkGen 1621620 408 = true := check_of_cover (by decide) level1621620
#print axioms fallback
end Q1621620
namespace Q1610070
abbrev gs := gensFor 1610070 408 1610070
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1610070 gs 1 := initial_cover _ _
theorem level2 : Covers 1610070 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1610070 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1610070 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1610070 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 1610070 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level39270 : Covers 1610070 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level1610070 : Covers 1610070 gs 1610070 :=
  enlarge_seeds (n:=41) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) step39270
theorem fallback : checkGen 1610070 408 = true := check_of_cover (by decide) level1610070
#print axioms fallback
end Q1610070
namespace Q1623930
abbrev gs := gensFor 1623930 408 1623930
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1623930 gs 1 := initial_cover _ _
theorem level2 : Covers 1623930 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1623930 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1623930 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1623930 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 1623930 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level43890 : Covers 1623930 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level1623930 : Covers 1623930 gs 1623930 :=
  enlarge_seeds (n:=37) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) step43890
theorem fallback : checkGen 1623930 408 = true := check_of_cover (by decide) level1623930
#print axioms fallback
end Q1623930
namespace Q1607760
abbrev gs := gensFor 1607760 408 1607760
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1607760 gs 1 := initial_cover _ _
theorem level16 : Covers 1607760 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level144 : Covers 1607760 gs 144 :=
  enlarge_seeds (n:=9) (ws:=words16) level16 ok (by decide) (by decide) (by decide) step16
theorem level720 : Covers 1607760 gs 720 :=
  enlarge_seeds (n:=5) (ws:=words144) level144 ok (by decide) (by decide) (by decide) step144
theorem level5040 : Covers 1607760 gs 5040 :=
  enlarge_seeds (n:=7) (ws:=words720) level720 ok (by decide) (by decide) (by decide) step720
theorem level55440 : Covers 1607760 gs 55440 :=
  enlarge_seeds (n:=11) (ws:=words5040) level5040 ok (by decide) (by decide) (by decide) step5040
theorem level1607760 : Covers 1607760 gs 1607760 :=
  enlarge_seeds (n:=29) (ws:=words55440) level55440 ok (by decide) (by decide) (by decide) step55440
theorem fallback : checkGen 1607760 408 = true := check_of_cover (by decide) level1607760
#print axioms fallback
end Q1607760
namespace Q1624350
abbrev gs := gensFor 1624350 408 1624350
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1624350 gs 1 := initial_cover _ _
theorem level2 : Covers 1624350 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1624350 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level150 : Covers 1624350 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level7350 : Covers 1624350 gs 7350 :=
  enlarge_seeds (n:=49) (ws:=words150) level150 ok (by decide) (by decide) (by decide) step150
theorem level95550 : Covers 1624350 gs 95550 :=
  enlarge_seeds (n:=13) (ws:=words7350) level7350 ok (by decide) (by decide) (by decide) step7350
theorem level1624350 : Covers 1624350 gs 1624350 :=
  enlarge_seeds (n:=17) (ws:=words95550) level95550 ok (by decide) (by decide) (by decide) step95550
theorem fallback : checkGen 1624350 408 = true := check_of_cover (by decide) level1624350
#print axioms fallback
end Q1624350
namespace Q1607970
abbrev gs := gensFor 1607970 408 1607970
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1607970 gs 1 := initial_cover _ _
theorem level2 : Covers 1607970 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1607970 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1607970 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1607970 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 1607970 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level51870 : Covers 1607970 gs 51870 :=
  enlarge_seeds (n:=19) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level1607970 : Covers 1607970 gs 1607970 :=
  enlarge_seeds (n:=31) (ws:=words51870) level51870 ok (by decide) (by decide) (by decide) step51870
theorem fallback : checkGen 1607970 408 = true := check_of_cover (by decide) level1607970
#print axioms fallback
end Q1607970
namespace Q1651650
abbrev gs := gensFor 1651650 409 1651650
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1651650 gs 1 := initial_cover _ _
theorem level2 : Covers 1651650 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1651650 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level150 : Covers 1651650 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1050 : Covers 1651650 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) step150
theorem level127050 : Covers 1651650 gs 127050 :=
  enlarge_seeds (n:=121) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) step1050
theorem level1651650 : Covers 1651650 gs 1651650 :=
  enlarge_seeds (n:=13) (ws:=words127050) level127050 ok (by decide) (by decide) (by decide) step127050
theorem fallback : checkGen 1651650 409 = true := check_of_cover (by decide) level1651650
#print axioms fallback
end Q1651650
namespace Q1649340
abbrev gs := gensFor 1649340 409 1649340
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1649340 gs 1 := initial_cover _ _
theorem level4 : Covers 1649340 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level36 : Covers 1649340 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level180 : Covers 1649340 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) step36
theorem level8820 : Covers 1649340 gs 8820 :=
  enlarge_seeds (n:=49) (ws:=words180) level180 ok (by decide) (by decide) (by decide) step180
theorem level97020 : Covers 1649340 gs 97020 :=
  enlarge_seeds (n:=11) (ws:=words8820) level8820 ok (by decide) (by decide) (by decide) step8820
theorem level1649340 : Covers 1649340 gs 1649340 :=
  enlarge_seeds (n:=17) (ws:=words97020) level97020 ok (by decide) (by decide) (by decide) step97020
theorem fallback : checkGen 1649340 409 = true := check_of_cover (by decide) level1649340
#print axioms fallback
end Q1649340
namespace Q1647030
abbrev gs := gensFor 1647030 409 1647030
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1647030 gs 1 := initial_cover _ _
theorem level2 : Covers 1647030 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1647030 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1647030 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1647030 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 1647030 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level53130 : Covers 1647030 gs 53130 :=
  enlarge_seeds (n:=23) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level1647030 : Covers 1647030 gs 1647030 :=
  enlarge_seeds (n:=31) (ws:=words53130) level53130 ok (by decide) (by decide) (by decide) step53130
theorem fallback : checkGen 1647030 409 = true := check_of_cover (by decide) level1647030
#print axioms fallback
end Q1647030
namespace Q1632540
abbrev gs := gensFor 1632540 409 1632540
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1632540 gs 1 := initial_cover _ _
theorem level4 : Covers 1632540 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1632540 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 1632540 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 1632540 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level70980 : Covers 1632540 gs 70980 :=
  enlarge_seeds (n:=169) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level1632540 : Covers 1632540 gs 1632540 :=
  enlarge_seeds (n:=23) (ws:=words70980) level70980 ok (by decide) (by decide) (by decide) step70980
theorem fallback : checkGen 1632540 409 = true := check_of_cover (by decide) level1632540
#print axioms fallback
end Q1632540
namespace Q1627920
abbrev gs := gensFor 1627920 409 1627920
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1627920 gs 1 := initial_cover _ _
theorem level16 : Covers 1627920 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level144 : Covers 1627920 gs 144 :=
  enlarge_seeds (n:=9) (ws:=words16) level16 ok (by decide) (by decide) (by decide) step16
theorem level720 : Covers 1627920 gs 720 :=
  enlarge_seeds (n:=5) (ws:=words144) level144 ok (by decide) (by decide) (by decide) step144
theorem level5040 : Covers 1627920 gs 5040 :=
  enlarge_seeds (n:=7) (ws:=words720) level720 ok (by decide) (by decide) (by decide) step720
theorem level85680 : Covers 1627920 gs 85680 :=
  enlarge_seeds (n:=17) (ws:=words5040) level5040 ok (by decide) (by decide) (by decide) step5040
theorem level1627920 : Covers 1627920 gs 1627920 :=
  enlarge_seeds (n:=19) (ws:=words85680) level85680 ok (by decide) (by decide) (by decide) step85680
theorem fallback : checkGen 1627920 409 = true := check_of_cover (by decide) level1627920
#print axioms fallback
end Q1627920
namespace Q1681680
abbrev gs := gensFor 1681680 410 1681680
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1681680 gs 1 := initial_cover _ _
theorem level16 : Covers 1681680 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level48 : Covers 1681680 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) step16
theorem level240 : Covers 1681680 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) step48
theorem level11760 : Covers 1681680 gs 11760 :=
  enlarge_seeds (n:=49) (ws:=words240) level240 ok (by decide) (by decide) (by decide) step240
theorem level129360 : Covers 1681680 gs 129360 :=
  enlarge_seeds (n:=11) (ws:=words11760) level11760 ok (by decide) (by decide) (by decide) step11760
theorem level1681680 : Covers 1681680 gs 1681680 :=
  enlarge_seeds (n:=13) (ws:=words129360) level129360 ok (by decide) (by decide) (by decide) step129360
theorem fallback : checkGen 1681680 410 = true := check_of_cover (by decide) level1681680
#print axioms fallback
end Q1681680
namespace Q1667820
abbrev gs := gensFor 1667820 410 1667820
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1667820 gs 1 := initial_cover _ _
theorem level4 : Covers 1667820 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1667820 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 1667820 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 1667820 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 1667820 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level1667820 : Covers 1667820 gs 1667820 :=
  enlarge_seeds (n:=361) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem fallback : checkGen 1667820 410 = true := check_of_cover (by decide) level1667820
#print axioms fallback
end Q1667820
namespace Q1674750
abbrev gs := gensFor 1674750 410 1674750
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1674750 gs 1 := initial_cover _ _
theorem level2 : Covers 1674750 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1674750 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level750 : Covers 1674750 gs 750 :=
  enlarge_seeds (n:=125) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level5250 : Covers 1674750 gs 5250 :=
  enlarge_seeds (n:=7) (ws:=words750) level750 ok (by decide) (by decide) (by decide) step750
theorem level57750 : Covers 1674750 gs 57750 :=
  enlarge_seeds (n:=11) (ws:=words5250) level5250 ok (by decide) (by decide) (by decide) step5250
theorem level1674750 : Covers 1674750 gs 1674750 :=
  enlarge_seeds (n:=29) (ws:=words57750) level57750 ok (by decide) (by decide) (by decide) step57750
theorem fallback : checkGen 1674750 410 = true := check_of_cover (by decide) level1674750
#print axioms fallback
end Q1674750
namespace Q1670760
abbrev gs := gensFor 1670760 410 1670760
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1670760 gs 1 := initial_cover _ _
theorem level8 : Covers 1670760 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level216 : Covers 1670760 gs 216 :=
  enlarge_seeds (n:=27) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level1080 : Covers 1670760 gs 1080 :=
  enlarge_seeds (n:=5) (ws:=words216) level216 ok (by decide) (by decide) (by decide) step216
theorem level7560 : Covers 1670760 gs 7560 :=
  enlarge_seeds (n:=7) (ws:=words1080) level1080 ok (by decide) (by decide) (by decide) step1080
theorem level98280 : Covers 1670760 gs 98280 :=
  enlarge_seeds (n:=13) (ws:=words7560) level7560 ok (by decide) (by decide) (by decide) step7560
theorem level1670760 : Covers 1670760 gs 1670760 :=
  enlarge_seeds (n:=17) (ws:=words98280) level98280 ok (by decide) (by decide) (by decide) step98280
theorem fallback : checkGen 1670760 410 = true := check_of_cover (by decide) level1670760
#print axioms fallback
end Q1670760
namespace Q1659840
abbrev gs := gensFor 1659840 410 1659840
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1659840 gs 1 := initial_cover _ _
theorem level64 : Covers 1659840 gs 64 :=
  enlarge_seeds (n:=64) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level192 : Covers 1659840 gs 192 :=
  enlarge_seeds (n:=3) (ws:=words64) level64 ok (by decide) (by decide) (by decide) step64
theorem level960 : Covers 1659840 gs 960 :=
  enlarge_seeds (n:=5) (ws:=words192) level192 ok (by decide) (by decide) (by decide) step192
theorem level6720 : Covers 1659840 gs 6720 :=
  enlarge_seeds (n:=7) (ws:=words960) level960 ok (by decide) (by decide) (by decide) step960
theorem level87360 : Covers 1659840 gs 87360 :=
  enlarge_seeds (n:=13) (ws:=words6720) level6720 ok (by decide) (by decide) (by decide) step6720
theorem level1659840 : Covers 1659840 gs 1659840 :=
  enlarge_seeds (n:=19) (ws:=words87360) level87360 ok (by decide) (by decide) (by decide) step87360
theorem fallback : checkGen 1659840 410 = true := check_of_cover (by decide) level1659840
#print axioms fallback
end Q1659840
end FM06.Lower.C4
