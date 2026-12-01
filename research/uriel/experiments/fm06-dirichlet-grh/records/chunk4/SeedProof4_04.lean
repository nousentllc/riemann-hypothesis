import SeedLift
import SeedNumeric4_04
namespace FM06.Lower.C4
open FM06.Search Ankeny.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q1288980
abbrev gs := gensFor 1288980 395 1288980
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1288980 gs 1 := initial_cover _ _
theorem level4 : Covers 1288980 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level108 : Covers 1288980 gs 108 :=
  enlarge_seeds (n:=27) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level540 : Covers 1288980 gs 540 :=
  enlarge_seeds (n:=5) (ws:=words108) level108 ok (by decide) (by decide) (by decide) step108
theorem level3780 : Covers 1288980 gs 3780 :=
  enlarge_seeds (n:=7) (ws:=words540) level540 ok (by decide) (by decide) (by decide) step540
theorem level41580 : Covers 1288980 gs 41580 :=
  enlarge_seeds (n:=11) (ws:=words3780) level3780 ok (by decide) (by decide) (by decide) step3780
theorem level1288980 : Covers 1288980 gs 1288980 :=
  enlarge_seeds (n:=31) (ws:=words41580) level41580 ok (by decide) (by decide) (by decide) step41580
theorem fallback : checkGen 1288980 395 = true := check_of_cover (by decide) level1288980
#print axioms fallback
end Q1288980
namespace Q1282050
abbrev gs := gensFor 1282050 395 1282050
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1282050 gs 1 := initial_cover _ _
theorem level2 : Covers 1282050 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 1282050 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level450 : Covers 1282050 gs 450 :=
  enlarge_seeds (n:=25) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level3150 : Covers 1282050 gs 3150 :=
  enlarge_seeds (n:=7) (ws:=words450) level450 ok (by decide) (by decide) (by decide) step450
theorem level34650 : Covers 1282050 gs 34650 :=
  enlarge_seeds (n:=11) (ws:=words3150) level3150 ok (by decide) (by decide) (by decide) step3150
theorem level1282050 : Covers 1282050 gs 1282050 :=
  enlarge_seeds (n:=37) (ws:=words34650) level34650 ok (by decide) (by decide) (by decide) step34650
theorem fallback : checkGen 1282050 395 = true := check_of_cover (by decide) level1282050
#print axioms fallback
end Q1282050
namespace Q1277430
abbrev gs := gensFor 1277430 395 1277430
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1277430 gs 1 := initial_cover _ _
theorem level2 : Covers 1277430 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1277430 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1277430 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1470 : Covers 1277430 gs 1470 :=
  enlarge_seeds (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level16170 : Covers 1277430 gs 16170 :=
  enlarge_seeds (n:=11) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) step1470
theorem level1277430 : Covers 1277430 gs 1277430 :=
  enlarge_seeds (n:=79) (ws:=words16170) level16170 ok (by decide) (by decide) (by decide) step16170
theorem fallback : checkGen 1277430 395 = true := check_of_cover (by decide) level1277430
#print axioms fallback
end Q1277430
namespace Q1283100
abbrev gs := gensFor 1283100 395 1283100
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1283100 gs 1 := initial_cover _ _
theorem level4 : Covers 1283100 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1283100 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level300 : Covers 1283100 gs 300 :=
  enlarge_seeds (n:=25) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level2100 : Covers 1283100 gs 2100 :=
  enlarge_seeds (n:=7) (ws:=words300) level300 ok (by decide) (by decide) (by decide) step300
theorem level27300 : Covers 1283100 gs 27300 :=
  enlarge_seeds (n:=13) (ws:=words2100) level2100 ok (by decide) (by decide) (by decide) step2100
theorem level1283100 : Covers 1283100 gs 1283100 :=
  enlarge_seeds (n:=47) (ws:=words27300) level27300 ok (by decide) (by decide) (by decide) step27300
theorem fallback : checkGen 1283100 395 = true := check_of_cover (by decide) level1283100
#print axioms fallback
end Q1283100
namespace Q1288770
abbrev gs := gensFor 1288770 395 1288770
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1288770 gs 1 := initial_cover _ _
theorem level2 : Covers 1288770 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1288770 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1288770 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1288770 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level3570 : Covers 1288770 gs 3570 :=
  enlarge_seeds (n:=17) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level1288770 : Covers 1288770 gs 1288770 :=
  enlarge_seeds (n:=361) (ws:=words3570) level3570 ok (by decide) (by decide) (by decide) step3570
theorem fallback : checkGen 1288770 395 = true := check_of_cover (by decide) level1288770
#print axioms fallback
end Q1288770
namespace Q1284780
abbrev gs := gensFor 1284780 395 1284780
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1284780 gs 1 := initial_cover _ _
theorem level4 : Covers 1284780 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1284780 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 1284780 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level2940 : Covers 1284780 gs 2940 :=
  enlarge_seeds (n:=49) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level55860 : Covers 1284780 gs 55860 :=
  enlarge_seeds (n:=19) (ws:=words2940) level2940 ok (by decide) (by decide) (by decide) step2940
theorem level1284780 : Covers 1284780 gs 1284780 :=
  enlarge_seeds (n:=23) (ws:=words55860) level55860 ok (by decide) (by decide) (by decide) step55860
theorem fallback : checkGen 1284780 395 = true := check_of_cover (by decide) level1284780
#print axioms fallback
end Q1284780
namespace Q1282710
abbrev gs := gensFor 1282710 395 1282710
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1282710 gs 1 := initial_cover _ _
theorem level2 : Covers 1282710 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1282710 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1282710 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level330 : Covers 1282710 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level55770 : Covers 1282710 gs 55770 :=
  enlarge_seeds (n:=169) (ws:=words330) level330 ok (by decide) (by decide) (by decide) step330
theorem level1282710 : Covers 1282710 gs 1282710 :=
  enlarge_seeds (n:=23) (ws:=words55770) level55770 ok (by decide) (by decide) (by decide) step55770
theorem fallback : checkGen 1282710 395 = true := check_of_cover (by decide) level1282710
#print axioms fallback
end Q1282710
namespace Q1295910
abbrev gs := gensFor 1295910 396 1295910
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1295910 gs 1 := initial_cover _ _
theorem level2 : Covers 1295910 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 1295910 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 1295910 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 1295910 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level76230 : Covers 1295910 gs 76230 :=
  enlarge_seeds (n:=121) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level1295910 : Covers 1295910 gs 1295910 :=
  enlarge_seeds (n:=17) (ws:=words76230) level76230 ok (by decide) (by decide) (by decide) step76230
theorem fallback : checkGen 1295910 396 = true := check_of_cover (by decide) level1295910
#print axioms fallback
end Q1295910
namespace Q1302840
abbrev gs := gensFor 1302840 396 1302840
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1302840 gs 1 := initial_cover _ _
theorem level8 : Covers 1302840 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level72 : Covers 1302840 gs 72 :=
  enlarge_seeds (n:=9) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level360 : Covers 1302840 gs 360 :=
  enlarge_seeds (n:=5) (ws:=words72) level72 ok (by decide) (by decide) (by decide) step72
theorem level2520 : Covers 1302840 gs 2520 :=
  enlarge_seeds (n:=7) (ws:=words360) level360 ok (by decide) (by decide) (by decide) step360
theorem level27720 : Covers 1302840 gs 27720 :=
  enlarge_seeds (n:=11) (ws:=words2520) level2520 ok (by decide) (by decide) (by decide) step2520
theorem level1302840 : Covers 1302840 gs 1302840 :=
  enlarge_seeds (n:=47) (ws:=words27720) level27720 ok (by decide) (by decide) (by decide) step27720
theorem fallback : checkGen 1302840 396 = true := check_of_cover (by decide) level1302840
#print axioms fallback
end Q1302840
namespace Q1312080
abbrev gs := gensFor 1312080 396 1312080
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1312080 gs 1 := initial_cover _ _
theorem level16 : Covers 1312080 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level48 : Covers 1312080 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) step16
theorem level240 : Covers 1312080 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) step48
theorem level1680 : Covers 1312080 gs 1680 :=
  enlarge_seeds (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) step240
theorem level18480 : Covers 1312080 gs 18480 :=
  enlarge_seeds (n:=11) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) step1680
theorem level1312080 : Covers 1312080 gs 1312080 :=
  enlarge_seeds (n:=71) (ws:=words18480) level18480 ok (by decide) (by decide) (by decide) step18480
theorem fallback : checkGen 1312080 396 = true := check_of_cover (by decide) level1312080
#print axioms fallback
end Q1312080
namespace Q1299480
abbrev gs := gensFor 1299480 396 1299480
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1299480 gs 1 := initial_cover _ _
theorem level8 : Covers 1299480 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 1299480 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 1299480 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level5880 : Covers 1299480 gs 5880 :=
  enlarge_seeds (n:=49) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level76440 : Covers 1299480 gs 76440 :=
  enlarge_seeds (n:=13) (ws:=words5880) level5880 ok (by decide) (by decide) (by decide) step5880
theorem level1299480 : Covers 1299480 gs 1299480 :=
  enlarge_seeds (n:=17) (ws:=words76440) level76440 ok (by decide) (by decide) (by decide) step76440
theorem fallback : checkGen 1299480 396 = true := check_of_cover (by decide) level1299480
#print axioms fallback
end Q1299480
namespace Q1296750
abbrev gs := gensFor 1296750 396 1296750
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1296750 gs 1 := initial_cover _ _
theorem level2 : Covers 1296750 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1296750 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level750 : Covers 1296750 gs 750 :=
  enlarge_seeds (n:=125) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level5250 : Covers 1296750 gs 5250 :=
  enlarge_seeds (n:=7) (ws:=words750) level750 ok (by decide) (by decide) (by decide) step750
theorem level68250 : Covers 1296750 gs 68250 :=
  enlarge_seeds (n:=13) (ws:=words5250) level5250 ok (by decide) (by decide) (by decide) step5250
theorem level1296750 : Covers 1296750 gs 1296750 :=
  enlarge_seeds (n:=19) (ws:=words68250) level68250 ok (by decide) (by decide) (by decide) step68250
theorem fallback : checkGen 1296750 396 = true := check_of_cover (by decide) level1296750
#print axioms fallback
end Q1296750
namespace Q1313130
abbrev gs := gensFor 1313130 396 1313130
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1313130 gs 1 := initial_cover _ _
theorem level2 : Covers 1313130 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1313130 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1313130 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1313130 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level35490 : Covers 1313130 gs 35490 :=
  enlarge_seeds (n:=169) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level1313130 : Covers 1313130 gs 1313130 :=
  enlarge_seeds (n:=37) (ws:=words35490) level35490 ok (by decide) (by decide) (by decide) step35490
theorem fallback : checkGen 1313130 396 = true := check_of_cover (by decide) level1313130
#print axioms fallback
end Q1313130
namespace Q1302210
abbrev gs := gensFor 1302210 396 1302210
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1302210 gs 1 := initial_cover _ _
theorem level2 : Covers 1302210 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level54 : Covers 1302210 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level270 : Covers 1302210 gs 270 :=
  enlarge_seeds (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) step54
theorem level1890 : Covers 1302210 gs 1890 :=
  enlarge_seeds (n:=7) (ws:=words270) level270 ok (by decide) (by decide) (by decide) step270
theorem level24570 : Covers 1302210 gs 24570 :=
  enlarge_seeds (n:=13) (ws:=words1890) level1890 ok (by decide) (by decide) (by decide) step1890
theorem level1302210 : Covers 1302210 gs 1302210 :=
  enlarge_seeds (n:=53) (ws:=words24570) level24570 ok (by decide) (by decide) (by decide) step24570
theorem fallback : checkGen 1302210 396 = true := check_of_cover (by decide) level1302210
#print axioms fallback
end Q1302210
namespace Q1313760
abbrev gs := gensFor 1313760 396 1313760
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1313760 gs 1 := initial_cover _ _
theorem level32 : Covers 1313760 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level96 : Covers 1313760 gs 96 :=
  enlarge_seeds (n:=3) (ws:=words32) level32 ok (by decide) (by decide) (by decide) step32
theorem level480 : Covers 1313760 gs 480 :=
  enlarge_seeds (n:=5) (ws:=words96) level96 ok (by decide) (by decide) (by decide) step96
theorem level3360 : Covers 1313760 gs 3360 :=
  enlarge_seeds (n:=7) (ws:=words480) level480 ok (by decide) (by decide) (by decide) step480
theorem level57120 : Covers 1313760 gs 57120 :=
  enlarge_seeds (n:=17) (ws:=words3360) level3360 ok (by decide) (by decide) (by decide) step3360
theorem level1313760 : Covers 1313760 gs 1313760 :=
  enlarge_seeds (n:=23) (ws:=words57120) level57120 ok (by decide) (by decide) (by decide) step57120
theorem fallback : checkGen 1313760 396 = true := check_of_cover (by decide) level1313760
#print axioms fallback
end Q1313760
namespace Q1312740
abbrev gs := gensFor 1312740 396 1312740
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1312740 gs 1 := initial_cover _ _
theorem level4 : Covers 1312740 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level108 : Covers 1312740 gs 108 :=
  enlarge_seeds (n:=27) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level540 : Covers 1312740 gs 540 :=
  enlarge_seeds (n:=5) (ws:=words108) level108 ok (by decide) (by decide) (by decide) step108
theorem level5940 : Covers 1312740 gs 5940 :=
  enlarge_seeds (n:=11) (ws:=words540) level540 ok (by decide) (by decide) (by decide) step540
theorem level77220 : Covers 1312740 gs 77220 :=
  enlarge_seeds (n:=13) (ws:=words5940) level5940 ok (by decide) (by decide) (by decide) step5940
theorem level1312740 : Covers 1312740 gs 1312740 :=
  enlarge_seeds (n:=17) (ws:=words77220) level77220 ok (by decide) (by decide) (by decide) step77220
theorem fallback : checkGen 1312740 396 = true := check_of_cover (by decide) level1312740
#print axioms fallback
end Q1312740
namespace Q1304160
abbrev gs := gensFor 1304160 396 1304160
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1304160 gs 1 := initial_cover _ _
theorem level32 : Covers 1304160 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level96 : Covers 1304160 gs 96 :=
  enlarge_seeds (n:=3) (ws:=words32) level32 ok (by decide) (by decide) (by decide) step32
theorem level480 : Covers 1304160 gs 480 :=
  enlarge_seeds (n:=5) (ws:=words96) level96 ok (by decide) (by decide) (by decide) step96
theorem level5280 : Covers 1304160 gs 5280 :=
  enlarge_seeds (n:=11) (ws:=words480) level480 ok (by decide) (by decide) (by decide) step480
theorem level68640 : Covers 1304160 gs 68640 :=
  enlarge_seeds (n:=13) (ws:=words5280) level5280 ok (by decide) (by decide) (by decide) step5280
theorem level1304160 : Covers 1304160 gs 1304160 :=
  enlarge_seeds (n:=19) (ws:=words68640) level68640 ok (by decide) (by decide) (by decide) step68640
theorem fallback : checkGen 1304160 396 = true := check_of_cover (by decide) level1304160
#print axioms fallback
end Q1304160
namespace Q1321320
abbrev gs := gensFor 1321320 397 1321320
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1321320 gs 1 := initial_cover _ _
theorem level8 : Covers 1321320 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 1321320 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 1321320 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level840 : Covers 1321320 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level101640 : Covers 1321320 gs 101640 :=
  enlarge_seeds (n:=121) (ws:=words840) level840 ok (by decide) (by decide) (by decide) step840
theorem level1321320 : Covers 1321320 gs 1321320 :=
  enlarge_seeds (n:=13) (ws:=words101640) level101640 ok (by decide) (by decide) (by decide) step101640
theorem fallback : checkGen 1321320 397 = true := check_of_cover (by decide) level1321320
#print axioms fallback
end Q1321320
namespace Q1335180
abbrev gs := gensFor 1335180 397 1335180
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1335180 gs 1 := initial_cover _ _
theorem level4 : Covers 1335180 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1335180 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 1335180 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 1335180 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 1335180 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level1335180 : Covers 1335180 gs 1335180 :=
  enlarge_seeds (n:=289) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem fallback : checkGen 1335180 397 = true := check_of_cover (by decide) level1335180
#print axioms fallback
end Q1335180
namespace Q1316700
abbrev gs := gensFor 1316700 397 1316700
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1316700 gs 1 := initial_cover _ _
theorem level4 : Covers 1316700 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level36 : Covers 1316700 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level900 : Covers 1316700 gs 900 :=
  enlarge_seeds (n:=25) (ws:=words36) level36 ok (by decide) (by decide) (by decide) step36
theorem level6300 : Covers 1316700 gs 6300 :=
  enlarge_seeds (n:=7) (ws:=words900) level900 ok (by decide) (by decide) (by decide) step900
theorem level69300 : Covers 1316700 gs 69300 :=
  enlarge_seeds (n:=11) (ws:=words6300) level6300 ok (by decide) (by decide) (by decide) step6300
theorem level1316700 : Covers 1316700 gs 1316700 :=
  enlarge_seeds (n:=19) (ws:=words69300) level69300 ok (by decide) (by decide) (by decide) step69300
theorem fallback : checkGen 1316700 397 = true := check_of_cover (by decide) level1316700
#print axioms fallback
end Q1316700
namespace Q1328250
abbrev gs := gensFor 1328250 397 1328250
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1328250 gs 1 := initial_cover _ _
theorem level2 : Covers 1328250 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1328250 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level750 : Covers 1328250 gs 750 :=
  enlarge_seeds (n:=125) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level5250 : Covers 1328250 gs 5250 :=
  enlarge_seeds (n:=7) (ws:=words750) level750 ok (by decide) (by decide) (by decide) step750
theorem level57750 : Covers 1328250 gs 57750 :=
  enlarge_seeds (n:=11) (ws:=words5250) level5250 ok (by decide) (by decide) (by decide) step5250
theorem level1328250 : Covers 1328250 gs 1328250 :=
  enlarge_seeds (n:=23) (ws:=words57750) level57750 ok (by decide) (by decide) (by decide) step57750
theorem fallback : checkGen 1328250 397 = true := check_of_cover (by decide) level1328250
#print axioms fallback
end Q1328250
namespace Q1325940
abbrev gs := gensFor 1325940 397 1325940
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1325940 gs 1 := initial_cover _ _
theorem level4 : Covers 1325940 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1325940 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 1325940 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level2940 : Covers 1325940 gs 2940 :=
  enlarge_seeds (n:=49) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level32340 : Covers 1325940 gs 32340 :=
  enlarge_seeds (n:=11) (ws:=words2940) level2940 ok (by decide) (by decide) (by decide) step2940
theorem level1325940 : Covers 1325940 gs 1325940 :=
  enlarge_seeds (n:=41) (ws:=words32340) level32340 ok (by decide) (by decide) (by decide) step32340
theorem fallback : checkGen 1325940 397 = true := check_of_cover (by decide) level1325940
#print axioms fallback
end Q1325940
namespace Q1318590
abbrev gs := gensFor 1318590 397 1318590
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1318590 gs 1 := initial_cover _ _
theorem level2 : Covers 1318590 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 1318590 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 1318590 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level4410 : Covers 1318590 gs 4410 :=
  enlarge_seeds (n:=49) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level57330 : Covers 1318590 gs 57330 :=
  enlarge_seeds (n:=13) (ws:=words4410) level4410 ok (by decide) (by decide) (by decide) step4410
theorem level1318590 : Covers 1318590 gs 1318590 :=
  enlarge_seeds (n:=23) (ws:=words57330) level57330 ok (by decide) (by decide) (by decide) step57330
theorem fallback : checkGen 1318590 397 = true := check_of_cover (by decide) level1318590
#print axioms fallback
end Q1318590
namespace Q1328040
abbrev gs := gensFor 1328040 397 1328040
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1328040 gs 1 := initial_cover _ _
theorem level8 : Covers 1328040 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level72 : Covers 1328040 gs 72 :=
  enlarge_seeds (n:=9) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level360 : Covers 1328040 gs 360 :=
  enlarge_seeds (n:=5) (ws:=words72) level72 ok (by decide) (by decide) (by decide) step72
theorem level2520 : Covers 1328040 gs 2520 :=
  enlarge_seeds (n:=7) (ws:=words360) level360 ok (by decide) (by decide) (by decide) step360
theorem level42840 : Covers 1328040 gs 42840 :=
  enlarge_seeds (n:=17) (ws:=words2520) level2520 ok (by decide) (by decide) (by decide) step2520
theorem level1328040 : Covers 1328040 gs 1328040 :=
  enlarge_seeds (n:=31) (ws:=words42840) level42840 ok (by decide) (by decide) (by decide) step42840
theorem fallback : checkGen 1328040 397 = true := check_of_cover (by decide) level1328040
#print axioms fallback
end Q1328040
namespace Q1351350
abbrev gs := gensFor 1351350 398 1351350
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1351350 gs 1 := initial_cover _ _
theorem level2 : Covers 1351350 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level54 : Covers 1351350 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level1350 : Covers 1351350 gs 1350 :=
  enlarge_seeds (n:=25) (ws:=words54) level54 ok (by decide) (by decide) (by decide) step54
theorem level9450 : Covers 1351350 gs 9450 :=
  enlarge_seeds (n:=7) (ws:=words1350) level1350 ok (by decide) (by decide) (by decide) step1350
theorem level103950 : Covers 1351350 gs 103950 :=
  enlarge_seeds (n:=11) (ws:=words9450) level9450 ok (by decide) (by decide) (by decide) step9450
theorem level1351350 : Covers 1351350 gs 1351350 :=
  enlarge_seeds (n:=13) (ws:=words103950) level103950 ok (by decide) (by decide) (by decide) step103950
theorem fallback : checkGen 1351350 398 = true := check_of_cover (by decide) level1351350
#print axioms fallback
end Q1351350
namespace Q1360590
abbrev gs := gensFor 1360590 398 1360590
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1360590 gs 1 := initial_cover _ _
theorem level2 : Covers 1360590 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1360590 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1360590 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1360590 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 1360590 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level43890 : Covers 1360590 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level1360590 : Covers 1360590 gs 1360590 :=
  enlarge_seeds (n:=31) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) step43890
theorem fallback : checkGen 1360590 398 = true := check_of_cover (by decide) level1360590
#print axioms fallback
end Q1360590
namespace Q1339800
abbrev gs := gensFor 1339800 398 1339800
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1339800 gs 1 := initial_cover _ _
theorem level8 : Covers 1339800 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 1339800 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level600 : Covers 1339800 gs 600 :=
  enlarge_seeds (n:=25) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level4200 : Covers 1339800 gs 4200 :=
  enlarge_seeds (n:=7) (ws:=words600) level600 ok (by decide) (by decide) (by decide) step600
theorem level46200 : Covers 1339800 gs 46200 :=
  enlarge_seeds (n:=11) (ws:=words4200) level4200 ok (by decide) (by decide) (by decide) step4200
theorem level1339800 : Covers 1339800 gs 1339800 :=
  enlarge_seeds (n:=29) (ws:=words46200) level46200 ok (by decide) (by decide) (by decide) step46200
theorem fallback : checkGen 1339800 398 = true := check_of_cover (by decide) level1339800
#print axioms fallback
end Q1339800
namespace Q1346730
abbrev gs := gensFor 1346730 398 1346730
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1346730 gs 1 := initial_cover _ _
theorem level2 : Covers 1346730 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1346730 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1346730 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1346730 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level25410 : Covers 1346730 gs 25410 :=
  enlarge_seeds (n:=121) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level1346730 : Covers 1346730 gs 1346730 :=
  enlarge_seeds (n:=53) (ws:=words25410) level25410 ok (by decide) (by decide) (by decide) step25410
theorem fallback : checkGen 1346730 398 = true := check_of_cover (by decide) level1346730
#print axioms fallback
end Q1346730
end FM06.Lower.C4
