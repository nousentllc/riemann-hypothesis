import SeedLift
import SeedNumeric4_00
namespace FM06.Lower.C4
open FM06.Search Ankeny.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q1051050
abbrev gs := gensFor 1051050 384 1051050
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1051050 gs 1 := initial_cover _ _
theorem level2 : Covers 1051050 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1051050 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level150 : Covers 1051050 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level7350 : Covers 1051050 gs 7350 :=
  enlarge_seeds (n:=49) (ws:=words150) level150 ok (by decide) (by decide) (by decide) step150
theorem level80850 : Covers 1051050 gs 80850 :=
  enlarge_seeds (n:=11) (ws:=words7350) level7350 ok (by decide) (by decide) (by decide) step7350
theorem level1051050 : Covers 1051050 gs 1051050 :=
  enlarge_seeds (n:=13) (ws:=words80850) level80850 ok (by decide) (by decide) (by decide) step80850
theorem fallback : checkGen 1051050 384 = true := check_of_cover (by decide) level1051050
#print axioms fallback
end Q1051050
namespace Q1060290
abbrev gs := gensFor 1060290 384 1060290
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1060290 gs 1 := initial_cover _ _
theorem level2 : Covers 1060290 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level162 : Covers 1060290 gs 162 :=
  enlarge_seeds (n:=81) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level810 : Covers 1060290 gs 810 :=
  enlarge_seeds (n:=5) (ws:=words162) level162 ok (by decide) (by decide) (by decide) step162
theorem level5670 : Covers 1060290 gs 5670 :=
  enlarge_seeds (n:=7) (ws:=words810) level810 ok (by decide) (by decide) (by decide) step810
theorem level62370 : Covers 1060290 gs 62370 :=
  enlarge_seeds (n:=11) (ws:=words5670) level5670 ok (by decide) (by decide) (by decide) step5670
theorem level1060290 : Covers 1060290 gs 1060290 :=
  enlarge_seeds (n:=17) (ws:=words62370) level62370 ok (by decide) (by decide) (by decide) step62370
theorem fallback : checkGen 1060290 384 = true := check_of_cover (by decide) level1060290
#print axioms fallback
end Q1060290
namespace Q1053360
abbrev gs := gensFor 1053360 384 1053360
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1053360 gs 1 := initial_cover _ _
theorem level16 : Covers 1053360 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level144 : Covers 1053360 gs 144 :=
  enlarge_seeds (n:=9) (ws:=words16) level16 ok (by decide) (by decide) (by decide) step16
theorem level720 : Covers 1053360 gs 720 :=
  enlarge_seeds (n:=5) (ws:=words144) level144 ok (by decide) (by decide) (by decide) step144
theorem level5040 : Covers 1053360 gs 5040 :=
  enlarge_seeds (n:=7) (ws:=words720) level720 ok (by decide) (by decide) (by decide) step720
theorem level55440 : Covers 1053360 gs 55440 :=
  enlarge_seeds (n:=11) (ws:=words5040) level5040 ok (by decide) (by decide) (by decide) step5040
theorem level1053360 : Covers 1053360 gs 1053360 :=
  enlarge_seeds (n:=19) (ws:=words55440) level55440 ok (by decide) (by decide) (by decide) step55440
theorem fallback : checkGen 1053360 384 = true := check_of_cover (by decide) level1053360
#print axioms fallback
end Q1053360
namespace Q1056510
abbrev gs := gensFor 1056510 384 1056510
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1056510 gs 1 := initial_cover _ _
theorem level2 : Covers 1056510 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level54 : Covers 1056510 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level270 : Covers 1056510 gs 270 :=
  enlarge_seeds (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) step54
theorem level1890 : Covers 1056510 gs 1890 :=
  enlarge_seeds (n:=7) (ws:=words270) level270 ok (by decide) (by decide) (by decide) step270
theorem level24570 : Covers 1056510 gs 24570 :=
  enlarge_seeds (n:=13) (ws:=words1890) level1890 ok (by decide) (by decide) (by decide) step1890
theorem level1056510 : Covers 1056510 gs 1056510 :=
  enlarge_seeds (n:=43) (ws:=words24570) level24570 ok (by decide) (by decide) (by decide) step24570
theorem fallback : checkGen 1056510 384 = true := check_of_cover (by decide) level1056510
#print axioms fallback
end Q1056510
namespace Q1059240
abbrev gs := gensFor 1059240 384 1059240
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1059240 gs 1 := initial_cover _ _
theorem level8 : Covers 1059240 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 1059240 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 1059240 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level840 : Covers 1059240 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level10920 : Covers 1059240 gs 10920 :=
  enlarge_seeds (n:=13) (ws:=words840) level840 ok (by decide) (by decide) (by decide) step840
theorem level1059240 : Covers 1059240 gs 1059240 :=
  enlarge_seeds (n:=97) (ws:=words10920) level10920 ok (by decide) (by decide) (by decide) step10920
theorem fallback : checkGen 1059240 384 = true := check_of_cover (by decide) level1059240
#print axioms fallback
end Q1059240
namespace Q1056720
abbrev gs := gensFor 1056720 384 1056720
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1056720 gs 1 := initial_cover _ _
theorem level16 : Covers 1056720 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level48 : Covers 1056720 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) step16
theorem level240 : Covers 1056720 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) step48
theorem level1680 : Covers 1056720 gs 1680 :=
  enlarge_seeds (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) step240
theorem level28560 : Covers 1056720 gs 28560 :=
  enlarge_seeds (n:=17) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) step1680
theorem level1056720 : Covers 1056720 gs 1056720 :=
  enlarge_seeds (n:=37) (ws:=words28560) level28560 ok (by decide) (by decide) (by decide) step28560
theorem fallback : checkGen 1056720 384 = true := check_of_cover (by decide) level1056720
#print axioms fallback
end Q1056720
namespace Q1053150
abbrev gs := gensFor 1053150 384 1053150
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1053150 gs 1 := initial_cover _ _
theorem level2 : Covers 1053150 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1053150 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level150 : Covers 1053150 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1050 : Covers 1053150 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) step150
theorem level17850 : Covers 1053150 gs 17850 :=
  enlarge_seeds (n:=17) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) step1050
theorem level1053150 : Covers 1053150 gs 1053150 :=
  enlarge_seeds (n:=59) (ws:=words17850) level17850 ok (by decide) (by decide) (by decide) step17850
theorem fallback : checkGen 1053150 384 = true := check_of_cover (by decide) level1053150
#print axioms fallback
end Q1053150
namespace Q1059630
abbrev gs := gensFor 1059630 384 1059630
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1059630 gs 1 := initial_cover _ _
theorem level2 : Covers 1059630 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1059630 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1059630 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level330 : Covers 1059630 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level55770 : Covers 1059630 gs 55770 :=
  enlarge_seeds (n:=169) (ws:=words330) level330 ok (by decide) (by decide) (by decide) step330
theorem level1059630 : Covers 1059630 gs 1059630 :=
  enlarge_seeds (n:=19) (ws:=words55770) level55770 ok (by decide) (by decide) (by decide) step55770
theorem fallback : checkGen 1059630 384 = true := check_of_cover (by decide) level1059630
#print axioms fallback
end Q1059630
namespace Q1062600
abbrev gs := gensFor 1062600 385 1062600
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1062600 gs 1 := initial_cover _ _
theorem level8 : Covers 1062600 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 1062600 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level600 : Covers 1062600 gs 600 :=
  enlarge_seeds (n:=25) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level4200 : Covers 1062600 gs 4200 :=
  enlarge_seeds (n:=7) (ws:=words600) level600 ok (by decide) (by decide) (by decide) step600
theorem level46200 : Covers 1062600 gs 46200 :=
  enlarge_seeds (n:=11) (ws:=words4200) level4200 ok (by decide) (by decide) (by decide) step4200
theorem level1062600 : Covers 1062600 gs 1062600 :=
  enlarge_seeds (n:=23) (ws:=words46200) level46200 ok (by decide) (by decide) (by decide) step46200
theorem fallback : checkGen 1062600 385 = true := check_of_cover (by decide) level1062600
#print axioms fallback
end Q1062600
namespace Q1071840
abbrev gs := gensFor 1071840 385 1071840
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1071840 gs 1 := initial_cover _ _
theorem level32 : Covers 1071840 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level96 : Covers 1071840 gs 96 :=
  enlarge_seeds (n:=3) (ws:=words32) level32 ok (by decide) (by decide) (by decide) step32
theorem level480 : Covers 1071840 gs 480 :=
  enlarge_seeds (n:=5) (ws:=words96) level96 ok (by decide) (by decide) (by decide) step96
theorem level3360 : Covers 1071840 gs 3360 :=
  enlarge_seeds (n:=7) (ws:=words480) level480 ok (by decide) (by decide) (by decide) step480
theorem level36960 : Covers 1071840 gs 36960 :=
  enlarge_seeds (n:=11) (ws:=words3360) level3360 ok (by decide) (by decide) (by decide) step3360
theorem level1071840 : Covers 1071840 gs 1071840 :=
  enlarge_seeds (n:=29) (ws:=words36960) level36960 ok (by decide) (by decide) (by decide) step36960
theorem fallback : checkGen 1071840 385 = true := check_of_cover (by decide) level1071840
#print axioms fallback
end Q1071840
namespace Q1074150
abbrev gs := gensFor 1074150 385 1074150
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1074150 gs 1 := initial_cover _ _
theorem level2 : Covers 1074150 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 1074150 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level450 : Covers 1074150 gs 450 :=
  enlarge_seeds (n:=25) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level3150 : Covers 1074150 gs 3150 :=
  enlarge_seeds (n:=7) (ws:=words450) level450 ok (by decide) (by decide) (by decide) step450
theorem level34650 : Covers 1074150 gs 34650 :=
  enlarge_seeds (n:=11) (ws:=words3150) level3150 ok (by decide) (by decide) (by decide) step3150
theorem level1074150 : Covers 1074150 gs 1074150 :=
  enlarge_seeds (n:=31) (ws:=words34650) level34650 ok (by decide) (by decide) (by decide) step34650
theorem fallback : checkGen 1074150 385 = true := check_of_cover (by decide) level1074150
#print axioms fallback
end Q1074150
namespace Q1067430
abbrev gs := gensFor 1067430 385 1067430
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1067430 gs 1 := initial_cover _ _
theorem level2 : Covers 1067430 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1067430 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1067430 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1067430 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 1067430 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level46410 : Covers 1067430 gs 46410 :=
  enlarge_seeds (n:=17) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level1067430 : Covers 1067430 gs 1067430 :=
  enlarge_seeds (n:=23) (ws:=words46410) level46410 ok (by decide) (by decide) (by decide) step46410
theorem fallback : checkGen 1067430 385 = true := check_of_cover (by decide) level1067430
#print axioms fallback
end Q1067430
namespace Q1078350
abbrev gs := gensFor 1078350 385 1078350
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1078350 gs 1 := initial_cover _ _
theorem level2 : Covers 1078350 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1078350 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level150 : Covers 1078350 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1050 : Covers 1078350 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) step150
theorem level13650 : Covers 1078350 gs 13650 :=
  enlarge_seeds (n:=13) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) step1050
theorem level1078350 : Covers 1078350 gs 1078350 :=
  enlarge_seeds (n:=79) (ws:=words13650) level13650 ok (by decide) (by decide) (by decide) step13650
theorem fallback : checkGen 1078350 385 = true := check_of_cover (by decide) level1078350
#print axioms fallback
end Q1078350
namespace Q1074570
abbrev gs := gensFor 1074570 385 1074570
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1074570 gs 1 := initial_cover _ _
theorem level2 : Covers 1074570 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1074570 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1074570 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1470 : Covers 1074570 gs 1470 :=
  enlarge_seeds (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level24990 : Covers 1074570 gs 24990 :=
  enlarge_seeds (n:=17) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) step1470
theorem level1074570 : Covers 1074570 gs 1074570 :=
  enlarge_seeds (n:=43) (ws:=words24990) level24990 ok (by decide) (by decide) (by decide) step24990
theorem fallback : checkGen 1074570 385 = true := check_of_cover (by decide) level1074570
#print axioms fallback
end Q1074570
namespace Q1072260
abbrev gs := gensFor 1072260 385 1072260
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1072260 gs 1 := initial_cover _ _
theorem level4 : Covers 1072260 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level36 : Covers 1072260 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level180 : Covers 1072260 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) step36
theorem level1260 : Covers 1072260 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) step180
theorem level28980 : Covers 1072260 gs 28980 :=
  enlarge_seeds (n:=23) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) step1260
theorem level1072260 : Covers 1072260 gs 1072260 :=
  enlarge_seeds (n:=37) (ws:=words28980) level28980 ok (by decide) (by decide) (by decide) step28980
theorem fallback : checkGen 1072260 385 = true := check_of_cover (by decide) level1072260
#print axioms fallback
end Q1072260
namespace Q1063920
abbrev gs := gensFor 1063920 385 1063920
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1063920 gs 1 := initial_cover _ _
theorem level16 : Covers 1063920 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level48 : Covers 1063920 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) step16
theorem level240 : Covers 1063920 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) step48
theorem level2640 : Covers 1063920 gs 2640 :=
  enlarge_seeds (n:=11) (ws:=words240) level240 ok (by decide) (by decide) (by decide) step240
theorem level34320 : Covers 1063920 gs 34320 :=
  enlarge_seeds (n:=13) (ws:=words2640) level2640 ok (by decide) (by decide) (by decide) step2640
theorem level1063920 : Covers 1063920 gs 1063920 :=
  enlarge_seeds (n:=31) (ws:=words34320) level34320 ok (by decide) (by decide) (by decide) step34320
theorem fallback : checkGen 1063920 385 = true := check_of_cover (by decide) level1063920
#print axioms fallback
end Q1063920
namespace Q1065900
abbrev gs := gensFor 1065900 385 1065900
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1065900 gs 1 := initial_cover _ _
theorem level4 : Covers 1065900 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1065900 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level300 : Covers 1065900 gs 300 :=
  enlarge_seeds (n:=25) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level3300 : Covers 1065900 gs 3300 :=
  enlarge_seeds (n:=11) (ws:=words300) level300 ok (by decide) (by decide) (by decide) step300
theorem level56100 : Covers 1065900 gs 56100 :=
  enlarge_seeds (n:=17) (ws:=words3300) level3300 ok (by decide) (by decide) (by decide) step3300
theorem level1065900 : Covers 1065900 gs 1065900 :=
  enlarge_seeds (n:=19) (ws:=words56100) level56100 ok (by decide) (by decide) (by decide) step56100
theorem fallback : checkGen 1065900 385 = true := check_of_cover (by decide) level1065900
#print axioms fallback
end Q1065900
namespace Q1081080
abbrev gs := gensFor 1081080 386 1081080
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1081080 gs 1 := initial_cover _ _
theorem level8 : Covers 1081080 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level216 : Covers 1081080 gs 216 :=
  enlarge_seeds (n:=27) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level1080 : Covers 1081080 gs 1080 :=
  enlarge_seeds (n:=5) (ws:=words216) level216 ok (by decide) (by decide) (by decide) step216
theorem level7560 : Covers 1081080 gs 7560 :=
  enlarge_seeds (n:=7) (ws:=words1080) level1080 ok (by decide) (by decide) (by decide) step1080
theorem level83160 : Covers 1081080 gs 83160 :=
  enlarge_seeds (n:=11) (ws:=words7560) level7560 ok (by decide) (by decide) (by decide) step7560
theorem level1081080 : Covers 1081080 gs 1081080 :=
  enlarge_seeds (n:=13) (ws:=words83160) level83160 ok (by decide) (by decide) (by decide) step83160
theorem fallback : checkGen 1081080 386 = true := check_of_cover (by decide) level1081080
#print axioms fallback
end Q1081080
namespace Q1099560
abbrev gs := gensFor 1099560 386 1099560
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1099560 gs 1 := initial_cover _ _
theorem level8 : Covers 1099560 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 1099560 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 1099560 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level5880 : Covers 1099560 gs 5880 :=
  enlarge_seeds (n:=49) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level64680 : Covers 1099560 gs 64680 :=
  enlarge_seeds (n:=11) (ws:=words5880) level5880 ok (by decide) (by decide) (by decide) step5880
theorem level1099560 : Covers 1099560 gs 1099560 :=
  enlarge_seeds (n:=17) (ws:=words64680) level64680 ok (by decide) (by decide) (by decide) step64680
theorem fallback : checkGen 1099560 386 = true := check_of_cover (by decide) level1099560
#print axioms fallback
end Q1099560
namespace Q1097250
abbrev gs := gensFor 1097250 386 1097250
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1097250 gs 1 := initial_cover _ _
theorem level2 : Covers 1097250 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1097250 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level750 : Covers 1097250 gs 750 :=
  enlarge_seeds (n:=125) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level5250 : Covers 1097250 gs 5250 :=
  enlarge_seeds (n:=7) (ws:=words750) level750 ok (by decide) (by decide) (by decide) step750
theorem level57750 : Covers 1097250 gs 57750 :=
  enlarge_seeds (n:=11) (ws:=words5250) level5250 ok (by decide) (by decide) (by decide) step5250
theorem level1097250 : Covers 1097250 gs 1097250 :=
  enlarge_seeds (n:=19) (ws:=words57750) level57750 ok (by decide) (by decide) (by decide) step57750
theorem fallback : checkGen 1097250 386 = true := check_of_cover (by decide) level1097250
#print axioms fallback
end Q1097250
namespace Q1092630
abbrev gs := gensFor 1092630 386 1092630
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1092630 gs 1 := initial_cover _ _
theorem level2 : Covers 1092630 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1092630 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1092630 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1092630 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level25410 : Covers 1092630 gs 25410 :=
  enlarge_seeds (n:=121) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level1092630 : Covers 1092630 gs 1092630 :=
  enlarge_seeds (n:=43) (ws:=words25410) level25410 ok (by decide) (by decide) (by decide) step25410
theorem fallback : checkGen 1092630 386 = true := check_of_cover (by decide) level1092630
#print axioms fallback
end Q1092630
namespace Q1085700
abbrev gs := gensFor 1085700 386 1085700
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1085700 gs 1 := initial_cover _ _
theorem level4 : Covers 1085700 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1085700 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level300 : Covers 1085700 gs 300 :=
  enlarge_seeds (n:=25) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level2100 : Covers 1085700 gs 2100 :=
  enlarge_seeds (n:=7) (ws:=words300) level300 ok (by decide) (by decide) (by decide) step300
theorem level23100 : Covers 1085700 gs 23100 :=
  enlarge_seeds (n:=11) (ws:=words2100) level2100 ok (by decide) (by decide) (by decide) step2100
theorem level1085700 : Covers 1085700 gs 1085700 :=
  enlarge_seeds (n:=47) (ws:=words23100) level23100 ok (by decide) (by decide) (by decide) step23100
theorem fallback : checkGen 1085700 386 = true := check_of_cover (by decide) level1085700
#print axioms fallback
end Q1085700
namespace Q1090320
abbrev gs := gensFor 1090320 386 1090320
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1090320 gs 1 := initial_cover _ _
theorem level16 : Covers 1090320 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level48 : Covers 1090320 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) step16
theorem level240 : Covers 1090320 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) step48
theorem level1680 : Covers 1090320 gs 1680 :=
  enlarge_seeds (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) step240
theorem level18480 : Covers 1090320 gs 18480 :=
  enlarge_seeds (n:=11) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) step1680
theorem level1090320 : Covers 1090320 gs 1090320 :=
  enlarge_seeds (n:=59) (ws:=words18480) level18480 ok (by decide) (by decide) (by decide) step18480
theorem fallback : checkGen 1090320 386 = true := check_of_cover (by decide) level1090320
#print axioms fallback
end Q1090320
namespace Q1083390
abbrev gs := gensFor 1083390 386 1083390
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1083390 gs 1 := initial_cover _ _
theorem level2 : Covers 1083390 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1083390 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1083390 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1470 : Covers 1083390 gs 1470 :=
  enlarge_seeds (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level16170 : Covers 1083390 gs 16170 :=
  enlarge_seeds (n:=11) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) step1470
theorem level1083390 : Covers 1083390 gs 1083390 :=
  enlarge_seeds (n:=67) (ws:=words16170) level16170 ok (by decide) (by decide) (by decide) step16170
theorem fallback : checkGen 1083390 386 = true := check_of_cover (by decide) level1083390
#print axioms fallback
end Q1083390
namespace Q1094940
abbrev gs := gensFor 1094940 386 1094940
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1094940 gs 1 := initial_cover _ _
theorem level4 : Covers 1094940 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level36 : Covers 1094940 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level180 : Covers 1094940 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) step36
theorem level1260 : Covers 1094940 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) step180
theorem level13860 : Covers 1094940 gs 13860 :=
  enlarge_seeds (n:=11) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) step1260
theorem level1094940 : Covers 1094940 gs 1094940 :=
  enlarge_seeds (n:=79) (ws:=words13860) level13860 ok (by decide) (by decide) (by decide) step13860
theorem fallback : checkGen 1094940 386 = true := check_of_cover (by decide) level1094940
#print axioms fallback
end Q1094940
namespace Q1088010
abbrev gs := gensFor 1088010 386 1088010
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1088010 gs 1 := initial_cover _ _
theorem level2 : Covers 1088010 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 1088010 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 1088010 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 1088010 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level6930 : Covers 1088010 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level1088010 : Covers 1088010 gs 1088010 :=
  enlarge_seeds (n:=157) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) step6930
theorem fallback : checkGen 1088010 386 = true := check_of_cover (by decide) level1088010
#print axioms fallback
end Q1088010
namespace Q1089270
abbrev gs := gensFor 1089270 386 1089270
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1089270 gs 1 := initial_cover _ _
theorem level2 : Covers 1089270 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 1089270 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 1089270 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level4410 : Covers 1089270 gs 4410 :=
  enlarge_seeds (n:=49) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level57330 : Covers 1089270 gs 57330 :=
  enlarge_seeds (n:=13) (ws:=words4410) level4410 ok (by decide) (by decide) (by decide) step4410
theorem level1089270 : Covers 1089270 gs 1089270 :=
  enlarge_seeds (n:=19) (ws:=words57330) level57330 ok (by decide) (by decide) (by decide) step57330
theorem fallback : checkGen 1089270 386 = true := check_of_cover (by decide) level1089270
#print axioms fallback
end Q1089270
namespace Q1100190
abbrev gs := gensFor 1100190 386 1100190
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1100190 gs 1 := initial_cover _ _
theorem level2 : Covers 1100190 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1100190 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1100190 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1100190 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level35490 : Covers 1100190 gs 35490 :=
  enlarge_seeds (n:=169) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level1100190 : Covers 1100190 gs 1100190 :=
  enlarge_seeds (n:=31) (ws:=words35490) level35490 ok (by decide) (by decide) (by decide) step35490
theorem fallback : checkGen 1100190 386 = true := check_of_cover (by decide) level1100190
#print axioms fallback
end Q1100190
end FM06.Lower.C4
