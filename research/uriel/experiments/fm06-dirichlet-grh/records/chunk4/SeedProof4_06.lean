import SeedLift
import SeedNumeric4_06
namespace FM06.Lower.C4
open FM06.Search Ankeny.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q1441440
abbrev gs := gensFor 1441440 402 1441440
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1441440 gs 1 := initial_cover _ _
theorem level32 : Covers 1441440 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level288 : Covers 1441440 gs 288 :=
  enlarge_seeds (n:=9) (ws:=words32) level32 ok (by decide) (by decide) (by decide) step32
theorem level1440 : Covers 1441440 gs 1440 :=
  enlarge_seeds (n:=5) (ws:=words288) level288 ok (by decide) (by decide) (by decide) step288
theorem level10080 : Covers 1441440 gs 10080 :=
  enlarge_seeds (n:=7) (ws:=words1440) level1440 ok (by decide) (by decide) (by decide) step1440
theorem level110880 : Covers 1441440 gs 110880 :=
  enlarge_seeds (n:=11) (ws:=words10080) level10080 ok (by decide) (by decide) (by decide) step10080
theorem level1441440 : Covers 1441440 gs 1441440 :=
  enlarge_seeds (n:=13) (ws:=words110880) level110880 ok (by decide) (by decide) (by decide) step110880
theorem fallback : checkGen 1441440 402 = true := check_of_cover (by decide) level1441440
#print axioms fallback
end Q1441440
namespace Q1452990
abbrev gs := gensFor 1452990 402 1452990
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1452990 gs 1 := initial_cover _ _
theorem level2 : Covers 1452990 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1452990 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1452990 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1452990 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 1452990 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level39270 : Covers 1452990 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level1452990 : Covers 1452990 gs 1452990 :=
  enlarge_seeds (n:=37) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) step39270
theorem fallback : checkGen 1452990 402 = true := check_of_cover (by decide) level1452990
#print axioms fallback
end Q1452990
namespace Q1448370
abbrev gs := gensFor 1448370 402 1448370
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1448370 gs 1 := initial_cover _ _
theorem level2 : Covers 1448370 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 1448370 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 1448370 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 1448370 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level76230 : Covers 1448370 gs 76230 :=
  enlarge_seeds (n:=121) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level1448370 : Covers 1448370 gs 1448370 :=
  enlarge_seeds (n:=19) (ws:=words76230) level76230 ok (by decide) (by decide) (by decide) step76230
theorem fallback : checkGen 1448370 402 = true := check_of_cover (by decide) level1448370
#print axioms fallback
end Q1448370
namespace Q1438710
abbrev gs := gensFor 1438710 402 1438710
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1438710 gs 1 := initial_cover _ _
theorem level2 : Covers 1438710 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1438710 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1438710 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1438710 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 1438710 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level46410 : Covers 1438710 gs 46410 :=
  enlarge_seeds (n:=17) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level1438710 : Covers 1438710 gs 1438710 :=
  enlarge_seeds (n:=31) (ws:=words46410) level46410 ok (by decide) (by decide) (by decide) step46410
theorem fallback : checkGen 1438710 402 = true := check_of_cover (by decide) level1438710
#print axioms fallback
end Q1438710
namespace Q1452360
abbrev gs := gensFor 1452360 402 1452360
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1452360 gs 1 := initial_cover _ _
theorem level8 : Covers 1452360 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 1452360 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 1452360 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level5880 : Covers 1452360 gs 5880 :=
  enlarge_seeds (n:=49) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level76440 : Covers 1452360 gs 76440 :=
  enlarge_seeds (n:=13) (ws:=words5880) level5880 ok (by decide) (by decide) (by decide) step5880
theorem level1452360 : Covers 1452360 gs 1452360 :=
  enlarge_seeds (n:=19) (ws:=words76440) level76440 ok (by decide) (by decide) (by decide) step76440
theorem fallback : checkGen 1452360 402 = true := check_of_cover (by decide) level1452360
#print axioms fallback
end Q1452360
namespace Q1444170
abbrev gs := gensFor 1444170 402 1444170
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1444170 gs 1 := initial_cover _ _
theorem level2 : Covers 1444170 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1444170 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1444170 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1444170 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 1444170 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level1444170 : Covers 1444170 gs 1444170 :=
  enlarge_seeds (n:=529) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem fallback : checkGen 1444170 402 = true := check_of_cover (by decide) level1444170
#print axioms fallback
end Q1444170
namespace Q1455090
abbrev gs := gensFor 1455090 402 1455090
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1455090 gs 1 := initial_cover _ _
theorem level2 : Covers 1455090 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1455090 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1455090 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1455090 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level35490 : Covers 1455090 gs 35490 :=
  enlarge_seeds (n:=169) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level1455090 : Covers 1455090 gs 1455090 :=
  enlarge_seeds (n:=41) (ws:=words35490) level35490 ok (by decide) (by decide) (by decide) step35490
theorem fallback : checkGen 1455090 402 = true := check_of_cover (by decide) level1455090
#print axioms fallback
end Q1455090
namespace Q1458600
abbrev gs := gensFor 1458600 402 1458600
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1458600 gs 1 := initial_cover _ _
theorem level8 : Covers 1458600 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 1458600 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level600 : Covers 1458600 gs 600 :=
  enlarge_seeds (n:=25) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level6600 : Covers 1458600 gs 6600 :=
  enlarge_seeds (n:=11) (ws:=words600) level600 ok (by decide) (by decide) (by decide) step600
theorem level85800 : Covers 1458600 gs 85800 :=
  enlarge_seeds (n:=13) (ws:=words6600) level6600 ok (by decide) (by decide) (by decide) step6600
theorem level1458600 : Covers 1458600 gs 1458600 :=
  enlarge_seeds (n:=17) (ws:=words85800) level85800 ok (by decide) (by decide) (by decide) step85800
theorem fallback : checkGen 1458600 402 = true := check_of_cover (by decide) level1458600
#print axioms fallback
end Q1458600
namespace Q1471470
abbrev gs := gensFor 1471470 403 1471470
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1471470 gs 1 := initial_cover _ _
theorem level2 : Covers 1471470 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1471470 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1471470 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level10290 : Covers 1471470 gs 10290 :=
  enlarge_seeds (n:=343) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level113190 : Covers 1471470 gs 113190 :=
  enlarge_seeds (n:=11) (ws:=words10290) level10290 ok (by decide) (by decide) (by decide) step10290
theorem level1471470 : Covers 1471470 gs 1471470 :=
  enlarge_seeds (n:=13) (ws:=words113190) level113190 ok (by decide) (by decide) (by decide) step113190
theorem fallback : checkGen 1471470 403 = true := check_of_cover (by decide) level1471470
#print axioms fallback
end Q1471470
namespace Q1487640
abbrev gs := gensFor 1487640 403 1487640
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1487640 gs 1 := initial_cover _ _
theorem level8 : Covers 1487640 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 1487640 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 1487640 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level5880 : Covers 1487640 gs 5880 :=
  enlarge_seeds (n:=49) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level64680 : Covers 1487640 gs 64680 :=
  enlarge_seeds (n:=11) (ws:=words5880) level5880 ok (by decide) (by decide) (by decide) step5880
theorem level1487640 : Covers 1487640 gs 1487640 :=
  enlarge_seeds (n:=23) (ws:=words64680) level64680 ok (by decide) (by decide) (by decide) step64680
theorem fallback : checkGen 1487640 403 = true := check_of_cover (by decide) level1487640
#print axioms fallback
end Q1487640
namespace Q1473780
abbrev gs := gensFor 1473780 403 1473780
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1473780 gs 1 := initial_cover _ _
theorem level4 : Covers 1473780 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1473780 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 1473780 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 1473780 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level50820 : Covers 1473780 gs 50820 :=
  enlarge_seeds (n:=121) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level1473780 : Covers 1473780 gs 1473780 :=
  enlarge_seeds (n:=29) (ws:=words50820) level50820 ok (by decide) (by decide) (by decide) step50820
theorem fallback : checkGen 1473780 403 = true := check_of_cover (by decide) level1473780
#print axioms fallback
end Q1473780
namespace Q1469160
abbrev gs := gensFor 1469160 403 1469160
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1469160 gs 1 := initial_cover _ _
theorem level8 : Covers 1469160 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level72 : Covers 1469160 gs 72 :=
  enlarge_seeds (n:=9) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level360 : Covers 1469160 gs 360 :=
  enlarge_seeds (n:=5) (ws:=words72) level72 ok (by decide) (by decide) (by decide) step72
theorem level2520 : Covers 1469160 gs 2520 :=
  enlarge_seeds (n:=7) (ws:=words360) level360 ok (by decide) (by decide) (by decide) step360
theorem level27720 : Covers 1469160 gs 27720 :=
  enlarge_seeds (n:=11) (ws:=words2520) level2520 ok (by decide) (by decide) (by decide) step2520
theorem level1469160 : Covers 1469160 gs 1469160 :=
  enlarge_seeds (n:=53) (ws:=words27720) level27720 ok (by decide) (by decide) (by decide) step27720
theorem fallback : checkGen 1469160 403 = true := check_of_cover (by decide) level1469160
#print axioms fallback
end Q1469160
namespace Q1485120
abbrev gs := gensFor 1485120 403 1485120
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1485120 gs 1 := initial_cover _ _
theorem level64 : Covers 1485120 gs 64 :=
  enlarge_seeds (n:=64) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level192 : Covers 1485120 gs 192 :=
  enlarge_seeds (n:=3) (ws:=words64) level64 ok (by decide) (by decide) (by decide) step64
theorem level960 : Covers 1485120 gs 960 :=
  enlarge_seeds (n:=5) (ws:=words192) level192 ok (by decide) (by decide) (by decide) step192
theorem level6720 : Covers 1485120 gs 6720 :=
  enlarge_seeds (n:=7) (ws:=words960) level960 ok (by decide) (by decide) (by decide) step960
theorem level87360 : Covers 1485120 gs 87360 :=
  enlarge_seeds (n:=13) (ws:=words6720) level6720 ok (by decide) (by decide) (by decide) step6720
theorem level1485120 : Covers 1485120 gs 1485120 :=
  enlarge_seeds (n:=17) (ws:=words87360) level87360 ok (by decide) (by decide) (by decide) step87360
theorem fallback : checkGen 1485120 403 = true := check_of_cover (by decide) level1485120
#print axioms fallback
end Q1485120
namespace Q1477980
abbrev gs := gensFor 1477980 403 1477980
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1477980 gs 1 := initial_cover _ _
theorem level4 : Covers 1477980 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level108 : Covers 1477980 gs 108 :=
  enlarge_seeds (n:=27) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level540 : Covers 1477980 gs 540 :=
  enlarge_seeds (n:=5) (ws:=words108) level108 ok (by decide) (by decide) (by decide) step108
theorem level3780 : Covers 1477980 gs 3780 :=
  enlarge_seeds (n:=7) (ws:=words540) level540 ok (by decide) (by decide) (by decide) step540
theorem level64260 : Covers 1477980 gs 64260 :=
  enlarge_seeds (n:=17) (ws:=words3780) level3780 ok (by decide) (by decide) (by decide) step3780
theorem level1477980 : Covers 1477980 gs 1477980 :=
  enlarge_seeds (n:=23) (ws:=words64260) level64260 ok (by decide) (by decide) (by decide) step64260
theorem fallback : checkGen 1477980 403 = true := check_of_cover (by decide) level1477980
#print axioms fallback
end Q1477980
namespace Q1468320
abbrev gs := gensFor 1468320 403 1468320
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1468320 gs 1 := initial_cover _ _
theorem level32 : Covers 1468320 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level96 : Covers 1468320 gs 96 :=
  enlarge_seeds (n:=3) (ws:=words32) level32 ok (by decide) (by decide) (by decide) step32
theorem level480 : Covers 1468320 gs 480 :=
  enlarge_seeds (n:=5) (ws:=words96) level96 ok (by decide) (by decide) (by decide) step96
theorem level3360 : Covers 1468320 gs 3360 :=
  enlarge_seeds (n:=7) (ws:=words480) level480 ok (by decide) (by decide) (by decide) step480
theorem level63840 : Covers 1468320 gs 63840 :=
  enlarge_seeds (n:=19) (ws:=words3360) level3360 ok (by decide) (by decide) (by decide) step3360
theorem level1468320 : Covers 1468320 gs 1468320 :=
  enlarge_seeds (n:=23) (ws:=words63840) level63840 ok (by decide) (by decide) (by decide) step63840
theorem fallback : checkGen 1468320 403 = true := check_of_cover (by decide) level1468320
#print axioms fallback
end Q1468320
namespace Q1501500
abbrev gs := gensFor 1501500 404 1501500
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1501500 gs 1 := initial_cover _ _
theorem level4 : Covers 1501500 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1501500 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level1500 : Covers 1501500 gs 1500 :=
  enlarge_seeds (n:=125) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level10500 : Covers 1501500 gs 10500 :=
  enlarge_seeds (n:=7) (ws:=words1500) level1500 ok (by decide) (by decide) (by decide) step1500
theorem level115500 : Covers 1501500 gs 115500 :=
  enlarge_seeds (n:=11) (ws:=words10500) level10500 ok (by decide) (by decide) (by decide) step10500
theorem level1501500 : Covers 1501500 gs 1501500 :=
  enlarge_seeds (n:=13) (ws:=words115500) level115500 ok (by decide) (by decide) (by decide) step115500
theorem fallback : checkGen 1501500 404 = true := check_of_cover (by decide) level1501500
#print axioms fallback
end Q1501500
namespace Q1492260
abbrev gs := gensFor 1492260 404 1492260
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1492260 gs 1 := initial_cover _ _
theorem level4 : Covers 1492260 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1492260 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 1492260 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 1492260 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 1492260 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level78540 : Covers 1492260 gs 78540 :=
  enlarge_seeds (n:=17) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level1492260 : Covers 1492260 gs 1492260 :=
  enlarge_seeds (n:=19) (ws:=words78540) level78540 ok (by decide) (by decide) (by decide) step78540
theorem fallback : checkGen 1492260 404 = true := check_of_cover (by decide) level1492260
#print axioms fallback
end Q1492260
namespace Q1503810
abbrev gs := gensFor 1503810 404 1503810
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1503810 gs 1 := initial_cover _ _
theorem level2 : Covers 1503810 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 1503810 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 1503810 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level4410 : Covers 1503810 gs 4410 :=
  enlarge_seeds (n:=49) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level48510 : Covers 1503810 gs 48510 :=
  enlarge_seeds (n:=11) (ws:=words4410) level4410 ok (by decide) (by decide) (by decide) step4410
theorem level1503810 : Covers 1503810 gs 1503810 :=
  enlarge_seeds (n:=31) (ws:=words48510) level48510 ok (by decide) (by decide) (by decide) step48510
theorem fallback : checkGen 1503810 404 = true := check_of_cover (by decide) level1503810
#print axioms fallback
end Q1503810
namespace Q1489950
abbrev gs := gensFor 1489950 404 1489950
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1489950 gs 1 := initial_cover _ _
theorem level2 : Covers 1489950 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 1489950 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level450 : Covers 1489950 gs 450 :=
  enlarge_seeds (n:=25) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level3150 : Covers 1489950 gs 3150 :=
  enlarge_seeds (n:=7) (ws:=words450) level450 ok (by decide) (by decide) (by decide) step450
theorem level34650 : Covers 1489950 gs 34650 :=
  enlarge_seeds (n:=11) (ws:=words3150) level3150 ok (by decide) (by decide) (by decide) step3150
theorem level1489950 : Covers 1489950 gs 1489950 :=
  enlarge_seeds (n:=43) (ws:=words34650) level34650 ok (by decide) (by decide) (by decide) step34650
theorem fallback : checkGen 1489950 404 = true := check_of_cover (by decide) level1489950
#print axioms fallback
end Q1489950
namespace Q1504230
abbrev gs := gensFor 1504230 404 1504230
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1504230 gs 1 := initial_cover _ _
theorem level2 : Covers 1504230 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1504230 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1504230 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1504230 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 1504230 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level51870 : Covers 1504230 gs 51870 :=
  enlarge_seeds (n:=19) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level1504230 : Covers 1504230 gs 1504230 :=
  enlarge_seeds (n:=29) (ws:=words51870) level51870 ok (by decide) (by decide) (by decide) step51870
theorem fallback : checkGen 1504230 404 = true := check_of_cover (by decide) level1504230
#print axioms fallback
end Q1504230
namespace Q1506960
abbrev gs := gensFor 1506960 404 1506960
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1506960 gs 1 := initial_cover _ _
theorem level16 : Covers 1506960 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level144 : Covers 1506960 gs 144 :=
  enlarge_seeds (n:=9) (ws:=words16) level16 ok (by decide) (by decide) (by decide) step16
theorem level720 : Covers 1506960 gs 720 :=
  enlarge_seeds (n:=5) (ws:=words144) level144 ok (by decide) (by decide) (by decide) step144
theorem level5040 : Covers 1506960 gs 5040 :=
  enlarge_seeds (n:=7) (ws:=words720) level720 ok (by decide) (by decide) (by decide) step720
theorem level65520 : Covers 1506960 gs 65520 :=
  enlarge_seeds (n:=13) (ws:=words5040) level5040 ok (by decide) (by decide) (by decide) step5040
theorem level1506960 : Covers 1506960 gs 1506960 :=
  enlarge_seeds (n:=23) (ws:=words65520) level65520 ok (by decide) (by decide) (by decide) step65520
theorem fallback : checkGen 1506960 404 = true := check_of_cover (by decide) level1506960
#print axioms fallback
end Q1506960
namespace Q1531530
abbrev gs := gensFor 1531530 405 1531530
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1531530 gs 1 := initial_cover _ _
theorem level2 : Covers 1531530 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 1531530 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 1531530 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 1531530 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level6930 : Covers 1531530 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level90090 : Covers 1531530 gs 90090 :=
  enlarge_seeds (n:=13) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) step6930
theorem level1531530 : Covers 1531530 gs 1531530 :=
  enlarge_seeds (n:=17) (ws:=words90090) level90090 ok (by decide) (by decide) (by decide) step90090
theorem fallback : checkGen 1531530 405 = true := check_of_cover (by decide) level1531530
#print axioms fallback
end Q1531530
namespace Q1536150
abbrev gs := gensFor 1536150 405 1536150
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1536150 gs 1 := initial_cover _ _
theorem level2 : Covers 1536150 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1536150 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level150 : Covers 1536150 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level7350 : Covers 1536150 gs 7350 :=
  enlarge_seeds (n:=49) (ws:=words150) level150 ok (by decide) (by decide) (by decide) step150
theorem level80850 : Covers 1536150 gs 80850 :=
  enlarge_seeds (n:=11) (ws:=words7350) level7350 ok (by decide) (by decide) (by decide) step7350
theorem level1536150 : Covers 1536150 gs 1536150 :=
  enlarge_seeds (n:=19) (ws:=words80850) level80850 ok (by decide) (by decide) (by decide) step80850
theorem fallback : checkGen 1536150 405 = true := check_of_cover (by decide) level1536150
#print axioms fallback
end Q1536150
namespace Q1540770
abbrev gs := gensFor 1540770 405 1540770
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1540770 gs 1 := initial_cover _ _
theorem level2 : Covers 1540770 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1540770 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1540770 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1540770 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 1540770 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level53130 : Covers 1540770 gs 53130 :=
  enlarge_seeds (n:=23) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level1540770 : Covers 1540770 gs 1540770 :=
  enlarge_seeds (n:=29) (ws:=words53130) level53130 ok (by decide) (by decide) (by decide) step53130
theorem fallback : checkGen 1540770 405 = true := check_of_cover (by decide) level1540770
#print axioms fallback
end Q1540770
namespace Q1538460
abbrev gs := gensFor 1538460 405 1538460
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1538460 gs 1 := initial_cover _ _
theorem level4 : Covers 1538460 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level108 : Covers 1538460 gs 108 :=
  enlarge_seeds (n:=27) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level540 : Covers 1538460 gs 540 :=
  enlarge_seeds (n:=5) (ws:=words108) level108 ok (by decide) (by decide) (by decide) step108
theorem level3780 : Covers 1538460 gs 3780 :=
  enlarge_seeds (n:=7) (ws:=words540) level540 ok (by decide) (by decide) (by decide) step540
theorem level41580 : Covers 1538460 gs 41580 :=
  enlarge_seeds (n:=11) (ws:=words3780) level3780 ok (by decide) (by decide) (by decide) step3780
theorem level1538460 : Covers 1538460 gs 1538460 :=
  enlarge_seeds (n:=37) (ws:=words41580) level41580 ok (by decide) (by decide) (by decide) step41580
theorem fallback : checkGen 1538460 405 = true := check_of_cover (by decide) level1538460
#print axioms fallback
end Q1538460
namespace Q1515360
abbrev gs := gensFor 1515360 405 1515360
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1515360 gs 1 := initial_cover _ _
theorem level32 : Covers 1515360 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level96 : Covers 1515360 gs 96 :=
  enlarge_seeds (n:=3) (ws:=words32) level32 ok (by decide) (by decide) (by decide) step32
theorem level480 : Covers 1515360 gs 480 :=
  enlarge_seeds (n:=5) (ws:=words96) level96 ok (by decide) (by decide) (by decide) step96
theorem level3360 : Covers 1515360 gs 3360 :=
  enlarge_seeds (n:=7) (ws:=words480) level480 ok (by decide) (by decide) (by decide) step480
theorem level36960 : Covers 1515360 gs 36960 :=
  enlarge_seeds (n:=11) (ws:=words3360) level3360 ok (by decide) (by decide) (by decide) step3360
theorem level1515360 : Covers 1515360 gs 1515360 :=
  enlarge_seeds (n:=41) (ws:=words36960) level36960 ok (by decide) (by decide) (by decide) step36960
theorem fallback : checkGen 1515360 405 = true := check_of_cover (by decide) level1515360
#print axioms fallback
end Q1515360
namespace Q1519980
abbrev gs := gensFor 1519980 405 1519980
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1519980 gs 1 := initial_cover _ _
theorem level4 : Covers 1519980 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1519980 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 1519980 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level2940 : Covers 1519980 gs 2940 :=
  enlarge_seeds (n:=49) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level32340 : Covers 1519980 gs 32340 :=
  enlarge_seeds (n:=11) (ws:=words2940) level2940 ok (by decide) (by decide) (by decide) step2940
theorem level1519980 : Covers 1519980 gs 1519980 :=
  enlarge_seeds (n:=47) (ws:=words32340) level32340 ok (by decide) (by decide) (by decide) step32340
theorem fallback : checkGen 1519980 405 = true := check_of_cover (by decide) level1519980
#print axioms fallback
end Q1519980
namespace Q1523340
abbrev gs := gensFor 1523340 405 1523340
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1523340 gs 1 := initial_cover _ _
theorem level4 : Covers 1523340 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level108 : Covers 1523340 gs 108 :=
  enlarge_seeds (n:=27) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level540 : Covers 1523340 gs 540 :=
  enlarge_seeds (n:=5) (ws:=words108) level108 ok (by decide) (by decide) (by decide) step108
theorem level3780 : Covers 1523340 gs 3780 :=
  enlarge_seeds (n:=7) (ws:=words540) level540 ok (by decide) (by decide) (by decide) step540
theorem level49140 : Covers 1523340 gs 49140 :=
  enlarge_seeds (n:=13) (ws:=words3780) level3780 ok (by decide) (by decide) (by decide) step3780
theorem level1523340 : Covers 1523340 gs 1523340 :=
  enlarge_seeds (n:=31) (ws:=words49140) level49140 ok (by decide) (by decide) (by decide) step49140
theorem fallback : checkGen 1523340 405 = true := check_of_cover (by decide) level1523340
#print axioms fallback
end Q1523340
end FM06.Lower.C4
