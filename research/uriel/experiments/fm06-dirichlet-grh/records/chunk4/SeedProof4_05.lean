import SeedLift
import SeedNumeric4_05
namespace FM06.Lower.C4
open FM06.Search Ankeny.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q1362900
abbrev gs := gensFor 1362900 398 1362900
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1362900 gs 1 := initial_cover _ _
theorem level4 : Covers 1362900 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1362900 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level300 : Covers 1362900 gs 300 :=
  enlarge_seeds (n:=25) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level2100 : Covers 1362900 gs 2100 :=
  enlarge_seeds (n:=7) (ws:=words300) level300 ok (by decide) (by decide) (by decide) step300
theorem level23100 : Covers 1362900 gs 23100 :=
  enlarge_seeds (n:=11) (ws:=words2100) level2100 ok (by decide) (by decide) (by decide) step2100
theorem level1362900 : Covers 1362900 gs 1362900 :=
  enlarge_seeds (n:=59) (ws:=words23100) level23100 ok (by decide) (by decide) (by decide) step23100
theorem fallback : checkGen 1362900 398 = true := check_of_cover (by decide) level1362900
#print axioms fallback
end Q1362900
namespace Q1349040
abbrev gs := gensFor 1349040 398 1349040
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1349040 gs 1 := initial_cover _ _
theorem level16 : Covers 1349040 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level48 : Covers 1349040 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) step16
theorem level240 : Covers 1349040 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) step48
theorem level1680 : Covers 1349040 gs 1680 :=
  enlarge_seeds (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) step240
theorem level18480 : Covers 1349040 gs 18480 :=
  enlarge_seeds (n:=11) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) step1680
theorem level1349040 : Covers 1349040 gs 1349040 :=
  enlarge_seeds (n:=73) (ws:=words18480) level18480 ok (by decide) (by decide) (by decide) step18480
theorem fallback : checkGen 1349040 398 = true := check_of_cover (by decide) level1349040
#print axioms fallback
end Q1349040
namespace Q1345890
abbrev gs := gensFor 1345890 398 1345890
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1345890 gs 1 := initial_cover _ _
theorem level2 : Covers 1345890 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1345890 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1345890 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1345890 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 1345890 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level46410 : Covers 1345890 gs 46410 :=
  enlarge_seeds (n:=17) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level1345890 : Covers 1345890 gs 1345890 :=
  enlarge_seeds (n:=29) (ws:=words46410) level46410 ok (by decide) (by decide) (by decide) step46410
theorem fallback : checkGen 1345890 398 = true := check_of_cover (by decide) level1345890
#print axioms fallback
end Q1345890
namespace Q1348620
abbrev gs := gensFor 1348620 398 1348620
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1348620 gs 1 := initial_cover _ _
theorem level4 : Covers 1348620 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1348620 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 1348620 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 1348620 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level70980 : Covers 1348620 gs 70980 :=
  enlarge_seeds (n:=169) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level1348620 : Covers 1348620 gs 1348620 :=
  enlarge_seeds (n:=19) (ws:=words70980) level70980 ok (by decide) (by decide) (by decide) step70980
theorem fallback : checkGen 1348620 398 = true := check_of_cover (by decide) level1348620
#print axioms fallback
end Q1348620
namespace Q1354080
abbrev gs := gensFor 1354080 398 1354080
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1354080 gs 1 := initial_cover _ _
theorem level32 : Covers 1354080 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level96 : Covers 1354080 gs 96 :=
  enlarge_seeds (n:=3) (ws:=words32) level32 ok (by decide) (by decide) (by decide) step32
theorem level480 : Covers 1354080 gs 480 :=
  enlarge_seeds (n:=5) (ws:=words96) level96 ok (by decide) (by decide) (by decide) step96
theorem level3360 : Covers 1354080 gs 3360 :=
  enlarge_seeds (n:=7) (ws:=words480) level480 ok (by decide) (by decide) (by decide) step480
theorem level43680 : Covers 1354080 gs 43680 :=
  enlarge_seeds (n:=13) (ws:=words3360) level3360 ok (by decide) (by decide) (by decide) step3360
theorem level1354080 : Covers 1354080 gs 1354080 :=
  enlarge_seeds (n:=31) (ws:=words43680) level43680 ok (by decide) (by decide) (by decide) step43680
theorem fallback : checkGen 1354080 398 = true := check_of_cover (by decide) level1354080
#print axioms fallback
end Q1354080
namespace Q1343160
abbrev gs := gensFor 1343160 398 1343160
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1343160 gs 1 := initial_cover _ _
theorem level8 : Covers 1343160 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level72 : Covers 1343160 gs 72 :=
  enlarge_seeds (n:=9) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level360 : Covers 1343160 gs 360 :=
  enlarge_seeds (n:=5) (ws:=words72) level72 ok (by decide) (by decide) (by decide) step72
theorem level2520 : Covers 1343160 gs 2520 :=
  enlarge_seeds (n:=7) (ws:=words360) level360 ok (by decide) (by decide) (by decide) step360
theorem level32760 : Covers 1343160 gs 32760 :=
  enlarge_seeds (n:=13) (ws:=words2520) level2520 ok (by decide) (by decide) (by decide) step2520
theorem level1343160 : Covers 1343160 gs 1343160 :=
  enlarge_seeds (n:=41) (ws:=words32760) level32760 ok (by decide) (by decide) (by decide) step32760
theorem fallback : checkGen 1343160 398 = true := check_of_cover (by decide) level1343160
#print axioms fallback
end Q1343160
namespace Q1356600
abbrev gs := gensFor 1356600 398 1356600
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1356600 gs 1 := initial_cover _ _
theorem level8 : Covers 1356600 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 1356600 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level600 : Covers 1356600 gs 600 :=
  enlarge_seeds (n:=25) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level4200 : Covers 1356600 gs 4200 :=
  enlarge_seeds (n:=7) (ws:=words600) level600 ok (by decide) (by decide) (by decide) step600
theorem level71400 : Covers 1356600 gs 71400 :=
  enlarge_seeds (n:=17) (ws:=words4200) level4200 ok (by decide) (by decide) (by decide) step4200
theorem level1356600 : Covers 1356600 gs 1356600 :=
  enlarge_seeds (n:=19) (ws:=words71400) level71400 ok (by decide) (by decide) (by decide) step71400
theorem fallback : checkGen 1356600 398 = true := check_of_cover (by decide) level1356600
#print axioms fallback
end Q1356600
namespace Q1381380
abbrev gs := gensFor 1381380 399 1381380
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1381380 gs 1 := initial_cover _ _
theorem level4 : Covers 1381380 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1381380 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 1381380 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 1381380 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 1381380 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level60060 : Covers 1381380 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level1381380 : Covers 1381380 gs 1381380 :=
  enlarge_seeds (n:=23) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) step60060
theorem fallback : checkGen 1381380 399 = true := check_of_cover (by decide) level1381380
#print axioms fallback
end Q1381380
namespace Q1374450
abbrev gs := gensFor 1374450 399 1374450
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1374450 gs 1 := initial_cover _ _
theorem level2 : Covers 1374450 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1374450 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level150 : Covers 1374450 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level7350 : Covers 1374450 gs 7350 :=
  enlarge_seeds (n:=49) (ws:=words150) level150 ok (by decide) (by decide) (by decide) step150
theorem level80850 : Covers 1374450 gs 80850 :=
  enlarge_seeds (n:=11) (ws:=words7350) level7350 ok (by decide) (by decide) (by decide) step7350
theorem level1374450 : Covers 1374450 gs 1374450 :=
  enlarge_seeds (n:=17) (ws:=words80850) level80850 ok (by decide) (by decide) (by decide) step80850
theorem fallback : checkGen 1374450 399 = true := check_of_cover (by decide) level1374450
#print axioms fallback
end Q1374450
namespace Q1367520
abbrev gs := gensFor 1367520 399 1367520
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1367520 gs 1 := initial_cover _ _
theorem level32 : Covers 1367520 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level96 : Covers 1367520 gs 96 :=
  enlarge_seeds (n:=3) (ws:=words32) level32 ok (by decide) (by decide) (by decide) step32
theorem level480 : Covers 1367520 gs 480 :=
  enlarge_seeds (n:=5) (ws:=words96) level96 ok (by decide) (by decide) (by decide) step96
theorem level3360 : Covers 1367520 gs 3360 :=
  enlarge_seeds (n:=7) (ws:=words480) level480 ok (by decide) (by decide) (by decide) step480
theorem level36960 : Covers 1367520 gs 36960 :=
  enlarge_seeds (n:=11) (ws:=words3360) level3360 ok (by decide) (by decide) (by decide) step3360
theorem level1367520 : Covers 1367520 gs 1367520 :=
  enlarge_seeds (n:=37) (ws:=words36960) level36960 ok (by decide) (by decide) (by decide) step36960
theorem fallback : checkGen 1367520 399 = true := check_of_cover (by decide) level1367520
#print axioms fallback
end Q1367520
namespace Q1376550
abbrev gs := gensFor 1376550 399 1376550
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1376550 gs 1 := initial_cover _ _
theorem level2 : Covers 1376550 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 1376550 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level450 : Covers 1376550 gs 450 :=
  enlarge_seeds (n:=25) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level3150 : Covers 1376550 gs 3150 :=
  enlarge_seeds (n:=7) (ws:=words450) level450 ok (by decide) (by decide) (by decide) step450
theorem level59850 : Covers 1376550 gs 59850 :=
  enlarge_seeds (n:=19) (ws:=words3150) level3150 ok (by decide) (by decide) (by decide) step3150
theorem level1376550 : Covers 1376550 gs 1376550 :=
  enlarge_seeds (n:=23) (ws:=words59850) level59850 ok (by decide) (by decide) (by decide) step59850
theorem fallback : checkGen 1376550 399 = true := check_of_cover (by decide) level1376550
#print axioms fallback
end Q1376550
namespace Q1385670
abbrev gs := gensFor 1385670 399 1385670
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1385670 gs 1 := initial_cover _ _
theorem level2 : Covers 1385670 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1385670 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1385670 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level330 : Covers 1385670 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level4290 : Covers 1385670 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) step330
theorem level72930 : Covers 1385670 gs 72930 :=
  enlarge_seeds (n:=17) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) step4290
theorem level1385670 : Covers 1385670 gs 1385670 :=
  enlarge_seeds (n:=19) (ws:=words72930) level72930 ok (by decide) (by decide) (by decide) step72930
theorem fallback : checkGen 1385670 399 = true := check_of_cover (by decide) level1385670
#print axioms fallback
end Q1385670
namespace Q1411410
abbrev gs := gensFor 1411410 400 1411410
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1411410 gs 1 := initial_cover _ _
theorem level2 : Covers 1411410 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1411410 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1411410 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1411410 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 1411410 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level30030 : Covers 1411410 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level1411410 : Covers 1411410 gs 1411410 :=
  enlarge_seeds (n:=47) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) step30030
theorem fallback : checkGen 1411410 400 = true := check_of_cover (by decide) level1411410
#print axioms fallback
end Q1411410
namespace Q1404480
abbrev gs := gensFor 1404480 400 1404480
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1404480 gs 1 := initial_cover _ _
theorem level64 : Covers 1404480 gs 64 :=
  enlarge_seeds (n:=64) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level192 : Covers 1404480 gs 192 :=
  enlarge_seeds (n:=3) (ws:=words64) level64 ok (by decide) (by decide) (by decide) step64
theorem level960 : Covers 1404480 gs 960 :=
  enlarge_seeds (n:=5) (ws:=words192) level192 ok (by decide) (by decide) (by decide) step192
theorem level6720 : Covers 1404480 gs 6720 :=
  enlarge_seeds (n:=7) (ws:=words960) level960 ok (by decide) (by decide) (by decide) step960
theorem level73920 : Covers 1404480 gs 73920 :=
  enlarge_seeds (n:=11) (ws:=words6720) level6720 ok (by decide) (by decide) (by decide) step6720
theorem level1404480 : Covers 1404480 gs 1404480 :=
  enlarge_seeds (n:=19) (ws:=words73920) level73920 ok (by decide) (by decide) (by decide) step73920
theorem fallback : checkGen 1404480 400 = true := check_of_cover (by decide) level1404480
#print axioms fallback
end Q1404480
namespace Q1406790
abbrev gs := gensFor 1406790 400 1406790
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1406790 gs 1 := initial_cover _ _
theorem level2 : Covers 1406790 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 1406790 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 1406790 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level4410 : Covers 1406790 gs 4410 :=
  enlarge_seeds (n:=49) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level48510 : Covers 1406790 gs 48510 :=
  enlarge_seeds (n:=11) (ws:=words4410) level4410 ok (by decide) (by decide) (by decide) step4410
theorem level1406790 : Covers 1406790 gs 1406790 :=
  enlarge_seeds (n:=29) (ws:=words48510) level48510 ok (by decide) (by decide) (by decide) step48510
theorem fallback : checkGen 1406790 400 = true := check_of_cover (by decide) level1406790
#print axioms fallback
end Q1406790
namespace Q1390620
abbrev gs := gensFor 1390620 400 1390620
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1390620 gs 1 := initial_cover _ _
theorem level4 : Covers 1390620 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1390620 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 1390620 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level2940 : Covers 1390620 gs 2940 :=
  enlarge_seeds (n:=49) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level32340 : Covers 1390620 gs 32340 :=
  enlarge_seeds (n:=11) (ws:=words2940) level2940 ok (by decide) (by decide) (by decide) step2940
theorem level1390620 : Covers 1390620 gs 1390620 :=
  enlarge_seeds (n:=43) (ws:=words32340) level32340 ok (by decide) (by decide) (by decide) step32340
theorem fallback : checkGen 1390620 400 = true := check_of_cover (by decide) level1390620
#print axioms fallback
end Q1390620
namespace Q1409100
abbrev gs := gensFor 1409100 400 1409100
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1409100 gs 1 := initial_cover _ _
theorem level4 : Covers 1409100 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1409100 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level300 : Covers 1409100 gs 300 :=
  enlarge_seeds (n:=25) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level2100 : Covers 1409100 gs 2100 :=
  enlarge_seeds (n:=7) (ws:=words300) level300 ok (by decide) (by decide) (by decide) step300
theorem level23100 : Covers 1409100 gs 23100 :=
  enlarge_seeds (n:=11) (ws:=words2100) level2100 ok (by decide) (by decide) (by decide) step2100
theorem level1409100 : Covers 1409100 gs 1409100 :=
  enlarge_seeds (n:=61) (ws:=words23100) level23100 ok (by decide) (by decide) (by decide) step23100
theorem fallback : checkGen 1409100 400 = true := check_of_cover (by decide) level1409100
#print axioms fallback
end Q1409100
namespace Q1392300
abbrev gs := gensFor 1392300 400 1392300
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1392300 gs 1 := initial_cover _ _
theorem level4 : Covers 1392300 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level36 : Covers 1392300 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level900 : Covers 1392300 gs 900 :=
  enlarge_seeds (n:=25) (ws:=words36) level36 ok (by decide) (by decide) (by decide) step36
theorem level6300 : Covers 1392300 gs 6300 :=
  enlarge_seeds (n:=7) (ws:=words900) level900 ok (by decide) (by decide) (by decide) step900
theorem level81900 : Covers 1392300 gs 81900 :=
  enlarge_seeds (n:=13) (ws:=words6300) level6300 ok (by decide) (by decide) (by decide) step6300
theorem level1392300 : Covers 1392300 gs 1392300 :=
  enlarge_seeds (n:=17) (ws:=words81900) level81900 ok (by decide) (by decide) (by decide) step81900
theorem fallback : checkGen 1392300 400 = true := check_of_cover (by decide) level1392300
#print axioms fallback
end Q1392300
namespace Q1400490
abbrev gs := gensFor 1400490 400 1400490
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1400490 gs 1 := initial_cover _ _
theorem level2 : Covers 1400490 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level162 : Covers 1400490 gs 162 :=
  enlarge_seeds (n:=81) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level810 : Covers 1400490 gs 810 :=
  enlarge_seeds (n:=5) (ws:=words162) level162 ok (by decide) (by decide) (by decide) step162
theorem level5670 : Covers 1400490 gs 5670 :=
  enlarge_seeds (n:=7) (ws:=words810) level810 ok (by decide) (by decide) (by decide) step810
theorem level73710 : Covers 1400490 gs 73710 :=
  enlarge_seeds (n:=13) (ws:=words5670) level5670 ok (by decide) (by decide) (by decide) step5670
theorem level1400490 : Covers 1400490 gs 1400490 :=
  enlarge_seeds (n:=19) (ws:=words73710) level73710 ok (by decide) (by decide) (by decide) step73710
theorem fallback : checkGen 1400490 400 = true := check_of_cover (by decide) level1400490
#print axioms fallback
end Q1400490
namespace Q1408680
abbrev gs := gensFor 1408680 400 1408680
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1408680 gs 1 := initial_cover _ _
theorem level8 : Covers 1408680 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level72 : Covers 1408680 gs 72 :=
  enlarge_seeds (n:=9) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level360 : Covers 1408680 gs 360 :=
  enlarge_seeds (n:=5) (ws:=words72) level72 ok (by decide) (by decide) (by decide) step72
theorem level2520 : Covers 1408680 gs 2520 :=
  enlarge_seeds (n:=7) (ws:=words360) level360 ok (by decide) (by decide) (by decide) step360
theorem level32760 : Covers 1408680 gs 32760 :=
  enlarge_seeds (n:=13) (ws:=words2520) level2520 ok (by decide) (by decide) (by decide) step2520
theorem level1408680 : Covers 1408680 gs 1408680 :=
  enlarge_seeds (n:=43) (ws:=words32760) level32760 ok (by decide) (by decide) (by decide) step32760
theorem fallback : checkGen 1408680 400 = true := check_of_cover (by decide) level1408680
#print axioms fallback
end Q1408680
namespace Q1395870
abbrev gs := gensFor 1395870 400 1395870
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1395870 gs 1 := initial_cover _ _
theorem level2 : Covers 1395870 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1395870 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1395870 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1395870 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level60690 : Covers 1395870 gs 60690 :=
  enlarge_seeds (n:=289) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level1395870 : Covers 1395870 gs 1395870 :=
  enlarge_seeds (n:=23) (ws:=words60690) level60690 ok (by decide) (by decide) (by decide) step60690
theorem fallback : checkGen 1395870 400 = true := check_of_cover (by decide) level1395870
#print axioms fallback
end Q1395870
namespace Q1413720
abbrev gs := gensFor 1413720 401 1413720
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1413720 gs 1 := initial_cover _ _
theorem level8 : Covers 1413720 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level216 : Covers 1413720 gs 216 :=
  enlarge_seeds (n:=27) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level1080 : Covers 1413720 gs 1080 :=
  enlarge_seeds (n:=5) (ws:=words216) level216 ok (by decide) (by decide) (by decide) step216
theorem level7560 : Covers 1413720 gs 7560 :=
  enlarge_seeds (n:=7) (ws:=words1080) level1080 ok (by decide) (by decide) (by decide) step1080
theorem level83160 : Covers 1413720 gs 83160 :=
  enlarge_seeds (n:=11) (ws:=words7560) level7560 ok (by decide) (by decide) (by decide) step7560
theorem level1413720 : Covers 1413720 gs 1413720 :=
  enlarge_seeds (n:=17) (ws:=words83160) level83160 ok (by decide) (by decide) (by decide) step83160
theorem fallback : checkGen 1413720 401 = true := check_of_cover (by decide) level1413720
#print axioms fallback
end Q1413720
namespace Q1434510
abbrev gs := gensFor 1434510 401 1434510
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1434510 gs 1 := initial_cover _ _
theorem level2 : Covers 1434510 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level162 : Covers 1434510 gs 162 :=
  enlarge_seeds (n:=81) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level810 : Covers 1434510 gs 810 :=
  enlarge_seeds (n:=5) (ws:=words162) level162 ok (by decide) (by decide) (by decide) step162
theorem level5670 : Covers 1434510 gs 5670 :=
  enlarge_seeds (n:=7) (ws:=words810) level810 ok (by decide) (by decide) (by decide) step810
theorem level62370 : Covers 1434510 gs 62370 :=
  enlarge_seeds (n:=11) (ws:=words5670) level5670 ok (by decide) (by decide) (by decide) step5670
theorem level1434510 : Covers 1434510 gs 1434510 :=
  enlarge_seeds (n:=23) (ws:=words62370) level62370 ok (by decide) (by decide) (by decide) step62370
theorem fallback : checkGen 1434510 401 = true := check_of_cover (by decide) level1434510
#print axioms fallback
end Q1434510
namespace Q1432200
abbrev gs := gensFor 1432200 401 1432200
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1432200 gs 1 := initial_cover _ _
theorem level8 : Covers 1432200 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 1432200 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level600 : Covers 1432200 gs 600 :=
  enlarge_seeds (n:=25) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level4200 : Covers 1432200 gs 4200 :=
  enlarge_seeds (n:=7) (ws:=words600) level600 ok (by decide) (by decide) (by decide) step600
theorem level46200 : Covers 1432200 gs 46200 :=
  enlarge_seeds (n:=11) (ws:=words4200) level4200 ok (by decide) (by decide) (by decide) step4200
theorem level1432200 : Covers 1432200 gs 1432200 :=
  enlarge_seeds (n:=31) (ws:=words46200) level46200 ok (by decide) (by decide) (by decide) step46200
theorem fallback : checkGen 1432200 401 = true := check_of_cover (by decide) level1432200
#print axioms fallback
end Q1432200
namespace Q1420650
abbrev gs := gensFor 1420650 401 1420650
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1420650 gs 1 := initial_cover _ _
theorem level2 : Covers 1420650 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 1420650 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level450 : Covers 1420650 gs 450 :=
  enlarge_seeds (n:=25) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level3150 : Covers 1420650 gs 3150 :=
  enlarge_seeds (n:=7) (ws:=words450) level450 ok (by decide) (by decide) (by decide) step450
theorem level34650 : Covers 1420650 gs 34650 :=
  enlarge_seeds (n:=11) (ws:=words3150) level3150 ok (by decide) (by decide) (by decide) step3150
theorem level1420650 : Covers 1420650 gs 1420650 :=
  enlarge_seeds (n:=41) (ws:=words34650) level34650 ok (by decide) (by decide) (by decide) step34650
theorem fallback : checkGen 1420650 401 = true := check_of_cover (by decide) level1420650
#print axioms fallback
end Q1420650
namespace Q1425060
abbrev gs := gensFor 1425060 401 1425060
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1425060 gs 1 := initial_cover _ _
theorem level4 : Covers 1425060 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level108 : Covers 1425060 gs 108 :=
  enlarge_seeds (n:=27) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level540 : Covers 1425060 gs 540 :=
  enlarge_seeds (n:=5) (ws:=words108) level108 ok (by decide) (by decide) (by decide) step108
theorem level3780 : Covers 1425060 gs 3780 :=
  enlarge_seeds (n:=7) (ws:=words540) level540 ok (by decide) (by decide) (by decide) step540
theorem level49140 : Covers 1425060 gs 49140 :=
  enlarge_seeds (n:=13) (ws:=words3780) level3780 ok (by decide) (by decide) (by decide) step3780
theorem level1425060 : Covers 1425060 gs 1425060 :=
  enlarge_seeds (n:=29) (ws:=words49140) level49140 ok (by decide) (by decide) (by decide) step49140
theorem fallback : checkGen 1425060 401 = true := check_of_cover (by decide) level1425060
#print axioms fallback
end Q1425060
namespace Q1414140
abbrev gs := gensFor 1414140 401 1414140
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1414140 gs 1 := initial_cover _ _
theorem level4 : Covers 1414140 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1414140 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 1414140 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level2940 : Covers 1414140 gs 2940 :=
  enlarge_seeds (n:=49) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level38220 : Covers 1414140 gs 38220 :=
  enlarge_seeds (n:=13) (ws:=words2940) level2940 ok (by decide) (by decide) (by decide) step2940
theorem level1414140 : Covers 1414140 gs 1414140 :=
  enlarge_seeds (n:=37) (ws:=words38220) level38220 ok (by decide) (by decide) (by decide) step38220
theorem fallback : checkGen 1414140 401 = true := check_of_cover (by decide) level1414140
#print axioms fallback
end Q1414140
namespace Q1424430
abbrev gs := gensFor 1424430 401 1424430
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1424430 gs 1 := initial_cover _ _
theorem level2 : Covers 1424430 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 1424430 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 1424430 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level4410 : Covers 1424430 gs 4410 :=
  enlarge_seeds (n:=49) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level74970 : Covers 1424430 gs 74970 :=
  enlarge_seeds (n:=17) (ws:=words4410) level4410 ok (by decide) (by decide) (by decide) step4410
theorem level1424430 : Covers 1424430 gs 1424430 :=
  enlarge_seeds (n:=19) (ws:=words74970) level74970 ok (by decide) (by decide) (by decide) step74970
theorem fallback : checkGen 1424430 401 = true := check_of_cover (by decide) level1424430
#print axioms fallback
end Q1424430
end FM06.Lower.C4
