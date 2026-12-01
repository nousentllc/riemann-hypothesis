import SeedLift
import SeedNumeric4_08
namespace FM06.Lower.C4
open FM06.Search Ankeny.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q1662570
abbrev gs := gensFor 1662570 410 1662570
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1662570 gs 1 := initial_cover _ _
theorem level2 : Covers 1662570 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 1662570 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 1662570 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level4410 : Covers 1662570 gs 4410 :=
  enlarge_seeds (n:=49) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level57330 : Covers 1662570 gs 57330 :=
  enlarge_seeds (n:=13) (ws:=words4410) level4410 ok (by decide) (by decide) (by decide) step4410
theorem level1662570 : Covers 1662570 gs 1662570 :=
  enlarge_seeds (n:=29) (ws:=words57330) level57330 ok (by decide) (by decide) (by decide) step57330
theorem fallback : checkGen 1662570 410 = true := check_of_cover (by decide) level1662570
#print axioms fallback
end Q1662570
namespace Q1677390
abbrev gs := gensFor 1677390 410 1677390
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1677390 gs 1 := initial_cover _ _
theorem level2 : Covers 1677390 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1677390 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1677390 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level330 : Covers 1677390 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level4290 : Covers 1677390 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) step330
theorem level72930 : Covers 1677390 gs 72930 :=
  enlarge_seeds (n:=17) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) step4290
theorem level1677390 : Covers 1677390 gs 1677390 :=
  enlarge_seeds (n:=23) (ws:=words72930) level72930 ok (by decide) (by decide) (by decide) step72930
theorem fallback : checkGen 1677390 410 = true := check_of_cover (by decide) level1677390
#print axioms fallback
end Q1677390
namespace Q1711710
abbrev gs := gensFor 1711710 411 1711710
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1711710 gs 1 := initial_cover _ _
theorem level2 : Covers 1711710 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 1711710 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 1711710 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 1711710 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level6930 : Covers 1711710 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level90090 : Covers 1711710 gs 90090 :=
  enlarge_seeds (n:=13) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) step6930
theorem level1711710 : Covers 1711710 gs 1711710 :=
  enlarge_seeds (n:=19) (ws:=words90090) level90090 ok (by decide) (by decide) (by decide) step90090
theorem fallback : checkGen 1711710 411 = true := check_of_cover (by decide) level1711710
#print axioms fallback
end Q1711710
namespace Q1688610
abbrev gs := gensFor 1688610 411 1688610
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1688610 gs 1 := initial_cover _ _
theorem level2 : Covers 1688610 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1688610 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1688610 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1688610 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 1688610 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level39270 : Covers 1688610 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level1688610 : Covers 1688610 gs 1688610 :=
  enlarge_seeds (n:=43) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) step39270
theorem fallback : checkGen 1688610 411 = true := check_of_cover (by decide) level1688610
#print axioms fallback
end Q1688610
namespace Q1700160
abbrev gs := gensFor 1700160 411 1700160
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1700160 gs 1 := initial_cover _ _
theorem level64 : Covers 1700160 gs 64 :=
  enlarge_seeds (n:=64) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level192 : Covers 1700160 gs 192 :=
  enlarge_seeds (n:=3) (ws:=words64) level64 ok (by decide) (by decide) (by decide) step64
theorem level960 : Covers 1700160 gs 960 :=
  enlarge_seeds (n:=5) (ws:=words192) level192 ok (by decide) (by decide) (by decide) step192
theorem level6720 : Covers 1700160 gs 6720 :=
  enlarge_seeds (n:=7) (ws:=words960) level960 ok (by decide) (by decide) (by decide) step960
theorem level73920 : Covers 1700160 gs 73920 :=
  enlarge_seeds (n:=11) (ws:=words6720) level6720 ok (by decide) (by decide) (by decide) step6720
theorem level1700160 : Covers 1700160 gs 1700160 :=
  enlarge_seeds (n:=23) (ws:=words73920) level73920 ok (by decide) (by decide) (by decide) step73920
theorem fallback : checkGen 1700160 411 = true := check_of_cover (by decide) level1700160
#print axioms fallback
end Q1700160
namespace Q1709400
abbrev gs := gensFor 1709400 411 1709400
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1709400 gs 1 := initial_cover _ _
theorem level8 : Covers 1709400 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 1709400 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level600 : Covers 1709400 gs 600 :=
  enlarge_seeds (n:=25) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level4200 : Covers 1709400 gs 4200 :=
  enlarge_seeds (n:=7) (ws:=words600) level600 ok (by decide) (by decide) (by decide) step600
theorem level46200 : Covers 1709400 gs 46200 :=
  enlarge_seeds (n:=11) (ws:=words4200) level4200 ok (by decide) (by decide) (by decide) step4200
theorem level1709400 : Covers 1709400 gs 1709400 :=
  enlarge_seeds (n:=37) (ws:=words46200) level46200 ok (by decide) (by decide) (by decide) step46200
theorem fallback : checkGen 1709400 411 = true := check_of_cover (by decide) level1709400
#print axioms fallback
end Q1709400
namespace Q1695330
abbrev gs := gensFor 1695330 411 1695330
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1695330 gs 1 := initial_cover _ _
theorem level2 : Covers 1695330 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level162 : Covers 1695330 gs 162 :=
  enlarge_seeds (n:=81) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level810 : Covers 1695330 gs 810 :=
  enlarge_seeds (n:=5) (ws:=words162) level162 ok (by decide) (by decide) (by decide) step162
theorem level5670 : Covers 1695330 gs 5670 :=
  enlarge_seeds (n:=7) (ws:=words810) level810 ok (by decide) (by decide) (by decide) step810
theorem level73710 : Covers 1695330 gs 73710 :=
  enlarge_seeds (n:=13) (ws:=words5670) level5670 ok (by decide) (by decide) (by decide) step5670
theorem level1695330 : Covers 1695330 gs 1695330 :=
  enlarge_seeds (n:=23) (ws:=words73710) level73710 ok (by decide) (by decide) (by decide) step73710
theorem fallback : checkGen 1695330 411 = true := check_of_cover (by decide) level1695330
#print axioms fallback
end Q1695330
namespace Q1695750
abbrev gs := gensFor 1695750 411 1695750
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1695750 gs 1 := initial_cover _ _
theorem level2 : Covers 1695750 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1695750 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level750 : Covers 1695750 gs 750 :=
  enlarge_seeds (n:=125) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level5250 : Covers 1695750 gs 5250 :=
  enlarge_seeds (n:=7) (ws:=words750) level750 ok (by decide) (by decide) (by decide) step750
theorem level89250 : Covers 1695750 gs 89250 :=
  enlarge_seeds (n:=17) (ws:=words5250) level5250 ok (by decide) (by decide) (by decide) step5250
theorem level1695750 : Covers 1695750 gs 1695750 :=
  enlarge_seeds (n:=19) (ws:=words89250) level89250 ok (by decide) (by decide) (by decide) step89250
theorem fallback : checkGen 1695750 411 = true := check_of_cover (by decide) level1695750
#print axioms fallback
end Q1695750
namespace Q1741740
abbrev gs := gensFor 1741740 412 1741740
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1741740 gs 1 := initial_cover _ _
theorem level4 : Covers 1741740 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1741740 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 1741740 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 1741740 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 1741740 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level60060 : Covers 1741740 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level1741740 : Covers 1741740 gs 1741740 :=
  enlarge_seeds (n:=29) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) step60060
theorem fallback : checkGen 1741740 412 = true := check_of_cover (by decide) level1741740
#print axioms fallback
end Q1741740
namespace Q1727880
abbrev gs := gensFor 1727880 412 1727880
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1727880 gs 1 := initial_cover _ _
theorem level8 : Covers 1727880 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 1727880 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 1727880 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level840 : Covers 1727880 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level101640 : Covers 1727880 gs 101640 :=
  enlarge_seeds (n:=121) (ws:=words840) level840 ok (by decide) (by decide) (by decide) step840
theorem level1727880 : Covers 1727880 gs 1727880 :=
  enlarge_seeds (n:=17) (ws:=words101640) level101640 ok (by decide) (by decide) (by decide) step101640
theorem fallback : checkGen 1727880 412 = true := check_of_cover (by decide) level1727880
#print axioms fallback
end Q1727880
namespace Q1718640
abbrev gs := gensFor 1718640 412 1718640
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1718640 gs 1 := initial_cover _ _
theorem level16 : Covers 1718640 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level144 : Covers 1718640 gs 144 :=
  enlarge_seeds (n:=9) (ws:=words16) level16 ok (by decide) (by decide) (by decide) step16
theorem level720 : Covers 1718640 gs 720 :=
  enlarge_seeds (n:=5) (ws:=words144) level144 ok (by decide) (by decide) (by decide) step144
theorem level5040 : Covers 1718640 gs 5040 :=
  enlarge_seeds (n:=7) (ws:=words720) level720 ok (by decide) (by decide) (by decide) step720
theorem level55440 : Covers 1718640 gs 55440 :=
  enlarge_seeds (n:=11) (ws:=words5040) level5040 ok (by decide) (by decide) (by decide) step5040
theorem level1718640 : Covers 1718640 gs 1718640 :=
  enlarge_seeds (n:=31) (ws:=words55440) level55440 ok (by decide) (by decide) (by decide) step55440
theorem fallback : checkGen 1718640 412 = true := check_of_cover (by decide) level1718640
#print axioms fallback
end Q1718640
namespace Q1717170
abbrev gs := gensFor 1717170 412 1717170
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1717170 gs 1 := initial_cover _ _
theorem level2 : Covers 1717170 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1717170 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1717170 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1717170 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 1717170 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level46410 : Covers 1717170 gs 46410 :=
  enlarge_seeds (n:=17) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level1717170 : Covers 1717170 gs 1717170 :=
  enlarge_seeds (n:=37) (ws:=words46410) level46410 ok (by decide) (by decide) (by decide) step46410
theorem fallback : checkGen 1717170 412 = true := check_of_cover (by decide) level1717170
#print axioms fallback
end Q1717170
namespace Q1771770
abbrev gs := gensFor 1771770 413 1771770
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1771770 gs 1 := initial_cover _ _
theorem level2 : Covers 1771770 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1771770 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1771770 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1771770 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 1771770 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level30030 : Covers 1771770 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level1771770 : Covers 1771770 gs 1771770 :=
  enlarge_seeds (n:=59) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) step30030
theorem fallback : checkGen 1771770 413 = true := check_of_cover (by decide) level1771770
#print axioms fallback
end Q1771770
namespace Q1767150
abbrev gs := gensFor 1767150 413 1767150
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1767150 gs 1 := initial_cover _ _
theorem level2 : Covers 1767150 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level54 : Covers 1767150 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level1350 : Covers 1767150 gs 1350 :=
  enlarge_seeds (n:=25) (ws:=words54) level54 ok (by decide) (by decide) (by decide) step54
theorem level9450 : Covers 1767150 gs 9450 :=
  enlarge_seeds (n:=7) (ws:=words1350) level1350 ok (by decide) (by decide) (by decide) step1350
theorem level103950 : Covers 1767150 gs 103950 :=
  enlarge_seeds (n:=11) (ws:=words9450) level9450 ok (by decide) (by decide) (by decide) step9450
theorem level1767150 : Covers 1767150 gs 1767150 :=
  enlarge_seeds (n:=17) (ws:=words103950) level103950 ok (by decide) (by decide) (by decide) step103950
theorem fallback : checkGen 1767150 413 = true := check_of_cover (by decide) level1767150
#print axioms fallback
end Q1767150
namespace Q1755600
abbrev gs := gensFor 1755600 413 1755600
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1755600 gs 1 := initial_cover _ _
theorem level16 : Covers 1755600 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level48 : Covers 1755600 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) step16
theorem level1200 : Covers 1755600 gs 1200 :=
  enlarge_seeds (n:=25) (ws:=words48) level48 ok (by decide) (by decide) (by decide) step48
theorem level8400 : Covers 1755600 gs 8400 :=
  enlarge_seeds (n:=7) (ws:=words1200) level1200 ok (by decide) (by decide) (by decide) step1200
theorem level92400 : Covers 1755600 gs 92400 :=
  enlarge_seeds (n:=11) (ws:=words8400) level8400 ok (by decide) (by decide) (by decide) step8400
theorem level1755600 : Covers 1755600 gs 1755600 :=
  enlarge_seeds (n:=19) (ws:=words92400) level92400 ok (by decide) (by decide) (by decide) step92400
theorem fallback : checkGen 1755600 413 = true := check_of_cover (by decide) level1755600
#print axioms fallback
end Q1755600
namespace Q1753290
abbrev gs := gensFor 1753290 413 1753290
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1753290 gs 1 := initial_cover _ _
theorem level2 : Covers 1753290 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 1753290 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 1753290 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 1753290 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level76230 : Covers 1753290 gs 76230 :=
  enlarge_seeds (n:=121) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level1753290 : Covers 1753290 gs 1753290 :=
  enlarge_seeds (n:=23) (ws:=words76230) level76230 ok (by decide) (by decide) (by decide) step76230
theorem fallback : checkGen 1753290 413 = true := check_of_cover (by decide) level1753290
#print axioms fallback
end Q1753290
namespace Q1763580
abbrev gs := gensFor 1763580 413 1763580
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1763580 gs 1 := initial_cover _ _
theorem level4 : Covers 1763580 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1763580 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 1763580 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 1763580 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level5460 : Covers 1763580 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level92820 : Covers 1763580 gs 92820 :=
  enlarge_seeds (n:=17) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) step5460
theorem level1763580 : Covers 1763580 gs 1763580 :=
  enlarge_seeds (n:=19) (ws:=words92820) level92820 ok (by decide) (by decide) (by decide) step92820
theorem fallback : checkGen 1763580 413 = true := check_of_cover (by decide) level1763580
#print axioms fallback
end Q1763580
namespace Q1758120
abbrev gs := gensFor 1758120 413 1758120
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1758120 gs 1 := initial_cover _ _
theorem level8 : Covers 1758120 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 1758120 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 1758120 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level5880 : Covers 1758120 gs 5880 :=
  enlarge_seeds (n:=49) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level76440 : Covers 1758120 gs 76440 :=
  enlarge_seeds (n:=13) (ws:=words5880) level5880 ok (by decide) (by decide) (by decide) step5880
theorem level1758120 : Covers 1758120 gs 1758120 :=
  enlarge_seeds (n:=23) (ws:=words76440) level76440 ok (by decide) (by decide) (by decide) step76440
theorem fallback : checkGen 1758120 413 = true := check_of_cover (by decide) level1758120
#print axioms fallback
end Q1758120
namespace Q1801800
abbrev gs := gensFor 1801800 414 1801800
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1801800 gs 1 := initial_cover _ _
theorem level8 : Covers 1801800 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level72 : Covers 1801800 gs 72 :=
  enlarge_seeds (n:=9) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level1800 : Covers 1801800 gs 1800 :=
  enlarge_seeds (n:=25) (ws:=words72) level72 ok (by decide) (by decide) (by decide) step72
theorem level12600 : Covers 1801800 gs 12600 :=
  enlarge_seeds (n:=7) (ws:=words1800) level1800 ok (by decide) (by decide) (by decide) step1800
theorem level138600 : Covers 1801800 gs 138600 :=
  enlarge_seeds (n:=11) (ws:=words12600) level12600 ok (by decide) (by decide) (by decide) step12600
theorem level1801800 : Covers 1801800 gs 1801800 :=
  enlarge_seeds (n:=13) (ws:=words138600) level138600 ok (by decide) (by decide) (by decide) step138600
theorem fallback : checkGen 1801800 414 = true := check_of_cover (by decide) level1801800
#print axioms fallback
end Q1801800
namespace Q1799490
abbrev gs := gensFor 1799490 414 1799490
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1799490 gs 1 := initial_cover _ _
theorem level2 : Covers 1799490 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1799490 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1799490 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1799490 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 1799490 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level43890 : Covers 1799490 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level1799490 : Covers 1799490 gs 1799490 :=
  enlarge_seeds (n:=41) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) step43890
theorem fallback : checkGen 1799490 414 = true := check_of_cover (by decide) level1799490
#print axioms fallback
end Q1799490
namespace Q1790250
abbrev gs := gensFor 1790250 414 1790250
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1790250 gs 1 := initial_cover _ _
theorem level2 : Covers 1790250 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1790250 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level750 : Covers 1790250 gs 750 :=
  enlarge_seeds (n:=125) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level5250 : Covers 1790250 gs 5250 :=
  enlarge_seeds (n:=7) (ws:=words750) level750 ok (by decide) (by decide) (by decide) step750
theorem level57750 : Covers 1790250 gs 57750 :=
  enlarge_seeds (n:=11) (ws:=words5250) level5250 ok (by decide) (by decide) (by decide) step5250
theorem level1790250 : Covers 1790250 gs 1790250 :=
  enlarge_seeds (n:=31) (ws:=words57750) level57750 ok (by decide) (by decide) (by decide) step57750
theorem fallback : checkGen 1790250 414 = true := check_of_cover (by decide) level1790250
#print axioms fallback
end Q1790250
namespace Q1831830
abbrev gs := gensFor 1831830 415 1831830
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1831830 gs 1 := initial_cover _ _
theorem level2 : Covers 1831830 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1831830 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1831830 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1831830 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 1831830 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level30030 : Covers 1831830 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level1831830 : Covers 1831830 gs 1831830 :=
  enlarge_seeds (n:=61) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) step30030
theorem fallback : checkGen 1831830 415 = true := check_of_cover (by decide) level1831830
#print axioms fallback
end Q1831830
namespace Q1806420
abbrev gs := gensFor 1806420 415 1806420
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1806420 gs 1 := initial_cover _ _
theorem level4 : Covers 1806420 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1806420 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 1806420 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 1806420 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 1806420 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level78540 : Covers 1806420 gs 78540 :=
  enlarge_seeds (n:=17) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level1806420 : Covers 1806420 gs 1806420 :=
  enlarge_seeds (n:=23) (ws:=words78540) level78540 ok (by decide) (by decide) (by decide) step78540
theorem fallback : checkGen 1806420 415 = true := check_of_cover (by decide) level1806420
#print axioms fallback
end Q1806420
namespace Q1808730
abbrev gs := gensFor 1808730 415 1808730
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1808730 gs 1 := initial_cover _ _
theorem level2 : Covers 1808730 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level162 : Covers 1808730 gs 162 :=
  enlarge_seeds (n:=81) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level810 : Covers 1808730 gs 810 :=
  enlarge_seeds (n:=5) (ws:=words162) level162 ok (by decide) (by decide) (by decide) step162
theorem level5670 : Covers 1808730 gs 5670 :=
  enlarge_seeds (n:=7) (ws:=words810) level810 ok (by decide) (by decide) (by decide) step810
theorem level62370 : Covers 1808730 gs 62370 :=
  enlarge_seeds (n:=11) (ws:=words5670) level5670 ok (by decide) (by decide) (by decide) step5670
theorem level1808730 : Covers 1808730 gs 1808730 :=
  enlarge_seeds (n:=29) (ws:=words62370) level62370 ok (by decide) (by decide) (by decide) step62370
theorem fallback : checkGen 1808730 415 = true := check_of_cover (by decide) level1808730
#print axioms fallback
end Q1808730
namespace Q1809990
abbrev gs := gensFor 1809990 415 1809990
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1809990 gs 1 := initial_cover _ _
theorem level2 : Covers 1809990 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 1809990 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 1809990 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 1809990 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level106470 : Covers 1809990 gs 106470 :=
  enlarge_seeds (n:=169) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level1809990 : Covers 1809990 gs 1809990 :=
  enlarge_seeds (n:=17) (ws:=words106470) level106470 ok (by decide) (by decide) (by decide) step106470
theorem fallback : checkGen 1809990 415 = true := check_of_cover (by decide) level1809990
#print axioms fallback
end Q1809990
namespace Q1815450
abbrev gs := gensFor 1815450 415 1815450
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1815450 gs 1 := initial_cover _ _
theorem level2 : Covers 1815450 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1815450 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level150 : Covers 1815450 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level7350 : Covers 1815450 gs 7350 :=
  enlarge_seeds (n:=49) (ws:=words150) level150 ok (by decide) (by decide) (by decide) step150
theorem level95550 : Covers 1815450 gs 95550 :=
  enlarge_seeds (n:=13) (ws:=words7350) level7350 ok (by decide) (by decide) (by decide) step7350
theorem level1815450 : Covers 1815450 gs 1815450 :=
  enlarge_seeds (n:=19) (ws:=words95550) level95550 ok (by decide) (by decide) (by decide) step95550
theorem fallback : checkGen 1815450 415 = true := check_of_cover (by decide) level1815450
#print axioms fallback
end Q1815450
namespace Q1820910
abbrev gs := gensFor 1820910 415 1820910
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1820910 gs 1 := initial_cover _ _
theorem level2 : Covers 1820910 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1820910 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1820910 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1820910 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 1820910 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level62790 : Covers 1820910 gs 62790 :=
  enlarge_seeds (n:=23) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level1820910 : Covers 1820910 gs 1820910 :=
  enlarge_seeds (n:=29) (ws:=words62790) level62790 ok (by decide) (by decide) (by decide) step62790
theorem fallback : checkGen 1820910 415 = true := check_of_cover (by decide) level1820910
#print axioms fallback
end Q1820910
namespace Q1861860
abbrev gs := gensFor 1861860 416 1861860
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1861860 gs 1 := initial_cover _ _
theorem level4 : Covers 1861860 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1861860 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 1861860 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 1861860 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 1861860 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level60060 : Covers 1861860 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level1861860 : Covers 1861860 gs 1861860 :=
  enlarge_seeds (n:=31) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) step60060
theorem fallback : checkGen 1861860 416 = true := check_of_cover (by decide) level1861860
#print axioms fallback
end Q1861860
end FM06.Lower.C4
