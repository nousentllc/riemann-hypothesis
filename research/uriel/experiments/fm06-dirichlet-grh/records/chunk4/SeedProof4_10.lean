import SeedLift
import SeedNumeric4_10
namespace FM06.Lower.C4
open FM06.Search Ankeny.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q2012010
abbrev gs := gensFor 2012010 421 2012010
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2012010 gs 1 := initial_cover _ _
theorem level2 : Covers 2012010 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2012010 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2012010 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2012010 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 2012010 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level30030 : Covers 2012010 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level2012010 : Covers 2012010 gs 2012010 :=
  enlarge_seeds (n:=67) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) step30030
theorem fallback : checkGen 2012010 421 = true := check_of_cover (by decide) level2012010
#print axioms fallback
end Q2012010
namespace Q2002770
abbrev gs := gensFor 2002770 421 2002770
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2002770 gs 1 := initial_cover _ _
theorem level2 : Covers 2002770 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 2002770 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 2002770 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 2002770 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level6930 : Covers 2002770 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level2002770 : Covers 2002770 gs 2002770 :=
  enlarge_seeds (n:=289) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) step6930
theorem fallback : checkGen 2002770 421 = true := check_of_cover (by decide) level2002770
#print axioms fallback
end Q2002770
namespace Q2018940
abbrev gs := gensFor 2018940 421 2018940
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2018940 gs 1 := initial_cover _ _
theorem level4 : Covers 2018940 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 2018940 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 2018940 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 2018940 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 2018940 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level87780 : Covers 2018940 gs 87780 :=
  enlarge_seeds (n:=19) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level2018940 : Covers 2018940 gs 2018940 :=
  enlarge_seeds (n:=23) (ws:=words87780) level87780 ok (by decide) (by decide) (by decide) step87780
theorem fallback : checkGen 2018940 421 = true := check_of_cover (by decide) level2018940
#print axioms fallback
end Q2018940
namespace Q2022930
abbrev gs := gensFor 2022930 421 2022930
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2022930 gs 1 := initial_cover _ _
theorem level2 : Covers 2022930 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 2022930 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 2022930 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 2022930 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level106470 : Covers 2022930 gs 106470 :=
  enlarge_seeds (n:=169) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level2022930 : Covers 2022930 gs 2022930 :=
  enlarge_seeds (n:=19) (ws:=words106470) level106470 ok (by decide) (by decide) (by decide) step106470
theorem fallback : checkGen 2022930 421 = true := check_of_cover (by decide) level2022930
#print axioms fallback
end Q2022930
namespace Q2042040
abbrev gs := gensFor 2042040 422 2042040
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2042040 gs 1 := initial_cover _ _
theorem level8 : Covers 2042040 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 2042040 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 2042040 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level840 : Covers 2042040 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level9240 : Covers 2042040 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) step840
theorem level120120 : Covers 2042040 gs 120120 :=
  enlarge_seeds (n:=13) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) step9240
theorem level2042040 : Covers 2042040 gs 2042040 :=
  enlarge_seeds (n:=17) (ws:=words120120) level120120 ok (by decide) (by decide) (by decide) step120120
theorem fallback : checkGen 2042040 422 = true := check_of_cover (by decide) level2042040
#print axioms fallback
end Q2042040
namespace Q2062830
abbrev gs := gensFor 2062830 422 2062830
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2062830 gs 1 := initial_cover _ _
theorem level2 : Covers 2062830 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2062830 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2062830 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2062830 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 2062830 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level43890 : Covers 2062830 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level2062830 : Covers 2062830 gs 2062830 :=
  enlarge_seeds (n:=47) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) step43890
theorem fallback : checkGen 2062830 422 = true := check_of_cover (by decide) level2062830
#print axioms fallback
end Q2062830
namespace Q2072070
abbrev gs := gensFor 2072070 423 2072070
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2072070 gs 1 := initial_cover _ _
theorem level2 : Covers 2072070 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 2072070 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 2072070 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 2072070 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level6930 : Covers 2072070 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level90090 : Covers 2072070 gs 90090 :=
  enlarge_seeds (n:=13) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) step6930
theorem level2072070 : Covers 2072070 gs 2072070 :=
  enlarge_seeds (n:=23) (ws:=words90090) level90090 ok (by decide) (by decide) (by decide) step90090
theorem fallback : checkGen 2072070 423 = true := check_of_cover (by decide) level2072070
#print axioms fallback
end Q2072070
namespace Q2081310
abbrev gs := gensFor 2081310 423 2081310
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2081310 gs 1 := initial_cover _ _
theorem level2 : Covers 2081310 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2081310 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2081310 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2081310 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 2081310 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level39270 : Covers 2081310 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level2081310 : Covers 2081310 gs 2081310 :=
  enlarge_seeds (n:=53) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) step39270
theorem fallback : checkGen 2081310 423 = true := check_of_cover (by decide) level2081310
#print axioms fallback
end Q2081310
namespace Q2076690
abbrev gs := gensFor 2076690 423 2076690
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2076690 gs 1 := initial_cover _ _
theorem level2 : Covers 2076690 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2076690 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2076690 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2076690 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 2076690 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level66990 : Covers 2076690 gs 66990 :=
  enlarge_seeds (n:=29) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level2076690 : Covers 2076690 gs 2076690 :=
  enlarge_seeds (n:=31) (ws:=words66990) level66990 ok (by decide) (by decide) (by decide) step66990
theorem fallback : checkGen 2076690 423 = true := check_of_cover (by decide) level2076690
#print axioms fallback
end Q2076690
namespace Q2088450
abbrev gs := gensFor 2088450 423 2088450
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2088450 gs 1 := initial_cover _ _
theorem level2 : Covers 2088450 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level54 : Covers 2088450 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level1350 : Covers 2088450 gs 1350 :=
  enlarge_seeds (n:=25) (ws:=words54) level54 ok (by decide) (by decide) (by decide) step54
theorem level9450 : Covers 2088450 gs 9450 :=
  enlarge_seeds (n:=7) (ws:=words1350) level1350 ok (by decide) (by decide) (by decide) step1350
theorem level122850 : Covers 2088450 gs 122850 :=
  enlarge_seeds (n:=13) (ws:=words9450) level9450 ok (by decide) (by decide) (by decide) step9450
theorem level2088450 : Covers 2088450 gs 2088450 :=
  enlarge_seeds (n:=17) (ws:=words122850) level122850 ok (by decide) (by decide) (by decide) step122850
theorem fallback : checkGen 2088450 423 = true := check_of_cover (by decide) level2088450
#print axioms fallback
end Q2088450
namespace Q2074800
abbrev gs := gensFor 2074800 423 2074800
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2074800 gs 1 := initial_cover _ _
theorem level16 : Covers 2074800 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level48 : Covers 2074800 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) step16
theorem level1200 : Covers 2074800 gs 1200 :=
  enlarge_seeds (n:=25) (ws:=words48) level48 ok (by decide) (by decide) (by decide) step48
theorem level8400 : Covers 2074800 gs 8400 :=
  enlarge_seeds (n:=7) (ws:=words1200) level1200 ok (by decide) (by decide) (by decide) step1200
theorem level109200 : Covers 2074800 gs 109200 :=
  enlarge_seeds (n:=13) (ws:=words8400) level8400 ok (by decide) (by decide) (by decide) step8400
theorem level2074800 : Covers 2074800 gs 2074800 :=
  enlarge_seeds (n:=19) (ws:=words109200) level109200 ok (by decide) (by decide) (by decide) step109200
theorem fallback : checkGen 2074800 423 = true := check_of_cover (by decide) level2074800
#print axioms fallback
end Q2074800
end FM06.Lower.C4
