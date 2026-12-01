import SeedLift
import SeedNumeric4_03
namespace FM06.Lower.C4
open FM06.Search Ankeny.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q1217370
abbrev gs := gensFor 1217370 392 1217370
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1217370 gs 1 := initial_cover _ _
theorem level2 : Covers 1217370 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1217370 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1217370 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1217370 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 1217370 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level39270 : Covers 1217370 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level1217370 : Covers 1217370 gs 1217370 :=
  enlarge_seeds (n:=31) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) step39270
theorem fallback : checkGen 1217370 392 = true := check_of_cover (by decide) level1217370
#print axioms fallback
end Q1217370
namespace Q1221990
abbrev gs := gensFor 1221990 392 1221990
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1221990 gs 1 := initial_cover _ _
theorem level2 : Covers 1221990 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1221990 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1221990 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1221990 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 1221990 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level1221990 : Covers 1221990 gs 1221990 :=
  enlarge_seeds (n:=529) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem fallback : checkGen 1221990 392 = true := check_of_cover (by decide) level1221990
#print axioms fallback
end Q1221990
namespace Q1205820
abbrev gs := gensFor 1205820 392 1205820
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1205820 gs 1 := initial_cover _ _
theorem level4 : Covers 1205820 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level108 : Covers 1205820 gs 108 :=
  enlarge_seeds (n:=27) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level540 : Covers 1205820 gs 540 :=
  enlarge_seeds (n:=5) (ws:=words108) level108 ok (by decide) (by decide) (by decide) step108
theorem level3780 : Covers 1205820 gs 3780 :=
  enlarge_seeds (n:=7) (ws:=words540) level540 ok (by decide) (by decide) (by decide) step540
theorem level41580 : Covers 1205820 gs 41580 :=
  enlarge_seeds (n:=11) (ws:=words3780) level3780 ok (by decide) (by decide) (by decide) step3780
theorem level1205820 : Covers 1205820 gs 1205820 :=
  enlarge_seeds (n:=29) (ws:=words41580) level41580 ok (by decide) (by decide) (by decide) step41580
theorem fallback : checkGen 1205820 392 = true := check_of_cover (by decide) level1205820
#print axioms fallback
end Q1205820
namespace Q1224300
abbrev gs := gensFor 1224300 392 1224300
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1224300 gs 1 := initial_cover _ _
theorem level4 : Covers 1224300 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1224300 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level300 : Covers 1224300 gs 300 :=
  enlarge_seeds (n:=25) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level2100 : Covers 1224300 gs 2100 :=
  enlarge_seeds (n:=7) (ws:=words300) level300 ok (by decide) (by decide) (by decide) step300
theorem level23100 : Covers 1224300 gs 23100 :=
  enlarge_seeds (n:=11) (ws:=words2100) level2100 ok (by decide) (by decide) (by decide) step2100
theorem level1224300 : Covers 1224300 gs 1224300 :=
  enlarge_seeds (n:=53) (ws:=words23100) level23100 ok (by decide) (by decide) (by decide) step23100
theorem fallback : checkGen 1224300 392 = true := check_of_cover (by decide) level1224300
#print axioms fallback
end Q1224300
namespace Q1206660
abbrev gs := gensFor 1206660 392 1206660
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1206660 gs 1 := initial_cover _ _
theorem level4 : Covers 1206660 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1206660 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 1206660 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 1206660 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level70980 : Covers 1206660 gs 70980 :=
  enlarge_seeds (n:=169) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level1206660 : Covers 1206660 gs 1206660 :=
  enlarge_seeds (n:=17) (ws:=words70980) level70980 ok (by decide) (by decide) (by decide) step70980
theorem fallback : checkGen 1206660 392 = true := check_of_cover (by decide) level1206660
#print axioms fallback
end Q1206660
namespace Q1212120
abbrev gs := gensFor 1212120 392 1212120
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1212120 gs 1 := initial_cover _ _
theorem level8 : Covers 1212120 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level72 : Covers 1212120 gs 72 :=
  enlarge_seeds (n:=9) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level360 : Covers 1212120 gs 360 :=
  enlarge_seeds (n:=5) (ws:=words72) level72 ok (by decide) (by decide) (by decide) step72
theorem level2520 : Covers 1212120 gs 2520 :=
  enlarge_seeds (n:=7) (ws:=words360) level360 ok (by decide) (by decide) (by decide) step360
theorem level32760 : Covers 1212120 gs 32760 :=
  enlarge_seeds (n:=13) (ws:=words2520) level2520 ok (by decide) (by decide) (by decide) step2520
theorem level1212120 : Covers 1212120 gs 1212120 :=
  enlarge_seeds (n:=37) (ws:=words32760) level32760 ok (by decide) (by decide) (by decide) step32760
theorem fallback : checkGen 1212120 392 = true := check_of_cover (by decide) level1212120
#print axioms fallback
end Q1212120
namespace Q1220940
abbrev gs := gensFor 1220940 392 1220940
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1220940 gs 1 := initial_cover _ _
theorem level4 : Covers 1220940 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level108 : Covers 1220940 gs 108 :=
  enlarge_seeds (n:=27) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level540 : Covers 1220940 gs 540 :=
  enlarge_seeds (n:=5) (ws:=words108) level108 ok (by decide) (by decide) (by decide) step108
theorem level3780 : Covers 1220940 gs 3780 :=
  enlarge_seeds (n:=7) (ws:=words540) level540 ok (by decide) (by decide) (by decide) step540
theorem level64260 : Covers 1220940 gs 64260 :=
  enlarge_seeds (n:=17) (ws:=words3780) level3780 ok (by decide) (by decide) (by decide) step3780
theorem level1220940 : Covers 1220940 gs 1220940 :=
  enlarge_seeds (n:=19) (ws:=words64260) level64260 ok (by decide) (by decide) (by decide) step64260
theorem fallback : checkGen 1220940 392 = true := check_of_cover (by decide) level1220940
#print axioms fallback
end Q1220940
namespace Q1222650
abbrev gs := gensFor 1222650 392 1222650
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1222650 gs 1 := initial_cover _ _
theorem level2 : Covers 1222650 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 1222650 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level450 : Covers 1222650 gs 450 :=
  enlarge_seeds (n:=25) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level4950 : Covers 1222650 gs 4950 :=
  enlarge_seeds (n:=11) (ws:=words450) level450 ok (by decide) (by decide) (by decide) step450
theorem level64350 : Covers 1222650 gs 64350 :=
  enlarge_seeds (n:=13) (ws:=words4950) level4950 ok (by decide) (by decide) (by decide) step4950
theorem level1222650 : Covers 1222650 gs 1222650 :=
  enlarge_seeds (n:=19) (ws:=words64350) level64350 ok (by decide) (by decide) (by decide) step64350
theorem fallback : checkGen 1222650 392 = true := check_of_cover (by decide) level1222650
#print axioms fallback
end Q1222650
namespace Q1231230
abbrev gs := gensFor 1231230 393 1231230
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1231230 gs 1 := initial_cover _ _
theorem level2 : Covers 1231230 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1231230 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1231230 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1231230 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 1231230 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level30030 : Covers 1231230 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level1231230 : Covers 1231230 gs 1231230 :=
  enlarge_seeds (n:=41) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) step30030
theorem fallback : checkGen 1231230 393 = true := check_of_cover (by decide) level1231230
#print axioms fallback
end Q1231230
namespace Q1228920
abbrev gs := gensFor 1228920 393 1228920
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1228920 gs 1 := initial_cover _ _
theorem level8 : Covers 1228920 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 1228920 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 1228920 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level5880 : Covers 1228920 gs 5880 :=
  enlarge_seeds (n:=49) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level64680 : Covers 1228920 gs 64680 :=
  enlarge_seeds (n:=11) (ws:=words5880) level5880 ok (by decide) (by decide) (by decide) step5880
theorem level1228920 : Covers 1228920 gs 1228920 :=
  enlarge_seeds (n:=19) (ws:=words64680) level64680 ok (by decide) (by decide) (by decide) step64680
theorem fallback : checkGen 1228920 393 = true := check_of_cover (by decide) level1228920
#print axioms fallback
end Q1228920
namespace Q1226610
abbrev gs := gensFor 1226610 393 1226610
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1226610 gs 1 := initial_cover _ _
theorem level2 : Covers 1226610 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level54 : Covers 1226610 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level270 : Covers 1226610 gs 270 :=
  enlarge_seeds (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) step54
theorem level1890 : Covers 1226610 gs 1890 :=
  enlarge_seeds (n:=7) (ws:=words270) level270 ok (by decide) (by decide) (by decide) step270
theorem level20790 : Covers 1226610 gs 20790 :=
  enlarge_seeds (n:=11) (ws:=words1890) level1890 ok (by decide) (by decide) (by decide) step1890
theorem level1226610 : Covers 1226610 gs 1226610 :=
  enlarge_seeds (n:=59) (ws:=words20790) level20790 ok (by decide) (by decide) (by decide) step20790
theorem fallback : checkGen 1226610 393 = true := check_of_cover (by decide) level1226610
#print axioms fallback
end Q1226610
namespace Q1238160
abbrev gs := gensFor 1238160 393 1238160
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1238160 gs 1 := initial_cover _ _
theorem level16 : Covers 1238160 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level48 : Covers 1238160 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) step16
theorem level240 : Covers 1238160 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) step48
theorem level1680 : Covers 1238160 gs 1680 :=
  enlarge_seeds (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) step240
theorem level18480 : Covers 1238160 gs 18480 :=
  enlarge_seeds (n:=11) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) step1680
theorem level1238160 : Covers 1238160 gs 1238160 :=
  enlarge_seeds (n:=67) (ws:=words18480) level18480 ok (by decide) (by decide) (by decide) step18480
theorem fallback : checkGen 1238160 393 = true := check_of_cover (by decide) level1238160
#print axioms fallback
end Q1238160
namespace Q1233540
abbrev gs := gensFor 1233540 393 1233540
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1233540 gs 1 := initial_cover _ _
theorem level4 : Covers 1233540 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level36 : Covers 1233540 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level180 : Covers 1233540 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) step36
theorem level1260 : Covers 1233540 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) step180
theorem level13860 : Covers 1233540 gs 13860 :=
  enlarge_seeds (n:=11) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) step1260
theorem level1233540 : Covers 1233540 gs 1233540 :=
  enlarge_seeds (n:=89) (ws:=words13860) level13860 ok (by decide) (by decide) (by decide) step13860
theorem fallback : checkGen 1233540 393 = true := check_of_cover (by decide) level1233540
#print axioms fallback
end Q1233540
namespace Q1244880
abbrev gs := gensFor 1244880 393 1244880
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1244880 gs 1 := initial_cover _ _
theorem level16 : Covers 1244880 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level144 : Covers 1244880 gs 144 :=
  enlarge_seeds (n:=9) (ws:=words16) level16 ok (by decide) (by decide) (by decide) step16
theorem level720 : Covers 1244880 gs 720 :=
  enlarge_seeds (n:=5) (ws:=words144) level144 ok (by decide) (by decide) (by decide) step144
theorem level5040 : Covers 1244880 gs 5040 :=
  enlarge_seeds (n:=7) (ws:=words720) level720 ok (by decide) (by decide) (by decide) step720
theorem level65520 : Covers 1244880 gs 65520 :=
  enlarge_seeds (n:=13) (ws:=words5040) level5040 ok (by decide) (by decide) (by decide) step5040
theorem level1244880 : Covers 1244880 gs 1244880 :=
  enlarge_seeds (n:=19) (ws:=words65520) level65520 ok (by decide) (by decide) (by decide) step65520
theorem fallback : checkGen 1244880 393 = true := check_of_cover (by decide) level1244880
#print axioms fallback
end Q1244880
namespace Q1231650
abbrev gs := gensFor 1231650 393 1231650
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1231650 gs 1 := initial_cover _ _
theorem level2 : Covers 1231650 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 1231650 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level450 : Covers 1231650 gs 450 :=
  enlarge_seeds (n:=25) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level3150 : Covers 1231650 gs 3150 :=
  enlarge_seeds (n:=7) (ws:=words450) level450 ok (by decide) (by decide) (by decide) step450
theorem level53550 : Covers 1231650 gs 53550 :=
  enlarge_seeds (n:=17) (ws:=words3150) level3150 ok (by decide) (by decide) (by decide) step3150
theorem level1231650 : Covers 1231650 gs 1231650 :=
  enlarge_seeds (n:=23) (ws:=words53550) level53550 ok (by decide) (by decide) (by decide) step53550
theorem fallback : checkGen 1231650 393 = true := check_of_cover (by decide) level1231650
#print axioms fallback
end Q1231650
namespace Q1242360
abbrev gs := gensFor 1242360 393 1242360
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1242360 gs 1 := initial_cover _ _
theorem level8 : Covers 1242360 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level72 : Covers 1242360 gs 72 :=
  enlarge_seeds (n:=9) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level360 : Covers 1242360 gs 360 :=
  enlarge_seeds (n:=5) (ws:=words72) level72 ok (by decide) (by decide) (by decide) step72
theorem level2520 : Covers 1242360 gs 2520 :=
  enlarge_seeds (n:=7) (ws:=words360) level360 ok (by decide) (by decide) (by decide) step360
theorem level42840 : Covers 1242360 gs 42840 :=
  enlarge_seeds (n:=17) (ws:=words2520) level2520 ok (by decide) (by decide) (by decide) step2520
theorem level1242360 : Covers 1242360 gs 1242360 :=
  enlarge_seeds (n:=29) (ws:=words42840) level42840 ok (by decide) (by decide) (by decide) step42840
theorem fallback : checkGen 1242360 393 = true := check_of_cover (by decide) level1242360
#print axioms fallback
end Q1242360
namespace Q1236900
abbrev gs := gensFor 1236900 393 1236900
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1236900 gs 1 := initial_cover _ _
theorem level4 : Covers 1236900 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1236900 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level300 : Covers 1236900 gs 300 :=
  enlarge_seeds (n:=25) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level2100 : Covers 1236900 gs 2100 :=
  enlarge_seeds (n:=7) (ws:=words300) level300 ok (by decide) (by decide) (by decide) step300
theorem level39900 : Covers 1236900 gs 39900 :=
  enlarge_seeds (n:=19) (ws:=words2100) level2100 ok (by decide) (by decide) (by decide) step2100
theorem level1236900 : Covers 1236900 gs 1236900 :=
  enlarge_seeds (n:=31) (ws:=words39900) level39900 ok (by decide) (by decide) (by decide) step39900
theorem fallback : checkGen 1236900 393 = true := check_of_cover (by decide) level1236900
#print axioms fallback
end Q1236900
namespace Q1239810
abbrev gs := gensFor 1239810 393 1239810
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1239810 gs 1 := initial_cover _ _
theorem level2 : Covers 1239810 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1239810 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1239810 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level330 : Covers 1239810 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level4290 : Covers 1239810 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) step330
theorem level1239810 : Covers 1239810 gs 1239810 :=
  enlarge_seeds (n:=289) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) step4290
theorem fallback : checkGen 1239810 393 = true := check_of_cover (by decide) level1239810
#print axioms fallback
end Q1239810
namespace Q1261260
abbrev gs := gensFor 1261260 394 1261260
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1261260 gs 1 := initial_cover _ _
theorem level4 : Covers 1261260 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level36 : Covers 1261260 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level180 : Covers 1261260 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) step36
theorem level8820 : Covers 1261260 gs 8820 :=
  enlarge_seeds (n:=49) (ws:=words180) level180 ok (by decide) (by decide) (by decide) step180
theorem level97020 : Covers 1261260 gs 97020 :=
  enlarge_seeds (n:=11) (ws:=words8820) level8820 ok (by decide) (by decide) (by decide) step8820
theorem level1261260 : Covers 1261260 gs 1261260 :=
  enlarge_seeds (n:=13) (ws:=words97020) level97020 ok (by decide) (by decide) (by decide) step97020
theorem fallback : checkGen 1261260 394 = true := check_of_cover (by decide) level1261260
#print axioms fallback
end Q1261260
namespace Q1256640
abbrev gs := gensFor 1256640 394 1256640
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1256640 gs 1 := initial_cover _ _
theorem level64 : Covers 1256640 gs 64 :=
  enlarge_seeds (n:=64) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level192 : Covers 1256640 gs 192 :=
  enlarge_seeds (n:=3) (ws:=words64) level64 ok (by decide) (by decide) (by decide) step64
theorem level960 : Covers 1256640 gs 960 :=
  enlarge_seeds (n:=5) (ws:=words192) level192 ok (by decide) (by decide) (by decide) step192
theorem level6720 : Covers 1256640 gs 6720 :=
  enlarge_seeds (n:=7) (ws:=words960) level960 ok (by decide) (by decide) (by decide) step960
theorem level73920 : Covers 1256640 gs 73920 :=
  enlarge_seeds (n:=11) (ws:=words6720) level6720 ok (by decide) (by decide) (by decide) step6720
theorem level1256640 : Covers 1256640 gs 1256640 :=
  enlarge_seeds (n:=17) (ws:=words73920) level73920 ok (by decide) (by decide) (by decide) step73920
theorem fallback : checkGen 1256640 394 = true := check_of_cover (by decide) level1256640
#print axioms fallback
end Q1256640
namespace Q1268190
abbrev gs := gensFor 1268190 394 1268190
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1268190 gs 1 := initial_cover _ _
theorem level2 : Covers 1268190 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level54 : Covers 1268190 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level270 : Covers 1268190 gs 270 :=
  enlarge_seeds (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) step54
theorem level1890 : Covers 1268190 gs 1890 :=
  enlarge_seeds (n:=7) (ws:=words270) level270 ok (by decide) (by decide) (by decide) step270
theorem level20790 : Covers 1268190 gs 20790 :=
  enlarge_seeds (n:=11) (ws:=words1890) level1890 ok (by decide) (by decide) (by decide) step1890
theorem level1268190 : Covers 1268190 gs 1268190 :=
  enlarge_seeds (n:=61) (ws:=words20790) level20790 ok (by decide) (by decide) (by decide) step20790
theorem fallback : checkGen 1268190 394 = true := check_of_cover (by decide) level1268190
#print axioms fallback
end Q1268190
namespace Q1253070
abbrev gs := gensFor 1253070 394 1253070
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1253070 gs 1 := initial_cover _ _
theorem level2 : Covers 1253070 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level162 : Covers 1253070 gs 162 :=
  enlarge_seeds (n:=81) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level810 : Covers 1253070 gs 810 :=
  enlarge_seeds (n:=5) (ws:=words162) level162 ok (by decide) (by decide) (by decide) step162
theorem level5670 : Covers 1253070 gs 5670 :=
  enlarge_seeds (n:=7) (ws:=words810) level810 ok (by decide) (by decide) (by decide) step810
theorem level73710 : Covers 1253070 gs 73710 :=
  enlarge_seeds (n:=13) (ws:=words5670) level5670 ok (by decide) (by decide) (by decide) step5670
theorem level1253070 : Covers 1253070 gs 1253070 :=
  enlarge_seeds (n:=17) (ws:=words73710) level73710 ok (by decide) (by decide) (by decide) step73710
theorem fallback : checkGen 1253070 394 = true := check_of_cover (by decide) level1253070
#print axioms fallback
end Q1253070
namespace Q1255800
abbrev gs := gensFor 1255800 394 1255800
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1255800 gs 1 := initial_cover _ _
theorem level8 : Covers 1255800 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 1255800 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level600 : Covers 1255800 gs 600 :=
  enlarge_seeds (n:=25) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level4200 : Covers 1255800 gs 4200 :=
  enlarge_seeds (n:=7) (ws:=words600) level600 ok (by decide) (by decide) (by decide) step600
theorem level54600 : Covers 1255800 gs 54600 :=
  enlarge_seeds (n:=13) (ws:=words4200) level4200 ok (by decide) (by decide) (by decide) step4200
theorem level1255800 : Covers 1255800 gs 1255800 :=
  enlarge_seeds (n:=23) (ws:=words54600) level54600 ok (by decide) (by decide) (by decide) step54600
theorem fallback : checkGen 1255800 394 = true := check_of_cover (by decide) level1255800
#print axioms fallback
end Q1255800
namespace Q1266720
abbrev gs := gensFor 1266720 394 1266720
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1266720 gs 1 := initial_cover _ _
theorem level32 : Covers 1266720 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level96 : Covers 1266720 gs 96 :=
  enlarge_seeds (n:=3) (ws:=words32) level32 ok (by decide) (by decide) (by decide) step32
theorem level480 : Covers 1266720 gs 480 :=
  enlarge_seeds (n:=5) (ws:=words96) level96 ok (by decide) (by decide) (by decide) step96
theorem level3360 : Covers 1266720 gs 3360 :=
  enlarge_seeds (n:=7) (ws:=words480) level480 ok (by decide) (by decide) (by decide) step480
theorem level43680 : Covers 1266720 gs 43680 :=
  enlarge_seeds (n:=13) (ws:=words3360) level3360 ok (by decide) (by decide) (by decide) step3360
theorem level1266720 : Covers 1266720 gs 1266720 :=
  enlarge_seeds (n:=29) (ws:=words43680) level43680 ok (by decide) (by decide) (by decide) step43680
theorem fallback : checkGen 1266720 394 = true := check_of_cover (by decide) level1266720
#print axioms fallback
end Q1266720
namespace Q1269450
abbrev gs := gensFor 1269450 394 1269450
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1269450 gs 1 := initial_cover _ _
theorem level2 : Covers 1269450 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 1269450 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level450 : Covers 1269450 gs 450 :=
  enlarge_seeds (n:=25) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level3150 : Covers 1269450 gs 3150 :=
  enlarge_seeds (n:=7) (ws:=words450) level450 ok (by decide) (by decide) (by decide) step450
theorem level40950 : Covers 1269450 gs 40950 :=
  enlarge_seeds (n:=13) (ws:=words3150) level3150 ok (by decide) (by decide) (by decide) step3150
theorem level1269450 : Covers 1269450 gs 1269450 :=
  enlarge_seeds (n:=31) (ws:=words40950) level40950 ok (by decide) (by decide) (by decide) step40950
theorem fallback : checkGen 1269450 394 = true := check_of_cover (by decide) level1269450
#print axioms fallback
end Q1269450
namespace Q1291290
abbrev gs := gensFor 1291290 395 1291290
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1291290 gs 1 := initial_cover _ _
theorem level2 : Covers 1291290 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1291290 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1291290 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1291290 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 1291290 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level30030 : Covers 1291290 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level1291290 : Covers 1291290 gs 1291290 :=
  enlarge_seeds (n:=43) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) step30030
theorem fallback : checkGen 1291290 395 = true := check_of_cover (by decide) level1291290
#print axioms fallback
end Q1291290
namespace Q1272810
abbrev gs := gensFor 1272810 395 1272810
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1272810 gs 1 := initial_cover _ _
theorem level2 : Covers 1272810 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1272810 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1272810 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1272810 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 1272810 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level43890 : Covers 1272810 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level1272810 : Covers 1272810 gs 1272810 :=
  enlarge_seeds (n:=29) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) step43890
theorem fallback : checkGen 1272810 395 = true := check_of_cover (by decide) level1272810
#print axioms fallback
end Q1272810
namespace Q1275120
abbrev gs := gensFor 1275120 395 1275120
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1275120 gs 1 := initial_cover _ _
theorem level16 : Covers 1275120 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level144 : Covers 1275120 gs 144 :=
  enlarge_seeds (n:=9) (ws:=words16) level16 ok (by decide) (by decide) (by decide) step16
theorem level720 : Covers 1275120 gs 720 :=
  enlarge_seeds (n:=5) (ws:=words144) level144 ok (by decide) (by decide) (by decide) step144
theorem level5040 : Covers 1275120 gs 5040 :=
  enlarge_seeds (n:=7) (ws:=words720) level720 ok (by decide) (by decide) (by decide) step720
theorem level55440 : Covers 1275120 gs 55440 :=
  enlarge_seeds (n:=11) (ws:=words5040) level5040 ok (by decide) (by decide) (by decide) step5040
theorem level1275120 : Covers 1275120 gs 1275120 :=
  enlarge_seeds (n:=23) (ws:=words55440) level55440 ok (by decide) (by decide) (by decide) step55440
theorem fallback : checkGen 1275120 395 = true := check_of_cover (by decide) level1275120
#print axioms fallback
end Q1275120
end FM06.Lower.C4
