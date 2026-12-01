import SeedLift
import SeedNumeric4_01
namespace FM06.Lower.C4
open FM06.Search Ankeny.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q1097460
abbrev gs := gensFor 1097460 386 1097460
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1097460 gs 1 := initial_cover _ _
theorem level4 : Covers 1097460 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level36 : Covers 1097460 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level180 : Covers 1097460 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) step36
theorem level1260 : Covers 1097460 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) step180
theorem level16380 : Covers 1097460 gs 16380 :=
  enlarge_seeds (n:=13) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) step1260
theorem level1097460 : Covers 1097460 gs 1097460 :=
  enlarge_seeds (n:=67) (ws:=words16380) level16380 ok (by decide) (by decide) (by decide) step16380
theorem fallback : checkGen 1097460 386 = true := check_of_cover (by decide) level1097460
#print axioms fallback
end Q1097460
namespace Q1085280
abbrev gs := gensFor 1085280 386 1085280
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1085280 gs 1 := initial_cover _ _
theorem level32 : Covers 1085280 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level96 : Covers 1085280 gs 96 :=
  enlarge_seeds (n:=3) (ws:=words32) level32 ok (by decide) (by decide) (by decide) step32
theorem level480 : Covers 1085280 gs 480 :=
  enlarge_seeds (n:=5) (ws:=words96) level96 ok (by decide) (by decide) (by decide) step96
theorem level3360 : Covers 1085280 gs 3360 :=
  enlarge_seeds (n:=7) (ws:=words480) level480 ok (by decide) (by decide) (by decide) step480
theorem level57120 : Covers 1085280 gs 57120 :=
  enlarge_seeds (n:=17) (ws:=words3360) level3360 ok (by decide) (by decide) (by decide) step3360
theorem level1085280 : Covers 1085280 gs 1085280 :=
  enlarge_seeds (n:=19) (ws:=words57120) level57120 ok (by decide) (by decide) (by decide) step57120
theorem fallback : checkGen 1085280 386 = true := check_of_cover (by decide) level1085280
#print axioms fallback
end Q1085280
namespace Q1093950
abbrev gs := gensFor 1093950 386 1093950
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1093950 gs 1 := initial_cover _ _
theorem level2 : Covers 1093950 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 1093950 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level450 : Covers 1093950 gs 450 :=
  enlarge_seeds (n:=25) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level4950 : Covers 1093950 gs 4950 :=
  enlarge_seeds (n:=11) (ws:=words450) level450 ok (by decide) (by decide) (by decide) step450
theorem level64350 : Covers 1093950 gs 64350 :=
  enlarge_seeds (n:=13) (ws:=words4950) level4950 ok (by decide) (by decide) (by decide) step4950
theorem level1093950 : Covers 1093950 gs 1093950 :=
  enlarge_seeds (n:=17) (ws:=words64350) level64350 ok (by decide) (by decide) (by decide) step64350
theorem fallback : checkGen 1093950 386 = true := check_of_cover (by decide) level1093950
#print axioms fallback
end Q1093950
namespace Q1085370
abbrev gs := gensFor 1085370 386 1085370
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1085370 gs 1 := initial_cover _ _
theorem level2 : Covers 1085370 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1085370 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1085370 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level3630 : Covers 1085370 gs 3630 :=
  enlarge_seeds (n:=121) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level47190 : Covers 1085370 gs 47190 :=
  enlarge_seeds (n:=13) (ws:=words3630) level3630 ok (by decide) (by decide) (by decide) step3630
theorem level1085370 : Covers 1085370 gs 1085370 :=
  enlarge_seeds (n:=23) (ws:=words47190) level47190 ok (by decide) (by decide) (by decide) step47190
theorem fallback : checkGen 1085370 386 = true := check_of_cover (by decide) level1085370
#print axioms fallback
end Q1085370
namespace Q1111110
abbrev gs := gensFor 1111110 387 1111110
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1111110 gs 1 := initial_cover _ _
theorem level2 : Covers 1111110 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1111110 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1111110 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1111110 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 1111110 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level30030 : Covers 1111110 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level1111110 : Covers 1111110 gs 1111110 :=
  enlarge_seeds (n:=37) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) step30030
theorem fallback : checkGen 1111110 387 = true := check_of_cover (by decide) level1111110
#print axioms fallback
end Q1111110
namespace Q1115730
abbrev gs := gensFor 1115730 387 1115730
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1115730 gs 1 := initial_cover _ _
theorem level2 : Covers 1115730 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 1115730 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 1115730 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level4410 : Covers 1115730 gs 4410 :=
  enlarge_seeds (n:=49) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level48510 : Covers 1115730 gs 48510 :=
  enlarge_seeds (n:=11) (ws:=words4410) level4410 ok (by decide) (by decide) (by decide) step4410
theorem level1115730 : Covers 1115730 gs 1115730 :=
  enlarge_seeds (n:=23) (ws:=words48510) level48510 ok (by decide) (by decide) (by decide) step48510
theorem fallback : checkGen 1115730 387 = true := check_of_cover (by decide) level1115730
#print axioms fallback
end Q1115730
namespace Q1101870
abbrev gs := gensFor 1101870 387 1101870
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1101870 gs 1 := initial_cover _ _
theorem level2 : Covers 1101870 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level54 : Covers 1101870 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level270 : Covers 1101870 gs 270 :=
  enlarge_seeds (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) step54
theorem level1890 : Covers 1101870 gs 1890 :=
  enlarge_seeds (n:=7) (ws:=words270) level270 ok (by decide) (by decide) (by decide) step270
theorem level20790 : Covers 1101870 gs 20790 :=
  enlarge_seeds (n:=11) (ws:=words1890) level1890 ok (by decide) (by decide) (by decide) step1890
theorem level1101870 : Covers 1101870 gs 1101870 :=
  enlarge_seeds (n:=53) (ws:=words20790) level20790 ok (by decide) (by decide) (by decide) step20790
theorem fallback : checkGen 1101870 387 = true := check_of_cover (by decide) level1101870
#print axioms fallback
end Q1101870
namespace Q1120350
abbrev gs := gensFor 1120350 387 1120350
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1120350 gs 1 := initial_cover _ _
theorem level2 : Covers 1120350 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1120350 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level150 : Covers 1120350 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1050 : Covers 1120350 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) step150
theorem level11550 : Covers 1120350 gs 11550 :=
  enlarge_seeds (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) step1050
theorem level1120350 : Covers 1120350 gs 1120350 :=
  enlarge_seeds (n:=97) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) step11550
theorem fallback : checkGen 1120350 387 = true := check_of_cover (by decide) level1120350
#print axioms fallback
end Q1120350
namespace Q1113840
abbrev gs := gensFor 1113840 387 1113840
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1113840 gs 1 := initial_cover _ _
theorem level16 : Covers 1113840 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level144 : Covers 1113840 gs 144 :=
  enlarge_seeds (n:=9) (ws:=words16) level16 ok (by decide) (by decide) (by decide) step16
theorem level720 : Covers 1113840 gs 720 :=
  enlarge_seeds (n:=5) (ws:=words144) level144 ok (by decide) (by decide) (by decide) step144
theorem level5040 : Covers 1113840 gs 5040 :=
  enlarge_seeds (n:=7) (ws:=words720) level720 ok (by decide) (by decide) (by decide) step720
theorem level65520 : Covers 1113840 gs 65520 :=
  enlarge_seeds (n:=13) (ws:=words5040) level5040 ok (by decide) (by decide) (by decide) step5040
theorem level1113840 : Covers 1113840 gs 1113840 :=
  enlarge_seeds (n:=17) (ws:=words65520) level65520 ok (by decide) (by decide) (by decide) step65520
theorem fallback : checkGen 1113840 387 = true := check_of_cover (by decide) level1113840
#print axioms fallback
end Q1113840
namespace Q1108380
abbrev gs := gensFor 1108380 387 1108380
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1108380 gs 1 := initial_cover _ _
theorem level4 : Covers 1108380 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1108380 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 1108380 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level2940 : Covers 1108380 gs 2940 :=
  enlarge_seeds (n:=49) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level38220 : Covers 1108380 gs 38220 :=
  enlarge_seeds (n:=13) (ws:=words2940) level2940 ok (by decide) (by decide) (by decide) step2940
theorem level1108380 : Covers 1108380 gs 1108380 :=
  enlarge_seeds (n:=29) (ws:=words38220) level38220 ok (by decide) (by decide) (by decide) step38220
theorem fallback : checkGen 1108380 387 = true := check_of_cover (by decide) level1108380
#print axioms fallback
end Q1108380
namespace Q1119300
abbrev gs := gensFor 1119300 387 1119300
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1119300 gs 1 := initial_cover _ _
theorem level4 : Covers 1119300 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1119300 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level300 : Covers 1119300 gs 300 :=
  enlarge_seeds (n:=25) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level2100 : Covers 1119300 gs 2100 :=
  enlarge_seeds (n:=7) (ws:=words300) level300 ok (by decide) (by decide) (by decide) step300
theorem level27300 : Covers 1119300 gs 27300 :=
  enlarge_seeds (n:=13) (ws:=words2100) level2100 ok (by decide) (by decide) (by decide) step2100
theorem level1119300 : Covers 1119300 gs 1119300 :=
  enlarge_seeds (n:=41) (ws:=words27300) level27300 ok (by decide) (by decide) (by decide) step27300
theorem fallback : checkGen 1119300 387 = true := check_of_cover (by decide) level1119300
#print axioms fallback
end Q1119300
namespace Q1106700
abbrev gs := gensFor 1106700 387 1106700
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1106700 gs 1 := initial_cover _ _
theorem level4 : Covers 1106700 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1106700 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level300 : Covers 1106700 gs 300 :=
  enlarge_seeds (n:=25) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level2100 : Covers 1106700 gs 2100 :=
  enlarge_seeds (n:=7) (ws:=words300) level300 ok (by decide) (by decide) (by decide) step300
theorem level35700 : Covers 1106700 gs 35700 :=
  enlarge_seeds (n:=17) (ws:=words2100) level2100 ok (by decide) (by decide) (by decide) step2100
theorem level1106700 : Covers 1106700 gs 1106700 :=
  enlarge_seeds (n:=31) (ws:=words35700) level35700 ok (by decide) (by decide) (by decide) step35700
theorem fallback : checkGen 1106700 387 = true := check_of_cover (by decide) level1106700
#print axioms fallback
end Q1106700
namespace Q1101240
abbrev gs := gensFor 1101240 387 1101240
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1101240 gs 1 := initial_cover _ _
theorem level8 : Covers 1101240 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level72 : Covers 1101240 gs 72 :=
  enlarge_seeds (n:=9) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level360 : Covers 1101240 gs 360 :=
  enlarge_seeds (n:=5) (ws:=words72) level72 ok (by decide) (by decide) (by decide) step72
theorem level2520 : Covers 1101240 gs 2520 :=
  enlarge_seeds (n:=7) (ws:=words360) level360 ok (by decide) (by decide) (by decide) step360
theorem level47880 : Covers 1101240 gs 47880 :=
  enlarge_seeds (n:=19) (ws:=words2520) level2520 ok (by decide) (by decide) (by decide) step2520
theorem level1101240 : Covers 1101240 gs 1101240 :=
  enlarge_seeds (n:=23) (ws:=words47880) level47880 ok (by decide) (by decide) (by decide) step47880
theorem fallback : checkGen 1101240 387 = true := check_of_cover (by decide) level1101240
#print axioms fallback
end Q1101240
namespace Q1113210
abbrev gs := gensFor 1113210 387 1113210
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1113210 gs 1 := initial_cover _ _
theorem level2 : Covers 1113210 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level54 : Covers 1113210 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level270 : Covers 1113210 gs 270 :=
  enlarge_seeds (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) step54
theorem level1890 : Covers 1113210 gs 1890 :=
  enlarge_seeds (n:=7) (ws:=words270) level270 ok (by decide) (by decide) (by decide) step270
theorem level35910 : Covers 1113210 gs 35910 :=
  enlarge_seeds (n:=19) (ws:=words1890) level1890 ok (by decide) (by decide) (by decide) step1890
theorem level1113210 : Covers 1113210 gs 1113210 :=
  enlarge_seeds (n:=31) (ws:=words35910) level35910 ok (by decide) (by decide) (by decide) step35910
theorem fallback : checkGen 1113210 387 = true := check_of_cover (by decide) level1113210
#print axioms fallback
end Q1113210
namespace Q1119690
abbrev gs := gensFor 1119690 387 1119690
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1119690 gs 1 := initial_cover _ _
theorem level2 : Covers 1119690 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level54 : Covers 1119690 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level270 : Covers 1119690 gs 270 :=
  enlarge_seeds (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) step54
theorem level2970 : Covers 1119690 gs 2970 :=
  enlarge_seeds (n:=11) (ws:=words270) level270 ok (by decide) (by decide) (by decide) step270
theorem level38610 : Covers 1119690 gs 38610 :=
  enlarge_seeds (n:=13) (ws:=words2970) level2970 ok (by decide) (by decide) (by decide) step2970
theorem level1119690 : Covers 1119690 gs 1119690 :=
  enlarge_seeds (n:=29) (ws:=words38610) level38610 ok (by decide) (by decide) (by decide) step38610
theorem fallback : checkGen 1119690 387 = true := check_of_cover (by decide) level1119690
#print axioms fallback
end Q1119690
namespace Q1141140
abbrev gs := gensFor 1141140 388 1141140
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1141140 gs 1 := initial_cover _ _
theorem level4 : Covers 1141140 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1141140 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 1141140 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 1141140 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 1141140 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level60060 : Covers 1141140 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level1141140 : Covers 1141140 gs 1141140 :=
  enlarge_seeds (n:=19) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) step60060
theorem fallback : checkGen 1141140 388 = true := check_of_cover (by decide) level1141140
#print axioms fallback
end Q1141140
namespace Q1138830
abbrev gs := gensFor 1138830 388 1138830
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1138830 gs 1 := initial_cover _ _
theorem level2 : Covers 1138830 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1138830 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1138830 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1138830 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 1138830 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level39270 : Covers 1138830 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level1138830 : Covers 1138830 gs 1138830 :=
  enlarge_seeds (n:=29) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) step39270
theorem fallback : checkGen 1138830 388 = true := check_of_cover (by decide) level1138830
#print axioms fallback
end Q1138830
namespace Q1136520
abbrev gs := gensFor 1136520 388 1136520
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1136520 gs 1 := initial_cover _ _
theorem level8 : Covers 1136520 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level72 : Covers 1136520 gs 72 :=
  enlarge_seeds (n:=9) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level360 : Covers 1136520 gs 360 :=
  enlarge_seeds (n:=5) (ws:=words72) level72 ok (by decide) (by decide) (by decide) step72
theorem level2520 : Covers 1136520 gs 2520 :=
  enlarge_seeds (n:=7) (ws:=words360) level360 ok (by decide) (by decide) (by decide) step360
theorem level27720 : Covers 1136520 gs 27720 :=
  enlarge_seeds (n:=11) (ws:=words2520) level2520 ok (by decide) (by decide) (by decide) step2520
theorem level1136520 : Covers 1136520 gs 1136520 :=
  enlarge_seeds (n:=41) (ws:=words27720) level27720 ok (by decide) (by decide) (by decide) step27720
theorem fallback : checkGen 1136520 388 = true := check_of_cover (by decide) level1136520
#print axioms fallback
end Q1136520
namespace Q1127280
abbrev gs := gensFor 1127280 388 1127280
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1127280 gs 1 := initial_cover _ _
theorem level16 : Covers 1127280 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level48 : Covers 1127280 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) step16
theorem level240 : Covers 1127280 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) step48
theorem level1680 : Covers 1127280 gs 1680 :=
  enlarge_seeds (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) step240
theorem level18480 : Covers 1127280 gs 18480 :=
  enlarge_seeds (n:=11) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) step1680
theorem level1127280 : Covers 1127280 gs 1127280 :=
  enlarge_seeds (n:=61) (ws:=words18480) level18480 ok (by decide) (by decide) (by decide) step18480
theorem fallback : checkGen 1127280 388 = true := check_of_cover (by decide) level1127280
#print axioms fallback
end Q1127280
namespace Q1130220
abbrev gs := gensFor 1130220 388 1130220
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1130220 gs 1 := initial_cover _ _
theorem level4 : Covers 1130220 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level108 : Covers 1130220 gs 108 :=
  enlarge_seeds (n:=27) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level540 : Covers 1130220 gs 540 :=
  enlarge_seeds (n:=5) (ws:=words108) level108 ok (by decide) (by decide) (by decide) step108
theorem level3780 : Covers 1130220 gs 3780 :=
  enlarge_seeds (n:=7) (ws:=words540) level540 ok (by decide) (by decide) (by decide) step540
theorem level49140 : Covers 1130220 gs 49140 :=
  enlarge_seeds (n:=13) (ws:=words3780) level3780 ok (by decide) (by decide) (by decide) step3780
theorem level1130220 : Covers 1130220 gs 1130220 :=
  enlarge_seeds (n:=23) (ws:=words49140) level49140 ok (by decide) (by decide) (by decide) step49140
theorem fallback : checkGen 1130220 388 = true := check_of_cover (by decide) level1130220
#print axioms fallback
end Q1130220
namespace Q1127490
abbrev gs := gensFor 1127490 388 1127490
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1127490 gs 1 := initial_cover _ _
theorem level2 : Covers 1127490 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1127490 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1127490 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1470 : Covers 1127490 gs 1470 :=
  enlarge_seeds (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level19110 : Covers 1127490 gs 19110 :=
  enlarge_seeds (n:=13) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) step1470
theorem level1127490 : Covers 1127490 gs 1127490 :=
  enlarge_seeds (n:=59) (ws:=words19110) level19110 ok (by decide) (by decide) (by decide) step19110
theorem fallback : checkGen 1127490 388 = true := check_of_cover (by decide) level1127490
#print axioms fallback
end Q1127490
namespace Q1132950
abbrev gs := gensFor 1132950 388 1132950
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1132950 gs 1 := initial_cover _ _
theorem level2 : Covers 1132950 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1132950 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level150 : Covers 1132950 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1050 : Covers 1132950 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) step150
theorem level13650 : Covers 1132950 gs 13650 :=
  enlarge_seeds (n:=13) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) step1050
theorem level1132950 : Covers 1132950 gs 1132950 :=
  enlarge_seeds (n:=83) (ws:=words13650) level13650 ok (by decide) (by decide) (by decide) step13650
theorem fallback : checkGen 1132950 388 = true := check_of_cover (by decide) level1132950
#print axioms fallback
end Q1132950
namespace Q1120560
abbrev gs := gensFor 1120560 388 1120560
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1120560 gs 1 := initial_cover _ _
theorem level16 : Covers 1120560 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level48 : Covers 1120560 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) step16
theorem level240 : Covers 1120560 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) step48
theorem level1680 : Covers 1120560 gs 1680 :=
  enlarge_seeds (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) step240
theorem level38640 : Covers 1120560 gs 38640 :=
  enlarge_seeds (n:=23) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) step1680
theorem level1120560 : Covers 1120560 gs 1120560 :=
  enlarge_seeds (n:=29) (ws:=words38640) level38640 ok (by decide) (by decide) (by decide) step38640
theorem fallback : checkGen 1120560 388 = true := check_of_cover (by decide) level1120560
#print axioms fallback
end Q1120560
namespace Q1145760
abbrev gs := gensFor 1145760 389 1145760
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1145760 gs 1 := initial_cover _ _
theorem level32 : Covers 1145760 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level96 : Covers 1145760 gs 96 :=
  enlarge_seeds (n:=3) (ws:=words32) level32 ok (by decide) (by decide) (by decide) step32
theorem level480 : Covers 1145760 gs 480 :=
  enlarge_seeds (n:=5) (ws:=words96) level96 ok (by decide) (by decide) (by decide) step96
theorem level3360 : Covers 1145760 gs 3360 :=
  enlarge_seeds (n:=7) (ws:=words480) level480 ok (by decide) (by decide) (by decide) step480
theorem level36960 : Covers 1145760 gs 36960 :=
  enlarge_seeds (n:=11) (ws:=words3360) level3360 ok (by decide) (by decide) (by decide) step3360
theorem level1145760 : Covers 1145760 gs 1145760 :=
  enlarge_seeds (n:=31) (ws:=words36960) level36960 ok (by decide) (by decide) (by decide) step36960
theorem fallback : checkGen 1145760 389 = true := check_of_cover (by decide) level1145760
#print axioms fallback
end Q1145760
namespace Q1148070
abbrev gs := gensFor 1148070 389 1148070
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1148070 gs 1 := initial_cover _ _
theorem level2 : Covers 1148070 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1148070 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1148070 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1470 : Covers 1148070 gs 1470 :=
  enlarge_seeds (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level16170 : Covers 1148070 gs 16170 :=
  enlarge_seeds (n:=11) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) step1470
theorem level1148070 : Covers 1148070 gs 1148070 :=
  enlarge_seeds (n:=71) (ws:=words16170) level16170 ok (by decide) (by decide) (by decide) step16170
theorem fallback : checkGen 1148070 389 = true := check_of_cover (by decide) level1148070
#print axioms fallback
end Q1148070
namespace Q1150380
abbrev gs := gensFor 1150380 389 1150380
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1150380 gs 1 := initial_cover _ _
theorem level4 : Covers 1150380 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level36 : Covers 1150380 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level180 : Covers 1150380 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) step36
theorem level1260 : Covers 1150380 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) step180
theorem level13860 : Covers 1150380 gs 13860 :=
  enlarge_seeds (n:=11) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) step1260
theorem level1150380 : Covers 1150380 gs 1150380 :=
  enlarge_seeds (n:=83) (ws:=words13860) level13860 ok (by decide) (by decide) (by decide) step13860
theorem fallback : checkGen 1150380 389 = true := check_of_cover (by decide) level1150380
#print axioms fallback
end Q1150380
namespace Q1160250
abbrev gs := gensFor 1160250 389 1160250
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1160250 gs 1 := initial_cover _ _
theorem level2 : Covers 1160250 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1160250 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level750 : Covers 1160250 gs 750 :=
  enlarge_seeds (n:=125) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level5250 : Covers 1160250 gs 5250 :=
  enlarge_seeds (n:=7) (ws:=words750) level750 ok (by decide) (by decide) (by decide) step750
theorem level68250 : Covers 1160250 gs 68250 :=
  enlarge_seeds (n:=13) (ws:=words5250) level5250 ok (by decide) (by decide) (by decide) step5250
theorem level1160250 : Covers 1160250 gs 1160250 :=
  enlarge_seeds (n:=17) (ws:=words68250) level68250 ok (by decide) (by decide) (by decide) step68250
theorem fallback : checkGen 1160250 389 = true := check_of_cover (by decide) level1160250
#print axioms fallback
end Q1160250
namespace Q1154790
abbrev gs := gensFor 1154790 389 1154790
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1154790 gs 1 := initial_cover _ _
theorem level2 : Covers 1154790 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level54 : Covers 1154790 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level270 : Covers 1154790 gs 270 :=
  enlarge_seeds (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) step54
theorem level1890 : Covers 1154790 gs 1890 :=
  enlarge_seeds (n:=7) (ws:=words270) level270 ok (by decide) (by decide) (by decide) step270
theorem level24570 : Covers 1154790 gs 24570 :=
  enlarge_seeds (n:=13) (ws:=words1890) level1890 ok (by decide) (by decide) (by decide) step1890
theorem level1154790 : Covers 1154790 gs 1154790 :=
  enlarge_seeds (n:=47) (ws:=words24570) level24570 ok (by decide) (by decide) (by decide) step24570
theorem fallback : checkGen 1154790 389 = true := check_of_cover (by decide) level1154790
#print axioms fallback
end Q1154790
end FM06.Lower.C4
