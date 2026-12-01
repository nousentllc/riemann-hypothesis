import SeedLift
import SeedNumeric4_02
namespace FM06.Lower.C4
open FM06.Search Ankeny.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q1157520
abbrev gs := gensFor 1157520 389 1157520
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1157520 gs 1 := initial_cover _ _
theorem level16 : Covers 1157520 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level48 : Covers 1157520 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) step16
theorem level240 : Covers 1157520 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) step48
theorem level1680 : Covers 1157520 gs 1680 :=
  enlarge_seeds (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) step240
theorem level21840 : Covers 1157520 gs 21840 :=
  enlarge_seeds (n:=13) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) step1680
theorem level1157520 : Covers 1157520 gs 1157520 :=
  enlarge_seeds (n:=53) (ws:=words21840) level21840 ok (by decide) (by decide) (by decide) step21840
theorem fallback : checkGen 1157520 389 = true := check_of_cover (by decide) level1157520
#print axioms fallback
end Q1157520
namespace Q1153110
abbrev gs := gensFor 1153110 389 1153110
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1153110 gs 1 := initial_cover _ _
theorem level2 : Covers 1153110 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1153110 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1153110 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1153110 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level60690 : Covers 1153110 gs 60690 :=
  enlarge_seeds (n:=289) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level1153110 : Covers 1153110 gs 1153110 :=
  enlarge_seeds (n:=19) (ws:=words60690) level60690 ok (by decide) (by decide) (by decide) step60690
theorem fallback : checkGen 1153110 389 = true := check_of_cover (by decide) level1153110
#print axioms fallback
end Q1153110
namespace Q1149540
abbrev gs := gensFor 1149540 389 1149540
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1149540 gs 1 := initial_cover _ _
theorem level4 : Covers 1149540 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1149540 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 1149540 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level2940 : Covers 1149540 gs 2940 :=
  enlarge_seeds (n:=49) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level49980 : Covers 1149540 gs 49980 :=
  enlarge_seeds (n:=17) (ws:=words2940) level2940 ok (by decide) (by decide) (by decide) step2940
theorem level1149540 : Covers 1149540 gs 1149540 :=
  enlarge_seeds (n:=23) (ws:=words49980) level49980 ok (by decide) (by decide) (by decide) step49980
theorem fallback : checkGen 1149540 389 = true := check_of_cover (by decide) level1149540
#print axioms fallback
end Q1149540
namespace Q1157100
abbrev gs := gensFor 1157100 389 1157100
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1157100 gs 1 := initial_cover _ _
theorem level4 : Covers 1157100 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1157100 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level300 : Covers 1157100 gs 300 :=
  enlarge_seeds (n:=25) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level2100 : Covers 1157100 gs 2100 :=
  enlarge_seeds (n:=7) (ws:=words300) level300 ok (by decide) (by decide) (by decide) step300
theorem level39900 : Covers 1157100 gs 39900 :=
  enlarge_seeds (n:=19) (ws:=words2100) level2100 ok (by decide) (by decide) (by decide) step2100
theorem level1157100 : Covers 1157100 gs 1157100 :=
  enlarge_seeds (n:=29) (ws:=words39900) level39900 ok (by decide) (by decide) (by decide) step39900
theorem fallback : checkGen 1157100 389 = true := check_of_cover (by decide) level1157100
#print axioms fallback
end Q1157100
namespace Q1171170
abbrev gs := gensFor 1171170 390 1171170
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1171170 gs 1 := initial_cover _ _
theorem level2 : Covers 1171170 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 1171170 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 1171170 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 1171170 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level6930 : Covers 1171170 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level1171170 : Covers 1171170 gs 1171170 :=
  enlarge_seeds (n:=169) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) step6930
theorem fallback : checkGen 1171170 390 = true := check_of_cover (by decide) level1171170
#print axioms fallback
end Q1171170
namespace Q1178100
abbrev gs := gensFor 1178100 390 1178100
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1178100 gs 1 := initial_cover _ _
theorem level4 : Covers 1178100 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level36 : Covers 1178100 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level900 : Covers 1178100 gs 900 :=
  enlarge_seeds (n:=25) (ws:=words36) level36 ok (by decide) (by decide) (by decide) step36
theorem level6300 : Covers 1178100 gs 6300 :=
  enlarge_seeds (n:=7) (ws:=words900) level900 ok (by decide) (by decide) (by decide) step900
theorem level69300 : Covers 1178100 gs 69300 :=
  enlarge_seeds (n:=11) (ws:=words6300) level6300 ok (by decide) (by decide) (by decide) step6300
theorem level1178100 : Covers 1178100 gs 1178100 :=
  enlarge_seeds (n:=17) (ws:=words69300) level69300 ok (by decide) (by decide) (by decide) step69300
theorem fallback : checkGen 1178100 390 = true := check_of_cover (by decide) level1178100
#print axioms fallback
end Q1178100
namespace Q1168860
abbrev gs := gensFor 1168860 390 1168860
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1168860 gs 1 := initial_cover _ _
theorem level4 : Covers 1168860 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1168860 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 1168860 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 1168860 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level50820 : Covers 1168860 gs 50820 :=
  enlarge_seeds (n:=121) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level1168860 : Covers 1168860 gs 1168860 :=
  enlarge_seeds (n:=23) (ws:=words50820) level50820 ok (by decide) (by decide) (by decide) step50820
theorem fallback : checkGen 1168860 390 = true := check_of_cover (by decide) level1168860
#print axioms fallback
end Q1168860
namespace Q1180410
abbrev gs := gensFor 1180410 390 1180410
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1180410 gs 1 := initial_cover _ _
theorem level2 : Covers 1180410 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1180410 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1180410 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1470 : Covers 1180410 gs 1470 :=
  enlarge_seeds (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level16170 : Covers 1180410 gs 16170 :=
  enlarge_seeds (n:=11) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) step1470
theorem level1180410 : Covers 1180410 gs 1180410 :=
  enlarge_seeds (n:=73) (ws:=words16170) level16170 ok (by decide) (by decide) (by decide) step16170
theorem fallback : checkGen 1180410 390 = true := check_of_cover (by decide) level1180410
#print axioms fallback
end Q1180410
namespace Q1166550
abbrev gs := gensFor 1166550 390 1166550
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1166550 gs 1 := initial_cover _ _
theorem level2 : Covers 1166550 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1166550 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level150 : Covers 1166550 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1050 : Covers 1166550 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) step150
theorem level11550 : Covers 1166550 gs 11550 :=
  enlarge_seeds (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) step1050
theorem level1166550 : Covers 1166550 gs 1166550 :=
  enlarge_seeds (n:=101) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) step11550
theorem fallback : checkGen 1166550 390 = true := check_of_cover (by decide) level1166550
#print axioms fallback
end Q1166550
namespace Q1173900
abbrev gs := gensFor 1173900 390 1173900
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1173900 gs 1 := initial_cover _ _
theorem level4 : Covers 1173900 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1173900 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level300 : Covers 1173900 gs 300 :=
  enlarge_seeds (n:=25) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level2100 : Covers 1173900 gs 2100 :=
  enlarge_seeds (n:=7) (ws:=words300) level300 ok (by decide) (by decide) (by decide) step300
theorem level27300 : Covers 1173900 gs 27300 :=
  enlarge_seeds (n:=13) (ws:=words2100) level2100 ok (by decide) (by decide) (by decide) step2100
theorem level1173900 : Covers 1173900 gs 1173900 :=
  enlarge_seeds (n:=43) (ws:=words27300) level27300 ok (by decide) (by decide) (by decide) step27300
theorem fallback : checkGen 1173900 390 = true := check_of_cover (by decide) level1173900
#print axioms fallback
end Q1173900
namespace Q1165710
abbrev gs := gensFor 1165710 390 1165710
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1165710 gs 1 := initial_cover _ _
theorem level2 : Covers 1165710 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1165710 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1165710 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1470 : Covers 1165710 gs 1470 :=
  enlarge_seeds (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level19110 : Covers 1165710 gs 19110 :=
  enlarge_seeds (n:=13) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) step1470
theorem level1165710 : Covers 1165710 gs 1165710 :=
  enlarge_seeds (n:=61) (ws:=words19110) level19110 ok (by decide) (by decide) (by decide) step19110
theorem fallback : checkGen 1165710 390 = true := check_of_cover (by decide) level1165710
#print axioms fallback
end Q1165710
namespace Q1162980
abbrev gs := gensFor 1162980 390 1162980
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1162980 gs 1 := initial_cover _ _
theorem level4 : Covers 1162980 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level36 : Covers 1162980 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level180 : Covers 1162980 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) step36
theorem level1260 : Covers 1162980 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) step180
theorem level16380 : Covers 1162980 gs 16380 :=
  enlarge_seeds (n:=13) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) step1260
theorem level1162980 : Covers 1162980 gs 1162980 :=
  enlarge_seeds (n:=71) (ws:=words16380) level16380 ok (by decide) (by decide) (by decide) step16380
theorem fallback : checkGen 1162980 390 = true := check_of_cover (by decide) level1162980
#print axioms fallback
end Q1162980
namespace Q1170960
abbrev gs := gensFor 1170960 390 1170960
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1170960 gs 1 := initial_cover _ _
theorem level16 : Covers 1170960 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level48 : Covers 1170960 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) step16
theorem level240 : Covers 1170960 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) step48
theorem level1680 : Covers 1170960 gs 1680 :=
  enlarge_seeds (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) step240
theorem level28560 : Covers 1170960 gs 28560 :=
  enlarge_seeds (n:=17) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) step1680
theorem level1170960 : Covers 1170960 gs 1170960 :=
  enlarge_seeds (n:=41) (ws:=words28560) level28560 ok (by decide) (by decide) (by decide) step28560
theorem fallback : checkGen 1170960 390 = true := check_of_cover (by decide) level1170960
#print axioms fallback
end Q1170960
namespace Q1181040
abbrev gs := gensFor 1181040 390 1181040
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1181040 gs 1 := initial_cover _ _
theorem level16 : Covers 1181040 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level48 : Covers 1181040 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) step16
theorem level240 : Covers 1181040 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) step48
theorem level1680 : Covers 1181040 gs 1680 :=
  enlarge_seeds (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) step240
theorem level31920 : Covers 1181040 gs 31920 :=
  enlarge_seeds (n:=19) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) step1680
theorem level1181040 : Covers 1181040 gs 1181040 :=
  enlarge_seeds (n:=37) (ws:=words31920) level31920 ok (by decide) (by decide) (by decide) step31920
theorem fallback : checkGen 1181040 390 = true := check_of_cover (by decide) level1181040
#print axioms fallback
end Q1181040
namespace Q1166880
abbrev gs := gensFor 1166880 390 1166880
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1166880 gs 1 := initial_cover _ _
theorem level32 : Covers 1166880 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level96 : Covers 1166880 gs 96 :=
  enlarge_seeds (n:=3) (ws:=words32) level32 ok (by decide) (by decide) (by decide) step32
theorem level480 : Covers 1166880 gs 480 :=
  enlarge_seeds (n:=5) (ws:=words96) level96 ok (by decide) (by decide) (by decide) step96
theorem level5280 : Covers 1166880 gs 5280 :=
  enlarge_seeds (n:=11) (ws:=words480) level480 ok (by decide) (by decide) (by decide) step480
theorem level68640 : Covers 1166880 gs 68640 :=
  enlarge_seeds (n:=13) (ws:=words5280) level5280 ok (by decide) (by decide) (by decide) step5280
theorem level1166880 : Covers 1166880 gs 1166880 :=
  enlarge_seeds (n:=17) (ws:=words68640) level68640 ok (by decide) (by decide) (by decide) step68640
theorem fallback : checkGen 1166880 390 = true := check_of_cover (by decide) level1166880
#print axioms fallback
end Q1166880
namespace Q1172490
abbrev gs := gensFor 1172490 390 1172490
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1172490 gs 1 := initial_cover _ _
theorem level2 : Covers 1172490 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1172490 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1172490 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level3630 : Covers 1172490 gs 3630 :=
  enlarge_seeds (n:=121) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level61710 : Covers 1172490 gs 61710 :=
  enlarge_seeds (n:=17) (ws:=words3630) level3630 ok (by decide) (by decide) (by decide) step3630
theorem level1172490 : Covers 1172490 gs 1172490 :=
  enlarge_seeds (n:=19) (ws:=words61710) level61710 ok (by decide) (by decide) (by decide) step61710
theorem fallback : checkGen 1172490 390 = true := check_of_cover (by decide) level1172490
#print axioms fallback
end Q1172490
namespace Q1201200
abbrev gs := gensFor 1201200 391 1201200
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1201200 gs 1 := initial_cover _ _
theorem level16 : Covers 1201200 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level48 : Covers 1201200 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) step16
theorem level1200 : Covers 1201200 gs 1200 :=
  enlarge_seeds (n:=25) (ws:=words48) level48 ok (by decide) (by decide) (by decide) step48
theorem level8400 : Covers 1201200 gs 8400 :=
  enlarge_seeds (n:=7) (ws:=words1200) level1200 ok (by decide) (by decide) (by decide) step1200
theorem level92400 : Covers 1201200 gs 92400 :=
  enlarge_seeds (n:=11) (ws:=words8400) level8400 ok (by decide) (by decide) (by decide) step8400
theorem level1201200 : Covers 1201200 gs 1201200 :=
  enlarge_seeds (n:=13) (ws:=words92400) level92400 ok (by decide) (by decide) (by decide) step92400
theorem fallback : checkGen 1201200 391 = true := check_of_cover (by decide) level1201200
#print axioms fallback
end Q1201200
namespace Q1185030
abbrev gs := gensFor 1185030 391 1185030
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1185030 gs 1 := initial_cover _ _
theorem level2 : Covers 1185030 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level162 : Covers 1185030 gs 162 :=
  enlarge_seeds (n:=81) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level810 : Covers 1185030 gs 810 :=
  enlarge_seeds (n:=5) (ws:=words162) level162 ok (by decide) (by decide) (by decide) step162
theorem level5670 : Covers 1185030 gs 5670 :=
  enlarge_seeds (n:=7) (ws:=words810) level810 ok (by decide) (by decide) (by decide) step810
theorem level62370 : Covers 1185030 gs 62370 :=
  enlarge_seeds (n:=11) (ws:=words5670) level5670 ok (by decide) (by decide) (by decide) step5670
theorem level1185030 : Covers 1185030 gs 1185030 :=
  enlarge_seeds (n:=19) (ws:=words62370) level62370 ok (by decide) (by decide) (by decide) step62370
theorem fallback : checkGen 1185030 391 = true := check_of_cover (by decide) level1185030
#print axioms fallback
end Q1185030
namespace Q1196580
abbrev gs := gensFor 1196580 391 1196580
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1196580 gs 1 := initial_cover _ _
theorem level4 : Covers 1196580 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1196580 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 1196580 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level2940 : Covers 1196580 gs 2940 :=
  enlarge_seeds (n:=49) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level32340 : Covers 1196580 gs 32340 :=
  enlarge_seeds (n:=11) (ws:=words2940) level2940 ok (by decide) (by decide) (by decide) step2940
theorem level1196580 : Covers 1196580 gs 1196580 :=
  enlarge_seeds (n:=37) (ws:=words32340) level32340 ok (by decide) (by decide) (by decide) step32340
theorem fallback : checkGen 1196580 391 = true := check_of_cover (by decide) level1196580
#print axioms fallback
end Q1196580
namespace Q1191960
abbrev gs := gensFor 1191960 391 1191960
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1191960 gs 1 := initial_cover _ _
theorem level8 : Covers 1191960 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level72 : Covers 1191960 gs 72 :=
  enlarge_seeds (n:=9) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level360 : Covers 1191960 gs 360 :=
  enlarge_seeds (n:=5) (ws:=words72) level72 ok (by decide) (by decide) (by decide) step72
theorem level2520 : Covers 1191960 gs 2520 :=
  enlarge_seeds (n:=7) (ws:=words360) level360 ok (by decide) (by decide) (by decide) step360
theorem level27720 : Covers 1191960 gs 27720 :=
  enlarge_seeds (n:=11) (ws:=words2520) level2520 ok (by decide) (by decide) (by decide) step2520
theorem level1191960 : Covers 1191960 gs 1191960 :=
  enlarge_seeds (n:=43) (ws:=words27720) level27720 ok (by decide) (by decide) (by decide) step27720
theorem fallback : checkGen 1191960 391 = true := check_of_cover (by decide) level1191960
#print axioms fallback
end Q1191960
namespace Q1194270
abbrev gs := gensFor 1194270 391 1194270
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1194270 gs 1 := initial_cover _ _
theorem level2 : Covers 1194270 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1194270 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1194270 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1194270 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level25410 : Covers 1194270 gs 25410 :=
  enlarge_seeds (n:=121) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level1194270 : Covers 1194270 gs 1194270 :=
  enlarge_seeds (n:=47) (ws:=words25410) level25410 ok (by decide) (by decide) (by decide) step25410
theorem fallback : checkGen 1194270 391 = true := check_of_cover (by decide) level1194270
#print axioms fallback
end Q1194270
namespace Q1189650
abbrev gs := gensFor 1189650 391 1189650
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1189650 gs 1 := initial_cover _ _
theorem level2 : Covers 1189650 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1189650 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level150 : Covers 1189650 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1050 : Covers 1189650 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) step150
theorem level11550 : Covers 1189650 gs 11550 :=
  enlarge_seeds (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) step1050
theorem level1189650 : Covers 1189650 gs 1189650 :=
  enlarge_seeds (n:=103) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) step11550
theorem fallback : checkGen 1189650 391 = true := check_of_cover (by decide) level1189650
#print axioms fallback
end Q1189650
namespace Q1193010
abbrev gs := gensFor 1193010 391 1193010
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1193010 gs 1 := initial_cover _ _
theorem level2 : Covers 1193010 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1193010 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1193010 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1193010 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 1193010 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level51870 : Covers 1193010 gs 51870 :=
  enlarge_seeds (n:=19) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level1193010 : Covers 1193010 gs 1193010 :=
  enlarge_seeds (n:=23) (ws:=words51870) level51870 ok (by decide) (by decide) (by decide) step51870
theorem fallback : checkGen 1193010 391 = true := check_of_cover (by decide) level1193010
#print axioms fallback
end Q1193010
namespace Q1187550
abbrev gs := gensFor 1187550 391 1187550
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1187550 gs 1 := initial_cover _ _
theorem level2 : Covers 1187550 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 1187550 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level450 : Covers 1187550 gs 450 :=
  enlarge_seeds (n:=25) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level3150 : Covers 1187550 gs 3150 :=
  enlarge_seeds (n:=7) (ws:=words450) level450 ok (by decide) (by decide) (by decide) step450
theorem level40950 : Covers 1187550 gs 40950 :=
  enlarge_seeds (n:=13) (ws:=words3150) level3150 ok (by decide) (by decide) (by decide) step3150
theorem level1187550 : Covers 1187550 gs 1187550 :=
  enlarge_seeds (n:=29) (ws:=words40950) level40950 ok (by decide) (by decide) (by decide) step40950
theorem fallback : checkGen 1187550 391 = true := check_of_cover (by decide) level1187550
#print axioms fallback
end Q1187550
namespace Q1184820
abbrev gs := gensFor 1184820 391 1184820
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1184820 gs 1 := initial_cover _ _
theorem level4 : Covers 1184820 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1184820 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 1184820 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level2940 : Covers 1184820 gs 2940 :=
  enlarge_seeds (n:=49) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level38220 : Covers 1184820 gs 38220 :=
  enlarge_seeds (n:=13) (ws:=words2940) level2940 ok (by decide) (by decide) (by decide) step2940
theorem level1184820 : Covers 1184820 gs 1184820 :=
  enlarge_seeds (n:=31) (ws:=words38220) level38220 ok (by decide) (by decide) (by decide) step38220
theorem fallback : checkGen 1184820 391 = true := check_of_cover (by decide) level1184820
#print axioms fallback
end Q1184820
namespace Q1195740
abbrev gs := gensFor 1195740 391 1195740
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1195740 gs 1 := initial_cover _ _
theorem level4 : Covers 1195740 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level36 : Covers 1195740 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level180 : Covers 1195740 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) step36
theorem level1260 : Covers 1195740 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) step180
theorem level16380 : Covers 1195740 gs 16380 :=
  enlarge_seeds (n:=13) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) step1260
theorem level1195740 : Covers 1195740 gs 1195740 :=
  enlarge_seeds (n:=73) (ws:=words16380) level16380 ok (by decide) (by decide) (by decide) step16380
theorem fallback : checkGen 1195740 391 = true := check_of_cover (by decide) level1195740
#print axioms fallback
end Q1195740
namespace Q1188810
abbrev gs := gensFor 1188810 391 1188810
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1188810 gs 1 := initial_cover _ _
theorem level2 : Covers 1188810 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level54 : Covers 1188810 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level270 : Covers 1188810 gs 270 :=
  enlarge_seeds (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) step54
theorem level1890 : Covers 1188810 gs 1890 :=
  enlarge_seeds (n:=7) (ws:=words270) level270 ok (by decide) (by decide) (by decide) step270
theorem level32130 : Covers 1188810 gs 32130 :=
  enlarge_seeds (n:=17) (ws:=words1890) level1890 ok (by decide) (by decide) (by decide) step1890
theorem level1188810 : Covers 1188810 gs 1188810 :=
  enlarge_seeds (n:=37) (ws:=words32130) level32130 ok (by decide) (by decide) (by decide) step32130
theorem fallback : checkGen 1188810 391 = true := check_of_cover (by decide) level1188810
#print axioms fallback
end Q1188810
namespace Q1184040
abbrev gs := gensFor 1184040 391 1184040
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1184040 gs 1 := initial_cover _ _
theorem level8 : Covers 1184040 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level72 : Covers 1184040 gs 72 :=
  enlarge_seeds (n:=9) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level360 : Covers 1184040 gs 360 :=
  enlarge_seeds (n:=5) (ws:=words72) level72 ok (by decide) (by decide) (by decide) step72
theorem level3960 : Covers 1184040 gs 3960 :=
  enlarge_seeds (n:=11) (ws:=words360) level360 ok (by decide) (by decide) (by decide) step360
theorem level51480 : Covers 1184040 gs 51480 :=
  enlarge_seeds (n:=13) (ws:=words3960) level3960 ok (by decide) (by decide) (by decide) step3960
theorem level1184040 : Covers 1184040 gs 1184040 :=
  enlarge_seeds (n:=23) (ws:=words51480) level51480 ok (by decide) (by decide) (by decide) step51480
theorem fallback : checkGen 1184040 391 = true := check_of_cover (by decide) level1184040
#print axioms fallback
end Q1184040
end FM06.Lower.C4
