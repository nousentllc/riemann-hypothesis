import SeedLift
import SeedNumeric4_09
namespace FM06.Lower.C4
open FM06.Search Ankeny.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q1845690
abbrev gs := gensFor 1845690 416 1845690
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1845690 gs 1 := initial_cover _ _
theorem level2 : Covers 1845690 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1845690 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1845690 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1845690 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 1845690 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level39270 : Covers 1845690 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level1845690 : Covers 1845690 gs 1845690 :=
  enlarge_seeds (n:=47) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) step39270
theorem fallback : checkGen 1845690 416 = true := check_of_cover (by decide) level1845690
#print axioms fallback
end Q1845690
namespace Q1843380
abbrev gs := gensFor 1843380 416 1843380
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1843380 gs 1 := initial_cover _ _
theorem level4 : Covers 1843380 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level36 : Covers 1843380 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level180 : Covers 1843380 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) step36
theorem level8820 : Covers 1843380 gs 8820 :=
  enlarge_seeds (n:=49) (ws:=words180) level180 ok (by decide) (by decide) (by decide) step180
theorem level97020 : Covers 1843380 gs 97020 :=
  enlarge_seeds (n:=11) (ws:=words8820) level8820 ok (by decide) (by decide) (by decide) step8820
theorem level1843380 : Covers 1843380 gs 1843380 :=
  enlarge_seeds (n:=19) (ws:=words97020) level97020 ok (by decide) (by decide) (by decide) step97020
theorem fallback : checkGen 1843380 416 = true := check_of_cover (by decide) level1843380
#print axioms fallback
end Q1843380
namespace Q1859550
abbrev gs := gensFor 1859550 416 1859550
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1859550 gs 1 := initial_cover _ _
theorem level2 : Covers 1859550 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1859550 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level150 : Covers 1859550 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level7350 : Covers 1859550 gs 7350 :=
  enlarge_seeds (n:=49) (ws:=words150) level150 ok (by decide) (by decide) (by decide) step150
theorem level80850 : Covers 1859550 gs 80850 :=
  enlarge_seeds (n:=11) (ws:=words7350) level7350 ok (by decide) (by decide) (by decide) step7350
theorem level1859550 : Covers 1859550 gs 1859550 :=
  enlarge_seeds (n:=23) (ws:=words80850) level80850 ok (by decide) (by decide) (by decide) step80850
theorem fallback : checkGen 1859550 416 = true := check_of_cover (by decide) level1859550
#print axioms fallback
end Q1859550
namespace Q1856400
abbrev gs := gensFor 1856400 416 1856400
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1856400 gs 1 := initial_cover _ _
theorem level16 : Covers 1856400 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level48 : Covers 1856400 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) step16
theorem level1200 : Covers 1856400 gs 1200 :=
  enlarge_seeds (n:=25) (ws:=words48) level48 ok (by decide) (by decide) (by decide) step48
theorem level8400 : Covers 1856400 gs 8400 :=
  enlarge_seeds (n:=7) (ws:=words1200) level1200 ok (by decide) (by decide) (by decide) step1200
theorem level109200 : Covers 1856400 gs 109200 :=
  enlarge_seeds (n:=13) (ws:=words8400) level8400 ok (by decide) (by decide) (by decide) step8400
theorem level1856400 : Covers 1856400 gs 1856400 :=
  enlarge_seeds (n:=17) (ws:=words109200) level109200 ok (by decide) (by decide) (by decide) step109200
theorem fallback : checkGen 1856400 416 = true := check_of_cover (by decide) level1856400
#print axioms fallback
end Q1856400
namespace Q1867320
abbrev gs := gensFor 1867320 416 1867320
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1867320 gs 1 := initial_cover _ _
theorem level8 : Covers 1867320 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level216 : Covers 1867320 gs 216 :=
  enlarge_seeds (n:=27) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level1080 : Covers 1867320 gs 1080 :=
  enlarge_seeds (n:=5) (ws:=words216) level216 ok (by decide) (by decide) (by decide) step216
theorem level7560 : Covers 1867320 gs 7560 :=
  enlarge_seeds (n:=7) (ws:=words1080) level1080 ok (by decide) (by decide) (by decide) step1080
theorem level98280 : Covers 1867320 gs 98280 :=
  enlarge_seeds (n:=13) (ws:=words7560) level7560 ok (by decide) (by decide) (by decide) step7560
theorem level1867320 : Covers 1867320 gs 1867320 :=
  enlarge_seeds (n:=19) (ws:=words98280) level98280 ok (by decide) (by decide) (by decide) step98280
theorem fallback : checkGen 1867320 416 = true := check_of_cover (by decide) level1867320
#print axioms fallback
end Q1867320
namespace Q1891890
abbrev gs := gensFor 1891890 417 1891890
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1891890 gs 1 := initial_cover _ _
theorem level2 : Covers 1891890 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level54 : Covers 1891890 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level270 : Covers 1891890 gs 270 :=
  enlarge_seeds (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) step54
theorem level13230 : Covers 1891890 gs 13230 :=
  enlarge_seeds (n:=49) (ws:=words270) level270 ok (by decide) (by decide) (by decide) step270
theorem level145530 : Covers 1891890 gs 145530 :=
  enlarge_seeds (n:=11) (ws:=words13230) level13230 ok (by decide) (by decide) (by decide) step13230
theorem level1891890 : Covers 1891890 gs 1891890 :=
  enlarge_seeds (n:=13) (ws:=words145530) level145530 ok (by decide) (by decide) (by decide) step145530
theorem fallback : checkGen 1891890 417 = true := check_of_cover (by decide) level1891890
#print axioms fallback
end Q1891890
namespace Q1884960
abbrev gs := gensFor 1884960 417 1884960
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1884960 gs 1 := initial_cover _ _
theorem level32 : Covers 1884960 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level288 : Covers 1884960 gs 288 :=
  enlarge_seeds (n:=9) (ws:=words32) level32 ok (by decide) (by decide) (by decide) step32
theorem level1440 : Covers 1884960 gs 1440 :=
  enlarge_seeds (n:=5) (ws:=words288) level288 ok (by decide) (by decide) (by decide) step288
theorem level10080 : Covers 1884960 gs 10080 :=
  enlarge_seeds (n:=7) (ws:=words1440) level1440 ok (by decide) (by decide) (by decide) step1440
theorem level110880 : Covers 1884960 gs 110880 :=
  enlarge_seeds (n:=11) (ws:=words10080) level10080 ok (by decide) (by decide) (by decide) step10080
theorem level1884960 : Covers 1884960 gs 1884960 :=
  enlarge_seeds (n:=17) (ws:=words110880) level110880 ok (by decide) (by decide) (by decide) step110880
theorem fallback : checkGen 1884960 417 = true := check_of_cover (by decide) level1884960
#print axioms fallback
end Q1884960
namespace Q1887270
abbrev gs := gensFor 1887270 417 1887270
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1887270 gs 1 := initial_cover _ _
theorem level2 : Covers 1887270 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1887270 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1887270 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1887270 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 1887270 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level43890 : Covers 1887270 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level1887270 : Covers 1887270 gs 1887270 :=
  enlarge_seeds (n:=43) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) step43890
theorem fallback : checkGen 1887270 417 = true := check_of_cover (by decide) level1887270
#print axioms fallback
end Q1887270
namespace Q1875720
abbrev gs := gensFor 1875720 417 1875720
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1875720 gs 1 := initial_cover _ _
theorem level8 : Covers 1875720 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 1875720 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 1875720 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level5880 : Covers 1875720 gs 5880 :=
  enlarge_seeds (n:=49) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level64680 : Covers 1875720 gs 64680 :=
  enlarge_seeds (n:=11) (ws:=words5880) level5880 ok (by decide) (by decide) (by decide) step5880
theorem level1875720 : Covers 1875720 gs 1875720 :=
  enlarge_seeds (n:=29) (ws:=words64680) level64680 ok (by decide) (by decide) (by decide) step64680
theorem fallback : checkGen 1875720 417 = true := check_of_cover (by decide) level1875720
#print axioms fallback
end Q1875720
namespace Q1883700
abbrev gs := gensFor 1883700 417 1883700
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1883700 gs 1 := initial_cover _ _
theorem level4 : Covers 1883700 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level36 : Covers 1883700 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level900 : Covers 1883700 gs 900 :=
  enlarge_seeds (n:=25) (ws:=words36) level36 ok (by decide) (by decide) (by decide) step36
theorem level6300 : Covers 1883700 gs 6300 :=
  enlarge_seeds (n:=7) (ws:=words900) level900 ok (by decide) (by decide) (by decide) step900
theorem level81900 : Covers 1883700 gs 81900 :=
  enlarge_seeds (n:=13) (ws:=words6300) level6300 ok (by decide) (by decide) (by decide) step6300
theorem level1883700 : Covers 1883700 gs 1883700 :=
  enlarge_seeds (n:=23) (ws:=words81900) level81900 ok (by decide) (by decide) (by decide) step81900
theorem fallback : checkGen 1883700 417 = true := check_of_cover (by decide) level1883700
#print axioms fallback
end Q1883700
namespace Q1874730
abbrev gs := gensFor 1874730 417 1874730
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1874730 gs 1 := initial_cover _ _
theorem level2 : Covers 1874730 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1874730 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1874730 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level330 : Covers 1874730 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level4290 : Covers 1874730 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) step330
theorem level81510 : Covers 1874730 gs 81510 :=
  enlarge_seeds (n:=19) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) step4290
theorem level1874730 : Covers 1874730 gs 1874730 :=
  enlarge_seeds (n:=23) (ws:=words81510) level81510 ok (by decide) (by decide) (by decide) step81510
theorem fallback : checkGen 1874730 417 = true := check_of_cover (by decide) level1874730
#print axioms fallback
end Q1874730
namespace Q1921920
abbrev gs := gensFor 1921920 418 1921920
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1921920 gs 1 := initial_cover _ _
theorem level128 : Covers 1921920 gs 128 :=
  enlarge_seeds (n:=128) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level384 : Covers 1921920 gs 384 :=
  enlarge_seeds (n:=3) (ws:=words128) level128 ok (by decide) (by decide) (by decide) step128
theorem level1920 : Covers 1921920 gs 1920 :=
  enlarge_seeds (n:=5) (ws:=words384) level384 ok (by decide) (by decide) (by decide) step384
theorem level13440 : Covers 1921920 gs 13440 :=
  enlarge_seeds (n:=7) (ws:=words1920) level1920 ok (by decide) (by decide) (by decide) step1920
theorem level147840 : Covers 1921920 gs 147840 :=
  enlarge_seeds (n:=11) (ws:=words13440) level13440 ok (by decide) (by decide) (by decide) step13440
theorem level1921920 : Covers 1921920 gs 1921920 :=
  enlarge_seeds (n:=13) (ws:=words147840) level147840 ok (by decide) (by decide) (by decide) step147840
theorem fallback : checkGen 1921920 418 = true := check_of_cover (by decide) level1921920
#print axioms fallback
end Q1921920
namespace Q1924230
abbrev gs := gensFor 1924230 418 1924230
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1924230 gs 1 := initial_cover _ _
theorem level2 : Covers 1924230 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1924230 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1924230 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level10290 : Covers 1924230 gs 10290 :=
  enlarge_seeds (n:=343) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level113190 : Covers 1924230 gs 113190 :=
  enlarge_seeds (n:=11) (ws:=words10290) level10290 ok (by decide) (by decide) (by decide) step10290
theorem level1924230 : Covers 1924230 gs 1924230 :=
  enlarge_seeds (n:=17) (ws:=words113190) level113190 ok (by decide) (by decide) (by decide) step113190
theorem fallback : checkGen 1924230 418 = true := check_of_cover (by decide) level1924230
#print axioms fallback
end Q1924230
namespace Q1931160
abbrev gs := gensFor 1931160 418 1931160
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1931160 gs 1 := initial_cover _ _
theorem level8 : Covers 1931160 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 1931160 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 1931160 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level840 : Covers 1931160 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level101640 : Covers 1931160 gs 101640 :=
  enlarge_seeds (n:=121) (ws:=words840) level840 ok (by decide) (by decide) (by decide) step840
theorem level1931160 : Covers 1931160 gs 1931160 :=
  enlarge_seeds (n:=19) (ws:=words101640) level101640 ok (by decide) (by decide) (by decide) step101640
theorem fallback : checkGen 1931160 418 = true := check_of_cover (by decide) level1931160
#print axioms fallback
end Q1931160
namespace Q1912680
abbrev gs := gensFor 1912680 418 1912680
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1912680 gs 1 := initial_cover _ _
theorem level8 : Covers 1912680 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level216 : Covers 1912680 gs 216 :=
  enlarge_seeds (n:=27) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level1080 : Covers 1912680 gs 1080 :=
  enlarge_seeds (n:=5) (ws:=words216) level216 ok (by decide) (by decide) (by decide) step216
theorem level7560 : Covers 1912680 gs 7560 :=
  enlarge_seeds (n:=7) (ws:=words1080) level1080 ok (by decide) (by decide) (by decide) step1080
theorem level83160 : Covers 1912680 gs 83160 :=
  enlarge_seeds (n:=11) (ws:=words7560) level7560 ok (by decide) (by decide) (by decide) step7560
theorem level1912680 : Covers 1912680 gs 1912680 :=
  enlarge_seeds (n:=23) (ws:=words83160) level83160 ok (by decide) (by decide) (by decide) step83160
theorem fallback : checkGen 1912680 418 = true := check_of_cover (by decide) level1912680
#print axioms fallback
end Q1912680
namespace Q1902810
abbrev gs := gensFor 1902810 418 1902810
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1902810 gs 1 := initial_cover _ _
theorem level2 : Covers 1902810 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1902810 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1902810 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1902810 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 1902810 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level46410 : Covers 1902810 gs 46410 :=
  enlarge_seeds (n:=17) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level1902810 : Covers 1902810 gs 1902810 :=
  enlarge_seeds (n:=41) (ws:=words46410) level46410 ok (by decide) (by decide) (by decide) step46410
theorem fallback : checkGen 1902810 418 = true := check_of_cover (by decide) level1902810
#print axioms fallback
end Q1902810
namespace Q1919190
abbrev gs := gensFor 1919190 418 1919190
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1919190 gs 1 := initial_cover _ _
theorem level2 : Covers 1919190 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1919190 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1919190 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1919190 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 1919190 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level51870 : Covers 1919190 gs 51870 :=
  enlarge_seeds (n:=19) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level1919190 : Covers 1919190 gs 1919190 :=
  enlarge_seeds (n:=37) (ws:=words51870) level51870 ok (by decide) (by decide) (by decide) step51870
theorem fallback : checkGen 1919190 418 = true := check_of_cover (by decide) level1919190
#print axioms fallback
end Q1919190
namespace Q1951950
abbrev gs := gensFor 1951950 419 1951950
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1951950 gs 1 := initial_cover _ _
theorem level2 : Covers 1951950 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1951950 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level150 : Covers 1951950 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1050 : Covers 1951950 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) step150
theorem level11550 : Covers 1951950 gs 11550 :=
  enlarge_seeds (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) step1050
theorem level1951950 : Covers 1951950 gs 1951950 :=
  enlarge_seeds (n:=169) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) step11550
theorem fallback : checkGen 1951950 419 = true := check_of_cover (by decide) level1951950
#print axioms fallback
end Q1951950
namespace Q1963500
abbrev gs := gensFor 1963500 419 1963500
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1963500 gs 1 := initial_cover _ _
theorem level4 : Covers 1963500 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1963500 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level1500 : Covers 1963500 gs 1500 :=
  enlarge_seeds (n:=125) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level10500 : Covers 1963500 gs 10500 :=
  enlarge_seeds (n:=7) (ws:=words1500) level1500 ok (by decide) (by decide) (by decide) step1500
theorem level115500 : Covers 1963500 gs 115500 :=
  enlarge_seeds (n:=11) (ws:=words10500) level10500 ok (by decide) (by decide) (by decide) step10500
theorem level1963500 : Covers 1963500 gs 1963500 :=
  enlarge_seeds (n:=17) (ws:=words115500) level115500 ok (by decide) (by decide) (by decide) step115500
theorem fallback : checkGen 1963500 419 = true := check_of_cover (by decide) level1963500
#print axioms fallback
end Q1963500
namespace Q1965810
abbrev gs := gensFor 1965810 419 1965810
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1965810 gs 1 := initial_cover _ _
theorem level2 : Covers 1965810 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1965810 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1965810 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1965810 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 1965810 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level53130 : Covers 1965810 gs 53130 :=
  enlarge_seeds (n:=23) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level1965810 : Covers 1965810 gs 1965810 :=
  enlarge_seeds (n:=37) (ws:=words53130) level53130 ok (by decide) (by decide) (by decide) step53130
theorem fallback : checkGen 1965810 419 = true := check_of_cover (by decide) level1965810
#print axioms fallback
end Q1965810
namespace Q1949220
abbrev gs := gensFor 1949220 419 1949220
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1949220 gs 1 := initial_cover _ _
theorem level4 : Covers 1949220 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level36 : Covers 1949220 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level180 : Covers 1949220 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) step36
theorem level8820 : Covers 1949220 gs 8820 :=
  enlarge_seeds (n:=49) (ws:=words180) level180 ok (by decide) (by decide) (by decide) step180
theorem level114660 : Covers 1949220 gs 114660 :=
  enlarge_seeds (n:=13) (ws:=words8820) level8820 ok (by decide) (by decide) (by decide) step8820
theorem level1949220 : Covers 1949220 gs 1949220 :=
  enlarge_seeds (n:=17) (ws:=words114660) level114660 ok (by decide) (by decide) (by decide) step114660
theorem fallback : checkGen 1949220 419 = true := check_of_cover (by decide) level1949220
#print axioms fallback
end Q1949220
namespace Q1946490
abbrev gs := gensFor 1946490 419 1946490
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1946490 gs 1 := initial_cover _ _
theorem level2 : Covers 1946490 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1946490 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1946490 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1946490 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 1946490 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level62790 : Covers 1946490 gs 62790 :=
  enlarge_seeds (n:=23) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level1946490 : Covers 1946490 gs 1946490 :=
  enlarge_seeds (n:=31) (ws:=words62790) level62790 ok (by decide) (by decide) (by decide) step62790
theorem fallback : checkGen 1946490 419 = true := check_of_cover (by decide) level1946490
#print axioms fallback
end Q1946490
namespace Q1967070
abbrev gs := gensFor 1967070 419 1967070
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1967070 gs 1 := initial_cover _ _
theorem level2 : Covers 1967070 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1967070 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1967070 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1967070 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level3570 : Covers 1967070 gs 3570 :=
  enlarge_seeds (n:=17) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level67830 : Covers 1967070 gs 67830 :=
  enlarge_seeds (n:=19) (ws:=words3570) level3570 ok (by decide) (by decide) (by decide) step3570
theorem level1967070 : Covers 1967070 gs 1967070 :=
  enlarge_seeds (n:=29) (ws:=words67830) level67830 ok (by decide) (by decide) (by decide) step67830
theorem fallback : checkGen 1967070 419 = true := check_of_cover (by decide) level1967070
#print axioms fallback
end Q1967070
namespace Q1939938
abbrev gs := gensFor 1939938 419 1939938
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1939938 gs 1 := initial_cover _ _
theorem level2 : Covers 1939938 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1939938 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level42 : Covers 1939938 gs 42 :=
  enlarge_seeds (n:=7) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level462 : Covers 1939938 gs 462 :=
  enlarge_seeds (n:=11) (ws:=words42) level42 ok (by decide) (by decide) (by decide) step42
theorem level6006 : Covers 1939938 gs 6006 :=
  enlarge_seeds (n:=13) (ws:=words462) level462 ok (by decide) (by decide) (by decide) step462
theorem level102102 : Covers 1939938 gs 102102 :=
  enlarge_seeds (n:=17) (ws:=words6006) level6006 ok (by decide) (by decide) (by decide) step6006
theorem level1939938 : Covers 1939938 gs 1939938 :=
  enlarge_seeds (n:=19) (ws:=words102102) level102102 ok (by decide) (by decide) (by decide) step102102
theorem fallback : checkGen 1939938 419 = true := check_of_cover (by decide) level1939938
#print axioms fallback
end Q1939938
namespace Q1981980
abbrev gs := gensFor 1981980 420 1981980
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1981980 gs 1 := initial_cover _ _
theorem level4 : Covers 1981980 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level36 : Covers 1981980 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level180 : Covers 1981980 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) step36
theorem level1260 : Covers 1981980 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) step180
theorem level152460 : Covers 1981980 gs 152460 :=
  enlarge_seeds (n:=121) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) step1260
theorem level1981980 : Covers 1981980 gs 1981980 :=
  enlarge_seeds (n:=13) (ws:=words152460) level152460 ok (by decide) (by decide) (by decide) step152460
theorem fallback : checkGen 1981980 420 = true := check_of_cover (by decide) level1981980
#print axioms fallback
end Q1981980
namespace Q1975050
abbrev gs := gensFor 1975050 420 1975050
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1975050 gs 1 := initial_cover _ _
theorem level2 : Covers 1975050 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level54 : Covers 1975050 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level1350 : Covers 1975050 gs 1350 :=
  enlarge_seeds (n:=25) (ws:=words54) level54 ok (by decide) (by decide) (by decide) step54
theorem level9450 : Covers 1975050 gs 9450 :=
  enlarge_seeds (n:=7) (ws:=words1350) level1350 ok (by decide) (by decide) (by decide) step1350
theorem level103950 : Covers 1975050 gs 103950 :=
  enlarge_seeds (n:=11) (ws:=words9450) level9450 ok (by decide) (by decide) (by decide) step9450
theorem level1975050 : Covers 1975050 gs 1975050 :=
  enlarge_seeds (n:=19) (ws:=words103950) level103950 ok (by decide) (by decide) (by decide) step103950
theorem fallback : checkGen 1975050 420 = true := check_of_cover (by decide) level1975050
#print axioms fallback
end Q1975050
namespace Q1995630
abbrev gs := gensFor 1995630 420 1995630
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1995630 gs 1 := initial_cover _ _
theorem level2 : Covers 1995630 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 1995630 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 1995630 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 1995630 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 1995630 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level46410 : Covers 1995630 gs 46410 :=
  enlarge_seeds (n:=17) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level1995630 : Covers 1995630 gs 1995630 :=
  enlarge_seeds (n:=43) (ws:=words46410) level46410 ok (by decide) (by decide) (by decide) step46410
theorem fallback : checkGen 1995630 420 = true := check_of_cover (by decide) level1995630
#print axioms fallback
end Q1995630
namespace Q1971060
abbrev gs := gensFor 1971060 420 1971060
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 1971060 gs 1 := initial_cover _ _
theorem level4 : Covers 1971060 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 1971060 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 1971060 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 1971060 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level5460 : Covers 1971060 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level1971060 : Covers 1971060 gs 1971060 :=
  enlarge_seeds (n:=361) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) step5460
theorem fallback : checkGen 1971060 420 = true := check_of_cover (by decide) level1971060
#print axioms fallback
end Q1971060
end FM06.Lower.C4
