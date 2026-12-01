import SeedLift
namespace FM06.Lower.C4
open FM06.Search Ankeny.Checker
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
namespace Q1051050
def allowed : List Nat := [17, 19, 29, 31, 37, 53, 61, 71, 137, 151, 233, 241, 347]
abbrev gs := gensFor 1051050 384 1051050
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1051050 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1051050 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1051050 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level150 : Covers 1051050 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[151], [17, 53]]
theorem level7350 : Covers 1051050 gs 7350 :=
  enlarge_seeds (n:=49) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words7350 : List (List Nat) := [[61, 241], [29, 37, 137]]
theorem level80850 : Covers 1051050 gs 80850 :=
  enlarge_seeds (n:=11) (ws:=words7350) level7350 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words80850 : List (List Nat) := [[233, 347], [19, 29, 31, 71]]
theorem level1051050 : Covers 1051050 gs 1051050 :=
  enlarge_seeds (n:=13) (ws:=words80850) level80850 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1051050 384 = true := check_of_cover (by decide) level1051050
#print axioms fallback
end Q1051050
namespace Q1060290
def allowed : List Nat := [13, 23, 29, 53, 71, 73, 107, 163, 211, 251, 317, 347, 383]
abbrev gs := gensFor 1060290 384 1060290
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1060290 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1060290 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [23]]
theorem level162 : Covers 1060290 gs 162 :=
  enlarge_seeds (n:=81) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words162 : List (List Nat) := [[163]]
theorem level810 : Covers 1060290 gs 810 :=
  enlarge_seeds (n:=5) (ws:=words162) level162 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words810 : List (List Nat) := [[23, 317], [71, 251]]
theorem level5670 : Covers 1060290 gs 5670 :=
  enlarge_seeds (n:=7) (ws:=words810) level810 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5670 : List (List Nat) := [[53, 107]]
theorem level62370 : Covers 1060290 gs 62370 :=
  enlarge_seeds (n:=11) (ws:=words5670) level5670 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words62370 : List (List Nat) := [[29, 73, 383], [23, 211, 347]]
theorem level1060290 : Covers 1060290 gs 1060290 :=
  enlarge_seeds (n:=17) (ws:=words62370) level62370 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1060290 384 = true := check_of_cover (by decide) level1060290
#print axioms fallback
end Q1060290
namespace Q1053360
def allowed : List Nat := [13, 17, 23, 37, 43, 67, 71, 73, 97, 109, 131, 167, 191, 277, 313]
abbrev gs := gensFor 1053360 384 1053360
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1053360 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [23]]
theorem level16 : Covers 1053360 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[17], [97]]
theorem level144 : Covers 1053360 gs 144 :=
  enlarge_seeds (n:=9) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words144 : List (List Nat) := [[17, 17], [37, 109]]
theorem level720 : Covers 1053360 gs 720 :=
  enlarge_seeds (n:=5) (ws:=words144) level144 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words720 : List (List Nat) := [[43, 67], [13, 277]]
theorem level5040 : Covers 1053360 gs 5040 :=
  enlarge_seeds (n:=7) (ws:=words720) level720 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5040 : List (List Nat) := [[71, 71], [17, 43, 131]]
theorem level55440 : Covers 1053360 gs 55440 :=
  enlarge_seeds (n:=11) (ws:=words5040) level5040 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words55440 : List (List Nat) := [[13, 109, 313], [73, 167, 191]]
theorem level1053360 : Covers 1053360 gs 1053360 :=
  enlarge_seeds (n:=19) (ws:=words55440) level55440 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1053360 384 = true := check_of_cover (by decide) level1053360
#print axioms fallback
end Q1053360
namespace Q1056510
def allowed : List Nat := [11, 17, 29, 31, 61, 73, 97, 109, 149, 157, 163, 271, 313, 383]
abbrev gs := gensFor 1056510 384 1056510
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1056510 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1056510 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level54 : Covers 1056510 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level270 : Covers 1056510 gs 270 :=
  enlarge_seeds (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words270 : List (List Nat) := [[271]]
theorem level1890 : Covers 1056510 gs 1890 :=
  enlarge_seeds (n:=7) (ws:=words270) level270 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1890 : List (List Nat) := [[31, 61]]
theorem level24570 : Covers 1056510 gs 24570 :=
  enlarge_seeds (n:=13) (ws:=words1890) level1890 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24570 : List (List Nat) := [[157, 313], [17, 97, 149], [29, 73, 383]]
theorem level1056510 : Covers 1056510 gs 1056510 :=
  enlarge_seeds (n:=43) (ws:=words24570) level24570 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1056510 384 = true := check_of_cover (by decide) level1056510
#print axioms fallback
end Q1056510
namespace Q1059240
def allowed : List Nat := [11, 17, 23, 29, 41, 53, 67, 73, 163, 241, 317]
abbrev gs := gensFor 1059240 384 1059240
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1059240 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [23]]
theorem level8 : Covers 1059240 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 1059240 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 1059240 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[11, 11], [241]]
theorem level840 : Covers 1059240 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words840 : List (List Nat) := [[29, 29], [41, 41], [53, 317]]
theorem level10920 : Covers 1059240 gs 10920 :=
  enlarge_seeds (n:=13) (ws:=words840) level840 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words10920 : List (List Nat) := [[67, 163]]
theorem level1059240 : Covers 1059240 gs 1059240 :=
  enlarge_seeds (n:=97) (ws:=words10920) level10920 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1059240 384 = true := check_of_cover (by decide) level1059240
#print axioms fallback
end Q1059240
namespace Q1056720
def allowed : List Nat := [11, 13, 19, 29, 41, 47, 97, 113, 239, 241, 311]
abbrev gs := gensFor 1056720 384 1056720
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1056720 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level16 : Covers 1056720 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[113]]
theorem level48 : Covers 1056720 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words48 : List (List Nat) := [[97]]
theorem level240 : Covers 1056720 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words240 : List (List Nat) := [[241]]
theorem level1680 : Covers 1056720 gs 1680 :=
  enlarge_seeds (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1680 : List (List Nat) := [[41, 41], [11, 13, 47]]
theorem level28560 : Covers 1056720 gs 28560 :=
  enlarge_seeds (n:=17) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words28560 : List (List Nat) := [[13, 13, 13, 13], [239, 239], [19, 29, 311]]
theorem level1056720 : Covers 1056720 gs 1056720 :=
  enlarge_seeds (n:=37) (ws:=words28560) level28560 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1056720 384 = true := check_of_cover (by decide) level1056720
#print axioms fallback
end Q1056720
namespace Q1053150
def allowed : List Nat := [11, 13, 19, 41, 101, 109, 151, 181, 191, 241]
abbrev gs := gensFor 1053150 384 1053150
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1053150 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1053150 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1053150 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level150 : Covers 1053150 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[151], [11, 41]]
theorem level1050 : Covers 1053150 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1050 : List (List Nat) := [[11, 191]]
theorem level17850 : Covers 1053150 gs 17850 :=
  enlarge_seeds (n:=17) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words17850 : List (List Nat) := [[11, 101, 241], [19, 109, 181]]
theorem level1053150 : Covers 1053150 gs 1053150 :=
  enlarge_seeds (n:=59) (ws:=words17850) level17850 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1053150 384 = true := check_of_cover (by decide) level1053150
#print axioms fallback
end Q1053150
namespace Q1059630
def allowed : List Nat := [7, 17, 31, 43, 47, 61, 149, 151, 181, 331, 349, 383]
abbrev gs := gensFor 1059630 384 1059630
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1059630 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1059630 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1059630 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 1059630 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level330 : Covers 1059630 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words330 : List (List Nat) := [[331]]
theorem level55770 : Covers 1059630 gs 55770 :=
  enlarge_seeds (n:=169) (ws:=words330) level330 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words55770 : List (List Nat) := [[17, 47, 349], [43, 149, 383], [151, 151, 181]]
theorem level1059630 : Covers 1059630 gs 1059630 :=
  enlarge_seeds (n:=19) (ws:=words55770) level55770 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1059630 384 = true := check_of_cover (by decide) level1059630
#print axioms fallback
end Q1059630
namespace Q1062600
def allowed : List Nat := [13, 17, 19, 31, 37, 73, 113, 263, 271, 277]
abbrev gs := gensFor 1062600 385 1062600
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1062600 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level8 : Covers 1062600 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 1062600 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level600 : Covers 1062600 gs 600 :=
  enlarge_seeds (n:=25) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words600 : List (List Nat) := [[13, 277]]
theorem level4200 : Covers 1062600 gs 4200 :=
  enlarge_seeds (n:=7) (ws:=words600) level600 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4200 : List (List Nat) := [[31, 271]]
theorem level46200 : Covers 1062600 gs 46200 :=
  enlarge_seeds (n:=11) (ws:=words4200) level4200 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words46200 : List (List Nat) := [[17, 31, 263], [13, 17, 37, 113]]
theorem level1062600 : Covers 1062600 gs 1062600 :=
  enlarge_seeds (n:=23) (ws:=words46200) level46200 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1062600 385 = true := check_of_cover (by decide) level1062600
#print axioms fallback
end Q1062600
namespace Q1071840
def allowed : List Nat := [13, 17, 19, 37, 53, 59, 67, 97, 109, 113, 257, 313, 317]
abbrev gs := gensFor 1071840 385 1071840
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1071840 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level32 : Covers 1071840 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words32 : List (List Nat) := [[257]]
theorem level96 : Covers 1071840 gs 96 :=
  enlarge_seeds (n:=3) (ws:=words32) level32 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words96 : List (List Nat) := [[97]]
theorem level480 : Covers 1071840 gs 480 :=
  enlarge_seeds (n:=5) (ws:=words96) level96 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words480 : List (List Nat) := [[13, 37]]
theorem level3360 : Covers 1071840 gs 3360 :=
  enlarge_seeds (n:=7) (ws:=words480) level480 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3360 : List (List Nat) := [[53, 317], [17, 59, 67]]
theorem level36960 : Covers 1071840 gs 36960 :=
  enlarge_seeds (n:=11) (ws:=words3360) level3360 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36960 : List (List Nat) := [[13, 109, 313], [13, 17, 37, 113]]
theorem level1071840 : Covers 1071840 gs 1071840 :=
  enlarge_seeds (n:=29) (ws:=words36960) level36960 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1071840 385 = true := check_of_cover (by decide) level1071840
#print axioms fallback
end Q1071840
namespace Q1074150
def allowed : List Nat := [13, 17, 19, 23, 29, 37, 47, 53, 67, 83, 107, 109, 137, 151]
abbrev gs := gensFor 1074150 385 1074150
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1074150 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1074150 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [17]]
theorem level18 : Covers 1074150 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level450 : Covers 1074150 gs 450 :=
  enlarge_seeds (n:=25) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words450 : List (List Nat) := [[17, 53]]
theorem level3150 : Covers 1074150 gs 3150 :=
  enlarge_seeds (n:=7) (ws:=words450) level450 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3150 : List (List Nat) := [[23, 137], [17, 17, 109]]
theorem level34650 : Covers 1074150 gs 34650 :=
  enlarge_seeds (n:=11) (ws:=words3150) level3150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words34650 : List (List Nat) := [[29, 67, 107], [47, 83, 151]]
theorem level1074150 : Covers 1074150 gs 1074150 :=
  enlarge_seeds (n:=31) (ws:=words34650) level34650 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1074150 385 = true := check_of_cover (by decide) level1074150
#print axioms fallback
end Q1074150
namespace Q1067430
def allowed : List Nat := [11, 19, 31, 37, 41, 43, 47, 53, 61, 67, 71, 127, 157, 163, 211, 239]
abbrev gs := gensFor 1067430 385 1067430
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1067430 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1067430 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1067430 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 1067430 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1067430 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [41, 41], [31, 61]]
theorem level2730 : Covers 1067430 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem level46410 : Covers 1067430 gs 46410 :=
  enlarge_seeds (n:=17) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words46410 : List (List Nat) := [[37, 53, 71], [47, 157, 239]]
theorem level1067430 : Covers 1067430 gs 1067430 :=
  enlarge_seeds (n:=23) (ws:=words46410) level46410 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1067430 385 = true := check_of_cover (by decide) level1067430
#print axioms fallback
end Q1067430
namespace Q1078350
def allowed : List Nat := [11, 17, 19, 31, 37, 41, 73, 151, 191, 271]
abbrev gs := gensFor 1078350 385 1078350
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1078350 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1078350 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1078350 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level150 : Covers 1078350 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[151], [11, 41]]
theorem level1050 : Covers 1078350 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1050 : List (List Nat) := [[11, 191], [31, 271]]
theorem level13650 : Covers 1078350 gs 13650 :=
  enlarge_seeds (n:=13) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words13650 : List (List Nat) := [[11, 17, 73]]
theorem level1078350 : Covers 1078350 gs 1078350 :=
  enlarge_seeds (n:=79) (ws:=words13650) level13650 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1078350 385 = true := check_of_cover (by decide) level1078350
#print axioms fallback
end Q1078350
namespace Q1074570
def allowed : List Nat := [11, 13, 31, 41, 61, 67, 151, 251, 331, 373]
abbrev gs := gensFor 1074570 385 1074570
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1074570 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1074570 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1074570 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 1074570 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level1470 : Covers 1074570 gs 1470 :=
  enlarge_seeds (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1470 : List (List Nat) := [[41, 251]]
theorem level24990 : Covers 1074570 gs 24990 :=
  enlarge_seeds (n:=17) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24990 : List (List Nat) := [[67, 373], [151, 331]]
theorem level1074570 : Covers 1074570 gs 1074570 :=
  enlarge_seeds (n:=43) (ws:=words24990) level24990 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1074570 385 = true := check_of_cover (by decide) level1074570
#print axioms fallback
end Q1074570
namespace Q1072260
def allowed : List Nat := [11, 13, 17, 19, 73, 97, 131, 181, 227, 383]
abbrev gs := gensFor 1072260 385 1072260
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1072260 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 1072260 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level36 : Covers 1072260 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36 : List (List Nat) := [[73]]
theorem level180 : Covers 1072260 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180 : List (List Nat) := [[181], [19, 19]]
theorem level1260 : Covers 1072260 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1260 : List (List Nat) := [[13, 97]]
theorem level28980 : Covers 1072260 gs 28980 :=
  enlarge_seeds (n:=23) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words28980 : List (List Nat) := [[227, 383], [11, 131, 181]]
theorem level1072260 : Covers 1072260 gs 1072260 :=
  enlarge_seeds (n:=37) (ws:=words28980) level28980 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1072260 385 = true := check_of_cover (by decide) level1072260
#print axioms fallback
end Q1072260
namespace Q1063920
def allowed : List Nat := [7, 17, 19, 37, 43, 97, 103, 139, 151, 241]
abbrev gs := gensFor 1063920 385 1063920
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1063920 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [19]]
theorem level16 : Covers 1063920 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 1063920 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words48 : List (List Nat) := [[7, 7], [97]]
theorem level240 : Covers 1063920 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words240 : List (List Nat) := [[241], [7, 103]]
theorem level2640 : Covers 1063920 gs 2640 :=
  enlarge_seeds (n:=11) (ws:=words240) level240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2640 : List (List Nat) := [[19, 139]]
theorem level34320 : Covers 1063920 gs 34320 :=
  enlarge_seeds (n:=13) (ws:=words2640) level2640 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words34320 : List (List Nat) := [[37, 43, 151]]
theorem level1063920 : Covers 1063920 gs 1063920 :=
  enlarge_seeds (n:=31) (ws:=words34320) level34320 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1063920 385 = true := check_of_cover (by decide) level1063920
#print axioms fallback
end Q1063920
namespace Q1065900
def allowed : List Nat := [7, 13, 23, 29, 37, 41, 43, 53, 59, 73, 191, 229]
abbrev gs := gensFor 1065900 385 1065900
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1065900 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 1065900 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 1065900 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level300 : Covers 1065900 gs 300 :=
  enlarge_seeds (n:=25) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words300 : List (List Nat) := [[7, 43], [37, 73]]
theorem level3300 : Covers 1065900 gs 3300 :=
  enlarge_seeds (n:=11) (ws:=words300) level300 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3300 : List (List Nat) := [[7, 23, 41]]
theorem level56100 : Covers 1065900 gs 56100 :=
  enlarge_seeds (n:=17) (ws:=words3300) level3300 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words56100 : List (List Nat) := [[29, 53, 73], [59, 191, 229]]
theorem level1065900 : Covers 1065900 gs 1065900 :=
  enlarge_seeds (n:=19) (ws:=words56100) level56100 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1065900 385 = true := check_of_cover (by decide) level1065900
#print axioms fallback
end Q1065900
namespace Q1081080
def allowed : List Nat := [17, 19, 23, 29, 41, 43, 47, 71, 89, 103, 157, 269, 271, 367]
abbrev gs := gensFor 1081080 386 1081080
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1081080 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19], [23]]
theorem level8 : Covers 1081080 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17], [41]]
theorem level216 : Covers 1081080 gs 216 :=
  enlarge_seeds (n:=27) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words216 : List (List Nat) := [[17, 89]]
theorem level1080 : Covers 1081080 gs 1080 :=
  enlarge_seeds (n:=5) (ws:=words216) level216 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1080 : List (List Nat) := [[23, 47]]
theorem level7560 : Covers 1081080 gs 7560 :=
  enlarge_seeds (n:=7) (ws:=words1080) level1080 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words7560 : List (List Nat) := [[103, 367], [19, 71, 269]]
theorem level83160 : Covers 1081080 gs 83160 :=
  enlarge_seeds (n:=11) (ws:=words7560) level7560 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words83160 : List (List Nat) := [[29, 29, 41, 41], [43, 157, 271]]
theorem level1081080 : Covers 1081080 gs 1081080 :=
  enlarge_seeds (n:=13) (ws:=words83160) level83160 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1081080 386 = true := check_of_cover (by decide) level1081080
#print axioms fallback
end Q1081080
namespace Q1099560
def allowed : List Nat := [13, 19, 23, 41, 47, 59, 73, 83, 167, 191, 241, 347, 349]
abbrev gs := gensFor 1099560 386 1099560
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1099560 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level8 : Covers 1099560 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level24 : Covers 1099560 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 1099560 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[241]]
theorem level5880 : Covers 1099560 gs 5880 :=
  enlarge_seeds (n:=49) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5880 : List (List Nat) := [[13, 23, 59]]
theorem level64680 : Covers 1099560 gs 64680 :=
  enlarge_seeds (n:=11) (ws:=words5880) level5880 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words64680 : List (List Nat) := [[13, 13, 83, 83], [73, 167, 191], [47, 347, 349]]
theorem level1099560 : Covers 1099560 gs 1099560 :=
  enlarge_seeds (n:=17) (ws:=words64680) level64680 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1099560 386 = true := check_of_cover (by decide) level1099560
#print axioms fallback
end Q1099560
namespace Q1097250
def allowed : List Nat := [13, 17, 23, 37, 43, 53, 59, 89, 109, 113, 157, 353, 379]
abbrev gs := gensFor 1097250 386 1097250
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1097250 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1097250 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1097250 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level750 : Covers 1097250 gs 750 :=
  enlarge_seeds (n:=125) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words750 : List (List Nat) := [[17, 353], [43, 157]]
theorem level5250 : Covers 1097250 gs 5250 :=
  enlarge_seeds (n:=7) (ws:=words750) level750 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5250 : List (List Nat) := [[59, 89], [17, 17, 109]]
theorem level57750 : Covers 1097250 gs 57750 :=
  enlarge_seeds (n:=11) (ws:=words5250) level5250 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words57750 : List (List Nat) := [[23, 53, 379], [13, 17, 37, 113]]
theorem level1097250 : Covers 1097250 gs 1097250 :=
  enlarge_seeds (n:=19) (ws:=words57750) level57750 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1097250 386 = true := check_of_cover (by decide) level1097250
#print axioms fallback
end Q1097250
namespace Q1092630
def allowed : List Nat := [13, 17, 31, 37, 131, 137, 173, 211, 353]
abbrev gs := gensFor 1092630 386 1092630
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1092630 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1092630 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1092630 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 1092630 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1092630 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level25410 : Covers 1092630 gs 25410 :=
  enlarge_seeds (n:=121) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words25410 : List (List Nat) := [[37, 131, 173], [31, 137, 353]]
theorem level1092630 : Covers 1092630 gs 1092630 :=
  enlarge_seeds (n:=43) (ws:=words25410) level25410 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1092630 386 = true := check_of_cover (by decide) level1092630
#print axioms fallback
end Q1092630
namespace Q1085700
def allowed : List Nat := [13, 17, 19, 31, 53, 263, 271]
abbrev gs := gensFor 1085700 386 1085700
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1085700 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 1085700 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 1085700 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level300 : Covers 1085700 gs 300 :=
  enlarge_seeds (n:=25) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words300 : List (List Nat) := [[17, 53]]
theorem level2100 : Covers 1085700 gs 2100 :=
  enlarge_seeds (n:=7) (ws:=words300) level300 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2100 : List (List Nat) := [[31, 271]]
theorem level23100 : Covers 1085700 gs 23100 :=
  enlarge_seeds (n:=11) (ws:=words2100) level2100 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words23100 : List (List Nat) := [[17, 31, 263]]
theorem level1085700 : Covers 1085700 gs 1085700 :=
  enlarge_seeds (n:=47) (ws:=words23100) level23100 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1085700 386 = true := check_of_cover (by decide) level1085700
#print axioms fallback
end Q1085700
namespace Q1090320
def allowed : List Nat := [13, 17, 19, 31, 37, 41, 43, 97, 151, 241, 271]
abbrev gs := gensFor 1090320 386 1090320
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1090320 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level16 : Covers 1090320 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 1090320 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words48 : List (List Nat) := [[97]]
theorem level240 : Covers 1090320 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words240 : List (List Nat) := [[241]]
theorem level1680 : Covers 1090320 gs 1680 :=
  enlarge_seeds (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1680 : List (List Nat) := [[41, 41], [31, 271]]
theorem level18480 : Covers 1090320 gs 18480 :=
  enlarge_seeds (n:=11) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18480 : List (List Nat) := [[37, 43, 151]]
theorem level1090320 : Covers 1090320 gs 1090320 :=
  enlarge_seeds (n:=59) (ws:=words18480) level18480 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1090320 386 = true := check_of_cover (by decide) level1090320
#print axioms fallback
end Q1090320
namespace Q1083390
def allowed : List Nat := [13, 17, 31, 41, 61, 103, 139, 157, 173, 233, 251, 347, 349]
abbrev gs := gensFor 1083390 386 1083390
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1083390 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1083390 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1083390 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 1083390 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level1470 : Covers 1083390 gs 1470 :=
  enlarge_seeds (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1470 : List (List Nat) := [[17, 173], [41, 251]]
theorem level16170 : Covers 1083390 gs 16170 :=
  enlarge_seeds (n:=11) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16170 : List (List Nat) := [[103, 157], [139, 349], [233, 347]]
theorem level1083390 : Covers 1083390 gs 1083390 :=
  enlarge_seeds (n:=67) (ws:=words16170) level16170 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1083390 386 = true := check_of_cover (by decide) level1083390
#print axioms fallback
end Q1083390
namespace Q1094940
def allowed : List Nat := [13, 17, 19, 31, 37, 83, 97, 167, 181, 263]
abbrev gs := gensFor 1094940 386 1094940
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1094940 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 1094940 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level36 : Covers 1094940 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 1094940 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180 : List (List Nat) := [[181], [19, 19]]
theorem level1260 : Covers 1094940 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1260 : List (List Nat) := [[13, 97]]
theorem level13860 : Covers 1094940 gs 13860 :=
  enlarge_seeds (n:=11) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words13860 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem level1094940 : Covers 1094940 gs 1094940 :=
  enlarge_seeds (n:=79) (ws:=words13860) level13860 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1094940 386 = true := check_of_cover (by decide) level1094940
#print axioms fallback
end Q1094940
namespace Q1088010
def allowed : List Nat := [13, 17, 19, 29, 31, 37, 97, 181, 239, 263, 271]
abbrev gs := gensFor 1088010 386 1088010
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1088010 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1088010 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [17]]
theorem level18 : Covers 1088010 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 1088010 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 1088010 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level6930 : Covers 1088010 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[29, 239], [17, 31, 263]]
theorem level1088010 : Covers 1088010 gs 1088010 :=
  enlarge_seeds (n:=157) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1088010 386 = true := check_of_cover (by decide) level1088010
#print axioms fallback
end Q1088010
namespace Q1089270
def allowed : List Nat := [11, 29, 37, 53, 101, 131, 139, 181, 271, 349, 373]
abbrev gs := gensFor 1089270 386 1089270
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1089270 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1089270 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 1089270 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[37]]
theorem level90 : Covers 1089270 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level4410 : Covers 1089270 gs 4410 :=
  enlarge_seeds (n:=49) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4410 : List (List Nat) := [[101, 131], [139, 349]]
theorem level57330 : Covers 1089270 gs 57330 :=
  enlarge_seeds (n:=13) (ws:=words4410) level4410 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words57330 : List (List Nat) := [[29, 53, 373]]
theorem level1089270 : Covers 1089270 gs 1089270 :=
  enlarge_seeds (n:=19) (ws:=words57330) level57330 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1089270 386 = true := check_of_cover (by decide) level1089270
#print axioms fallback
end Q1089270
namespace Q1100190
def allowed : List Nat := [11, 19, 29, 37, 41, 61, 67, 109, 191, 211, 277]
abbrev gs := gensFor 1100190 386 1100190
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1100190 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1100190 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1100190 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 1100190 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level210 : Covers 1100190 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [41, 41], [11, 191]]
theorem level35490 : Covers 1100190 gs 35490 :=
  enlarge_seeds (n:=169) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words35490 : List (List Nat) := [[29, 29, 211], [67, 109, 277]]
theorem level1100190 : Covers 1100190 gs 1100190 :=
  enlarge_seeds (n:=31) (ws:=words35490) level35490 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1100190 386 = true := check_of_cover (by decide) level1100190
#print axioms fallback
end Q1100190
namespace Q1097460
def allowed : List Nat := [11, 17, 19, 29, 37, 157, 181, 199, 313]
abbrev gs := gensFor 1097460 386 1097460
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1097460 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 1097460 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17], [29]]
theorem level36 : Covers 1097460 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 1097460 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180 : List (List Nat) := [[181], [19, 19]]
theorem level1260 : Covers 1097460 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1260 : List (List Nat) := [[19, 199]]
theorem level16380 : Covers 1097460 gs 16380 :=
  enlarge_seeds (n:=13) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16380 : List (List Nat) := [[181, 181], [157, 313]]
theorem level1097460 : Covers 1097460 gs 1097460 :=
  enlarge_seeds (n:=67) (ws:=words16380) level16380 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1097460 386 = true := check_of_cover (by decide) level1097460
#print axioms fallback
end Q1097460
namespace Q1085280
def allowed : List Nat := [11, 13, 37, 47, 73, 97, 239, 257]
abbrev gs := gensFor 1085280 386 1085280
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1085280 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level32 : Covers 1085280 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words32 : List (List Nat) := [[257]]
theorem level96 : Covers 1085280 gs 96 :=
  enlarge_seeds (n:=3) (ws:=words32) level32 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words96 : List (List Nat) := [[97]]
theorem level480 : Covers 1085280 gs 480 :=
  enlarge_seeds (n:=5) (ws:=words96) level96 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words480 : List (List Nat) := [[13, 37]]
theorem level3360 : Covers 1085280 gs 3360 :=
  enlarge_seeds (n:=7) (ws:=words480) level480 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3360 : List (List Nat) := [[11, 13, 47]]
theorem level57120 : Covers 1085280 gs 57120 :=
  enlarge_seeds (n:=17) (ws:=words3360) level3360 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words57120 : List (List Nat) := [[239, 239], [11, 11, 73, 97]]
theorem level1085280 : Covers 1085280 gs 1085280 :=
  enlarge_seeds (n:=19) (ws:=words57120) level57120 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1085280 386 = true := check_of_cover (by decide) level1085280
#print axioms fallback
end Q1085280
namespace Q1093950
def allowed : List Nat := [7, 19, 23, 29, 37, 43, 73, 103, 191, 193, 199, 311, 317]
abbrev gs := gensFor 1093950 386 1093950
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1093950 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1093950 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[7], [23]]
theorem level18 : Covers 1093950 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level450 : Covers 1093950 gs 450 :=
  enlarge_seeds (n:=25) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words450 : List (List Nat) := [[7, 193], [37, 73]]
theorem level4950 : Covers 1093950 gs 4950 :=
  enlarge_seeds (n:=11) (ws:=words450) level450 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4950 : List (List Nat) := [[199, 199], [191, 311], [19, 43, 103]]
theorem level64350 : Covers 1093950 gs 64350 :=
  enlarge_seeds (n:=13) (ws:=words4950) level4950 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words64350 : List (List Nat) := [[7, 29, 317]]
theorem level1093950 : Covers 1093950 gs 1093950 :=
  enlarge_seeds (n:=17) (ws:=words64350) level64350 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1093950 386 = true := check_of_cover (by decide) level1093950
#print axioms fallback
end Q1093950
namespace Q1085370
def allowed : List Nat := [7, 17, 31, 53, 61, 89, 97, 127, 137, 139, 167]
abbrev gs := gensFor 1085370 386 1085370
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1085370 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1085370 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1085370 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 1085370 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level3630 : Covers 1085370 gs 3630 :=
  enlarge_seeds (n:=121) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3630 : List (List Nat) := [[53, 137]]
theorem level47190 : Covers 1085370 gs 47190 :=
  enlarge_seeds (n:=13) (ws:=words3630) level3630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words47190 : List (List Nat) := [[7, 97, 139], [89, 127, 167]]
theorem level1085370 : Covers 1085370 gs 1085370 :=
  enlarge_seeds (n:=23) (ws:=words47190) level47190 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1085370 386 = true := check_of_cover (by decide) level1085370
#print axioms fallback
end Q1085370
namespace Q1111110
def allowed : List Nat := [17, 19, 29, 31, 43, 97, 211, 239, 277]
abbrev gs := gensFor 1111110 387 1111110
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1111110 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1111110 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1111110 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [43]]
theorem level30 : Covers 1111110 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1111110 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 1111110 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level30030 : Covers 1111110 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[19, 97, 277]]
theorem level1111110 : Covers 1111110 gs 1111110 :=
  enlarge_seeds (n:=37) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1111110 387 = true := check_of_cover (by decide) level1111110
#print axioms fallback
end Q1111110
namespace Q1115730
def allowed : List Nat := [13, 17, 19, 37, 43, 53, 73, 79, 101, 131, 139, 149, 181, 271, 349]
abbrev gs := gensFor 1115730 387 1115730
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1115730 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1115730 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [17]]
theorem level18 : Covers 1115730 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 1115730 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level4410 : Covers 1115730 gs 4410 :=
  enlarge_seeds (n:=49) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4410 : List (List Nat) := [[101, 131], [13, 73, 79]]
theorem level48510 : Covers 1115730 gs 48510 :=
  enlarge_seeds (n:=11) (ws:=words4410) level4410 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words48510 : List (List Nat) := [[139, 349], [43, 53, 149]]
theorem level1115730 : Covers 1115730 gs 1115730 :=
  enlarge_seeds (n:=23) (ws:=words48510) level48510 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1115730 387 = true := check_of_cover (by decide) level1115730
#print axioms fallback
end Q1115730
namespace Q1101870
def allowed : List Nat := [13, 17, 19, 29, 31, 61, 67, 107, 109, 163, 199, 271]
abbrev gs := gensFor 1101870 387 1101870
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1101870 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1101870 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [17]]
theorem level54 : Covers 1101870 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level270 : Covers 1101870 gs 270 :=
  enlarge_seeds (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words270 : List (List Nat) := [[271]]
theorem level1890 : Covers 1101870 gs 1890 :=
  enlarge_seeds (n:=7) (ws:=words270) level270 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1890 : List (List Nat) := [[31, 61], [19, 199]]
theorem level20790 : Covers 1101870 gs 20790 :=
  enlarge_seeds (n:=11) (ws:=words1890) level1890 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words20790 : List (List Nat) := [[29, 67, 107]]
theorem level1101870 : Covers 1101870 gs 1101870 :=
  enlarge_seeds (n:=53) (ws:=words20790) level20790 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1101870 387 = true := check_of_cover (by decide) level1101870
#print axioms fallback
end Q1101870
namespace Q1120350
def allowed : List Nat := [13, 17, 19, 23, 29, 31, 53, 61, 67, 107, 137, 151, 233, 263, 271, 347]
abbrev gs := gensFor 1120350 387 1120350
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1120350 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1120350 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1120350 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level150 : Covers 1120350 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[151], [17, 53]]
theorem level1050 : Covers 1120350 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1050 : List (List Nat) := [[23, 137], [31, 271]]
theorem level11550 : Covers 1120350 gs 11550 :=
  enlarge_seeds (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words11550 : List (List Nat) := [[233, 347], [17, 31, 263], [29, 67, 107], [17, 17, 19, 61]]
theorem level1120350 : Covers 1120350 gs 1120350 :=
  enlarge_seeds (n:=97) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1120350 387 = true := check_of_cover (by decide) level1120350
#print axioms fallback
end Q1120350
namespace Q1113840
def allowed : List Nat := [11, 19, 23, 29, 31, 37, 43, 47, 67, 71, 79, 97, 101, 109, 113, 131, 167, 239]
abbrev gs := gensFor 1113840 387 1113840
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1113840 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [23]]
theorem level16 : Covers 1113840 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[97], [113]]
theorem level144 : Covers 1113840 gs 144 :=
  enlarge_seeds (n:=9) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words144 : List (List Nat) := [[31, 79], [37, 109]]
theorem level720 : Covers 1113840 gs 720 :=
  enlarge_seeds (n:=5) (ws:=words144) level144 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words720 : List (List Nat) := [[11, 131], [43, 67]]
theorem level5040 : Covers 1113840 gs 5040 :=
  enlarge_seeds (n:=7) (ws:=words720) level720 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5040 : List (List Nat) := [[71, 71], [11, 29, 79]]
theorem level65520 : Covers 1113840 gs 65520 :=
  enlarge_seeds (n:=13) (ws:=words5040) level5040 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words65520 : List (List Nat) := [[19, 101, 239], [37, 37, 47, 167]]
theorem level1113840 : Covers 1113840 gs 1113840 :=
  enlarge_seeds (n:=17) (ws:=words65520) level65520 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1113840 387 = true := check_of_cover (by decide) level1113840
#print axioms fallback
end Q1113840
namespace Q1108380
def allowed : List Nat := [11, 17, 23, 37, 43, 61, 173, 211, 241, 337]
abbrev gs := gensFor 1108380 387 1108380
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1108380 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 1108380 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 1108380 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 1108380 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level2940 : Covers 1108380 gs 2940 :=
  enlarge_seeds (n:=49) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2940 : List (List Nat) := [[17, 173], [61, 241]]
theorem level38220 : Covers 1108380 gs 38220 :=
  enlarge_seeds (n:=13) (ws:=words2940) level2940 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words38220 : List (List Nat) := [[17, 17, 23, 23], [43, 211, 337]]
theorem level1108380 : Covers 1108380 gs 1108380 :=
  enlarge_seeds (n:=29) (ws:=words38220) level38220 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1108380 387 = true := check_of_cover (by decide) level1108380
#print axioms fallback
end Q1108380
namespace Q1119300
def allowed : List Nat := [11, 17, 31, 37, 53, 97, 149, 191, 271]
abbrev gs := gensFor 1119300 387 1119300
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1119300 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 1119300 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 1119300 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level300 : Covers 1119300 gs 300 :=
  enlarge_seeds (n:=25) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words300 : List (List Nat) := [[17, 53]]
theorem level2100 : Covers 1119300 gs 2100 :=
  enlarge_seeds (n:=7) (ws:=words300) level300 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2100 : List (List Nat) := [[11, 191], [31, 271]]
theorem level27300 : Covers 1119300 gs 27300 :=
  enlarge_seeds (n:=13) (ws:=words2100) level2100 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words27300 : List (List Nat) := [[17, 97, 149]]
theorem level1119300 : Covers 1119300 gs 1119300 :=
  enlarge_seeds (n:=41) (ws:=words27300) level27300 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1119300 387 = true := check_of_cover (by decide) level1119300
#print axioms fallback
end Q1119300
namespace Q1106700
def allowed : List Nat := [11, 13, 19, 29, 37, 41, 73, 79, 97, 191, 353]
abbrev gs := gensFor 1106700 387 1106700
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1106700 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 1106700 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 1106700 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level300 : Covers 1106700 gs 300 :=
  enlarge_seeds (n:=25) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words300 : List (List Nat) := [[19, 79]]
theorem level2100 : Covers 1106700 gs 2100 :=
  enlarge_seeds (n:=7) (ws:=words300) level300 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2100 : List (List Nat) := [[11, 191]]
theorem level35700 : Covers 1106700 gs 35700 :=
  enlarge_seeds (n:=17) (ws:=words2100) level2100 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words35700 : List (List Nat) := [[37, 41, 353], [11, 11, 73, 97]]
theorem level1106700 : Covers 1106700 gs 1106700 :=
  enlarge_seeds (n:=31) (ws:=words35700) level35700 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1106700 387 = true := check_of_cover (by decide) level1106700
#print axioms fallback
end Q1106700
namespace Q1101240
def allowed : List Nat := [11, 13, 17, 41, 43, 67, 71, 73, 103, 131, 193, 229, 367]
abbrev gs := gensFor 1101240 387 1101240
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1101240 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level8 : Covers 1101240 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17], [41]]
theorem level72 : Covers 1101240 gs 72 :=
  enlarge_seeds (n:=9) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level360 : Covers 1101240 gs 360 :=
  enlarge_seeds (n:=5) (ws:=words72) level72 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words360 : List (List Nat) := [[11, 131], [43, 67]]
theorem level2520 : Covers 1101240 gs 2520 :=
  enlarge_seeds (n:=7) (ws:=words360) level360 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2520 : List (List Nat) := [[71, 71], [103, 367]]
theorem level47880 : Covers 1101240 gs 47880 :=
  enlarge_seeds (n:=19) (ws:=words2520) level2520 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words47880 : List (List Nat) := [[17, 43, 131], [13, 193, 229]]
theorem level1101240 : Covers 1101240 gs 1101240 :=
  enlarge_seeds (n:=23) (ws:=words47880) level47880 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1101240 387 = true := check_of_cover (by decide) level1101240
#print axioms fallback
end Q1101240
namespace Q1113210
def allowed : List Nat := [11, 23, 53, 107, 109, 127, 163, 251, 271, 367, 379]
abbrev gs := gensFor 1113210 387 1113210
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1113210 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1113210 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level54 : Covers 1113210 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level270 : Covers 1113210 gs 270 :=
  enlarge_seeds (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words270 : List (List Nat) := [[271]]
theorem level1890 : Covers 1113210 gs 1890 :=
  enlarge_seeds (n:=7) (ws:=words270) level270 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1890 : List (List Nat) := [[53, 107], [11, 23, 127]]
theorem level35910 : Covers 1113210 gs 35910 :=
  enlarge_seeds (n:=19) (ws:=words1890) level1890 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words35910 : List (List Nat) := [[379, 379], [23, 251, 367]]
theorem level1113210 : Covers 1113210 gs 1113210 :=
  enlarge_seeds (n:=31) (ws:=words35910) level35910 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1113210 387 = true := check_of_cover (by decide) level1113210
#print axioms fallback
end Q1113210
namespace Q1119690
def allowed : List Nat := [7, 17, 19, 31, 43, 47, 53, 67, 83, 107, 109, 127, 163, 179, 271]
abbrev gs := gensFor 1119690 387 1119690
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1119690 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1119690 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[7], [17]]
theorem level54 : Covers 1119690 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level270 : Covers 1119690 gs 270 :=
  enlarge_seeds (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words270 : List (List Nat) := [[271]]
theorem level2970 : Covers 1119690 gs 2970 :=
  enlarge_seeds (n:=11) (ws:=words270) level270 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2970 : List (List Nat) := [[7, 19, 67]]
theorem level38610 : Covers 1119690 gs 38610 :=
  enlarge_seeds (n:=13) (ws:=words2970) level2970 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words38610 : List (List Nat) := [[31, 47, 53], [7, 17, 43, 83], [107, 127, 179]]
theorem level1119690 : Covers 1119690 gs 1119690 :=
  enlarge_seeds (n:=29) (ws:=words38610) level38610 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1119690 387 = true := check_of_cover (by decide) level1119690
#print axioms fallback
end Q1119690
namespace Q1141140
def allowed : List Nat := [17, 23, 29, 31, 37, 43, 61, 83, 127, 137, 151, 167, 193, 263, 359]
abbrev gs := gensFor 1141140 388 1141140
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1141140 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[23]]
theorem level4 : Covers 1141140 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 1141140 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 1141140 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 1141140 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[29, 29], [37, 193]]
theorem level4620 : Covers 1141140 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem level60060 : Covers 1141140 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60060 : List (List Nat) := [[37, 43, 151], [127, 137, 359]]
theorem level1141140 : Covers 1141140 gs 1141140 :=
  enlarge_seeds (n:=19) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1141140 388 = true := check_of_cover (by decide) level1141140
#print axioms fallback
end Q1141140
namespace Q1138830
def allowed : List Nat := [13, 23, 31, 47, 83, 151, 167, 173, 211, 227]
abbrev gs := gensFor 1138830 388 1138830
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1138830 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1138830 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 1138830 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 1138830 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1138830 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 1138830 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[83, 167]]
theorem level39270 : Covers 1138830 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words39270 : List (List Nat) := [[173, 227], [47, 83, 151]]
theorem level1138830 : Covers 1138830 gs 1138830 :=
  enlarge_seeds (n:=29) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1138830 388 = true := check_of_cover (by decide) level1138830
#print axioms fallback
end Q1138830
namespace Q1136520
def allowed : List Nat := [13, 17, 19, 23, 31, 47, 59, 71, 73, 97, 109, 263, 313]
abbrev gs := gensFor 1136520 388 1136520
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1136520 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level8 : Covers 1136520 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17], [97]]
theorem level72 : Covers 1136520 gs 72 :=
  enlarge_seeds (n:=9) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level360 : Covers 1136520 gs 360 :=
  enlarge_seeds (n:=5) (ws:=words72) level72 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words360 : List (List Nat) := [[19, 19], [23, 47]]
theorem level2520 : Covers 1136520 gs 2520 :=
  enlarge_seeds (n:=7) (ws:=words360) level360 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2520 : List (List Nat) := [[71, 71], [13, 23, 59]]
theorem level27720 : Covers 1136520 gs 27720 :=
  enlarge_seeds (n:=11) (ws:=words2520) level2520 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words27720 : List (List Nat) := [[17, 31, 263], [13, 109, 313]]
theorem level1136520 : Covers 1136520 gs 1136520 :=
  enlarge_seeds (n:=41) (ws:=words27720) level27720 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1136520 388 = true := check_of_cover (by decide) level1136520
#print axioms fallback
end Q1136520
namespace Q1127280
def allowed : List Nat := [13, 17, 19, 31, 37, 41, 43, 97, 109, 151, 241, 271, 313]
abbrev gs := gensFor 1127280 388 1127280
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1127280 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level16 : Covers 1127280 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 1127280 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words48 : List (List Nat) := [[97]]
theorem level240 : Covers 1127280 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words240 : List (List Nat) := [[241]]
theorem level1680 : Covers 1127280 gs 1680 :=
  enlarge_seeds (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1680 : List (List Nat) := [[41, 41], [31, 271]]
theorem level18480 : Covers 1127280 gs 18480 :=
  enlarge_seeds (n:=11) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18480 : List (List Nat) := [[37, 43, 151], [13, 109, 313]]
theorem level1127280 : Covers 1127280 gs 1127280 :=
  enlarge_seeds (n:=61) (ws:=words18480) level18480 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1127280 388 = true := check_of_cover (by decide) level1127280
#print axioms fallback
end Q1127280
namespace Q1130220
def allowed : List Nat := [11, 17, 19, 29, 37, 73, 89, 97, 109, 149, 157, 199, 313]
abbrev gs := gensFor 1130220 388 1130220
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1130220 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 1130220 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17], [29]]
theorem level108 : Covers 1130220 gs 108 :=
  enlarge_seeds (n:=27) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words108 : List (List Nat) := [[109], [17, 89]]
theorem level540 : Covers 1130220 gs 540 :=
  enlarge_seeds (n:=5) (ws:=words108) level108 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words540 : List (List Nat) := [[37, 73], [29, 149]]
theorem level3780 : Covers 1130220 gs 3780 :=
  enlarge_seeds (n:=7) (ws:=words540) level540 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3780 : List (List Nat) := [[19, 199]]
theorem level49140 : Covers 1130220 gs 49140 :=
  enlarge_seeds (n:=13) (ws:=words3780) level3780 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words49140 : List (List Nat) := [[157, 313], [17, 97, 149]]
theorem level1130220 : Covers 1130220 gs 1130220 :=
  enlarge_seeds (n:=23) (ws:=words49140) level49140 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1130220 388 = true := check_of_cover (by decide) level1130220
#print axioms fallback
end Q1130220
namespace Q1127490
def allowed : List Nat := [11, 17, 19, 31, 37, 41, 47, 61, 107, 173, 251]
abbrev gs := gensFor 1127490 388 1127490
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1127490 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1127490 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1127490 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 1127490 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level1470 : Covers 1127490 gs 1470 :=
  enlarge_seeds (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1470 : List (List Nat) := [[17, 173], [41, 251]]
theorem level19110 : Covers 1127490 gs 19110 :=
  enlarge_seeds (n:=13) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words19110 : List (List Nat) := [[19, 47, 107]]
theorem level1127490 : Covers 1127490 gs 1127490 :=
  enlarge_seeds (n:=59) (ws:=words19110) level19110 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1127490 388 = true := check_of_cover (by decide) level1127490
#print axioms fallback
end Q1127490
namespace Q1132950
def allowed : List Nat := [11, 17, 19, 31, 37, 41, 73, 151, 191, 271]
abbrev gs := gensFor 1132950 388 1132950
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1132950 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1132950 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1132950 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level150 : Covers 1132950 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[151], [11, 41]]
theorem level1050 : Covers 1132950 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1050 : List (List Nat) := [[11, 191], [31, 271]]
theorem level13650 : Covers 1132950 gs 13650 :=
  enlarge_seeds (n:=13) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words13650 : List (List Nat) := [[11, 17, 73]]
theorem level1132950 : Covers 1132950 gs 1132950 :=
  enlarge_seeds (n:=83) (ws:=words13650) level13650 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1132950 388 = true := check_of_cover (by decide) level1132950
#print axioms fallback
end Q1132950
namespace Q1120560
def allowed : List Nat := [11, 13, 17, 37, 41, 47, 97, 241]
abbrev gs := gensFor 1120560 388 1120560
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1120560 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level16 : Covers 1120560 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 1120560 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words48 : List (List Nat) := [[97]]
theorem level240 : Covers 1120560 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words240 : List (List Nat) := [[241]]
theorem level1680 : Covers 1120560 gs 1680 :=
  enlarge_seeds (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1680 : List (List Nat) := [[41, 41], [11, 13, 47]]
theorem level38640 : Covers 1120560 gs 38640 :=
  enlarge_seeds (n:=23) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words38640 : List (List Nat) := [[13, 37, 241]]
theorem level1120560 : Covers 1120560 gs 1120560 :=
  enlarge_seeds (n:=29) (ws:=words38640) level38640 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1120560 388 = true := check_of_cover (by decide) level1120560
#print axioms fallback
end Q1120560
namespace Q1145760
def allowed : List Nat := [13, 17, 19, 37, 53, 59, 67, 89, 97, 109, 113, 137, 257, 313, 317]
abbrev gs := gensFor 1145760 389 1145760
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1145760 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level32 : Covers 1145760 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words32 : List (List Nat) := [[257]]
theorem level96 : Covers 1145760 gs 96 :=
  enlarge_seeds (n:=3) (ws:=words32) level32 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words96 : List (List Nat) := [[97]]
theorem level480 : Covers 1145760 gs 480 :=
  enlarge_seeds (n:=5) (ws:=words96) level96 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words480 : List (List Nat) := [[13, 37]]
theorem level3360 : Covers 1145760 gs 3360 :=
  enlarge_seeds (n:=7) (ws:=words480) level480 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3360 : List (List Nat) := [[53, 317], [17, 59, 67]]
theorem level36960 : Covers 1145760 gs 36960 :=
  enlarge_seeds (n:=11) (ws:=words3360) level3360 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36960 : List (List Nat) := [[13, 109, 313], [13, 17, 37, 113], [89, 97, 137]]
theorem level1145760 : Covers 1145760 gs 1145760 :=
  enlarge_seeds (n:=31) (ws:=words36960) level36960 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1145760 389 = true := check_of_cover (by decide) level1145760
#print axioms fallback
end Q1145760
namespace Q1148070
def allowed : List Nat := [13, 17, 31, 41, 61, 103, 139, 157, 173, 233, 251, 347, 349]
abbrev gs := gensFor 1148070 389 1148070
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1148070 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1148070 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1148070 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 1148070 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level1470 : Covers 1148070 gs 1470 :=
  enlarge_seeds (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1470 : List (List Nat) := [[17, 173], [41, 251]]
theorem level16170 : Covers 1148070 gs 16170 :=
  enlarge_seeds (n:=11) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16170 : List (List Nat) := [[103, 157], [139, 349], [233, 347]]
theorem level1148070 : Covers 1148070 gs 1148070 :=
  enlarge_seeds (n:=71) (ws:=words16170) level16170 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1148070 389 = true := check_of_cover (by decide) level1148070
#print axioms fallback
end Q1148070
namespace Q1150380
def allowed : List Nat := [13, 17, 19, 31, 37, 97, 181, 263]
abbrev gs := gensFor 1150380 389 1150380
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1150380 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 1150380 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level36 : Covers 1150380 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 1150380 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180 : List (List Nat) := [[181], [19, 19]]
theorem level1260 : Covers 1150380 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1260 : List (List Nat) := [[13, 97]]
theorem level13860 : Covers 1150380 gs 13860 :=
  enlarge_seeds (n:=11) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words13860 : List (List Nat) := [[17, 31, 263]]
theorem level1150380 : Covers 1150380 gs 1150380 :=
  enlarge_seeds (n:=83) (ws:=words13860) level13860 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1150380 389 = true := check_of_cover (by decide) level1150380
#print axioms fallback
end Q1150380
namespace Q1160250
def allowed : List Nat := [11, 19, 29, 37, 59, 79, 89, 251, 281, 389]
abbrev gs := gensFor 1160250 389 1160250
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1160250 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1160250 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1160250 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level750 : Covers 1160250 gs 750 :=
  enlarge_seeds (n:=125) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words750 : List (List Nat) := [[19, 79]]
theorem level5250 : Covers 1160250 gs 5250 :=
  enlarge_seeds (n:=7) (ws:=words750) level750 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5250 : List (List Nat) := [[59, 89], [251, 251], [19, 59, 281]]
theorem level68250 : Covers 1160250 gs 68250 :=
  enlarge_seeds (n:=13) (ws:=words5250) level5250 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words68250 : List (List Nat) := [[11, 11, 29, 389]]
theorem level1160250 : Covers 1160250 gs 1160250 :=
  enlarge_seeds (n:=17) (ws:=words68250) level68250 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1160250 389 = true := check_of_cover (by decide) level1160250
#print axioms fallback
end Q1160250
namespace Q1154790
def allowed : List Nat := [11, 31, 61, 109, 157, 163, 271, 313]
abbrev gs := gensFor 1154790 389 1154790
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1154790 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1154790 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level54 : Covers 1154790 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level270 : Covers 1154790 gs 270 :=
  enlarge_seeds (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words270 : List (List Nat) := [[271]]
theorem level1890 : Covers 1154790 gs 1890 :=
  enlarge_seeds (n:=7) (ws:=words270) level270 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1890 : List (List Nat) := [[31, 61]]
theorem level24570 : Covers 1154790 gs 24570 :=
  enlarge_seeds (n:=13) (ws:=words1890) level1890 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24570 : List (List Nat) := [[157, 313]]
theorem level1154790 : Covers 1154790 gs 1154790 :=
  enlarge_seeds (n:=47) (ws:=words24570) level24570 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1154790 389 = true := check_of_cover (by decide) level1154790
#print axioms fallback
end Q1154790
namespace Q1157520
def allowed : List Nat := [11, 17, 19, 23, 29, 37, 41, 43, 79, 97, 151, 241]
abbrev gs := gensFor 1157520 389 1157520
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1157520 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [23]]
theorem level16 : Covers 1157520 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 1157520 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words48 : List (List Nat) := [[97]]
theorem level240 : Covers 1157520 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words240 : List (List Nat) := [[241]]
theorem level1680 : Covers 1157520 gs 1680 :=
  enlarge_seeds (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1680 : List (List Nat) := [[41, 41], [11, 29, 79]]
theorem level21840 : Covers 1157520 gs 21840 :=
  enlarge_seeds (n:=13) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words21840 : List (List Nat) := [[11, 11, 19, 19], [37, 43, 151]]
theorem level1157520 : Covers 1157520 gs 1157520 :=
  enlarge_seeds (n:=53) (ws:=words21840) level21840 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1157520 389 = true := check_of_cover (by decide) level1157520
#print axioms fallback
end Q1157520
namespace Q1153110
def allowed : List Nat := [11, 13, 31, 41, 101, 131, 191, 211]
abbrev gs := gensFor 1153110 389 1153110
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1153110 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1153110 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1153110 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 1153110 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1153110 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level60690 : Covers 1153110 gs 60690 :=
  enlarge_seeds (n:=289) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60690 : List (List Nat) := [[31, 41, 191], [101, 131, 211]]
theorem level1153110 : Covers 1153110 gs 1153110 :=
  enlarge_seeds (n:=19) (ws:=words60690) level60690 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1153110 389 = true := check_of_cover (by decide) level1153110
#print axioms fallback
end Q1153110
namespace Q1149540
def allowed : List Nat := [11, 13, 19, 29, 31, 43, 47, 61, 67, 71, 97, 151, 241, 331]
abbrev gs := gensFor 1149540 389 1149540
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1149540 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 1149540 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 1149540 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 1149540 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level2940 : Covers 1149540 gs 2940 :=
  enlarge_seeds (n:=49) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2940 : List (List Nat) := [[61, 241], [19, 67, 97]]
theorem level49980 : Covers 1149540 gs 49980 :=
  enlarge_seeds (n:=17) (ws:=words2940) level2940 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words49980 : List (List Nat) := [[151, 331], [31, 43, 47, 71]]
theorem level1149540 : Covers 1149540 gs 1149540 :=
  enlarge_seeds (n:=23) (ws:=words49980) level49980 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1149540 389 = true := check_of_cover (by decide) level1149540
#print axioms fallback
end Q1149540
namespace Q1157100
def allowed : List Nat := [11, 13, 17, 31, 53, 61, 191, 211, 271]
abbrev gs := gensFor 1157100 389 1157100
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1157100 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 1157100 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 1157100 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level300 : Covers 1157100 gs 300 :=
  enlarge_seeds (n:=25) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words300 : List (List Nat) := [[17, 53]]
theorem level2100 : Covers 1157100 gs 2100 :=
  enlarge_seeds (n:=7) (ws:=words300) level300 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2100 : List (List Nat) := [[11, 191], [31, 271]]
theorem level39900 : Covers 1157100 gs 39900 :=
  enlarge_seeds (n:=19) (ws:=words2100) level2100 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words39900 : List (List Nat) := [[31, 61, 211]]
theorem level1157100 : Covers 1157100 gs 1157100 :=
  enlarge_seeds (n:=29) (ws:=words39900) level39900 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1157100 389 = true := check_of_cover (by decide) level1157100
#print axioms fallback
end Q1157100
namespace Q1171170
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 61, 137, 181, 239, 271]
abbrev gs := gensFor 1171170 390 1171170
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1171170 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1171170 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17], [23]]
theorem level18 : Covers 1171170 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 1171170 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 1171170 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[31, 61], [23, 137]]
theorem level6930 : Covers 1171170 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[29, 239]]
theorem level1171170 : Covers 1171170 gs 1171170 :=
  enlarge_seeds (n:=169) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1171170 390 = true := check_of_cover (by decide) level1171170
#print axioms fallback
end Q1171170
namespace Q1178100
def allowed : List Nat := [13, 19, 29, 37, 41, 67, 73, 83, 103, 107, 109, 277, 353, 367, 383]
abbrev gs := gensFor 1178100 390 1178100
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1178100 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 1178100 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[13], [29]]
theorem level36 : Covers 1178100 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level900 : Covers 1178100 gs 900 :=
  enlarge_seeds (n:=25) (ws:=words36) level36 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words900 : List (List Nat) := [[37, 73], [13, 277]]
theorem level6300 : Covers 1178100 gs 6300 :=
  enlarge_seeds (n:=7) (ws:=words900) level900 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6300 : List (List Nat) := [[103, 367], [37, 41, 353]]
theorem level69300 : Covers 1178100 gs 69300 :=
  enlarge_seeds (n:=11) (ws:=words6300) level6300 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words69300 : List (List Nat) := [[29, 67, 107], [83, 109, 383]]
theorem level1178100 : Covers 1178100 gs 1178100 :=
  enlarge_seeds (n:=17) (ws:=words69300) level69300 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1178100 390 = true := check_of_cover (by decide) level1178100
#print axioms fallback
end Q1178100
namespace Q1168860
def allowed : List Nat := [13, 17, 19, 29, 31, 43, 59, 61, 97, 157, 271, 389]
abbrev gs := gensFor 1168860 390 1168860
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1168860 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 1168860 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 1168860 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 1168860 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 1168860 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[29, 29], [13, 97]]
theorem level50820 : Covers 1168860 gs 50820 :=
  enlarge_seeds (n:=121) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words50820 : List (List Nat) := [[31, 59, 389], [43, 157, 271]]
theorem level1168860 : Covers 1168860 gs 1168860 :=
  enlarge_seeds (n:=23) (ws:=words50820) level50820 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1168860 390 = true := check_of_cover (by decide) level1168860
#print axioms fallback
end Q1168860
namespace Q1180410
def allowed : List Nat := [13, 17, 31, 41, 61, 103, 139, 157, 173, 251, 349]
abbrev gs := gensFor 1180410 390 1180410
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1180410 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1180410 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1180410 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 1180410 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level1470 : Covers 1180410 gs 1470 :=
  enlarge_seeds (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1470 : List (List Nat) := [[17, 173], [41, 251]]
theorem level16170 : Covers 1180410 gs 16170 :=
  enlarge_seeds (n:=11) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16170 : List (List Nat) := [[103, 157], [139, 349]]
theorem level1180410 : Covers 1180410 gs 1180410 :=
  enlarge_seeds (n:=73) (ws:=words16170) level16170 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1180410 390 = true := check_of_cover (by decide) level1180410
#print axioms fallback
end Q1180410
namespace Q1166550
def allowed : List Nat := [13, 17, 23, 31, 53, 137, 151, 233, 271, 347]
abbrev gs := gensFor 1166550 390 1166550
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1166550 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1166550 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1166550 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level150 : Covers 1166550 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[151], [17, 53]]
theorem level1050 : Covers 1166550 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1050 : List (List Nat) := [[23, 137], [31, 271]]
theorem level11550 : Covers 1166550 gs 11550 :=
  enlarge_seeds (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words11550 : List (List Nat) := [[233, 347]]
theorem level1166550 : Covers 1166550 gs 1166550 :=
  enlarge_seeds (n:=101) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1166550 390 = true := check_of_cover (by decide) level1166550
#print axioms fallback
end Q1166550
namespace Q1173900
def allowed : List Nat := [11, 17, 31, 37, 41, 53, 59, 79, 97, 149, 191, 271]
abbrev gs := gensFor 1173900 390 1173900
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1173900 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 1173900 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 1173900 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level300 : Covers 1173900 gs 300 :=
  enlarge_seeds (n:=25) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words300 : List (List Nat) := [[17, 53]]
theorem level2100 : Covers 1173900 gs 2100 :=
  enlarge_seeds (n:=7) (ws:=words300) level300 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2100 : List (List Nat) := [[11, 191], [31, 271]]
theorem level27300 : Covers 1173900 gs 27300 :=
  enlarge_seeds (n:=13) (ws:=words2100) level2100 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words27300 : List (List Nat) := [[41, 59, 79], [17, 97, 149]]
theorem level1173900 : Covers 1173900 gs 1173900 :=
  enlarge_seeds (n:=43) (ws:=words27300) level27300 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1173900 390 = true := check_of_cover (by decide) level1173900
#print axioms fallback
end Q1173900
namespace Q1165710
def allowed : List Nat := [11, 17, 19, 31, 37, 41, 47, 59, 79, 101, 107, 173, 239, 251]
abbrev gs := gensFor 1165710 390 1165710
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1165710 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1165710 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1165710 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 1165710 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [11, 11]]
theorem level1470 : Covers 1165710 gs 1470 :=
  enlarge_seeds (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1470 : List (List Nat) := [[17, 173], [41, 251]]
theorem level19110 : Covers 1165710 gs 19110 :=
  enlarge_seeds (n:=13) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words19110 : List (List Nat) := [[19, 47, 107], [41, 59, 79], [19, 101, 239]]
theorem level1165710 : Covers 1165710 gs 1165710 :=
  enlarge_seeds (n:=61) (ws:=words19110) level19110 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1165710 390 = true := check_of_cover (by decide) level1165710
#print axioms fallback
end Q1165710
namespace Q1162980
def allowed : List Nat := [11, 17, 19, 29, 37, 97, 149, 157, 181, 199, 313]
abbrev gs := gensFor 1162980 390 1162980
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1162980 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 1162980 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17], [29]]
theorem level36 : Covers 1162980 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 1162980 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180 : List (List Nat) := [[181], [19, 19]]
theorem level1260 : Covers 1162980 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1260 : List (List Nat) := [[19, 199]]
theorem level16380 : Covers 1162980 gs 16380 :=
  enlarge_seeds (n:=13) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16380 : List (List Nat) := [[181, 181], [157, 313], [17, 97, 149]]
theorem level1162980 : Covers 1162980 gs 1162980 :=
  enlarge_seeds (n:=71) (ws:=words16380) level16380 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1162980 390 = true := check_of_cover (by decide) level1162980
#print axioms fallback
end Q1162980
namespace Q1170960
def allowed : List Nat := [11, 13, 19, 29, 47, 71, 97, 113, 239, 241, 311]
abbrev gs := gensFor 1170960 390 1170960
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1170960 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level16 : Covers 1170960 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[113]]
theorem level48 : Covers 1170960 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words48 : List (List Nat) := [[97]]
theorem level240 : Covers 1170960 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words240 : List (List Nat) := [[241]]
theorem level1680 : Covers 1170960 gs 1680 :=
  enlarge_seeds (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1680 : List (List Nat) := [[71, 71], [11, 13, 47]]
theorem level28560 : Covers 1170960 gs 28560 :=
  enlarge_seeds (n:=17) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words28560 : List (List Nat) := [[13, 13, 13, 13], [239, 239], [19, 29, 311]]
theorem level1170960 : Covers 1170960 gs 1170960 :=
  enlarge_seeds (n:=41) (ws:=words28560) level28560 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1170960 390 = true := check_of_cover (by decide) level1170960
#print axioms fallback
end Q1170960
namespace Q1181040
def allowed : List Nat := [11, 13, 17, 41, 43, 47, 97, 131, 137, 233, 241]
abbrev gs := gensFor 1181040 390 1181040
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1181040 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level16 : Covers 1181040 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 1181040 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words48 : List (List Nat) := [[97]]
theorem level240 : Covers 1181040 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words240 : List (List Nat) := [[241]]
theorem level1680 : Covers 1181040 gs 1680 :=
  enlarge_seeds (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1680 : List (List Nat) := [[41, 41], [11, 13, 47]]
theorem level31920 : Covers 1181040 gs 31920 :=
  enlarge_seeds (n:=19) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words31920 : List (List Nat) := [[137, 233], [17, 43, 131]]
theorem level1181040 : Covers 1181040 gs 1181040 :=
  enlarge_seeds (n:=37) (ws:=words31920) level31920 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1181040 390 = true := check_of_cover (by decide) level1181040
#print axioms fallback
end Q1181040
namespace Q1166880
def allowed : List Nat := [7, 19, 23, 31, 43, 59, 67, 73, 83, 89, 97, 101, 127, 137, 179, 317, 359, 367]
abbrev gs := gensFor 1166880 390 1166880
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1166880 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [19]]
theorem level32 : Covers 1166880 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words32 : List (List Nat) := [[7, 23]]
theorem level96 : Covers 1166880 gs 96 :=
  enlarge_seeds (n:=3) (ws:=words32) level32 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words96 : List (List Nat) := [[97]]
theorem level480 : Covers 1166880 gs 480 :=
  enlarge_seeds (n:=5) (ws:=words96) level96 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words480 : List (List Nat) := [[31, 31], [43, 67]]
theorem level5280 : Covers 1166880 gs 5280 :=
  enlarge_seeds (n:=11) (ws:=words480) level480 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5280 : List (List Nat) := [[59, 179], [7, 31, 73]]
theorem level68640 : Covers 1166880 gs 68640 :=
  enlarge_seeds (n:=13) (ws:=words5280) level5280 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words68640 : List (List Nat) := [[127, 137, 359], [59, 317, 367], [23, 83, 89, 101]]
theorem level1166880 : Covers 1166880 gs 1166880 :=
  enlarge_seeds (n:=17) (ws:=words68640) level68640 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1166880 390 = true := check_of_cover (by decide) level1166880
#print axioms fallback
end Q1166880
namespace Q1172490
def allowed : List Nat := [7, 13, 23, 31, 37, 47, 53, 61, 101, 113, 137, 149, 179, 197, 257, 347]
abbrev gs := gensFor 1172490 390 1172490
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1172490 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1172490 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 1172490 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 1172490 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level3630 : Covers 1172490 gs 3630 :=
  enlarge_seeds (n:=121) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3630 : List (List Nat) := [[53, 137], [113, 257]]
theorem level61710 : Covers 1172490 gs 61710 :=
  enlarge_seeds (n:=17) (ws:=words3630) level3630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words61710 : List (List Nat) := [[13, 47, 101], [7, 179, 197], [37, 149, 347]]
theorem level1172490 : Covers 1172490 gs 1172490 :=
  enlarge_seeds (n:=19) (ws:=words61710) level61710 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1172490 390 = true := check_of_cover (by decide) level1172490
#print axioms fallback
end Q1172490
namespace Q1201200
def allowed : List Nat := [17, 19, 23, 31, 53, 97, 271, 353, 379]
abbrev gs := gensFor 1201200 391 1201200
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1201200 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19], [23]]
theorem level16 : Covers 1201200 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 1201200 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words48 : List (List Nat) := [[97]]
theorem level1200 : Covers 1201200 gs 1200 :=
  enlarge_seeds (n:=25) (ws:=words48) level48 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1200 : List (List Nat) := [[17, 353], [19, 379]]
theorem level8400 : Covers 1201200 gs 8400 :=
  enlarge_seeds (n:=7) (ws:=words1200) level1200 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8400 : List (List Nat) := [[31, 271]]
theorem level92400 : Covers 1201200 gs 92400 :=
  enlarge_seeds (n:=11) (ws:=words8400) level8400 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words92400 : List (List Nat) := [[23, 53, 379]]
theorem level1201200 : Covers 1201200 gs 1201200 :=
  enlarge_seeds (n:=13) (ws:=words92400) level92400 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1201200 391 = true := check_of_cover (by decide) level1201200
#print axioms fallback
end Q1201200
namespace Q1185030
def allowed : List Nat := [13, 17, 23, 29, 53, 71, 73, 107, 163, 211, 251, 317, 347, 383]
abbrev gs := gensFor 1185030 391 1185030
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1185030 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1185030 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [17]]
theorem level162 : Covers 1185030 gs 162 :=
  enlarge_seeds (n:=81) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words162 : List (List Nat) := [[163]]
theorem level810 : Covers 1185030 gs 810 :=
  enlarge_seeds (n:=5) (ws:=words162) level162 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words810 : List (List Nat) := [[23, 317], [71, 251]]
theorem level5670 : Covers 1185030 gs 5670 :=
  enlarge_seeds (n:=7) (ws:=words810) level810 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5670 : List (List Nat) := [[53, 107]]
theorem level62370 : Covers 1185030 gs 62370 :=
  enlarge_seeds (n:=11) (ws:=words5670) level5670 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words62370 : List (List Nat) := [[29, 73, 383], [23, 211, 347]]
theorem level1185030 : Covers 1185030 gs 1185030 :=
  enlarge_seeds (n:=19) (ws:=words62370) level62370 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1185030 391 = true := check_of_cover (by decide) level1185030
#print axioms fallback
end Q1185030
namespace Q1196580
def allowed : List Nat := [13, 17, 19, 23, 31, 59, 61, 73, 167, 173, 191, 389]
abbrev gs := gensFor 1196580 391 1196580
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1196580 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 1196580 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 1196580 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 1196580 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level2940 : Covers 1196580 gs 2940 :=
  enlarge_seeds (n:=49) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2940 : List (List Nat) := [[17, 173], [13, 23, 59]]
theorem level32340 : Covers 1196580 gs 32340 :=
  enlarge_seeds (n:=11) (ws:=words2940) level2940 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words32340 : List (List Nat) := [[31, 59, 389], [73, 167, 191]]
theorem level1196580 : Covers 1196580 gs 1196580 :=
  enlarge_seeds (n:=37) (ws:=words32340) level32340 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1196580 391 = true := check_of_cover (by decide) level1196580
#print axioms fallback
end Q1196580
namespace Q1191960
def allowed : List Nat := [13, 17, 19, 23, 31, 41, 47, 59, 71, 73, 263]
abbrev gs := gensFor 1191960 391 1191960
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1191960 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level8 : Covers 1191960 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17], [41]]
theorem level72 : Covers 1191960 gs 72 :=
  enlarge_seeds (n:=9) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level360 : Covers 1191960 gs 360 :=
  enlarge_seeds (n:=5) (ws:=words72) level72 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words360 : List (List Nat) := [[19, 19], [23, 47]]
theorem level2520 : Covers 1191960 gs 2520 :=
  enlarge_seeds (n:=7) (ws:=words360) level360 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2520 : List (List Nat) := [[71, 71], [13, 23, 59]]
theorem level27720 : Covers 1191960 gs 27720 :=
  enlarge_seeds (n:=11) (ws:=words2520) level2520 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words27720 : List (List Nat) := [[17, 31, 263]]
theorem level1191960 : Covers 1191960 gs 1191960 :=
  enlarge_seeds (n:=43) (ws:=words27720) level27720 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1191960 391 = true := check_of_cover (by decide) level1191960
#print axioms fallback
end Q1191960
namespace Q1194270
def allowed : List Nat := [13, 17, 31, 43, 59, 157, 211, 271, 389]
abbrev gs := gensFor 1194270 391 1194270
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1194270 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1194270 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1194270 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 1194270 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1194270 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level25410 : Covers 1194270 gs 25410 :=
  enlarge_seeds (n:=121) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words25410 : List (List Nat) := [[31, 59, 389], [43, 157, 271]]
theorem level1194270 : Covers 1194270 gs 1194270 :=
  enlarge_seeds (n:=47) (ws:=words25410) level25410 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1194270 391 = true := check_of_cover (by decide) level1194270
#print axioms fallback
end Q1194270
namespace Q1189650
def allowed : List Nat := [13, 17, 23, 31, 53, 137, 151, 233, 271, 347]
abbrev gs := gensFor 1189650 391 1189650
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1189650 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1189650 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1189650 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level150 : Covers 1189650 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[151], [17, 53]]
theorem level1050 : Covers 1189650 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1050 : List (List Nat) := [[23, 137], [31, 271]]
theorem level11550 : Covers 1189650 gs 11550 :=
  enlarge_seeds (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words11550 : List (List Nat) := [[233, 347]]
theorem level1189650 : Covers 1189650 gs 1189650 :=
  enlarge_seeds (n:=103) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1189650 391 = true := check_of_cover (by decide) level1189650
#print axioms fallback
end Q1189650
namespace Q1193010
def allowed : List Nat := [11, 29, 31, 37, 41, 43, 61, 67, 127, 131, 163, 211, 281, 349]
abbrev gs := gensFor 1193010 391 1193010
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1193010 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1193010 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1193010 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[37]]
theorem level30 : Covers 1193010 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1193010 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [41, 41], [31, 61]]
theorem level2730 : Covers 1193010 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem level51870 : Covers 1193010 gs 51870 :=
  enlarge_seeds (n:=19) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words51870 : List (List Nat) := [[29, 41, 349], [31, 131, 281]]
theorem level1193010 : Covers 1193010 gs 1193010 :=
  enlarge_seeds (n:=23) (ws:=words51870) level51870 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1193010 391 = true := check_of_cover (by decide) level1193010
#print axioms fallback
end Q1193010
namespace Q1187550
def allowed : List Nat := [11, 17, 19, 23, 37, 41, 97, 109, 113, 137, 149, 173, 199]
abbrev gs := gensFor 1187550 391 1187550
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1187550 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1187550 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 1187550 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level450 : Covers 1187550 gs 450 :=
  enlarge_seeds (n:=25) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words450 : List (List Nat) := [[11, 41]]
theorem level3150 : Covers 1187550 gs 3150 :=
  enlarge_seeds (n:=7) (ws:=words450) level450 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3150 : List (List Nat) := [[23, 137], [17, 17, 109]]
theorem level40950 : Covers 1187550 gs 40950 :=
  enlarge_seeds (n:=13) (ws:=words3150) level3150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words40950 : List (List Nat) := [[17, 97, 149], [113, 173, 199]]
theorem level1187550 : Covers 1187550 gs 1187550 :=
  enlarge_seeds (n:=29) (ws:=words40950) level40950 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1187550 391 = true := check_of_cover (by decide) level1187550
#print axioms fallback
end Q1187550
namespace Q1184820
def allowed : List Nat := [11, 17, 23, 37, 41, 59, 61, 79, 173, 241]
abbrev gs := gensFor 1184820 391 1184820
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1184820 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 1184820 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 1184820 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 1184820 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level2940 : Covers 1184820 gs 2940 :=
  enlarge_seeds (n:=49) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2940 : List (List Nat) := [[17, 173], [61, 241]]
theorem level38220 : Covers 1184820 gs 38220 :=
  enlarge_seeds (n:=13) (ws:=words2940) level2940 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words38220 : List (List Nat) := [[17, 17, 23, 23], [41, 59, 79]]
theorem level1184820 : Covers 1184820 gs 1184820 :=
  enlarge_seeds (n:=31) (ws:=words38220) level38220 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1184820 391 = true := check_of_cover (by decide) level1184820
#print axioms fallback
end Q1184820
namespace Q1195740
def allowed : List Nat := [11, 17, 19, 29, 37, 97, 149, 157, 181, 199, 313]
abbrev gs := gensFor 1195740 391 1195740
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1195740 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 1195740 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17], [29]]
theorem level36 : Covers 1195740 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 1195740 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180 : List (List Nat) := [[181], [19, 19]]
theorem level1260 : Covers 1195740 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1260 : List (List Nat) := [[19, 199]]
theorem level16380 : Covers 1195740 gs 16380 :=
  enlarge_seeds (n:=13) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16380 : List (List Nat) := [[181, 181], [157, 313], [17, 97, 149]]
theorem level1195740 : Covers 1195740 gs 1195740 :=
  enlarge_seeds (n:=73) (ws:=words16380) level16380 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1195740 391 = true := check_of_cover (by decide) level1195740
#print axioms fallback
end Q1195740
namespace Q1188810
def allowed : List Nat := [11, 19, 23, 31, 61, 109, 127, 163, 199, 271]
abbrev gs := gensFor 1188810 391 1188810
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1188810 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1188810 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level54 : Covers 1188810 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level270 : Covers 1188810 gs 270 :=
  enlarge_seeds (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words270 : List (List Nat) := [[271]]
theorem level1890 : Covers 1188810 gs 1890 :=
  enlarge_seeds (n:=7) (ws:=words270) level270 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1890 : List (List Nat) := [[31, 61], [19, 199]]
theorem level32130 : Covers 1188810 gs 32130 :=
  enlarge_seeds (n:=17) (ws:=words1890) level1890 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words32130 : List (List Nat) := [[11, 23, 127]]
theorem level1188810 : Covers 1188810 gs 1188810 :=
  enlarge_seeds (n:=37) (ws:=words32130) level32130 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1188810 391 = true := check_of_cover (by decide) level1188810
#print axioms fallback
end Q1188810
namespace Q1184040
def allowed : List Nat := [7, 17, 19, 31, 41, 73, 89, 103, 233, 251, 293]
abbrev gs := gensFor 1184040 391 1184040
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1184040 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [19]]
theorem level8 : Covers 1184040 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17], [41]]
theorem level72 : Covers 1184040 gs 72 :=
  enlarge_seeds (n:=9) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level360 : Covers 1184040 gs 360 :=
  enlarge_seeds (n:=5) (ws:=words72) level72 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words360 : List (List Nat) := [[19, 19], [7, 103]]
theorem level3960 : Covers 1184040 gs 3960 :=
  enlarge_seeds (n:=11) (ws:=words360) level360 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3960 : List (List Nat) := [[17, 233], [89, 89], [7, 31, 73]]
theorem level51480 : Covers 1184040 gs 51480 :=
  enlarge_seeds (n:=13) (ws:=words3960) level3960 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words51480 : List (List Nat) := [[7, 251, 293]]
theorem level1184040 : Covers 1184040 gs 1184040 :=
  enlarge_seeds (n:=23) (ws:=words51480) level51480 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1184040 391 = true := check_of_cover (by decide) level1184040
#print axioms fallback
end Q1184040
namespace Q1217370
def allowed : List Nat := [13, 19, 23, 29, 61, 97, 173, 211, 227, 239, 277]
abbrev gs := gensFor 1217370 392 1217370
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1217370 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1217370 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 1217370 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 1217370 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level210 : Covers 1217370 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 1217370 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level39270 : Covers 1217370 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words39270 : List (List Nat) := [[173, 227], [19, 97, 277]]
theorem level1217370 : Covers 1217370 gs 1217370 :=
  enlarge_seeds (n:=31) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1217370 392 = true := check_of_cover (by decide) level1217370
#print axioms fallback
end Q1217370
namespace Q1221990
def allowed : List Nat := [13, 17, 29, 31, 83, 167, 211, 239]
abbrev gs := gensFor 1221990 392 1221990
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1221990 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1221990 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1221990 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 1221990 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1221990 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 1221990 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem level1221990 : Covers 1221990 gs 1221990 :=
  enlarge_seeds (n:=529) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1221990 392 = true := check_of_cover (by decide) level1221990
#print axioms fallback
end Q1221990
namespace Q1205820
def allowed : List Nat := [13, 17, 19, 23, 43, 47, 83, 89, 109, 157, 199, 271]
abbrev gs := gensFor 1205820 392 1205820
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1205820 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 1205820 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level108 : Covers 1205820 gs 108 :=
  enlarge_seeds (n:=27) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words108 : List (List Nat) := [[109], [17, 89]]
theorem level540 : Covers 1205820 gs 540 :=
  enlarge_seeds (n:=5) (ws:=words108) level108 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words540 : List (List Nat) := [[23, 47]]
theorem level3780 : Covers 1205820 gs 3780 :=
  enlarge_seeds (n:=7) (ws:=words540) level540 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3780 : List (List Nat) := [[19, 199]]
theorem level41580 : Covers 1205820 gs 41580 :=
  enlarge_seeds (n:=11) (ws:=words3780) level3780 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words41580 : List (List Nat) := [[13, 13, 83, 83], [43, 157, 271]]
theorem level1205820 : Covers 1205820 gs 1205820 :=
  enlarge_seeds (n:=29) (ws:=words41580) level41580 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1205820 392 = true := check_of_cover (by decide) level1205820
#print axioms fallback
end Q1205820
namespace Q1224300
def allowed : List Nat := [13, 17, 19, 29, 31, 67, 79, 107, 263, 271]
abbrev gs := gensFor 1224300 392 1224300
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1224300 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 1224300 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 1224300 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level300 : Covers 1224300 gs 300 :=
  enlarge_seeds (n:=25) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words300 : List (List Nat) := [[19, 79]]
theorem level2100 : Covers 1224300 gs 2100 :=
  enlarge_seeds (n:=7) (ws:=words300) level300 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2100 : List (List Nat) := [[31, 271]]
theorem level23100 : Covers 1224300 gs 23100 :=
  enlarge_seeds (n:=11) (ws:=words2100) level2100 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words23100 : List (List Nat) := [[17, 31, 263], [29, 67, 107]]
theorem level1224300 : Covers 1224300 gs 1224300 :=
  enlarge_seeds (n:=53) (ws:=words23100) level23100 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1224300 392 = true := check_of_cover (by decide) level1224300
#print axioms fallback
end Q1224300
namespace Q1206660
def allowed : List Nat := [11, 23, 29, 37, 41, 61, 71, 127, 137, 191, 359]
abbrev gs := gensFor 1206660 392 1206660
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1206660 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 1206660 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 1206660 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 1206660 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 1206660 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[29, 29], [41, 41], [11, 191]]
theorem level70980 : Covers 1206660 gs 70980 :=
  enlarge_seeds (n:=169) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words70980 : List (List Nat) := [[127, 137, 359], [11, 11, 23, 37, 71]]
theorem level1206660 : Covers 1206660 gs 1206660 :=
  enlarge_seeds (n:=17) (ws:=words70980) level70980 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1206660 392 = true := check_of_cover (by decide) level1206660
#print axioms fallback
end Q1206660
namespace Q1212120
def allowed : List Nat := [11, 17, 19, 23, 29, 31, 41, 47, 71, 73, 79, 139, 181, 191, 269, 359]
abbrev gs := gensFor 1212120 392 1212120
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1212120 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [23]]
theorem level8 : Covers 1212120 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17], [41]]
theorem level72 : Covers 1212120 gs 72 :=
  enlarge_seeds (n:=9) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level360 : Covers 1212120 gs 360 :=
  enlarge_seeds (n:=5) (ws:=words72) level72 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words360 : List (List Nat) := [[19, 19], [23, 47]]
theorem level2520 : Covers 1212120 gs 2520 :=
  enlarge_seeds (n:=7) (ws:=words360) level360 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2520 : List (List Nat) := [[71, 71], [11, 29, 79]]
theorem level32760 : Covers 1212120 gs 32760 :=
  enlarge_seeds (n:=13) (ws:=words2520) level2520 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words32760 : List (List Nat) := [[181, 181], [11, 19, 31, 359], [139, 191, 269]]
theorem level1212120 : Covers 1212120 gs 1212120 :=
  enlarge_seeds (n:=37) (ws:=words32760) level32760 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1212120 392 = true := check_of_cover (by decide) level1212120
#print axioms fallback
end Q1212120
namespace Q1220940
def allowed : List Nat := [11, 13, 23, 29, 47, 103, 109, 167, 179, 359, 367]
abbrev gs := gensFor 1220940 392 1220940
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1220940 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 1220940 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[13], [29]]
theorem level108 : Covers 1220940 gs 108 :=
  enlarge_seeds (n:=27) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words108 : List (List Nat) := [[109], [11, 167]]
theorem level540 : Covers 1220940 gs 540 :=
  enlarge_seeds (n:=5) (ws:=words108) level108 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words540 : List (List Nat) := [[23, 47]]
theorem level3780 : Covers 1220940 gs 3780 :=
  enlarge_seeds (n:=7) (ws:=words540) level540 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3780 : List (List Nat) := [[103, 367]]
theorem level64260 : Covers 1220940 gs 64260 :=
  enlarge_seeds (n:=17) (ws:=words3780) level3780 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words64260 : List (List Nat) := [[179, 359]]
theorem level1220940 : Covers 1220940 gs 1220940 :=
  enlarge_seeds (n:=19) (ws:=words64260) level64260 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1220940 392 = true := check_of_cover (by decide) level1220940
#print axioms fallback
end Q1220940
namespace Q1222650
def allowed : List Nat := [7, 17, 29, 37, 53, 61, 191, 193, 199, 251, 293, 311, 313, 317]
abbrev gs := gensFor 1222650 392 1222650
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1222650 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1222650 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[7], [17]]
theorem level18 : Covers 1222650 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[37]]
theorem level450 : Covers 1222650 gs 450 :=
  enlarge_seeds (n:=25) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words450 : List (List Nat) := [[17, 53], [7, 193]]
theorem level4950 : Covers 1222650 gs 4950 :=
  enlarge_seeds (n:=11) (ws:=words450) level450 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4950 : List (List Nat) := [[199, 199], [191, 311], [7, 61, 313]]
theorem level64350 : Covers 1222650 gs 64350 :=
  enlarge_seeds (n:=13) (ws:=words4950) level4950 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words64350 : List (List Nat) := [[7, 29, 317], [7, 251, 293]]
theorem level1222650 : Covers 1222650 gs 1222650 :=
  enlarge_seeds (n:=19) (ws:=words64350) level64350 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1222650 392 = true := check_of_cover (by decide) level1222650
#print axioms fallback
end Q1222650
namespace Q1231230
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 151, 211, 239]
abbrev gs := gensFor 1231230 393 1231230
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1231230 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1231230 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1231230 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 1231230 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1231230 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 1231230 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level30030 : Covers 1231230 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[37, 43, 151]]
theorem level1231230 : Covers 1231230 gs 1231230 :=
  enlarge_seeds (n:=41) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1231230 393 = true := check_of_cover (by decide) level1231230
#print axioms fallback
end Q1231230
namespace Q1228920
def allowed : List Nat := [13, 17, 23, 31, 59, 73, 83, 167, 191, 241, 389]
abbrev gs := gensFor 1228920 393 1228920
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1228920 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [23]]
theorem level8 : Covers 1228920 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 1228920 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 1228920 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[241]]
theorem level5880 : Covers 1228920 gs 5880 :=
  enlarge_seeds (n:=49) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5880 : List (List Nat) := [[13, 23, 59]]
theorem level64680 : Covers 1228920 gs 64680 :=
  enlarge_seeds (n:=11) (ws:=words5880) level5880 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words64680 : List (List Nat) := [[31, 59, 389], [13, 13, 83, 83], [73, 167, 191]]
theorem level1228920 : Covers 1228920 gs 1228920 :=
  enlarge_seeds (n:=19) (ws:=words64680) level64680 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1228920 393 = true := check_of_cover (by decide) level1228920
#print axioms fallback
end Q1228920
namespace Q1226610
def allowed : List Nat := [13, 17, 19, 29, 31, 61, 67, 107, 109, 163, 199, 271]
abbrev gs := gensFor 1226610 393 1226610
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1226610 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1226610 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [17]]
theorem level54 : Covers 1226610 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level270 : Covers 1226610 gs 270 :=
  enlarge_seeds (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words270 : List (List Nat) := [[271]]
theorem level1890 : Covers 1226610 gs 1890 :=
  enlarge_seeds (n:=7) (ws:=words270) level270 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1890 : List (List Nat) := [[31, 61], [19, 199]]
theorem level20790 : Covers 1226610 gs 20790 :=
  enlarge_seeds (n:=11) (ws:=words1890) level1890 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words20790 : List (List Nat) := [[29, 67, 107]]
theorem level1226610 : Covers 1226610 gs 1226610 :=
  enlarge_seeds (n:=59) (ws:=words20790) level20790 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1226610 393 = true := check_of_cover (by decide) level1226610
#print axioms fallback
end Q1226610
namespace Q1238160
def allowed : List Nat := [13, 17, 19, 31, 37, 41, 43, 97, 151, 241, 271]
abbrev gs := gensFor 1238160 393 1238160
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1238160 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level16 : Covers 1238160 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 1238160 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words48 : List (List Nat) := [[97]]
theorem level240 : Covers 1238160 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words240 : List (List Nat) := [[241]]
theorem level1680 : Covers 1238160 gs 1680 :=
  enlarge_seeds (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1680 : List (List Nat) := [[41, 41], [31, 271]]
theorem level18480 : Covers 1238160 gs 18480 :=
  enlarge_seeds (n:=11) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18480 : List (List Nat) := [[37, 43, 151]]
theorem level1238160 : Covers 1238160 gs 1238160 :=
  enlarge_seeds (n:=67) (ws:=words18480) level18480 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1238160 393 = true := check_of_cover (by decide) level1238160
#print axioms fallback
end Q1238160
namespace Q1233540
def allowed : List Nat := [13, 17, 19, 37, 83, 97, 167, 181]
abbrev gs := gensFor 1233540 393 1233540
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1233540 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 1233540 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level36 : Covers 1233540 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 1233540 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180 : List (List Nat) := [[181], [19, 19]]
theorem level1260 : Covers 1233540 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1260 : List (List Nat) := [[13, 97]]
theorem level13860 : Covers 1233540 gs 13860 :=
  enlarge_seeds (n:=11) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words13860 : List (List Nat) := [[83, 167]]
theorem level1233540 : Covers 1233540 gs 1233540 :=
  enlarge_seeds (n:=89) (ws:=words13860) level13860 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1233540 393 = true := check_of_cover (by decide) level1233540
#print axioms fallback
end Q1233540
namespace Q1244880
def allowed : List Nat := [11, 17, 23, 29, 37, 43, 67, 71, 79, 97, 109, 131, 139, 149, 191, 269]
abbrev gs := gensFor 1244880 393 1244880
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1244880 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [23]]
theorem level16 : Covers 1244880 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[17], [97]]
theorem level144 : Covers 1244880 gs 144 :=
  enlarge_seeds (n:=9) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words144 : List (List Nat) := [[17, 17], [37, 109]]
theorem level720 : Covers 1244880 gs 720 :=
  enlarge_seeds (n:=5) (ws:=words144) level144 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words720 : List (List Nat) := [[11, 131], [43, 67]]
theorem level5040 : Covers 1244880 gs 5040 :=
  enlarge_seeds (n:=7) (ws:=words720) level720 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5040 : List (List Nat) := [[71, 71], [11, 29, 79]]
theorem level65520 : Covers 1244880 gs 65520 :=
  enlarge_seeds (n:=13) (ws:=words5040) level5040 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words65520 : List (List Nat) := [[11, 11, 149, 149], [139, 191, 269]]
theorem level1244880 : Covers 1244880 gs 1244880 :=
  enlarge_seeds (n:=19) (ws:=words65520) level65520 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1244880 393 = true := check_of_cover (by decide) level1244880
#print axioms fallback
end Q1244880
namespace Q1231650
def allowed : List Nat := [11, 19, 29, 37, 41, 79, 101, 109, 181, 241]
abbrev gs := gensFor 1231650 393 1231650
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1231650 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1231650 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 1231650 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level450 : Covers 1231650 gs 450 :=
  enlarge_seeds (n:=25) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words450 : List (List Nat) := [[11, 41]]
theorem level3150 : Covers 1231650 gs 3150 :=
  enlarge_seeds (n:=7) (ws:=words450) level450 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3150 : List (List Nat) := [[11, 29, 79]]
theorem level53550 : Covers 1231650 gs 53550 :=
  enlarge_seeds (n:=17) (ws:=words3150) level3150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words53550 : List (List Nat) := [[11, 101, 241], [19, 109, 181]]
theorem level1231650 : Covers 1231650 gs 1231650 :=
  enlarge_seeds (n:=23) (ws:=words53550) level53550 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1231650 393 = true := check_of_cover (by decide) level1231650
#print axioms fallback
end Q1231650
namespace Q1242360
def allowed : List Nat := [11, 13, 19, 23, 37, 41, 47, 59, 71, 73, 97, 251]
abbrev gs := gensFor 1242360 393 1242360
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1242360 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level8 : Covers 1242360 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level72 : Covers 1242360 gs 72 :=
  enlarge_seeds (n:=9) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level360 : Covers 1242360 gs 360 :=
  enlarge_seeds (n:=5) (ws:=words72) level72 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words360 : List (List Nat) := [[19, 19], [23, 47]]
theorem level2520 : Covers 1242360 gs 2520 :=
  enlarge_seeds (n:=7) (ws:=words360) level360 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2520 : List (List Nat) := [[71, 71], [13, 23, 59]]
theorem level42840 : Covers 1242360 gs 42840 :=
  enlarge_seeds (n:=17) (ws:=words2520) level2520 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words42840 : List (List Nat) := [[11, 11, 73, 97], [11, 13, 37, 251]]
theorem level1242360 : Covers 1242360 gs 1242360 :=
  enlarge_seeds (n:=29) (ws:=words42840) level42840 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1242360 393 = true := check_of_cover (by decide) level1242360
#print axioms fallback
end Q1242360
namespace Q1236900
def allowed : List Nat := [11, 13, 17, 43, 53, 59, 61, 173, 191, 241]
abbrev gs := gensFor 1236900 393 1236900
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1236900 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 1236900 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 1236900 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level300 : Covers 1236900 gs 300 :=
  enlarge_seeds (n:=25) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words300 : List (List Nat) := [[17, 53]]
theorem level2100 : Covers 1236900 gs 2100 :=
  enlarge_seeds (n:=7) (ws:=words300) level300 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2100 : List (List Nat) := [[11, 191], [61, 241]]
theorem level39900 : Covers 1236900 gs 39900 :=
  enlarge_seeds (n:=19) (ws:=words2100) level2100 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words39900 : List (List Nat) := [[43, 59, 173]]
theorem level1236900 : Covers 1236900 gs 1236900 :=
  enlarge_seeds (n:=31) (ws:=words39900) level39900 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1236900 393 = true := check_of_cover (by decide) level1236900
#print axioms fallback
end Q1236900
namespace Q1239810
def allowed : List Nat := [7, 23, 29, 31, 61, 211, 317, 331]
abbrev gs := gensFor 1239810 393 1239810
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1239810 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1239810 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 1239810 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 1239810 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level330 : Covers 1239810 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words330 : List (List Nat) := [[331]]
theorem level4290 : Covers 1239810 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4290 : List (List Nat) := [[61, 211], [7, 29, 317]]
theorem level1239810 : Covers 1239810 gs 1239810 :=
  enlarge_seeds (n:=289) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1239810 393 = true := check_of_cover (by decide) level1239810
#print axioms fallback
end Q1239810
namespace Q1261260
def allowed : List Nat := [17, 19, 23, 29, 37, 67, 73, 83, 97, 167, 181, 191, 229, 293, 379]
abbrev gs := gensFor 1261260 394 1261260
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1261260 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 1261260 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17], [29]]
theorem level36 : Covers 1261260 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 1261260 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180 : List (List Nat) := [[181], [19, 19]]
theorem level8820 : Covers 1261260 gs 8820 :=
  enlarge_seeds (n:=49) (ws:=words180) level180 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8820 : List (List Nat) := [[19, 67, 97]]
theorem level97020 : Covers 1261260 gs 97020 :=
  enlarge_seeds (n:=11) (ws:=words8820) level8820 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words97020 : List (List Nat) := [[73, 167, 191], [83, 293, 379], [23, 23, 181, 229]]
theorem level1261260 : Covers 1261260 gs 1261260 :=
  enlarge_seeds (n:=13) (ws:=words97020) level97020 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1261260 394 = true := check_of_cover (by decide) level1261260
#print axioms fallback
end Q1261260
namespace Q1256640
def allowed : List Nat := [13, 19, 23, 29, 31, 71, 89, 97, 109, 137, 167, 193, 257, 269, 313]
abbrev gs := gensFor 1256640 394 1256640
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1256640 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level64 : Covers 1256640 gs 64 :=
  enlarge_seeds (n:=64) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words64 : List (List Nat) := [[257]]
theorem level192 : Covers 1256640 gs 192 :=
  enlarge_seeds (n:=3) (ws:=words64) level64 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words192 : List (List Nat) := [[193]]
theorem level960 : Covers 1256640 gs 960 :=
  enlarge_seeds (n:=5) (ws:=words192) level192 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words960 : List (List Nat) := [[31, 31], [23, 167]]
theorem level6720 : Covers 1256640 gs 6720 :=
  enlarge_seeds (n:=7) (ws:=words960) level960 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6720 : List (List Nat) := [[13, 23, 29, 31], [19, 71, 269]]
theorem level73920 : Covers 1256640 gs 73920 :=
  enlarge_seeds (n:=11) (ws:=words6720) level6720 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words73920 : List (List Nat) := [[13, 109, 313], [89, 97, 137]]
theorem level1256640 : Covers 1256640 gs 1256640 :=
  enlarge_seeds (n:=17) (ws:=words73920) level73920 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1256640 394 = true := check_of_cover (by decide) level1256640
#print axioms fallback
end Q1256640
namespace Q1268190
def allowed : List Nat := [13, 17, 19, 29, 67, 73, 83, 107, 109, 163, 167, 191, 199, 271, 383]
abbrev gs := gensFor 1268190 394 1268190
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1268190 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1268190 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [17]]
theorem level54 : Covers 1268190 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level270 : Covers 1268190 gs 270 :=
  enlarge_seeds (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words270 : List (List Nat) := [[271]]
theorem level1890 : Covers 1268190 gs 1890 :=
  enlarge_seeds (n:=7) (ws:=words270) level270 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1890 : List (List Nat) := [[19, 199]]
theorem level20790 : Covers 1268190 gs 20790 :=
  enlarge_seeds (n:=11) (ws:=words1890) level1890 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words20790 : List (List Nat) := [[29, 67, 107], [29, 73, 383], [13, 13, 83, 83], [73, 167, 191]]
theorem level1268190 : Covers 1268190 gs 1268190 :=
  enlarge_seeds (n:=61) (ws:=words20790) level20790 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1268190 394 = true := check_of_cover (by decide) level1268190
#print axioms fallback
end Q1268190
namespace Q1253070
def allowed : List Nat := [11, 19, 23, 29, 53, 71, 73, 107, 163, 251, 257, 317, 353, 383]
abbrev gs := gensFor 1253070 394 1253070
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1253070 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1253070 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level162 : Covers 1253070 gs 162 :=
  enlarge_seeds (n:=81) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words162 : List (List Nat) := [[163]]
theorem level810 : Covers 1253070 gs 810 :=
  enlarge_seeds (n:=5) (ws:=words162) level162 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words810 : List (List Nat) := [[23, 317], [71, 251]]
theorem level5670 : Covers 1253070 gs 5670 :=
  enlarge_seeds (n:=7) (ws:=words810) level810 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5670 : List (List Nat) := [[53, 107], [257, 353]]
theorem level73710 : Covers 1253070 gs 73710 :=
  enlarge_seeds (n:=13) (ws:=words5670) level5670 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words73710 : List (List Nat) := [[29, 73, 383], [19, 257, 317]]
theorem level1253070 : Covers 1253070 gs 1253070 :=
  enlarge_seeds (n:=17) (ws:=words73710) level73710 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1253070 394 = true := check_of_cover (by decide) level1253070
#print axioms fallback
end Q1253070
namespace Q1255800
def allowed : List Nat := [11, 17, 19, 29, 31, 53, 73, 271, 317, 353, 379, 389]
abbrev gs := gensFor 1255800 394 1255800
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1255800 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [29]]
theorem level8 : Covers 1255800 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 1255800 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level600 : Covers 1255800 gs 600 :=
  enlarge_seeds (n:=25) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words600 : List (List Nat) := [[17, 353], [19, 379]]
theorem level4200 : Covers 1255800 gs 4200 :=
  enlarge_seeds (n:=7) (ws:=words600) level600 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4200 : List (List Nat) := [[31, 271], [53, 317]]
theorem level54600 : Covers 1255800 gs 54600 :=
  enlarge_seeds (n:=13) (ws:=words4200) level4200 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words54600 : List (List Nat) := [[11, 11, 29, 389]]
theorem level1255800 : Covers 1255800 gs 1255800 :=
  enlarge_seeds (n:=23) (ws:=words54600) level54600 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1255800 394 = true := check_of_cover (by decide) level1255800
#print axioms fallback
end Q1255800
namespace Q1266720
def allowed : List Nat := [11, 17, 19, 23, 31, 37, 53, 59, 67, 83, 97, 101, 107, 131, 241, 257, 317]
abbrev gs := gensFor 1266720 394 1266720
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1266720 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [23]]
theorem level32 : Covers 1266720 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words32 : List (List Nat) := [[257]]
theorem level96 : Covers 1266720 gs 96 :=
  enlarge_seeds (n:=3) (ws:=words32) level32 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words96 : List (List Nat) := [[97]]
theorem level480 : Covers 1266720 gs 480 :=
  enlarge_seeds (n:=5) (ws:=words96) level96 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words480 : List (List Nat) := [[31, 31], [11, 131]]
theorem level3360 : Covers 1266720 gs 3360 :=
  enlarge_seeds (n:=7) (ws:=words480) level480 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3360 : List (List Nat) := [[53, 317], [17, 59, 67]]
theorem level43680 : Covers 1266720 gs 43680 :=
  enlarge_seeds (n:=13) (ws:=words3360) level3360 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words43680 : List (List Nat) := [[11, 11, 19, 19], [83, 107, 241], [23, 31, 37, 101]]
theorem level1266720 : Covers 1266720 gs 1266720 :=
  enlarge_seeds (n:=29) (ws:=words43680) level43680 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1266720 394 = true := check_of_cover (by decide) level1266720
#print axioms fallback
end Q1266720
namespace Q1269450
def allowed : List Nat := [11, 17, 19, 23, 29, 37, 41, 53, 79, 97, 137, 149, 373]
abbrev gs := gensFor 1269450 394 1269450
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1269450 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1269450 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 1269450 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level450 : Covers 1269450 gs 450 :=
  enlarge_seeds (n:=25) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words450 : List (List Nat) := [[11, 41]]
theorem level3150 : Covers 1269450 gs 3150 :=
  enlarge_seeds (n:=7) (ws:=words450) level450 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3150 : List (List Nat) := [[23, 137], [11, 29, 79]]
theorem level40950 : Covers 1269450 gs 40950 :=
  enlarge_seeds (n:=13) (ws:=words3150) level3150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words40950 : List (List Nat) := [[17, 97, 149], [29, 53, 373]]
theorem level1269450 : Covers 1269450 gs 1269450 :=
  enlarge_seeds (n:=31) (ws:=words40950) level40950 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1269450 394 = true := check_of_cover (by decide) level1269450
#print axioms fallback
end Q1269450
namespace Q1291290
def allowed : List Nat := [17, 19, 29, 31, 37, 73, 97, 211, 239, 277, 383]
abbrev gs := gensFor 1291290 395 1291290
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1291290 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1291290 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1291290 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 1291290 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1291290 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 1291290 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level30030 : Covers 1291290 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[19, 97, 277], [29, 73, 383]]
theorem level1291290 : Covers 1291290 gs 1291290 :=
  enlarge_seeds (n:=43) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1291290 395 = true := check_of_cover (by decide) level1291290
#print axioms fallback
end Q1291290
namespace Q1272810
def allowed : List Nat := [13, 17, 31, 43, 59, 83, 167, 173, 211]
abbrev gs := gensFor 1272810 395 1272810
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1272810 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1272810 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1272810 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 1272810 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1272810 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 1272810 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[83, 167]]
theorem level43890 : Covers 1272810 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words43890 : List (List Nat) := [[43, 59, 173]]
theorem level1272810 : Covers 1272810 gs 1272810 :=
  enlarge_seeds (n:=29) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1272810 395 = true := check_of_cover (by decide) level1272810
#print axioms fallback
end Q1272810
namespace Q1275120
def allowed : List Nat := [13, 17, 19, 37, 43, 67, 71, 73, 97, 109, 131, 167, 191, 277, 313]
abbrev gs := gensFor 1275120 395 1275120
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1275120 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level16 : Covers 1275120 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[17], [97]]
theorem level144 : Covers 1275120 gs 144 :=
  enlarge_seeds (n:=9) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words144 : List (List Nat) := [[17, 17], [37, 109]]
theorem level720 : Covers 1275120 gs 720 :=
  enlarge_seeds (n:=5) (ws:=words144) level144 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words720 : List (List Nat) := [[43, 67], [13, 277]]
theorem level5040 : Covers 1275120 gs 5040 :=
  enlarge_seeds (n:=7) (ws:=words720) level720 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5040 : List (List Nat) := [[71, 71], [17, 43, 131]]
theorem level55440 : Covers 1275120 gs 55440 :=
  enlarge_seeds (n:=11) (ws:=words5040) level5040 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words55440 : List (List Nat) := [[13, 109, 313], [73, 167, 191]]
theorem level1275120 : Covers 1275120 gs 1275120 :=
  enlarge_seeds (n:=23) (ws:=words55440) level55440 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1275120 395 = true := check_of_cover (by decide) level1275120
#print axioms fallback
end Q1275120
namespace Q1288980
def allowed : List Nat := [13, 17, 19, 23, 29, 47, 67, 83, 89, 107, 109, 199]
abbrev gs := gensFor 1288980 395 1288980
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1288980 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 1288980 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level108 : Covers 1288980 gs 108 :=
  enlarge_seeds (n:=27) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words108 : List (List Nat) := [[109], [17, 89]]
theorem level540 : Covers 1288980 gs 540 :=
  enlarge_seeds (n:=5) (ws:=words108) level108 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words540 : List (List Nat) := [[23, 47]]
theorem level3780 : Covers 1288980 gs 3780 :=
  enlarge_seeds (n:=7) (ws:=words540) level540 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3780 : List (List Nat) := [[19, 199]]
theorem level41580 : Covers 1288980 gs 41580 :=
  enlarge_seeds (n:=11) (ws:=words3780) level3780 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words41580 : List (List Nat) := [[29, 67, 107], [13, 13, 83, 83]]
theorem level1288980 : Covers 1288980 gs 1288980 :=
  enlarge_seeds (n:=31) (ws:=words41580) level41580 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1288980 395 = true := check_of_cover (by decide) level1288980
#print axioms fallback
end Q1288980
namespace Q1282050
def allowed : List Nat := [13, 17, 19, 23, 29, 31, 53, 67, 73, 107, 109, 137, 263]
abbrev gs := gensFor 1282050 395 1282050
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1282050 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1282050 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [17]]
theorem level18 : Covers 1282050 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [73]]
theorem level450 : Covers 1282050 gs 450 :=
  enlarge_seeds (n:=25) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words450 : List (List Nat) := [[17, 53]]
theorem level3150 : Covers 1282050 gs 3150 :=
  enlarge_seeds (n:=7) (ws:=words450) level450 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3150 : List (List Nat) := [[23, 137], [17, 17, 109]]
theorem level34650 : Covers 1282050 gs 34650 :=
  enlarge_seeds (n:=11) (ws:=words3150) level3150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words34650 : List (List Nat) := [[17, 31, 263], [29, 67, 107]]
theorem level1282050 : Covers 1282050 gs 1282050 :=
  enlarge_seeds (n:=37) (ws:=words34650) level34650 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1282050 395 = true := check_of_cover (by decide) level1282050
#print axioms fallback
end Q1282050
namespace Q1277430
def allowed : List Nat := [13, 17, 31, 41, 61, 103, 139, 157, 173, 233, 251, 347, 349]
abbrev gs := gensFor 1277430 395 1277430
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1277430 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1277430 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1277430 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 1277430 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level1470 : Covers 1277430 gs 1470 :=
  enlarge_seeds (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1470 : List (List Nat) := [[17, 173], [41, 251]]
theorem level16170 : Covers 1277430 gs 16170 :=
  enlarge_seeds (n:=11) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16170 : List (List Nat) := [[103, 157], [139, 349], [233, 347]]
theorem level1277430 : Covers 1277430 gs 1277430 :=
  enlarge_seeds (n:=79) (ws:=words16170) level16170 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1277430 395 = true := check_of_cover (by decide) level1277430
#print axioms fallback
end Q1277430
namespace Q1283100
def allowed : List Nat := [11, 17, 31, 37, 41, 53, 59, 79, 97, 149, 191, 271]
abbrev gs := gensFor 1283100 395 1283100
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1283100 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 1283100 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 1283100 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level300 : Covers 1283100 gs 300 :=
  enlarge_seeds (n:=25) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words300 : List (List Nat) := [[17, 53]]
theorem level2100 : Covers 1283100 gs 2100 :=
  enlarge_seeds (n:=7) (ws:=words300) level300 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2100 : List (List Nat) := [[11, 191], [31, 271]]
theorem level27300 : Covers 1283100 gs 27300 :=
  enlarge_seeds (n:=13) (ws:=words2100) level2100 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words27300 : List (List Nat) := [[41, 59, 79], [17, 97, 149]]
theorem level1283100 : Covers 1283100 gs 1283100 :=
  enlarge_seeds (n:=47) (ws:=words27300) level27300 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1283100 395 = true := check_of_cover (by decide) level1283100
#print axioms fallback
end Q1283100
namespace Q1288770
def allowed : List Nat := [11, 13, 23, 31, 37, 127, 193, 211]
abbrev gs := gensFor 1288770 395 1288770
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1288770 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1288770 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1288770 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 1288770 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1288770 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level3570 : Covers 1288770 gs 3570 :=
  enlarge_seeds (n:=17) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3570 : List (List Nat) := [[37, 193], [11, 23, 127]]
theorem level1288770 : Covers 1288770 gs 1288770 :=
  enlarge_seeds (n:=361) (ws:=words3570) level3570 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1288770 395 = true := check_of_cover (by decide) level1288770
#print axioms fallback
end Q1288770
namespace Q1284780
def allowed : List Nat := [11, 13, 17, 53, 61, 173, 199]
abbrev gs := gensFor 1284780 395 1284780
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1284780 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 1284780 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 1284780 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 1284780 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level2940 : Covers 1284780 gs 2940 :=
  enlarge_seeds (n:=49) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2940 : List (List Nat) := [[17, 173]]
theorem level55860 : Covers 1284780 gs 55860 :=
  enlarge_seeds (n:=19) (ws:=words2940) level2940 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words55860 : List (List Nat) := [[11, 13, 53, 199]]
theorem level1284780 : Covers 1284780 gs 1284780 :=
  enlarge_seeds (n:=23) (ws:=words55860) level55860 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1284780 395 = true := check_of_cover (by decide) level1284780
#print axioms fallback
end Q1284780
namespace Q1282710
def allowed : List Nat := [7, 17, 19, 31, 47, 53, 61, 269, 331, 349]
abbrev gs := gensFor 1282710 395 1282710
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1282710 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1282710 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1282710 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 1282710 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level330 : Covers 1282710 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words330 : List (List Nat) := [[331]]
theorem level55770 : Covers 1282710 gs 55770 :=
  enlarge_seeds (n:=169) (ws:=words330) level330 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words55770 : List (List Nat) := [[17, 47, 349], [7, 19, 53, 269]]
theorem level1282710 : Covers 1282710 gs 1282710 :=
  enlarge_seeds (n:=23) (ws:=words55770) level55770 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1282710 395 = true := check_of_cover (by decide) level1282710
#print axioms fallback
end Q1282710
namespace Q1295910
def allowed : List Nat := [13, 19, 23, 37, 97, 131, 173, 181, 271]
abbrev gs := gensFor 1295910 396 1295910
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1295910 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1295910 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [23]]
theorem level18 : Covers 1295910 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 1295910 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 1295910 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level76230 : Covers 1295910 gs 76230 :=
  enlarge_seeds (n:=121) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words76230 : List (List Nat) := [[37, 131, 173]]
theorem level1295910 : Covers 1295910 gs 1295910 :=
  enlarge_seeds (n:=17) (ws:=words76230) level76230 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1295910 396 = true := check_of_cover (by decide) level1295910
#print axioms fallback
end Q1295910
namespace Q1302840
def allowed : List Nat := [13, 17, 19, 23, 31, 41, 59, 71, 73, 263, 277]
abbrev gs := gensFor 1302840 396 1302840
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1302840 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level8 : Covers 1302840 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17], [41]]
theorem level72 : Covers 1302840 gs 72 :=
  enlarge_seeds (n:=9) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level360 : Covers 1302840 gs 360 :=
  enlarge_seeds (n:=5) (ws:=words72) level72 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words360 : List (List Nat) := [[19, 19], [13, 277]]
theorem level2520 : Covers 1302840 gs 2520 :=
  enlarge_seeds (n:=7) (ws:=words360) level360 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2520 : List (List Nat) := [[71, 71], [13, 23, 59]]
theorem level27720 : Covers 1302840 gs 27720 :=
  enlarge_seeds (n:=11) (ws:=words2520) level2520 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words27720 : List (List Nat) := [[17, 31, 263]]
theorem level1302840 : Covers 1302840 gs 1302840 :=
  enlarge_seeds (n:=47) (ws:=words27720) level27720 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1302840 396 = true := check_of_cover (by decide) level1302840
#print axioms fallback
end Q1302840
namespace Q1312080
def allowed : List Nat := [13, 17, 19, 31, 37, 41, 43, 97, 109, 151, 241, 271, 313]
abbrev gs := gensFor 1312080 396 1312080
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1312080 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level16 : Covers 1312080 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 1312080 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words48 : List (List Nat) := [[97]]
theorem level240 : Covers 1312080 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words240 : List (List Nat) := [[241]]
theorem level1680 : Covers 1312080 gs 1680 :=
  enlarge_seeds (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1680 : List (List Nat) := [[41, 41], [31, 271]]
theorem level18480 : Covers 1312080 gs 18480 :=
  enlarge_seeds (n:=11) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18480 : List (List Nat) := [[37, 43, 151], [13, 109, 313]]
theorem level1312080 : Covers 1312080 gs 1312080 :=
  enlarge_seeds (n:=71) (ws:=words18480) level18480 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1312080 396 = true := check_of_cover (by decide) level1312080
#print axioms fallback
end Q1312080
namespace Q1299480
def allowed : List Nat := [11, 19, 23, 41, 59, 61, 67, 73, 97, 101, 193, 239, 241]
abbrev gs := gensFor 1299480 396 1299480
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1299480 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [23]]
theorem level8 : Covers 1299480 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level24 : Covers 1299480 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 1299480 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[11, 11], [241]]
theorem level5880 : Covers 1299480 gs 5880 :=
  enlarge_seeds (n:=49) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5880 : List (List Nat) := [[19, 67, 97]]
theorem level76440 : Covers 1299480 gs 76440 :=
  enlarge_seeds (n:=13) (ws:=words5880) level5880 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words76440 : List (List Nat) := [[19, 101, 239], [23, 59, 61, 193]]
theorem level1299480 : Covers 1299480 gs 1299480 :=
  enlarge_seeds (n:=17) (ws:=words76440) level76440 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1299480 396 = true := check_of_cover (by decide) level1299480
#print axioms fallback
end Q1299480
namespace Q1296750
def allowed : List Nat := [11, 17, 31, 37, 59, 89, 109, 157, 179, 353]
abbrev gs := gensFor 1296750 396 1296750
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1296750 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1296750 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1296750 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[31], [37]]
theorem level750 : Covers 1296750 gs 750 :=
  enlarge_seeds (n:=125) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words750 : List (List Nat) := [[11, 11, 31], [17, 353]]
theorem level5250 : Covers 1296750 gs 5250 :=
  enlarge_seeds (n:=7) (ws:=words750) level750 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5250 : List (List Nat) := [[59, 89], [17, 17, 109]]
theorem level68250 : Covers 1296750 gs 68250 :=
  enlarge_seeds (n:=13) (ws:=words5250) level5250 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words68250 : List (List Nat) := [[17, 157, 179]]
theorem level1296750 : Covers 1296750 gs 1296750 :=
  enlarge_seeds (n:=19) (ws:=words68250) level68250 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1296750 396 = true := check_of_cover (by decide) level1296750
#print axioms fallback
end Q1296750
namespace Q1313130
def allowed : List Nat := [11, 19, 29, 31, 41, 43, 61, 67, 109, 163, 211, 277]
abbrev gs := gensFor 1313130 396 1313130
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1313130 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1313130 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1313130 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [43]]
theorem level30 : Covers 1313130 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1313130 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [41, 41], [31, 61]]
theorem level35490 : Covers 1313130 gs 35490 :=
  enlarge_seeds (n:=169) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words35490 : List (List Nat) := [[29, 29, 211], [67, 109, 277], [11, 29, 43, 163]]
theorem level1313130 : Covers 1313130 gs 1313130 :=
  enlarge_seeds (n:=37) (ws:=words35490) level35490 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1313130 396 = true := check_of_cover (by decide) level1313130
#print axioms fallback
end Q1313130
namespace Q1302210
def allowed : List Nat := [11, 29, 31, 61, 73, 109, 157, 163, 271, 313, 353, 367, 383]
abbrev gs := gensFor 1302210 396 1302210
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1302210 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1302210 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level54 : Covers 1302210 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level270 : Covers 1302210 gs 270 :=
  enlarge_seeds (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words270 : List (List Nat) := [[271]]
theorem level1890 : Covers 1302210 gs 1890 :=
  enlarge_seeds (n:=7) (ws:=words270) level270 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1890 : List (List Nat) := [[31, 61]]
theorem level24570 : Covers 1302210 gs 24570 :=
  enlarge_seeds (n:=13) (ws:=words1890) level1890 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24570 : List (List Nat) := [[157, 313], [29, 73, 383], [11, 353, 367]]
theorem level1302210 : Covers 1302210 gs 1302210 :=
  enlarge_seeds (n:=53) (ws:=words24570) level24570 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1302210 396 = true := check_of_cover (by decide) level1302210
#print axioms fallback
end Q1302210
namespace Q1313760
def allowed : List Nat := [11, 13, 19, 29, 37, 47, 97, 239, 257, 311]
abbrev gs := gensFor 1313760 396 1313760
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1313760 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level32 : Covers 1313760 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words32 : List (List Nat) := [[257]]
theorem level96 : Covers 1313760 gs 96 :=
  enlarge_seeds (n:=3) (ws:=words32) level32 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words96 : List (List Nat) := [[97]]
theorem level480 : Covers 1313760 gs 480 :=
  enlarge_seeds (n:=5) (ws:=words96) level96 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words480 : List (List Nat) := [[13, 37]]
theorem level3360 : Covers 1313760 gs 3360 :=
  enlarge_seeds (n:=7) (ws:=words480) level480 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3360 : List (List Nat) := [[11, 13, 47]]
theorem level57120 : Covers 1313760 gs 57120 :=
  enlarge_seeds (n:=17) (ws:=words3360) level3360 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words57120 : List (List Nat) := [[239, 239], [19, 29, 311]]
theorem level1313760 : Covers 1313760 gs 1313760 :=
  enlarge_seeds (n:=23) (ws:=words57120) level57120 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1313760 396 = true := check_of_cover (by decide) level1313760
#print axioms fallback
end Q1313760
namespace Q1312740
def allowed : List Nat := [7, 23, 29, 31, 37, 47, 53, 71, 73, 109, 251]
abbrev gs := gensFor 1312740 396 1312740
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1312740 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 1312740 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level108 : Covers 1312740 gs 108 :=
  enlarge_seeds (n:=27) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words108 : List (List Nat) := [[109], [7, 31]]
theorem level540 : Covers 1312740 gs 540 :=
  enlarge_seeds (n:=5) (ws:=words108) level108 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words540 : List (List Nat) := [[23, 47], [37, 73]]
theorem level5940 : Covers 1312740 gs 5940 :=
  enlarge_seeds (n:=11) (ws:=words540) level540 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5940 : List (List Nat) := [[109, 109], [71, 251]]
theorem level77220 : Covers 1312740 gs 77220 :=
  enlarge_seeds (n:=13) (ws:=words5940) level5940 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words77220 : List (List Nat) := [[31, 47, 53]]
theorem level1312740 : Covers 1312740 gs 1312740 :=
  enlarge_seeds (n:=17) (ws:=words77220) level77220 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1312740 396 = true := check_of_cover (by decide) level1312740
#print axioms fallback
end Q1312740
namespace Q1304160
def allowed : List Nat := [7, 17, 23, 29, 31, 59, 73, 97, 113, 127, 137, 179, 193, 263, 359]
abbrev gs := gensFor 1304160 396 1304160
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1304160 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [29]]
theorem level32 : Covers 1304160 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words32 : List (List Nat) := [[7, 23]]
theorem level96 : Covers 1304160 gs 96 :=
  enlarge_seeds (n:=3) (ws:=words32) level32 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words96 : List (List Nat) := [[97]]
theorem level480 : Covers 1304160 gs 480 :=
  enlarge_seeds (n:=5) (ws:=words96) level96 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words480 : List (List Nat) := [[31, 31], [17, 113]]
theorem level5280 : Covers 1304160 gs 5280 :=
  enlarge_seeds (n:=11) (ws:=words480) level480 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5280 : List (List Nat) := [[59, 179], [7, 31, 73]]
theorem level68640 : Covers 1304160 gs 68640 :=
  enlarge_seeds (n:=13) (ws:=words5280) level5280 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words68640 : List (List Nat) := [[7, 17, 193, 263], [127, 137, 359]]
theorem level1304160 : Covers 1304160 gs 1304160 :=
  enlarge_seeds (n:=19) (ws:=words68640) level68640 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1304160 396 = true := check_of_cover (by decide) level1304160
#print axioms fallback
end Q1304160
namespace Q1321320
def allowed : List Nat := [17, 19, 23, 29, 31, 43, 59, 73, 157, 241, 271, 389]
abbrev gs := gensFor 1321320 397 1321320
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1321320 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19], [23]]
theorem level8 : Covers 1321320 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 1321320 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 1321320 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[241]]
theorem level840 : Covers 1321320 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words840 : List (List Nat) := [[29, 29], [31, 271]]
theorem level101640 : Covers 1321320 gs 101640 :=
  enlarge_seeds (n:=121) (ws:=words840) level840 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words101640 : List (List Nat) := [[31, 59, 389], [43, 157, 271]]
theorem level1321320 : Covers 1321320 gs 1321320 :=
  enlarge_seeds (n:=13) (ws:=words101640) level101640 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1321320 397 = true := check_of_cover (by decide) level1321320
#print axioms fallback
end Q1321320
namespace Q1335180
def allowed : List Nat := [13, 19, 29, 61, 83, 97, 167]
abbrev gs := gensFor 1335180 397 1335180
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1335180 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 1335180 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 1335180 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 1335180 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 1335180 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[29, 29], [13, 97]]
theorem level4620 : Covers 1335180 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167]]
theorem level1335180 : Covers 1335180 gs 1335180 :=
  enlarge_seeds (n:=289) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1335180 397 = true := check_of_cover (by decide) level1335180
#print axioms fallback
end Q1335180
namespace Q1316700
def allowed : List Nat := [13, 17, 23, 31, 37, 53, 109, 263]
abbrev gs := gensFor 1316700 397 1316700
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1316700 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[23]]
theorem level4 : Covers 1316700 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level36 : Covers 1316700 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level900 : Covers 1316700 gs 900 :=
  enlarge_seeds (n:=25) (ws:=words36) level36 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words900 : List (List Nat) := [[17, 53]]
theorem level6300 : Covers 1316700 gs 6300 :=
  enlarge_seeds (n:=7) (ws:=words900) level900 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6300 : List (List Nat) := [[17, 17, 109]]
theorem level69300 : Covers 1316700 gs 69300 :=
  enlarge_seeds (n:=11) (ws:=words6300) level6300 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words69300 : List (List Nat) := [[17, 31, 263]]
theorem level1316700 : Covers 1316700 gs 1316700 :=
  enlarge_seeds (n:=19) (ws:=words69300) level69300 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1316700 397 = true := check_of_cover (by decide) level1316700
#print axioms fallback
end Q1316700
namespace Q1328250
def allowed : List Nat := [13, 17, 19, 29, 31, 37, 59, 71, 79, 89, 109, 113]
abbrev gs := gensFor 1328250 397 1328250
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1328250 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1328250 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1328250 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level750 : Covers 1328250 gs 750 :=
  enlarge_seeds (n:=125) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words750 : List (List Nat) := [[19, 79]]
theorem level5250 : Covers 1328250 gs 5250 :=
  enlarge_seeds (n:=7) (ws:=words750) level750 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5250 : List (List Nat) := [[59, 89], [17, 17, 109]]
theorem level57750 : Covers 1328250 gs 57750 :=
  enlarge_seeds (n:=11) (ws:=words5250) level5250 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words57750 : List (List Nat) := [[13, 17, 37, 113], [19, 29, 31, 71]]
theorem level1328250 : Covers 1328250 gs 1328250 :=
  enlarge_seeds (n:=23) (ws:=words57750) level57750 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1328250 397 = true := check_of_cover (by decide) level1328250
#print axioms fallback
end Q1328250
namespace Q1325940
def allowed : List Nat := [13, 17, 19, 23, 31, 59, 61, 73, 173, 389]
abbrev gs := gensFor 1325940 397 1325940
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1325940 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 1325940 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 1325940 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 1325940 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level2940 : Covers 1325940 gs 2940 :=
  enlarge_seeds (n:=49) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2940 : List (List Nat) := [[17, 173], [13, 23, 59]]
theorem level32340 : Covers 1325940 gs 32340 :=
  enlarge_seeds (n:=11) (ws:=words2940) level2940 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words32340 : List (List Nat) := [[31, 59, 389], [13, 17, 19, 23, 73]]
theorem level1325940 : Covers 1325940 gs 1325940 :=
  enlarge_seeds (n:=41) (ws:=words32340) level32340 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1325940 397 = true := check_of_cover (by decide) level1325940
#print axioms fallback
end Q1325940
namespace Q1318590
def allowed : List Nat := [11, 19, 37, 101, 131, 139, 181, 239, 271, 349]
abbrev gs := gensFor 1318590 397 1318590
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1318590 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1318590 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 1318590 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 1318590 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level4410 : Covers 1318590 gs 4410 :=
  enlarge_seeds (n:=49) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4410 : List (List Nat) := [[101, 131], [139, 349]]
theorem level57330 : Covers 1318590 gs 57330 :=
  enlarge_seeds (n:=13) (ws:=words4410) level4410 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words57330 : List (List Nat) := [[19, 101, 239]]
theorem level1318590 : Covers 1318590 gs 1318590 :=
  enlarge_seeds (n:=23) (ws:=words57330) level57330 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1318590 397 = true := check_of_cover (by decide) level1318590
#print axioms fallback
end Q1318590
namespace Q1328040
def allowed : List Nat := [11, 13, 19, 23, 29, 41, 47, 59, 71, 73, 311]
abbrev gs := gensFor 1328040 397 1328040
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1328040 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level8 : Covers 1328040 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level72 : Covers 1328040 gs 72 :=
  enlarge_seeds (n:=9) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level360 : Covers 1328040 gs 360 :=
  enlarge_seeds (n:=5) (ws:=words72) level72 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words360 : List (List Nat) := [[19, 19], [23, 47]]
theorem level2520 : Covers 1328040 gs 2520 :=
  enlarge_seeds (n:=7) (ws:=words360) level360 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2520 : List (List Nat) := [[71, 71], [13, 23, 59]]
theorem level42840 : Covers 1328040 gs 42840 :=
  enlarge_seeds (n:=17) (ws:=words2520) level2520 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words42840 : List (List Nat) := [[19, 29, 311]]
theorem level1328040 : Covers 1328040 gs 1328040 :=
  enlarge_seeds (n:=31) (ws:=words42840) level42840 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1328040 397 = true := check_of_cover (by decide) level1328040
#print axioms fallback
end Q1328040
namespace Q1351350
def allowed : List Nat := [17, 19, 23, 29, 37, 43, 47, 59, 67, 73, 103, 107, 109, 157, 163, 271, 367]
abbrev gs := gensFor 1351350 398 1351350
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1351350 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1351350 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17], [23]]
theorem level54 : Covers 1351350 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level1350 : Covers 1351350 gs 1350 :=
  enlarge_seeds (n:=25) (ws:=words54) level54 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1350 : List (List Nat) := [[37, 73], [43, 157]]
theorem level9450 : Covers 1351350 gs 9450 :=
  enlarge_seeds (n:=7) (ws:=words1350) level1350 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words9450 : List (List Nat) := [[103, 367], [23, 47, 271]]
theorem level103950 : Covers 1351350 gs 103950 :=
  enlarge_seeds (n:=11) (ws:=words9450) level9450 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words103950 : List (List Nat) := [[29, 67, 107], [19, 47, 59, 73]]
theorem level1351350 : Covers 1351350 gs 1351350 :=
  enlarge_seeds (n:=13) (ws:=words103950) level103950 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1351350 398 = true := check_of_cover (by decide) level1351350
#print axioms fallback
end Q1351350
namespace Q1360590
def allowed : List Nat := [13, 17, 29, 43, 59, 61, 173, 211, 239]
abbrev gs := gensFor 1360590 398 1360590
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1360590 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1360590 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1360590 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 1360590 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level210 : Covers 1360590 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 1360590 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level43890 : Covers 1360590 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words43890 : List (List Nat) := [[43, 59, 173]]
theorem level1360590 : Covers 1360590 gs 1360590 :=
  enlarge_seeds (n:=31) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1360590 398 = true := check_of_cover (by decide) level1360590
#print axioms fallback
end Q1360590
namespace Q1339800
def allowed : List Nat := [13, 17, 19, 31, 73, 263, 271, 277]
abbrev gs := gensFor 1339800 398 1339800
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1339800 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level8 : Covers 1339800 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 1339800 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level600 : Covers 1339800 gs 600 :=
  enlarge_seeds (n:=25) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words600 : List (List Nat) := [[13, 277]]
theorem level4200 : Covers 1339800 gs 4200 :=
  enlarge_seeds (n:=7) (ws:=words600) level600 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4200 : List (List Nat) := [[31, 271]]
theorem level46200 : Covers 1339800 gs 46200 :=
  enlarge_seeds (n:=11) (ws:=words4200) level4200 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words46200 : List (List Nat) := [[17, 31, 263]]
theorem level1339800 : Covers 1339800 gs 1339800 :=
  enlarge_seeds (n:=29) (ws:=words46200) level46200 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1339800 398 = true := check_of_cover (by decide) level1339800
#print axioms fallback
end Q1339800
namespace Q1346730
def allowed : List Nat := [13, 17, 31, 37, 59, 131, 173, 211, 389]
abbrev gs := gensFor 1346730 398 1346730
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1346730 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1346730 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1346730 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 1346730 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1346730 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level25410 : Covers 1346730 gs 25410 :=
  enlarge_seeds (n:=121) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words25410 : List (List Nat) := [[31, 59, 389], [37, 131, 173]]
theorem level1346730 : Covers 1346730 gs 1346730 :=
  enlarge_seeds (n:=53) (ws:=words25410) level25410 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1346730 398 = true := check_of_cover (by decide) level1346730
#print axioms fallback
end Q1346730
namespace Q1362900
def allowed : List Nat := [13, 17, 19, 31, 53, 263, 271]
abbrev gs := gensFor 1362900 398 1362900
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1362900 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 1362900 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 1362900 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level300 : Covers 1362900 gs 300 :=
  enlarge_seeds (n:=25) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words300 : List (List Nat) := [[17, 53]]
theorem level2100 : Covers 1362900 gs 2100 :=
  enlarge_seeds (n:=7) (ws:=words300) level300 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2100 : List (List Nat) := [[31, 271]]
theorem level23100 : Covers 1362900 gs 23100 :=
  enlarge_seeds (n:=11) (ws:=words2100) level2100 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words23100 : List (List Nat) := [[17, 31, 263]]
theorem level1362900 : Covers 1362900 gs 1362900 :=
  enlarge_seeds (n:=59) (ws:=words23100) level23100 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1362900 398 = true := check_of_cover (by decide) level1362900
#print axioms fallback
end Q1362900
namespace Q1349040
def allowed : List Nat := [13, 17, 19, 31, 37, 41, 43, 97, 109, 149, 151, 241, 271, 313, 353]
abbrev gs := gensFor 1349040 398 1349040
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1349040 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level16 : Covers 1349040 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 1349040 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words48 : List (List Nat) := [[97]]
theorem level240 : Covers 1349040 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words240 : List (List Nat) := [[241]]
theorem level1680 : Covers 1349040 gs 1680 :=
  enlarge_seeds (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1680 : List (List Nat) := [[41, 41], [31, 271]]
theorem level18480 : Covers 1349040 gs 18480 :=
  enlarge_seeds (n:=11) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18480 : List (List Nat) := [[37, 43, 151], [13, 109, 313], [13, 149, 353]]
theorem level1349040 : Covers 1349040 gs 1349040 :=
  enlarge_seeds (n:=73) (ws:=words18480) level18480 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1349040 398 = true := check_of_cover (by decide) level1349040
#print axioms fallback
end Q1349040
namespace Q1345890
def allowed : List Nat := [11, 19, 31, 37, 41, 43, 53, 61, 67, 71, 127, 163, 211]
abbrev gs := gensFor 1345890 398 1345890
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1345890 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1345890 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1345890 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 1345890 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1345890 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [41, 41], [31, 61]]
theorem level2730 : Covers 1345890 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem level46410 : Covers 1345890 gs 46410 :=
  enlarge_seeds (n:=17) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words46410 : List (List Nat) := [[37, 53, 71]]
theorem level1345890 : Covers 1345890 gs 1345890 :=
  enlarge_seeds (n:=29) (ws:=words46410) level46410 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1345890 398 = true := check_of_cover (by decide) level1345890
#print axioms fallback
end Q1345890
namespace Q1348620
def allowed : List Nat := [11, 17, 23, 29, 37, 41, 61, 127, 137, 191, 317, 331, 359]
abbrev gs := gensFor 1348620 398 1348620
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1348620 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 1348620 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 1348620 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 1348620 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 1348620 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[29, 29], [41, 41], [11, 191]]
theorem level70980 : Covers 1348620 gs 70980 :=
  enlarge_seeds (n:=169) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words70980 : List (List Nat) := [[23, 317, 331], [127, 137, 359]]
theorem level1348620 : Covers 1348620 gs 1348620 :=
  enlarge_seeds (n:=19) (ws:=words70980) level70980 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1348620 398 = true := check_of_cover (by decide) level1348620
#print axioms fallback
end Q1348620
namespace Q1354080
def allowed : List Nat := [11, 17, 19, 23, 53, 59, 67, 83, 97, 107, 113, 131, 241, 257, 269, 277, 317]
abbrev gs := gensFor 1354080 398 1354080
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1354080 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [23]]
theorem level32 : Covers 1354080 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words32 : List (List Nat) := [[257]]
theorem level96 : Covers 1354080 gs 96 :=
  enlarge_seeds (n:=3) (ws:=words32) level32 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words96 : List (List Nat) := [[97]]
theorem level480 : Covers 1354080 gs 480 :=
  enlarge_seeds (n:=5) (ws:=words96) level96 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words480 : List (List Nat) := [[11, 131], [17, 113]]
theorem level3360 : Covers 1354080 gs 3360 :=
  enlarge_seeds (n:=7) (ws:=words480) level480 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3360 : List (List Nat) := [[53, 317], [17, 59, 67]]
theorem level43680 : Covers 1354080 gs 43680 :=
  enlarge_seeds (n:=13) (ws:=words3360) level3360 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words43680 : List (List Nat) := [[11, 11, 19, 19], [17, 269, 277], [83, 107, 241]]
theorem level1354080 : Covers 1354080 gs 1354080 :=
  enlarge_seeds (n:=31) (ws:=words43680) level43680 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1354080 398 = true := check_of_cover (by decide) level1354080
#print axioms fallback
end Q1354080
namespace Q1343160
def allowed : List Nat := [11, 17, 19, 23, 29, 47, 71, 73, 79, 97, 101, 181, 239]
abbrev gs := gensFor 1343160 398 1343160
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1343160 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [23]]
theorem level8 : Covers 1343160 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17], [97]]
theorem level72 : Covers 1343160 gs 72 :=
  enlarge_seeds (n:=9) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level360 : Covers 1343160 gs 360 :=
  enlarge_seeds (n:=5) (ws:=words72) level72 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words360 : List (List Nat) := [[19, 19], [23, 47]]
theorem level2520 : Covers 1343160 gs 2520 :=
  enlarge_seeds (n:=7) (ws:=words360) level360 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2520 : List (List Nat) := [[71, 71], [11, 29, 79]]
theorem level32760 : Covers 1343160 gs 32760 :=
  enlarge_seeds (n:=13) (ws:=words2520) level2520 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words32760 : List (List Nat) := [[181, 181], [19, 101, 239]]
theorem level1343160 : Covers 1343160 gs 1343160 :=
  enlarge_seeds (n:=41) (ws:=words32760) level32760 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1343160 398 = true := check_of_cover (by decide) level1343160
#print axioms fallback
end Q1343160
namespace Q1356600
def allowed : List Nat := [11, 13, 31, 41, 73, 97, 271, 277]
abbrev gs := gensFor 1356600 398 1356600
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1356600 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level8 : Covers 1356600 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level24 : Covers 1356600 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level600 : Covers 1356600 gs 600 :=
  enlarge_seeds (n:=25) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words600 : List (List Nat) := [[13, 277]]
theorem level4200 : Covers 1356600 gs 4200 :=
  enlarge_seeds (n:=7) (ws:=words600) level600 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4200 : List (List Nat) := [[31, 271]]
theorem level71400 : Covers 1356600 gs 71400 :=
  enlarge_seeds (n:=17) (ws:=words4200) level4200 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words71400 : List (List Nat) := [[11, 11, 73, 97]]
theorem level1356600 : Covers 1356600 gs 1356600 :=
  enlarge_seeds (n:=19) (ws:=words71400) level71400 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1356600 398 = true := check_of_cover (by decide) level1356600
#print axioms fallback
end Q1356600
namespace Q1381380
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 61, 83, 131, 151, 167, 199, 263, 281]
abbrev gs := gensFor 1381380 399 1381380
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1381380 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 1381380 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 1381380 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 1381380 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 1381380 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[29, 29], [19, 199]]
theorem level4620 : Covers 1381380 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem level60060 : Covers 1381380 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60060 : List (List Nat) := [[37, 43, 151], [31, 131, 281]]
theorem level1381380 : Covers 1381380 gs 1381380 :=
  enlarge_seeds (n:=23) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1381380 399 = true := check_of_cover (by decide) level1381380
#print axioms fallback
end Q1381380
namespace Q1374450
def allowed : List Nat := [13, 19, 23, 29, 31, 61, 71, 79, 151, 233, 241, 347, 359, 389]
abbrev gs := gensFor 1374450 399 1374450
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1374450 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1374450 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 1374450 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level150 : Covers 1374450 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[151], [19, 79]]
theorem level7350 : Covers 1374450 gs 7350 :=
  enlarge_seeds (n:=49) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words7350 : List (List Nat) := [[61, 241], [359, 389]]
theorem level80850 : Covers 1374450 gs 80850 :=
  enlarge_seeds (n:=11) (ws:=words7350) level7350 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words80850 : List (List Nat) := [[233, 347], [19, 29, 31, 71]]
theorem level1374450 : Covers 1374450 gs 1374450 :=
  enlarge_seeds (n:=17) (ws:=words80850) level80850 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1374450 399 = true := check_of_cover (by decide) level1374450
#print axioms fallback
end Q1374450
namespace Q1367520
def allowed : List Nat := [13, 17, 19, 31, 53, 59, 67, 97, 109, 113, 257, 313, 317]
abbrev gs := gensFor 1367520 399 1367520
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1367520 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level32 : Covers 1367520 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words32 : List (List Nat) := [[257]]
theorem level96 : Covers 1367520 gs 96 :=
  enlarge_seeds (n:=3) (ws:=words32) level32 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words96 : List (List Nat) := [[97]]
theorem level480 : Covers 1367520 gs 480 :=
  enlarge_seeds (n:=5) (ws:=words96) level96 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words480 : List (List Nat) := [[31, 31], [17, 113]]
theorem level3360 : Covers 1367520 gs 3360 :=
  enlarge_seeds (n:=7) (ws:=words480) level480 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3360 : List (List Nat) := [[53, 317], [17, 59, 67]]
theorem level36960 : Covers 1367520 gs 36960 :=
  enlarge_seeds (n:=11) (ws:=words3360) level3360 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36960 : List (List Nat) := [[13, 109, 313]]
theorem level1367520 : Covers 1367520 gs 1367520 :=
  enlarge_seeds (n:=37) (ws:=words36960) level36960 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1367520 399 = true := check_of_cover (by decide) level1367520
#print axioms fallback
end Q1367520
namespace Q1376550
def allowed : List Nat := [11, 13, 17, 29, 37, 41, 53, 67, 79, 103, 109, 191, 337, 367]
abbrev gs := gensFor 1376550 399 1376550
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1376550 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1376550 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 1376550 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[37]]
theorem level450 : Covers 1376550 gs 450 :=
  enlarge_seeds (n:=25) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words450 : List (List Nat) := [[11, 41]]
theorem level3150 : Covers 1376550 gs 3150 :=
  enlarge_seeds (n:=7) (ws:=words450) level450 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3150 : List (List Nat) := [[11, 29, 79], [17, 17, 109], [103, 367]]
theorem level59850 : Covers 1376550 gs 59850 :=
  enlarge_seeds (n:=19) (ws:=words3150) level3150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words59850 : List (List Nat) := [[13, 13, 37, 67], [53, 191, 337]]
theorem level1376550 : Covers 1376550 gs 1376550 :=
  enlarge_seeds (n:=23) (ws:=words59850) level59850 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1376550 399 = true := check_of_cover (by decide) level1376550
#print axioms fallback
end Q1376550
namespace Q1385670
def allowed : List Nat := [7, 23, 29, 31, 37, 61, 79, 109, 191, 211, 317, 331]
abbrev gs := gensFor 1385670 399 1385670
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1385670 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1385670 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 1385670 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 1385670 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level330 : Covers 1385670 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words330 : List (List Nat) := [[331]]
theorem level4290 : Covers 1385670 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4290 : List (List Nat) := [[61, 211], [7, 29, 317]]
theorem level72930 : Covers 1385670 gs 72930 :=
  enlarge_seeds (n:=17) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words72930 : List (List Nat) := [[29, 79, 191], [7, 31, 37, 109]]
theorem level1385670 : Covers 1385670 gs 1385670 :=
  enlarge_seeds (n:=19) (ws:=words72930) level72930 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1385670 399 = true := check_of_cover (by decide) level1385670
#print axioms fallback
end Q1385670
namespace Q1411410
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 97, 151, 211, 239, 277]
abbrev gs := gensFor 1411410 400 1411410
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1411410 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1411410 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1411410 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 1411410 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1411410 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 1411410 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level30030 : Covers 1411410 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[37, 43, 151], [19, 97, 277]]
theorem level1411410 : Covers 1411410 gs 1411410 :=
  enlarge_seeds (n:=47) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1411410 400 = true := check_of_cover (by decide) level1411410
#print axioms fallback
end Q1411410
namespace Q1404480
def allowed : List Nat := [13, 17, 23, 31, 59, 67, 73, 79, 109, 113, 193, 211, 257, 313]
abbrev gs := gensFor 1404480 400 1404480
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1404480 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [23]]
theorem level64 : Covers 1404480 gs 64 :=
  enlarge_seeds (n:=64) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words64 : List (List Nat) := [[257]]
theorem level192 : Covers 1404480 gs 192 :=
  enlarge_seeds (n:=3) (ws:=words64) level64 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words192 : List (List Nat) := [[193]]
theorem level960 : Covers 1404480 gs 960 :=
  enlarge_seeds (n:=5) (ws:=words192) level192 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words960 : List (List Nat) := [[31, 31], [17, 113]]
theorem level6720 : Covers 1404480 gs 6720 :=
  enlarge_seeds (n:=7) (ws:=words960) level960 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6720 : List (List Nat) := [[17, 59, 67]]
theorem level73920 : Covers 1404480 gs 73920 :=
  enlarge_seeds (n:=11) (ws:=words6720) level6720 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words73920 : List (List Nat) := [[13, 109, 313], [13, 73, 79, 211]]
theorem level1404480 : Covers 1404480 gs 1404480 :=
  enlarge_seeds (n:=19) (ws:=words73920) level73920 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1404480 400 = true := check_of_cover (by decide) level1404480
#print axioms fallback
end Q1404480
namespace Q1406790
def allowed : List Nat := [13, 17, 19, 23, 37, 43, 53, 59, 101, 131, 139, 149, 181, 271, 349]
abbrev gs := gensFor 1406790 400 1406790
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1406790 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1406790 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [17]]
theorem level18 : Covers 1406790 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 1406790 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level4410 : Covers 1406790 gs 4410 :=
  enlarge_seeds (n:=49) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4410 : List (List Nat) := [[101, 131], [13, 23, 59]]
theorem level48510 : Covers 1406790 gs 48510 :=
  enlarge_seeds (n:=11) (ws:=words4410) level4410 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words48510 : List (List Nat) := [[139, 349], [43, 53, 149]]
theorem level1406790 : Covers 1406790 gs 1406790 :=
  enlarge_seeds (n:=29) (ws:=words48510) level48510 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1406790 400 = true := check_of_cover (by decide) level1406790
#print axioms fallback
end Q1406790
namespace Q1390620
def allowed : List Nat := [13, 17, 19, 23, 31, 59, 61, 173, 389]
abbrev gs := gensFor 1390620 400 1390620
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1390620 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 1390620 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 1390620 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 1390620 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level2940 : Covers 1390620 gs 2940 :=
  enlarge_seeds (n:=49) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2940 : List (List Nat) := [[17, 173], [13, 23, 59]]
theorem level32340 : Covers 1390620 gs 32340 :=
  enlarge_seeds (n:=11) (ws:=words2940) level2940 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words32340 : List (List Nat) := [[31, 59, 389]]
theorem level1390620 : Covers 1390620 gs 1390620 :=
  enlarge_seeds (n:=43) (ws:=words32340) level32340 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1390620 400 = true := check_of_cover (by decide) level1390620
#print axioms fallback
end Q1390620
namespace Q1409100
def allowed : List Nat := [13, 17, 19, 29, 31, 43, 53, 59, 67, 107, 173, 263, 271]
abbrev gs := gensFor 1409100 400 1409100
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1409100 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 1409100 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 1409100 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level300 : Covers 1409100 gs 300 :=
  enlarge_seeds (n:=25) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words300 : List (List Nat) := [[17, 53]]
theorem level2100 : Covers 1409100 gs 2100 :=
  enlarge_seeds (n:=7) (ws:=words300) level300 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2100 : List (List Nat) := [[31, 271]]
theorem level23100 : Covers 1409100 gs 23100 :=
  enlarge_seeds (n:=11) (ws:=words2100) level2100 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words23100 : List (List Nat) := [[17, 31, 263], [29, 67, 107], [43, 59, 173]]
theorem level1409100 : Covers 1409100 gs 1409100 :=
  enlarge_seeds (n:=61) (ws:=words23100) level23100 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1409100 400 = true := check_of_cover (by decide) level1409100
#print axioms fallback
end Q1409100
namespace Q1392300
def allowed : List Nat := [11, 19, 29, 37, 53, 73, 79, 373, 379]
abbrev gs := gensFor 1392300 400 1392300
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1392300 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 1392300 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level36 : Covers 1392300 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level900 : Covers 1392300 gs 900 :=
  enlarge_seeds (n:=25) (ws:=words36) level36 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words900 : List (List Nat) := [[37, 73], [19, 379]]
theorem level6300 : Covers 1392300 gs 6300 :=
  enlarge_seeds (n:=7) (ws:=words900) level900 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6300 : List (List Nat) := [[11, 29, 79]]
theorem level81900 : Covers 1392300 gs 81900 :=
  enlarge_seeds (n:=13) (ws:=words6300) level6300 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words81900 : List (List Nat) := [[29, 53, 373]]
theorem level1392300 : Covers 1392300 gs 1392300 :=
  enlarge_seeds (n:=17) (ws:=words81900) level81900 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1392300 400 = true := check_of_cover (by decide) level1392300
#print axioms fallback
end Q1392300
namespace Q1400490
def allowed : List Nat := [11, 23, 29, 53, 71, 73, 107, 127, 163, 179, 251, 257, 317, 353, 383]
abbrev gs := gensFor 1400490 400 1400490
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1400490 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1400490 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level162 : Covers 1400490 gs 162 :=
  enlarge_seeds (n:=81) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words162 : List (List Nat) := [[163]]
theorem level810 : Covers 1400490 gs 810 :=
  enlarge_seeds (n:=5) (ws:=words162) level162 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words810 : List (List Nat) := [[23, 317], [71, 251]]
theorem level5670 : Covers 1400490 gs 5670 :=
  enlarge_seeds (n:=7) (ws:=words810) level810 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5670 : List (List Nat) := [[53, 107], [257, 353]]
theorem level73710 : Covers 1400490 gs 73710 :=
  enlarge_seeds (n:=13) (ws:=words5670) level5670 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words73710 : List (List Nat) := [[29, 73, 383], [107, 127, 179]]
theorem level1400490 : Covers 1400490 gs 1400490 :=
  enlarge_seeds (n:=19) (ws:=words73710) level73710 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1400490 400 = true := check_of_cover (by decide) level1400490
#print axioms fallback
end Q1400490
namespace Q1408680
def allowed : List Nat := [11, 17, 19, 23, 29, 41, 47, 71, 73, 79, 101, 181, 239]
abbrev gs := gensFor 1408680 400 1408680
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1408680 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [23]]
theorem level8 : Covers 1408680 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17], [41]]
theorem level72 : Covers 1408680 gs 72 :=
  enlarge_seeds (n:=9) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level360 : Covers 1408680 gs 360 :=
  enlarge_seeds (n:=5) (ws:=words72) level72 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words360 : List (List Nat) := [[19, 19], [23, 47]]
theorem level2520 : Covers 1408680 gs 2520 :=
  enlarge_seeds (n:=7) (ws:=words360) level360 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2520 : List (List Nat) := [[71, 71], [11, 29, 79]]
theorem level32760 : Covers 1408680 gs 32760 :=
  enlarge_seeds (n:=13) (ws:=words2520) level2520 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words32760 : List (List Nat) := [[181, 181], [19, 101, 239]]
theorem level1408680 : Covers 1408680 gs 1408680 :=
  enlarge_seeds (n:=43) (ws:=words32760) level32760 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1408680 400 = true := check_of_cover (by decide) level1408680
#print axioms fallback
end Q1408680
namespace Q1395870
def allowed : List Nat := [11, 13, 31, 41, 191, 211]
abbrev gs := gensFor 1395870 400 1395870
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1395870 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1395870 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1395870 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 1395870 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1395870 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level60690 : Covers 1395870 gs 60690 :=
  enlarge_seeds (n:=289) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60690 : List (List Nat) := [[31, 41, 191]]
theorem level1395870 : Covers 1395870 gs 1395870 :=
  enlarge_seeds (n:=23) (ws:=words60690) level60690 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1395870 400 = true := check_of_cover (by decide) level1395870
#print axioms fallback
end Q1395870
namespace Q1413720
def allowed : List Nat := [13, 19, 23, 41, 43, 47, 53, 71, 83, 103, 157, 211, 269, 271, 349, 367]
abbrev gs := gensFor 1413720 401 1413720
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1413720 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level8 : Covers 1413720 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level216 : Covers 1413720 gs 216 :=
  enlarge_seeds (n:=27) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words216 : List (List Nat) := [[53, 53], [13, 349]]
theorem level1080 : Covers 1413720 gs 1080 :=
  enlarge_seeds (n:=5) (ws:=words216) level216 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1080 : List (List Nat) := [[23, 47]]
theorem level7560 : Covers 1413720 gs 7560 :=
  enlarge_seeds (n:=7) (ws:=words1080) level1080 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words7560 : List (List Nat) := [[103, 367], [19, 71, 269]]
theorem level83160 : Covers 1413720 gs 83160 :=
  enlarge_seeds (n:=11) (ws:=words7560) level7560 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words83160 : List (List Nat) := [[13, 13, 83, 83], [43, 157, 271], [13, 43, 211, 349]]
theorem level1413720 : Covers 1413720 gs 1413720 :=
  enlarge_seeds (n:=17) (ws:=words83160) level83160 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1413720 401 = true := check_of_cover (by decide) level1413720
#print axioms fallback
end Q1413720
namespace Q1434510
def allowed : List Nat := [13, 17, 29, 47, 53, 71, 73, 107, 163, 251, 293, 383]
abbrev gs := gensFor 1434510 401 1434510
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1434510 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1434510 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [17]]
theorem level162 : Covers 1434510 gs 162 :=
  enlarge_seeds (n:=81) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words162 : List (List Nat) := [[163]]
theorem level810 : Covers 1434510 gs 810 :=
  enlarge_seeds (n:=5) (ws:=words162) level162 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words810 : List (List Nat) := [[47, 293], [71, 251]]
theorem level5670 : Covers 1434510 gs 5670 :=
  enlarge_seeds (n:=7) (ws:=words810) level810 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5670 : List (List Nat) := [[53, 107]]
theorem level62370 : Covers 1434510 gs 62370 :=
  enlarge_seeds (n:=11) (ws:=words5670) level5670 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words62370 : List (List Nat) := [[29, 73, 383]]
theorem level1434510 : Covers 1434510 gs 1434510 :=
  enlarge_seeds (n:=23) (ws:=words62370) level62370 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1434510 401 = true := check_of_cover (by decide) level1434510
#print axioms fallback
end Q1434510
namespace Q1432200
def allowed : List Nat := [13, 17, 19, 23, 37, 41, 53, 59, 67, 73, 113, 211, 251, 277, 317, 379]
abbrev gs := gensFor 1432200 401 1432200
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1432200 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level8 : Covers 1432200 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 1432200 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level600 : Covers 1432200 gs 600 :=
  enlarge_seeds (n:=25) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words600 : List (List Nat) := [[13, 277]]
theorem level4200 : Covers 1432200 gs 4200 :=
  enlarge_seeds (n:=7) (ws:=words600) level600 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4200 : List (List Nat) := [[53, 317], [17, 59, 67]]
theorem level46200 : Covers 1432200 gs 46200 :=
  enlarge_seeds (n:=11) (ws:=words4200) level4200 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words46200 : List (List Nat) := [[23, 53, 379], [13, 17, 37, 113], [41, 211, 251]]
theorem level1432200 : Covers 1432200 gs 1432200 :=
  enlarge_seeds (n:=31) (ws:=words46200) level46200 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1432200 401 = true := check_of_cover (by decide) level1432200
#print axioms fallback
end Q1432200
namespace Q1420650
def allowed : List Nat := [13, 17, 19, 23, 29, 31, 37, 53, 71, 109, 137, 263]
abbrev gs := gensFor 1420650 401 1420650
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1420650 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1420650 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [17]]
theorem level18 : Covers 1420650 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level450 : Covers 1420650 gs 450 :=
  enlarge_seeds (n:=25) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words450 : List (List Nat) := [[17, 53]]
theorem level3150 : Covers 1420650 gs 3150 :=
  enlarge_seeds (n:=7) (ws:=words450) level450 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3150 : List (List Nat) := [[23, 137], [17, 17, 109]]
theorem level34650 : Covers 1420650 gs 34650 :=
  enlarge_seeds (n:=11) (ws:=words3150) level3150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words34650 : List (List Nat) := [[17, 31, 263], [19, 29, 31, 71]]
theorem level1420650 : Covers 1420650 gs 1420650 :=
  enlarge_seeds (n:=41) (ws:=words34650) level34650 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1420650 401 = true := check_of_cover (by decide) level1420650
#print axioms fallback
end Q1420650
namespace Q1425060
def allowed : List Nat := [11, 17, 19, 23, 41, 47, 89, 109, 157, 199, 313]
abbrev gs := gensFor 1425060 401 1425060
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1425060 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 1425060 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17], [41]]
theorem level108 : Covers 1425060 gs 108 :=
  enlarge_seeds (n:=27) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words108 : List (List Nat) := [[109], [17, 89]]
theorem level540 : Covers 1425060 gs 540 :=
  enlarge_seeds (n:=5) (ws:=words108) level108 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words540 : List (List Nat) := [[23, 47]]
theorem level3780 : Covers 1425060 gs 3780 :=
  enlarge_seeds (n:=7) (ws:=words540) level540 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3780 : List (List Nat) := [[19, 199]]
theorem level49140 : Covers 1425060 gs 49140 :=
  enlarge_seeds (n:=13) (ws:=words3780) level3780 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words49140 : List (List Nat) := [[157, 313]]
theorem level1425060 : Covers 1425060 gs 1425060 :=
  enlarge_seeds (n:=29) (ws:=words49140) level49140 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1425060 401 = true := check_of_cover (by decide) level1425060
#print axioms fallback
end Q1425060
namespace Q1414140
def allowed : List Nat := [11, 17, 23, 29, 53, 61, 73, 173, 241, 373]
abbrev gs := gensFor 1414140 401 1414140
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1414140 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 1414140 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 1414140 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[73]]
theorem level60 : Covers 1414140 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level2940 : Covers 1414140 gs 2940 :=
  enlarge_seeds (n:=49) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2940 : List (List Nat) := [[17, 173], [61, 241]]
theorem level38220 : Covers 1414140 gs 38220 :=
  enlarge_seeds (n:=13) (ws:=words2940) level2940 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words38220 : List (List Nat) := [[17, 17, 23, 23], [29, 53, 373]]
theorem level1414140 : Covers 1414140 gs 1414140 :=
  enlarge_seeds (n:=37) (ws:=words38220) level38220 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1414140 401 = true := check_of_cover (by decide) level1414140
#print axioms fallback
end Q1414140
namespace Q1424430
def allowed : List Nat := [11, 13, 37, 43, 73, 79, 101, 131, 181, 271, 317, 401]
abbrev gs := gensFor 1424430 401 1424430
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1424430 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1424430 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 1424430 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[37]]
theorem level90 : Covers 1424430 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level4410 : Covers 1424430 gs 4410 :=
  enlarge_seeds (n:=49) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4410 : List (List Nat) := [[11, 401], [101, 131]]
theorem level74970 : Covers 1424430 gs 74970 :=
  enlarge_seeds (n:=17) (ws:=words4410) level4410 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words74970 : List (List Nat) := [[13, 73, 79], [11, 43, 317]]
theorem level1424430 : Covers 1424430 gs 1424430 :=
  enlarge_seeds (n:=19) (ws:=words74970) level74970 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1424430 401 = true := check_of_cover (by decide) level1424430
#print axioms fallback
end Q1424430
namespace Q1441440
def allowed : List Nat := [17, 19, 23, 37, 43, 59, 67, 71, 73, 97, 109, 149, 167, 191, 257, 269, 347, 353, 379]
abbrev gs := gensFor 1441440 402 1441440
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1441440 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[17], [19], [23]]
theorem level32 : Covers 1441440 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words32 : List (List Nat) := [[97], [257]]
theorem level288 : Covers 1441440 gs 288 :=
  enlarge_seeds (n:=9) (ws:=words32) level32 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words288 : List (List Nat) := [[17, 17], [37, 109]]
theorem level1440 : Covers 1441440 gs 1440 :=
  enlarge_seeds (n:=5) (ws:=words288) level288 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1440 : List (List Nat) := [[43, 67], [19, 379]]
theorem level10080 : Covers 1441440 gs 10080 :=
  enlarge_seeds (n:=7) (ws:=words1440) level1440 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words10080 : List (List Nat) := [[257, 353], [19, 71, 269]]
theorem level110880 : Covers 1441440 gs 110880 :=
  enlarge_seeds (n:=11) (ws:=words10080) level10080 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words110880 : List (List Nat) := [[73, 167, 191], [17, 23, 59, 149], [17, 43, 73, 347]]
theorem level1441440 : Covers 1441440 gs 1441440 :=
  enlarge_seeds (n:=13) (ws:=words110880) level110880 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1441440 402 = true := check_of_cover (by decide) level1441440
#print axioms fallback
end Q1441440
namespace Q1452990
def allowed : List Nat := [13, 19, 23, 29, 31, 97, 173, 211, 227, 239, 277]
abbrev gs := gensFor 1452990 402 1452990
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1452990 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1452990 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 1452990 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 1452990 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1452990 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 1452990 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level39270 : Covers 1452990 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words39270 : List (List Nat) := [[173, 227], [19, 97, 277]]
theorem level1452990 : Covers 1452990 gs 1452990 :=
  enlarge_seeds (n:=37) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1452990 402 = true := check_of_cover (by decide) level1452990
#print axioms fallback
end Q1452990
namespace Q1448370
def allowed : List Nat := [13, 17, 37, 97, 131, 139, 173, 181, 241, 271]
abbrev gs := gensFor 1448370 402 1448370
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1448370 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1448370 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [17]]
theorem level18 : Covers 1448370 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[37]]
theorem level90 : Covers 1448370 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 1448370 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level76230 : Covers 1448370 gs 76230 :=
  enlarge_seeds (n:=121) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words76230 : List (List Nat) := [[37, 131, 173], [17, 17, 139, 241]]
theorem level1448370 : Covers 1448370 gs 1448370 :=
  enlarge_seeds (n:=19) (ws:=words76230) level76230 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1448370 402 = true := check_of_cover (by decide) level1448370
#print axioms fallback
end Q1448370
namespace Q1438710
def allowed : List Nat := [11, 19, 37, 41, 43, 53, 61, 67, 71, 97, 127, 163, 191, 211, 277]
abbrev gs := gensFor 1438710 402 1438710
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1438710 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1438710 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1438710 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 1438710 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level210 : Covers 1438710 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [41, 41], [11, 191]]
theorem level2730 : Covers 1438710 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem level46410 : Covers 1438710 gs 46410 :=
  enlarge_seeds (n:=17) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words46410 : List (List Nat) := [[37, 53, 71], [19, 97, 277]]
theorem level1438710 : Covers 1438710 gs 1438710 :=
  enlarge_seeds (n:=31) (ws:=words46410) level46410 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1438710 402 = true := check_of_cover (by decide) level1438710
#print axioms fallback
end Q1438710
namespace Q1452360
def allowed : List Nat := [11, 17, 23, 41, 73, 137, 241, 283, 313]
abbrev gs := gensFor 1452360 402 1452360
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1452360 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [23]]
theorem level8 : Covers 1452360 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 1452360 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 1452360 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[11, 11], [241]]
theorem level5880 : Covers 1452360 gs 5880 :=
  enlarge_seeds (n:=49) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5880 : List (List Nat) := [[11, 17, 283]]
theorem level76440 : Covers 1452360 gs 76440 :=
  enlarge_seeds (n:=13) (ws:=words5880) level5880 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words76440 : List (List Nat) := [[17, 17, 23, 23], [41, 137, 313]]
theorem level1452360 : Covers 1452360 gs 1452360 :=
  enlarge_seeds (n:=19) (ws:=words76440) level76440 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1452360 402 = true := check_of_cover (by decide) level1452360
#print axioms fallback
end Q1452360
namespace Q1444170
def allowed : List Nat := [11, 19, 31, 37, 41, 43, 61, 127, 211]
abbrev gs := gensFor 1444170 402 1444170
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1444170 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1444170 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1444170 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 1444170 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1444170 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [41, 41], [31, 61]]
theorem level2730 : Covers 1444170 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127]]
theorem level1444170 : Covers 1444170 gs 1444170 :=
  enlarge_seeds (n:=529) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1444170 402 = true := check_of_cover (by decide) level1444170
#print axioms fallback
end Q1444170
namespace Q1455090
def allowed : List Nat := [11, 19, 29, 31, 37, 43, 61, 163, 211]
abbrev gs := gensFor 1455090 402 1455090
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1455090 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1455090 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1455090 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 1455090 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1455090 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [31, 61]]
theorem level35490 : Covers 1455090 gs 35490 :=
  enlarge_seeds (n:=169) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words35490 : List (List Nat) := [[29, 29, 211], [11, 29, 43, 163]]
theorem level1455090 : Covers 1455090 gs 1455090 :=
  enlarge_seeds (n:=41) (ws:=words35490) level35490 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1455090 402 = true := check_of_cover (by decide) level1455090
#print axioms fallback
end Q1455090
namespace Q1458600
def allowed : List Nat := [7, 19, 23, 41, 43, 67, 73, 239, 307, 337, 359, 379]
abbrev gs := gensFor 1458600 402 1458600
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1458600 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [19]]
theorem level8 : Covers 1458600 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level24 : Covers 1458600 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[7, 7], [73]]
theorem level600 : Covers 1458600 gs 600 :=
  enlarge_seeds (n:=25) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words600 : List (List Nat) := [[7, 7, 7, 7], [19, 379]]
theorem level6600 : Covers 1458600 gs 6600 :=
  enlarge_seeds (n:=11) (ws:=words600) level600 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6600 : List (List Nat) := [[7, 23, 41], [43, 307]]
theorem level85800 : Covers 1458600 gs 85800 :=
  enlarge_seeds (n:=13) (ws:=words6600) level6600 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words85800 : List (List Nat) := [[239, 359], [19, 67, 337]]
theorem level1458600 : Covers 1458600 gs 1458600 :=
  enlarge_seeds (n:=17) (ws:=words85800) level85800 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1458600 402 = true := check_of_cover (by decide) level1458600
#print axioms fallback
end Q1458600
namespace Q1471470
def allowed : List Nat := [17, 19, 31, 37, 41, 43, 53, 61, 149, 251]
abbrev gs := gensFor 1471470 403 1471470
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1471470 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1471470 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1471470 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 1471470 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level10290 : Covers 1471470 gs 10290 :=
  enlarge_seeds (n:=343) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words10290 : List (List Nat) := [[41, 251]]
theorem level113190 : Covers 1471470 gs 113190 :=
  enlarge_seeds (n:=11) (ws:=words10290) level10290 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words113190 : List (List Nat) := [[43, 53, 149]]
theorem level1471470 : Covers 1471470 gs 1471470 :=
  enlarge_seeds (n:=13) (ws:=words113190) level113190 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1471470 403 = true := check_of_cover (by decide) level1471470
#print axioms fallback
end Q1471470
namespace Q1487640
def allowed : List Nat := [13, 17, 19, 31, 59, 67, 73, 83, 97, 241, 389]
abbrev gs := gensFor 1487640 403 1487640
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1487640 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level8 : Covers 1487640 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 1487640 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 1487640 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[241]]
theorem level5880 : Covers 1487640 gs 5880 :=
  enlarge_seeds (n:=49) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5880 : List (List Nat) := [[19, 67, 97]]
theorem level64680 : Covers 1487640 gs 64680 :=
  enlarge_seeds (n:=11) (ws:=words5880) level5880 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words64680 : List (List Nat) := [[31, 59, 389], [13, 13, 83, 83]]
theorem level1487640 : Covers 1487640 gs 1487640 :=
  enlarge_seeds (n:=23) (ws:=words64680) level64680 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1487640 403 = true := check_of_cover (by decide) level1487640
#print axioms fallback
end Q1487640
namespace Q1473780
def allowed : List Nat := [13, 17, 19, 31, 43, 59, 61, 97, 157, 271, 389]
abbrev gs := gensFor 1473780 403 1473780
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1473780 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 1473780 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 1473780 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 1473780 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 1473780 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[13, 97]]
theorem level50820 : Covers 1473780 gs 50820 :=
  enlarge_seeds (n:=121) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words50820 : List (List Nat) := [[31, 59, 389], [43, 157, 271]]
theorem level1473780 : Covers 1473780 gs 1473780 :=
  enlarge_seeds (n:=29) (ws:=words50820) level50820 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1473780 403 = true := check_of_cover (by decide) level1473780
#print axioms fallback
end Q1473780
namespace Q1469160
def allowed : List Nat := [13, 17, 19, 23, 31, 41, 43, 47, 59, 71, 73, 157, 263, 271]
abbrev gs := gensFor 1469160 403 1469160
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1469160 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level8 : Covers 1469160 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17], [41]]
theorem level72 : Covers 1469160 gs 72 :=
  enlarge_seeds (n:=9) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level360 : Covers 1469160 gs 360 :=
  enlarge_seeds (n:=5) (ws:=words72) level72 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words360 : List (List Nat) := [[19, 19], [23, 47]]
theorem level2520 : Covers 1469160 gs 2520 :=
  enlarge_seeds (n:=7) (ws:=words360) level360 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2520 : List (List Nat) := [[71, 71], [13, 23, 59]]
theorem level27720 : Covers 1469160 gs 27720 :=
  enlarge_seeds (n:=11) (ws:=words2520) level2520 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words27720 : List (List Nat) := [[17, 31, 263], [43, 157, 271]]
theorem level1469160 : Covers 1469160 gs 1469160 :=
  enlarge_seeds (n:=53) (ws:=words27720) level27720 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1469160 403 = true := check_of_cover (by decide) level1469160
#print axioms fallback
end Q1469160
namespace Q1485120
def allowed : List Nat := [11, 19, 23, 31, 37, 43, 47, 71, 79, 83, 167, 193, 211, 233, 257, 269, 337]
abbrev gs := gensFor 1485120 403 1485120
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1485120 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [23]]
theorem level64 : Covers 1485120 gs 64 :=
  enlarge_seeds (n:=64) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words64 : List (List Nat) := [[257]]
theorem level192 : Covers 1485120 gs 192 :=
  enlarge_seeds (n:=3) (ws:=words64) level64 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words192 : List (List Nat) := [[193]]
theorem level960 : Covers 1485120 gs 960 :=
  enlarge_seeds (n:=5) (ws:=words192) level192 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words960 : List (List Nat) := [[31, 31], [23, 167]]
theorem level6720 : Covers 1485120 gs 6720 :=
  enlarge_seeds (n:=7) (ws:=words960) level960 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6720 : List (List Nat) := [[19, 71, 269], [23, 79, 233], [11, 19, 43, 83]]
theorem level87360 : Covers 1485120 gs 87360 :=
  enlarge_seeds (n:=13) (ws:=words6720) level6720 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words87360 : List (List Nat) := [[43, 211, 337], [37, 37, 47, 167]]
theorem level1485120 : Covers 1485120 gs 1485120 :=
  enlarge_seeds (n:=17) (ws:=words87360) level87360 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1485120 403 = true := check_of_cover (by decide) level1485120
#print axioms fallback
end Q1485120
namespace Q1477980
def allowed : List Nat := [11, 13, 19, 29, 37, 41, 73, 109, 149, 167, 179, 199, 359]
abbrev gs := gensFor 1477980 403 1477980
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1477980 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 1477980 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[13], [29]]
theorem level108 : Covers 1477980 gs 108 :=
  enlarge_seeds (n:=27) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words108 : List (List Nat) := [[109], [11, 167]]
theorem level540 : Covers 1477980 gs 540 :=
  enlarge_seeds (n:=5) (ws:=words108) level108 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words540 : List (List Nat) := [[37, 73], [29, 149]]
theorem level3780 : Covers 1477980 gs 3780 :=
  enlarge_seeds (n:=7) (ws:=words540) level540 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3780 : List (List Nat) := [[19, 199]]
theorem level64260 : Covers 1477980 gs 64260 :=
  enlarge_seeds (n:=17) (ws:=words3780) level3780 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words64260 : List (List Nat) := [[179, 359], [29, 29, 41, 41]]
theorem level1477980 : Covers 1477980 gs 1477980 :=
  enlarge_seeds (n:=23) (ws:=words64260) level64260 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1477980 403 = true := check_of_cover (by decide) level1477980
#print axioms fallback
end Q1477980
namespace Q1468320
def allowed : List Nat := [11, 13, 37, 47, 97, 193, 229, 257]
abbrev gs := gensFor 1468320 403 1468320
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1468320 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level32 : Covers 1468320 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words32 : List (List Nat) := [[257]]
theorem level96 : Covers 1468320 gs 96 :=
  enlarge_seeds (n:=3) (ws:=words32) level32 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words96 : List (List Nat) := [[97]]
theorem level480 : Covers 1468320 gs 480 :=
  enlarge_seeds (n:=5) (ws:=words96) level96 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words480 : List (List Nat) := [[13, 37]]
theorem level3360 : Covers 1468320 gs 3360 :=
  enlarge_seeds (n:=7) (ws:=words480) level480 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3360 : List (List Nat) := [[11, 13, 47]]
theorem level63840 : Covers 1468320 gs 63840 :=
  enlarge_seeds (n:=19) (ws:=words3360) level3360 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words63840 : List (List Nat) := [[13, 193, 229]]
theorem level1468320 : Covers 1468320 gs 1468320 :=
  enlarge_seeds (n:=23) (ws:=words63840) level63840 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1468320 403 = true := check_of_cover (by decide) level1468320
#print axioms fallback
end Q1468320
namespace Q1501500
def allowed : List Nat := [17, 19, 23, 37, 53, 79, 109, 379]
abbrev gs := gensFor 1501500 404 1501500
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1501500 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 1501500 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 1501500 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level1500 : Covers 1501500 gs 1500 :=
  enlarge_seeds (n:=125) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1500 : List (List Nat) := [[19, 79]]
theorem level10500 : Covers 1501500 gs 10500 :=
  enlarge_seeds (n:=7) (ws:=words1500) level1500 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words10500 : List (List Nat) := [[17, 17, 109]]
theorem level115500 : Covers 1501500 gs 115500 :=
  enlarge_seeds (n:=11) (ws:=words10500) level10500 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words115500 : List (List Nat) := [[23, 53, 379]]
theorem level1501500 : Covers 1501500 gs 1501500 :=
  enlarge_seeds (n:=13) (ws:=words115500) level115500 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1501500 404 = true := check_of_cover (by decide) level1501500
#print axioms fallback
end Q1501500
namespace Q1492260
def allowed : List Nat := [13, 23, 29, 41, 61, 83, 97, 167, 179, 229, 251]
abbrev gs := gensFor 1492260 404 1492260
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1492260 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[23]]
theorem level4 : Covers 1492260 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 1492260 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 1492260 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 1492260 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[29, 29], [13, 97]]
theorem level4620 : Covers 1492260 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167]]
theorem level78540 : Covers 1492260 gs 78540 :=
  enlarge_seeds (n:=17) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words78540 : List (List Nat) := [[29, 29, 41, 41], [179, 229, 251]]
theorem level1492260 : Covers 1492260 gs 1492260 :=
  enlarge_seeds (n:=19) (ws:=words78540) level78540 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1492260 404 = true := check_of_cover (by decide) level1492260
#print axioms fallback
end Q1492260
namespace Q1503810
def allowed : List Nat := [13, 17, 19, 23, 37, 43, 53, 59, 101, 131, 139, 149, 181, 271, 349]
abbrev gs := gensFor 1503810 404 1503810
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1503810 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1503810 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [17]]
theorem level18 : Covers 1503810 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 1503810 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level4410 : Covers 1503810 gs 4410 :=
  enlarge_seeds (n:=49) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4410 : List (List Nat) := [[101, 131], [13, 23, 59]]
theorem level48510 : Covers 1503810 gs 48510 :=
  enlarge_seeds (n:=11) (ws:=words4410) level4410 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words48510 : List (List Nat) := [[139, 349], [43, 53, 149]]
theorem level1503810 : Covers 1503810 gs 1503810 :=
  enlarge_seeds (n:=31) (ws:=words48510) level48510 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1503810 404 = true := check_of_cover (by decide) level1503810
#print axioms fallback
end Q1503810
namespace Q1489950
def allowed : List Nat := [13, 17, 19, 23, 31, 37, 53, 109, 137, 263]
abbrev gs := gensFor 1489950 404 1489950
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1489950 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1489950 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [17]]
theorem level18 : Covers 1489950 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level450 : Covers 1489950 gs 450 :=
  enlarge_seeds (n:=25) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words450 : List (List Nat) := [[17, 53]]
theorem level3150 : Covers 1489950 gs 3150 :=
  enlarge_seeds (n:=7) (ws:=words450) level450 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3150 : List (List Nat) := [[23, 137], [17, 17, 109]]
theorem level34650 : Covers 1489950 gs 34650 :=
  enlarge_seeds (n:=11) (ws:=words3150) level3150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words34650 : List (List Nat) := [[17, 31, 263]]
theorem level1489950 : Covers 1489950 gs 1489950 :=
  enlarge_seeds (n:=43) (ws:=words34650) level34650 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1489950 404 = true := check_of_cover (by decide) level1489950
#print axioms fallback
end Q1489950
namespace Q1504230
def allowed : List Nat := [11, 31, 37, 41, 43, 47, 61, 67, 127, 131, 157, 163, 211, 239, 281, 293, 311]
abbrev gs := gensFor 1504230 404 1504230
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1504230 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1504230 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1504230 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[37]]
theorem level30 : Covers 1504230 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1504230 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [41, 41], [31, 61]]
theorem level2730 : Covers 1504230 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem level51870 : Covers 1504230 gs 51870 :=
  enlarge_seeds (n:=19) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words51870 : List (List Nat) := [[31, 131, 281], [47, 157, 239], [37, 293, 311]]
theorem level1504230 : Covers 1504230 gs 1504230 :=
  enlarge_seeds (n:=29) (ws:=words51870) level51870 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1504230 404 = true := check_of_cover (by decide) level1504230
#print axioms fallback
end Q1504230
namespace Q1506960
def allowed : List Nat := [11, 17, 19, 29, 37, 43, 67, 71, 79, 97, 101, 109, 131, 239]
abbrev gs := gensFor 1506960 404 1506960
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1506960 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [29]]
theorem level16 : Covers 1506960 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[17], [97]]
theorem level144 : Covers 1506960 gs 144 :=
  enlarge_seeds (n:=9) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words144 : List (List Nat) := [[17, 17], [37, 109]]
theorem level720 : Covers 1506960 gs 720 :=
  enlarge_seeds (n:=5) (ws:=words144) level144 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words720 : List (List Nat) := [[11, 131], [43, 67]]
theorem level5040 : Covers 1506960 gs 5040 :=
  enlarge_seeds (n:=7) (ws:=words720) level720 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5040 : List (List Nat) := [[71, 71], [11, 29, 79]]
theorem level65520 : Covers 1506960 gs 65520 :=
  enlarge_seeds (n:=13) (ws:=words5040) level5040 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words65520 : List (List Nat) := [[19, 101, 239]]
theorem level1506960 : Covers 1506960 gs 1506960 :=
  enlarge_seeds (n:=23) (ws:=words65520) level65520 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1506960 404 = true := check_of_cover (by decide) level1506960
#print axioms fallback
end Q1506960
namespace Q1531530
def allowed : List Nat := [19, 23, 29, 31, 37, 61, 73, 107, 127, 137, 179, 181, 239, 271, 383]
abbrev gs := gensFor 1531530 405 1531530
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1531530 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1531530 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level18 : Covers 1531530 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 1531530 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 1531530 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[31, 61], [23, 137]]
theorem level6930 : Covers 1531530 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[29, 239]]
theorem level90090 : Covers 1531530 gs 90090 :=
  enlarge_seeds (n:=13) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90090 : List (List Nat) := [[29, 73, 383], [107, 127, 179]]
theorem level1531530 : Covers 1531530 gs 1531530 :=
  enlarge_seeds (n:=17) (ws:=words90090) level90090 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1531530 405 = true := check_of_cover (by decide) level1531530
#print axioms fallback
end Q1531530
namespace Q1536150
def allowed : List Nat := [13, 17, 53, 61, 79, 151, 191, 233, 241, 347, 359, 389]
abbrev gs := gensFor 1536150 405 1536150
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1536150 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1536150 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1536150 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level150 : Covers 1536150 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[151], [17, 53]]
theorem level7350 : Covers 1536150 gs 7350 :=
  enlarge_seeds (n:=49) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words7350 : List (List Nat) := [[61, 241], [359, 389]]
theorem level80850 : Covers 1536150 gs 80850 :=
  enlarge_seeds (n:=11) (ws:=words7350) level7350 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words80850 : List (List Nat) := [[233, 347], [79, 191, 359]]
theorem level1536150 : Covers 1536150 gs 1536150 :=
  enlarge_seeds (n:=19) (ws:=words80850) level80850 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1536150 405 = true := check_of_cover (by decide) level1536150
#print axioms fallback
end Q1536150
namespace Q1540770
def allowed : List Nat := [13, 17, 31, 61, 67, 83, 167, 211]
abbrev gs := gensFor 1540770 405 1540770
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1540770 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1540770 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1540770 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 1540770 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1540770 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 1540770 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[83, 167]]
theorem level53130 : Covers 1540770 gs 53130 :=
  enlarge_seeds (n:=23) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words53130 : List (List Nat) := [[13, 61, 67]]
theorem level1540770 : Covers 1540770 gs 1540770 :=
  enlarge_seeds (n:=29) (ws:=words53130) level53130 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1540770 405 = true := check_of_cover (by decide) level1540770
#print axioms fallback
end Q1540770
namespace Q1538460
def allowed : List Nat := [13, 17, 19, 23, 29, 47, 67, 89, 107, 109, 199]
abbrev gs := gensFor 1538460 405 1538460
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1538460 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 1538460 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level108 : Covers 1538460 gs 108 :=
  enlarge_seeds (n:=27) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words108 : List (List Nat) := [[109], [17, 89]]
theorem level540 : Covers 1538460 gs 540 :=
  enlarge_seeds (n:=5) (ws:=words108) level108 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words540 : List (List Nat) := [[23, 47]]
theorem level3780 : Covers 1538460 gs 3780 :=
  enlarge_seeds (n:=7) (ws:=words540) level540 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3780 : List (List Nat) := [[19, 199]]
theorem level41580 : Covers 1538460 gs 41580 :=
  enlarge_seeds (n:=11) (ws:=words3780) level3780 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words41580 : List (List Nat) := [[29, 67, 107]]
theorem level1538460 : Covers 1538460 gs 1538460 :=
  enlarge_seeds (n:=37) (ws:=words41580) level41580 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1538460 405 = true := check_of_cover (by decide) level1538460
#print axioms fallback
end Q1538460
namespace Q1515360
def allowed : List Nat := [13, 17, 19, 37, 53, 59, 67, 97, 109, 257, 313, 317]
abbrev gs := gensFor 1515360 405 1515360
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1515360 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level32 : Covers 1515360 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words32 : List (List Nat) := [[257]]
theorem level96 : Covers 1515360 gs 96 :=
  enlarge_seeds (n:=3) (ws:=words32) level32 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words96 : List (List Nat) := [[97]]
theorem level480 : Covers 1515360 gs 480 :=
  enlarge_seeds (n:=5) (ws:=words96) level96 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words480 : List (List Nat) := [[13, 37]]
theorem level3360 : Covers 1515360 gs 3360 :=
  enlarge_seeds (n:=7) (ws:=words480) level480 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3360 : List (List Nat) := [[53, 317], [17, 59, 67]]
theorem level36960 : Covers 1515360 gs 36960 :=
  enlarge_seeds (n:=11) (ws:=words3360) level3360 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36960 : List (List Nat) := [[13, 109, 313]]
theorem level1515360 : Covers 1515360 gs 1515360 :=
  enlarge_seeds (n:=41) (ws:=words36960) level36960 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1515360 405 = true := check_of_cover (by decide) level1515360
#print axioms fallback
end Q1515360
namespace Q1519980
def allowed : List Nat := [13, 17, 19, 23, 31, 59, 61, 157, 173, 281, 389]
abbrev gs := gensFor 1519980 405 1519980
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1519980 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 1519980 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 1519980 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 1519980 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level2940 : Covers 1519980 gs 2940 :=
  enlarge_seeds (n:=49) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2940 : List (List Nat) := [[17, 173], [13, 23, 59]]
theorem level32340 : Covers 1519980 gs 32340 :=
  enlarge_seeds (n:=11) (ws:=words2940) level2940 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words32340 : List (List Nat) := [[31, 59, 389], [157, 173, 281]]
theorem level1519980 : Covers 1519980 gs 1519980 :=
  enlarge_seeds (n:=47) (ws:=words32340) level32340 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1519980 405 = true := check_of_cover (by decide) level1519980
#print axioms fallback
end Q1519980
namespace Q1523340
def allowed : List Nat := [11, 17, 19, 23, 29, 47, 89, 109, 157, 199, 313, 353, 367]
abbrev gs := gensFor 1523340 405 1523340
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1523340 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 1523340 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17], [29]]
theorem level108 : Covers 1523340 gs 108 :=
  enlarge_seeds (n:=27) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words108 : List (List Nat) := [[109], [17, 89]]
theorem level540 : Covers 1523340 gs 540 :=
  enlarge_seeds (n:=5) (ws:=words108) level108 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words540 : List (List Nat) := [[23, 47]]
theorem level3780 : Covers 1523340 gs 3780 :=
  enlarge_seeds (n:=7) (ws:=words540) level540 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3780 : List (List Nat) := [[19, 199]]
theorem level49140 : Covers 1523340 gs 49140 :=
  enlarge_seeds (n:=13) (ws:=words3780) level3780 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words49140 : List (List Nat) := [[157, 313], [11, 353, 367]]
theorem level1523340 : Covers 1523340 gs 1523340 :=
  enlarge_seeds (n:=31) (ws:=words49140) level49140 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1523340 405 = true := check_of_cover (by decide) level1523340
#print axioms fallback
end Q1523340
namespace Q1561560
def allowed : List Nat := [17, 19, 23, 29, 31, 53, 73, 241, 263, 271, 379]
abbrev gs := gensFor 1561560 406 1561560
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1561560 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19], [23]]
theorem level8 : Covers 1561560 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 1561560 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 1561560 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[241]]
theorem level840 : Covers 1561560 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words840 : List (List Nat) := [[29, 29], [31, 271]]
theorem level9240 : Covers 1561560 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words9240 : List (List Nat) := [[17, 31, 263], [23, 53, 379]]
theorem level1561560 : Covers 1561560 gs 1561560 :=
  enlarge_seeds (n:=169) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1561560 406 = true := check_of_cover (by decide) level1561560
#print axioms fallback
end Q1561560
namespace Q1556100
def allowed : List Nat := [11, 17, 29, 37, 53, 79, 97, 149, 373]
abbrev gs := gensFor 1556100 406 1556100
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1556100 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 1556100 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17], [29]]
theorem level36 : Covers 1556100 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level900 : Covers 1556100 gs 900 :=
  enlarge_seeds (n:=25) (ws:=words36) level36 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words900 : List (List Nat) := [[17, 53]]
theorem level6300 : Covers 1556100 gs 6300 :=
  enlarge_seeds (n:=7) (ws:=words900) level900 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6300 : List (List Nat) := [[11, 29, 79]]
theorem level81900 : Covers 1556100 gs 81900 :=
  enlarge_seeds (n:=13) (ws:=words6300) level6300 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words81900 : List (List Nat) := [[17, 97, 149], [29, 53, 373]]
theorem level1556100 : Covers 1556100 gs 1556100 :=
  enlarge_seeds (n:=19) (ws:=words81900) level81900 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1556100 406 = true := check_of_cover (by decide) level1556100
#print axioms fallback
end Q1556100
namespace Q1560090
def allowed : List Nat := [11, 13, 31, 37, 47, 71, 109, 149, 157, 179, 193, 211, 239, 359]
abbrev gs := gensFor 1560090 406 1560090
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1560090 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1560090 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1560090 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 1560090 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1560090 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level3570 : Covers 1560090 gs 3570 :=
  enlarge_seeds (n:=17) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3570 : List (List Nat) := [[37, 193], [179, 359]]
theorem level67830 : Covers 1560090 gs 67830 :=
  enlarge_seeds (n:=19) (ws:=words3570) level3570 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words67830 : List (List Nat) := [[71, 109, 149], [47, 157, 239]]
theorem level1560090 : Covers 1560090 gs 1560090 :=
  enlarge_seeds (n:=23) (ws:=words67830) level67830 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1560090 406 = true := check_of_cover (by decide) level1560090
#print axioms fallback
end Q1560090
namespace Q1591590
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 151, 211, 239]
abbrev gs := gensFor 1591590 407 1591590
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1591590 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1591590 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1591590 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 1591590 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1591590 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 1591590 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level30030 : Covers 1591590 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[37, 43, 151]]
theorem level1591590 : Covers 1591590 gs 1591590 :=
  enlarge_seeds (n:=53) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1591590 407 = true := check_of_cover (by decide) level1591590
#print axioms fallback
end Q1591590
namespace Q1570800
def allowed : List Nat := [13, 19, 23, 31, 53, 79, 97, 107, 113, 271, 277, 317, 379]
abbrev gs := gensFor 1570800 407 1570800
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1570800 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level16 : Covers 1570800 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[113]]
theorem level48 : Covers 1570800 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words48 : List (List Nat) := [[97]]
theorem level1200 : Covers 1570800 gs 1200 :=
  enlarge_seeds (n:=25) (ws:=words48) level48 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1200 : List (List Nat) := [[13, 277]]
theorem level8400 : Covers 1570800 gs 8400 :=
  enlarge_seeds (n:=7) (ws:=words1200) level1200 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8400 : List (List Nat) := [[31, 271]]
theorem level92400 : Covers 1570800 gs 92400 :=
  enlarge_seeds (n:=11) (ws:=words8400) level8400 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words92400 : List (List Nat) := [[23, 53, 379], [79, 107, 317]]
theorem level1570800 : Covers 1570800 gs 1570800 :=
  enlarge_seeds (n:=17) (ws:=words92400) level92400 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1570800 407 = true := check_of_cover (by decide) level1570800
#print axioms fallback
end Q1570800
namespace Q1580040
def allowed : List Nat := [13, 17, 23, 31, 41, 43, 47, 73, 83, 89, 103, 167, 191, 367, 397]
abbrev gs := gensFor 1580040 407 1580040
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1580040 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [23]]
theorem level8 : Covers 1580040 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17], [41]]
theorem level216 : Covers 1580040 gs 216 :=
  enlarge_seeds (n:=27) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words216 : List (List Nat) := [[17, 89]]
theorem level1080 : Covers 1580040 gs 1080 :=
  enlarge_seeds (n:=5) (ws:=words216) level216 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1080 : List (List Nat) := [[23, 47]]
theorem level7560 : Covers 1580040 gs 7560 :=
  enlarge_seeds (n:=7) (ws:=words1080) level1080 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words7560 : List (List Nat) := [[103, 367], [31, 43, 397]]
theorem level83160 : Covers 1580040 gs 83160 :=
  enlarge_seeds (n:=11) (ws:=words7560) level7560 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words83160 : List (List Nat) := [[13, 13, 83, 83], [73, 167, 191]]
theorem level1580040 : Covers 1580040 gs 1580040 :=
  enlarge_seeds (n:=19) (ws:=words83160) level83160 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1580040 407 = true := check_of_cover (by decide) level1580040
#print axioms fallback
end Q1580040
namespace Q1593900
def allowed : List Nat := [13, 17, 19, 31, 37, 53, 83, 109, 263, 383]
abbrev gs := gensFor 1593900 407 1593900
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1593900 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 1593900 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level36 : Covers 1593900 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level900 : Covers 1593900 gs 900 :=
  enlarge_seeds (n:=25) (ws:=words36) level36 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words900 : List (List Nat) := [[17, 53]]
theorem level6300 : Covers 1593900 gs 6300 :=
  enlarge_seeds (n:=7) (ws:=words900) level900 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6300 : List (List Nat) := [[17, 17, 109]]
theorem level69300 : Covers 1593900 gs 69300 :=
  enlarge_seeds (n:=11) (ws:=words6300) level6300 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words69300 : List (List Nat) := [[17, 31, 263], [83, 109, 383]]
theorem level1593900 : Covers 1593900 gs 1593900 :=
  enlarge_seeds (n:=23) (ws:=words69300) level69300 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1593900 407 = true := check_of_cover (by decide) level1593900
#print axioms fallback
end Q1593900
namespace Q1575420
def allowed : List Nat := [13, 17, 19, 29, 43, 59, 61, 97, 157, 227, 271, 277]
abbrev gs := gensFor 1575420 407 1575420
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1575420 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 1575420 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 1575420 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 1575420 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 1575420 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[29, 29], [13, 97]]
theorem level50820 : Covers 1575420 gs 50820 :=
  enlarge_seeds (n:=121) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words50820 : List (List Nat) := [[43, 157, 271], [59, 227, 277]]
theorem level1575420 : Covers 1575420 gs 1575420 :=
  enlarge_seeds (n:=31) (ws:=words50820) level50820 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1575420 407 = true := check_of_cover (by decide) level1575420
#print axioms fallback
end Q1575420
namespace Q1589280
def allowed : List Nat := [13, 17, 19, 37, 53, 59, 67, 97, 109, 257, 313, 317]
abbrev gs := gensFor 1589280 407 1589280
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1589280 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level32 : Covers 1589280 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words32 : List (List Nat) := [[257]]
theorem level96 : Covers 1589280 gs 96 :=
  enlarge_seeds (n:=3) (ws:=words32) level32 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words96 : List (List Nat) := [[97]]
theorem level480 : Covers 1589280 gs 480 :=
  enlarge_seeds (n:=5) (ws:=words96) level96 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words480 : List (List Nat) := [[13, 37]]
theorem level3360 : Covers 1589280 gs 3360 :=
  enlarge_seeds (n:=7) (ws:=words480) level480 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3360 : List (List Nat) := [[53, 317], [17, 59, 67]]
theorem level36960 : Covers 1589280 gs 36960 :=
  enlarge_seeds (n:=11) (ws:=words3360) level3360 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36960 : List (List Nat) := [[13, 109, 313]]
theorem level1589280 : Covers 1589280 gs 1589280 :=
  enlarge_seeds (n:=43) (ws:=words36960) level36960 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1589280 407 = true := check_of_cover (by decide) level1589280
#print axioms fallback
end Q1589280
namespace Q1577940
def allowed : List Nat := [11, 29, 37, 41, 43, 61, 67, 127, 163, 191]
abbrev gs := gensFor 1577940 407 1577940
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1577940 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 1577940 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 1577940 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 1577940 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 1577940 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[29, 29], [41, 41], [11, 191]]
theorem level5460 : Covers 1577940 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5460 : List (List Nat) := [[43, 127], [67, 163]]
theorem level1577940 : Covers 1577940 gs 1577940 :=
  enlarge_seeds (n:=289) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1577940 407 = true := check_of_cover (by decide) level1577940
#print axioms fallback
end Q1577940
namespace Q1569750
def allowed : List Nat := [11, 17, 19, 29, 37, 59, 79, 89, 109, 157, 179, 389]
abbrev gs := gensFor 1569750 407 1569750
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1569750 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1569750 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1569750 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level750 : Covers 1569750 gs 750 :=
  enlarge_seeds (n:=125) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words750 : List (List Nat) := [[19, 79]]
theorem level5250 : Covers 1569750 gs 5250 :=
  enlarge_seeds (n:=7) (ws:=words750) level750 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5250 : List (List Nat) := [[59, 89], [17, 17, 109]]
theorem level68250 : Covers 1569750 gs 68250 :=
  enlarge_seeds (n:=13) (ws:=words5250) level5250 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words68250 : List (List Nat) := [[17, 157, 179], [11, 11, 29, 389]]
theorem level1569750 : Covers 1569750 gs 1569750 :=
  enlarge_seeds (n:=23) (ws:=words68250) level68250 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1569750 407 = true := check_of_cover (by decide) level1569750
#print axioms fallback
end Q1569750
namespace Q1583400
def allowed : List Nat := [11, 17, 19, 23, 31, 37, 53, 73, 79, 113, 131, 263, 271, 317, 353, 379, 383]
abbrev gs := gensFor 1583400 407 1583400
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1583400 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [23]]
theorem level8 : Covers 1583400 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 1583400 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level600 : Covers 1583400 gs 600 :=
  enlarge_seeds (n:=25) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words600 : List (List Nat) := [[17, 353], [19, 379]]
theorem level4200 : Covers 1583400 gs 4200 :=
  enlarge_seeds (n:=7) (ws:=words600) level600 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4200 : List (List Nat) := [[31, 271], [53, 317]]
theorem level54600 : Covers 1583400 gs 54600 :=
  enlarge_seeds (n:=13) (ws:=words4200) level4200 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words54600 : List (List Nat) := [[37, 131, 383], [79, 113, 263]]
theorem level1583400 : Covers 1583400 gs 1583400 :=
  enlarge_seeds (n:=29) (ws:=words54600) level54600 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1583400 407 = true := check_of_cover (by decide) level1583400
#print axioms fallback
end Q1583400
namespace Q1621620
def allowed : List Nat := [17, 19, 29, 31, 53, 71, 83, 109, 173, 229, 233, 251, 257, 307, 353]
abbrev gs := gensFor 1621620 408 1621620
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1621620 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 1621620 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17], [29]]
theorem level324 : Covers 1621620 gs 324 :=
  enlarge_seeds (n:=81) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words324 : List (List Nat) := [[19, 307]]
theorem level1620 : Covers 1621620 gs 1620 :=
  enlarge_seeds (n:=5) (ws:=words324) level324 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1620 : List (List Nat) := [[71, 251], [17, 31, 83]]
theorem level11340 : Covers 1621620 gs 11340 :=
  enlarge_seeds (n:=7) (ws:=words1620) level1620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words11340 : List (List Nat) := [[257, 353], [53, 53, 109]]
theorem level124740 : Covers 1621620 gs 124740 :=
  enlarge_seeds (n:=11) (ws:=words11340) level11340 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words124740 : List (List Nat) := [[173, 229, 233]]
theorem level1621620 : Covers 1621620 gs 1621620 :=
  enlarge_seeds (n:=13) (ws:=words124740) level124740 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1621620 408 = true := check_of_cover (by decide) level1621620
#print axioms fallback
end Q1621620
namespace Q1610070
def allowed : List Nat := [13, 23, 29, 31, 173, 211, 227, 239]
abbrev gs := gensFor 1610070 408 1610070
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1610070 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1610070 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 1610070 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 1610070 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1610070 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 1610070 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level39270 : Covers 1610070 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words39270 : List (List Nat) := [[173, 227]]
theorem level1610070 : Covers 1610070 gs 1610070 :=
  enlarge_seeds (n:=41) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1610070 408 = true := check_of_cover (by decide) level1610070
#print axioms fallback
end Q1610070
namespace Q1623930
def allowed : List Nat := [13, 17, 29, 31, 43, 59, 131, 173, 211, 239, 281]
abbrev gs := gensFor 1623930 408 1623930
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1623930 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1623930 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1623930 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 1623930 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1623930 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 1623930 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level43890 : Covers 1623930 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words43890 : List (List Nat) := [[43, 59, 173], [31, 131, 281]]
theorem level1623930 : Covers 1623930 gs 1623930 :=
  enlarge_seeds (n:=37) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1623930 408 = true := check_of_cover (by decide) level1623930
#print axioms fallback
end Q1623930
namespace Q1607760
def allowed : List Nat := [13, 17, 19, 37, 43, 67, 71, 97, 109, 131, 157, 271, 277, 313]
abbrev gs := gensFor 1607760 408 1607760
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1607760 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level16 : Covers 1607760 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[17], [97]]
theorem level144 : Covers 1607760 gs 144 :=
  enlarge_seeds (n:=9) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words144 : List (List Nat) := [[17, 17], [37, 109]]
theorem level720 : Covers 1607760 gs 720 :=
  enlarge_seeds (n:=5) (ws:=words144) level144 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words720 : List (List Nat) := [[43, 67], [13, 277]]
theorem level5040 : Covers 1607760 gs 5040 :=
  enlarge_seeds (n:=7) (ws:=words720) level720 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5040 : List (List Nat) := [[71, 71], [17, 43, 131]]
theorem level55440 : Covers 1607760 gs 55440 :=
  enlarge_seeds (n:=11) (ws:=words5040) level5040 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words55440 : List (List Nat) := [[13, 109, 313], [43, 157, 271]]
theorem level1607760 : Covers 1607760 gs 1607760 :=
  enlarge_seeds (n:=29) (ws:=words55440) level55440 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1607760 408 = true := check_of_cover (by decide) level1607760
#print axioms fallback
end Q1607760
namespace Q1624350
def allowed : List Nat := [11, 19, 37, 41, 47, 61, 107, 151, 241]
abbrev gs := gensFor 1624350 408 1624350
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1624350 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1624350 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1624350 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level150 : Covers 1624350 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[151], [11, 41]]
theorem level7350 : Covers 1624350 gs 7350 :=
  enlarge_seeds (n:=49) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words7350 : List (List Nat) := [[61, 241]]
theorem level95550 : Covers 1624350 gs 95550 :=
  enlarge_seeds (n:=13) (ws:=words7350) level7350 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words95550 : List (List Nat) := [[19, 47, 107]]
theorem level1624350 : Covers 1624350 gs 1624350 :=
  enlarge_seeds (n:=17) (ws:=words95550) level95550 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1624350 408 = true := check_of_cover (by decide) level1624350
#print axioms fallback
end Q1624350
namespace Q1607970
def allowed : List Nat := [11, 29, 37, 41, 43, 47, 61, 67, 127, 157, 163, 191, 211, 239, 349]
abbrev gs := gensFor 1607970 408 1607970
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1607970 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1607970 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1607970 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[37]]
theorem level30 : Covers 1607970 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level210 : Covers 1607970 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [41, 41], [11, 191]]
theorem level2730 : Covers 1607970 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem level51870 : Covers 1607970 gs 51870 :=
  enlarge_seeds (n:=19) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words51870 : List (List Nat) := [[29, 41, 349], [47, 157, 239]]
theorem level1607970 : Covers 1607970 gs 1607970 :=
  enlarge_seeds (n:=31) (ws:=words51870) level51870 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1607970 408 = true := check_of_cover (by decide) level1607970
#print axioms fallback
end Q1607970
namespace Q1651650
def allowed : List Nat := [17, 19, 23, 31, 37, 41, 53, 137, 151, 271, 307]
abbrev gs := gensFor 1651650 409 1651650
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1651650 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1651650 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1651650 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level150 : Covers 1651650 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[151], [17, 53]]
theorem level1050 : Covers 1651650 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1050 : List (List Nat) := [[23, 137], [31, 271]]
theorem level127050 : Covers 1651650 gs 127050 :=
  enlarge_seeds (n:=121) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words127050 : List (List Nat) := [[17, 19, 41, 307]]
theorem level1651650 : Covers 1651650 gs 1651650 :=
  enlarge_seeds (n:=13) (ws:=words127050) level127050 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1651650 409 = true := check_of_cover (by decide) level1651650
#print axioms fallback
end Q1651650
namespace Q1649340
def allowed : List Nat := [13, 19, 23, 29, 37, 59, 73, 83, 167, 181, 191, 293, 379]
abbrev gs := gensFor 1649340 409 1649340
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1649340 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 1649340 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[13], [29]]
theorem level36 : Covers 1649340 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 1649340 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180 : List (List Nat) := [[181], [19, 19]]
theorem level8820 : Covers 1649340 gs 8820 :=
  enlarge_seeds (n:=49) (ws:=words180) level180 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8820 : List (List Nat) := [[13, 23, 59]]
theorem level97020 : Covers 1649340 gs 97020 :=
  enlarge_seeds (n:=11) (ws:=words8820) level8820 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words97020 : List (List Nat) := [[13, 13, 83, 83], [73, 167, 191], [83, 293, 379]]
theorem level1649340 : Covers 1649340 gs 1649340 :=
  enlarge_seeds (n:=17) (ws:=words97020) level97020 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1649340 409 = true := check_of_cover (by decide) level1649340
#print axioms fallback
end Q1649340
namespace Q1647030
def allowed : List Nat := [13, 17, 29, 61, 67, 83, 137, 167, 211, 239, 271]
abbrev gs := gensFor 1647030 409 1647030
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1647030 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1647030 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1647030 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 1647030 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level210 : Covers 1647030 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 1647030 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem level53130 : Covers 1647030 gs 53130 :=
  enlarge_seeds (n:=23) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words53130 : List (List Nat) := [[13, 61, 67], [83, 137, 271]]
theorem level1647030 : Covers 1647030 gs 1647030 :=
  enlarge_seeds (n:=31) (ws:=words53130) level53130 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1647030 409 = true := check_of_cover (by decide) level1647030
#print axioms fallback
end Q1647030
namespace Q1632540
def allowed : List Nat := [11, 17, 19, 29, 31, 37, 41, 61, 127, 137, 191, 359]
abbrev gs := gensFor 1632540 409 1632540
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1632540 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 1632540 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 1632540 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 1632540 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 1632540 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[29, 29], [41, 41], [11, 191]]
theorem level70980 : Covers 1632540 gs 70980 :=
  enlarge_seeds (n:=169) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words70980 : List (List Nat) := [[127, 137, 359], [17, 19, 31, 37, 41]]
theorem level1632540 : Covers 1632540 gs 1632540 :=
  enlarge_seeds (n:=23) (ws:=words70980) level70980 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1632540 409 = true := check_of_cover (by decide) level1632540
#print axioms fallback
end Q1632540
namespace Q1627920
def allowed : List Nat := [11, 13, 29, 31, 37, 43, 67, 71, 73, 79, 97, 109, 113, 131]
abbrev gs := gensFor 1627920 409 1627920
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1627920 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level16 : Covers 1627920 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[97], [113]]
theorem level144 : Covers 1627920 gs 144 :=
  enlarge_seeds (n:=9) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words144 : List (List Nat) := [[31, 79], [37, 109]]
theorem level720 : Covers 1627920 gs 720 :=
  enlarge_seeds (n:=5) (ws:=words144) level144 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words720 : List (List Nat) := [[11, 131], [43, 67]]
theorem level5040 : Covers 1627920 gs 5040 :=
  enlarge_seeds (n:=7) (ws:=words720) level720 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5040 : List (List Nat) := [[71, 71], [11, 29, 79]]
theorem level85680 : Covers 1627920 gs 85680 :=
  enlarge_seeds (n:=17) (ws:=words5040) level5040 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words85680 : List (List Nat) := [[11, 11, 73, 97]]
theorem level1627920 : Covers 1627920 gs 1627920 :=
  enlarge_seeds (n:=19) (ws:=words85680) level85680 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1627920 409 = true := check_of_cover (by decide) level1627920
#print axioms fallback
end Q1627920
namespace Q1681680
def allowed : List Nat := [17, 19, 23, 37, 59, 73, 97, 157, 167, 173, 191, 241, 281]
abbrev gs := gensFor 1681680 410 1681680
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1681680 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19], [23]]
theorem level16 : Covers 1681680 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 1681680 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words48 : List (List Nat) := [[97]]
theorem level240 : Covers 1681680 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words240 : List (List Nat) := [[241]]
theorem level11760 : Covers 1681680 gs 11760 :=
  enlarge_seeds (n:=49) (ws:=words240) level240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words11760 : List (List Nat) := [[17, 17, 23, 23], [37, 59, 167]]
theorem level129360 : Covers 1681680 gs 129360 :=
  enlarge_seeds (n:=11) (ws:=words11760) level11760 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words129360 : List (List Nat) := [[73, 167, 191], [157, 173, 281]]
theorem level1681680 : Covers 1681680 gs 1681680 :=
  enlarge_seeds (n:=13) (ws:=words129360) level129360 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1681680 410 = true := check_of_cover (by decide) level1681680
#print axioms fallback
end Q1681680
namespace Q1667820
def allowed : List Nat := [13, 17, 23, 29, 61, 83, 97, 167]
abbrev gs := gensFor 1667820 410 1667820
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1667820 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[23]]
theorem level4 : Covers 1667820 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 1667820 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 1667820 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 1667820 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[29, 29], [13, 97]]
theorem level4620 : Covers 1667820 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167]]
theorem level1667820 : Covers 1667820 gs 1667820 :=
  enlarge_seeds (n:=361) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1667820 410 = true := check_of_cover (by decide) level1667820
#print axioms fallback
end Q1667820
namespace Q1674750
def allowed : List Nat := [13, 17, 19, 23, 53, 59, 79, 89, 109, 379]
abbrev gs := gensFor 1674750 410 1674750
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1674750 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1674750 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1674750 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level750 : Covers 1674750 gs 750 :=
  enlarge_seeds (n:=125) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words750 : List (List Nat) := [[19, 79]]
theorem level5250 : Covers 1674750 gs 5250 :=
  enlarge_seeds (n:=7) (ws:=words750) level750 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5250 : List (List Nat) := [[59, 89], [17, 17, 109]]
theorem level57750 : Covers 1674750 gs 57750 :=
  enlarge_seeds (n:=11) (ws:=words5250) level5250 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words57750 : List (List Nat) := [[23, 53, 379]]
theorem level1674750 : Covers 1674750 gs 1674750 :=
  enlarge_seeds (n:=29) (ws:=words57750) level57750 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1674750 410 = true := check_of_cover (by decide) level1674750
#print axioms fallback
end Q1674750
namespace Q1670760
def allowed : List Nat := [11, 19, 23, 37, 41, 47, 59, 103, 137, 173, 199, 307, 367, 397]
abbrev gs := gensFor 1670760 410 1670760
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1670760 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [23]]
theorem level8 : Covers 1670760 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level216 : Covers 1670760 gs 216 :=
  enlarge_seeds (n:=27) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words216 : List (List Nat) := [[11, 59], [41, 137]]
theorem level1080 : Covers 1670760 gs 1080 :=
  enlarge_seeds (n:=5) (ws:=words216) level216 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1080 : List (List Nat) := [[23, 47]]
theorem level7560 : Covers 1670760 gs 7560 :=
  enlarge_seeds (n:=7) (ws:=words1080) level1080 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words7560 : List (List Nat) := [[103, 367], [19, 23, 173]]
theorem level98280 : Covers 1670760 gs 98280 :=
  enlarge_seeds (n:=13) (ws:=words7560) level7560 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words98280 : List (List Nat) := [[37, 199, 307], [11, 37, 59, 397]]
theorem level1670760 : Covers 1670760 gs 1670760 :=
  enlarge_seeds (n:=17) (ws:=words98280) level98280 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1670760 410 = true := check_of_cover (by decide) level1670760
#print axioms fallback
end Q1670760
namespace Q1659840
def allowed : List Nat := [11, 17, 23, 31, 43, 47, 59, 67, 79, 109, 113, 139, 193, 211, 257, 271, 337]
abbrev gs := gensFor 1659840 410 1659840
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1659840 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [23]]
theorem level64 : Covers 1659840 gs 64 :=
  enlarge_seeds (n:=64) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words64 : List (List Nat) := [[257]]
theorem level192 : Covers 1659840 gs 192 :=
  enlarge_seeds (n:=3) (ws:=words64) level64 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words192 : List (List Nat) := [[193]]
theorem level960 : Covers 1659840 gs 960 :=
  enlarge_seeds (n:=5) (ws:=words192) level192 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words960 : List (List Nat) := [[31, 31], [17, 113]]
theorem level6720 : Covers 1659840 gs 6720 :=
  enlarge_seeds (n:=7) (ws:=words960) level960 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6720 : List (List Nat) := [[17, 59, 67], [47, 79, 257]]
theorem level87360 : Covers 1659840 gs 87360 :=
  enlarge_seeds (n:=13) (ws:=words6720) level6720 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words87360 : List (List Nat) := [[43, 211, 337], [109, 139, 271]]
theorem level1659840 : Covers 1659840 gs 1659840 :=
  enlarge_seeds (n:=19) (ws:=words87360) level87360 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1659840 410 = true := check_of_cover (by decide) level1659840
#print axioms fallback
end Q1659840
namespace Q1662570
def allowed : List Nat := [11, 19, 37, 79, 101, 139, 181, 239, 271, 313, 349, 401]
abbrev gs := gensFor 1662570 410 1662570
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1662570 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1662570 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 1662570 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 1662570 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level4410 : Covers 1662570 gs 4410 :=
  enlarge_seeds (n:=49) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4410 : List (List Nat) := [[11, 401], [139, 349]]
theorem level57330 : Covers 1662570 gs 57330 :=
  enlarge_seeds (n:=13) (ws:=words4410) level4410 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words57330 : List (List Nat) := [[19, 101, 239], [79, 313, 313]]
theorem level1662570 : Covers 1662570 gs 1662570 :=
  enlarge_seeds (n:=29) (ws:=words57330) level57330 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1662570 410 = true := check_of_cover (by decide) level1662570
#print axioms fallback
end Q1662570
namespace Q1677390
def allowed : List Nat := [7, 29, 31, 37, 61, 79, 109, 191, 211, 317, 331]
abbrev gs := gensFor 1677390 410 1677390
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1677390 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1677390 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[29]]
theorem level6 : Covers 1677390 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 1677390 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level330 : Covers 1677390 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words330 : List (List Nat) := [[331]]
theorem level4290 : Covers 1677390 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4290 : List (List Nat) := [[61, 211], [7, 29, 317]]
theorem level72930 : Covers 1677390 gs 72930 :=
  enlarge_seeds (n:=17) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words72930 : List (List Nat) := [[29, 79, 191], [7, 31, 37, 109]]
theorem level1677390 : Covers 1677390 gs 1677390 :=
  enlarge_seeds (n:=23) (ws:=words72930) level72930 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1677390 410 = true := check_of_cover (by decide) level1677390
#print axioms fallback
end Q1677390
namespace Q1711710
def allowed : List Nat := [17, 23, 29, 31, 37, 61, 73, 107, 127, 137, 179, 181, 239, 271, 383]
abbrev gs := gensFor 1711710 411 1711710
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1711710 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1711710 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17], [23]]
theorem level18 : Covers 1711710 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[37]]
theorem level90 : Covers 1711710 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 1711710 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[31, 61], [23, 137]]
theorem level6930 : Covers 1711710 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[29, 239]]
theorem level90090 : Covers 1711710 gs 90090 :=
  enlarge_seeds (n:=13) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90090 : List (List Nat) := [[29, 73, 383], [107, 127, 179]]
theorem level1711710 : Covers 1711710 gs 1711710 :=
  enlarge_seeds (n:=19) (ws:=words90090) level90090 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1711710 411 = true := check_of_cover (by decide) level1711710
#print axioms fallback
end Q1711710
namespace Q1688610
def allowed : List Nat := [13, 23, 29, 31, 173, 211, 227, 239]
abbrev gs := gensFor 1688610 411 1688610
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1688610 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1688610 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 1688610 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 1688610 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1688610 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 1688610 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level39270 : Covers 1688610 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words39270 : List (List Nat) := [[173, 227]]
theorem level1688610 : Covers 1688610 gs 1688610 :=
  enlarge_seeds (n:=43) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1688610 411 = true := check_of_cover (by decide) level1688610
#print axioms fallback
end Q1688610
namespace Q1700160
def allowed : List Nat := [13, 17, 19, 31, 59, 67, 89, 97, 109, 113, 137, 193, 257, 313]
abbrev gs := gensFor 1700160 411 1700160
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1700160 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level64 : Covers 1700160 gs 64 :=
  enlarge_seeds (n:=64) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words64 : List (List Nat) := [[257]]
theorem level192 : Covers 1700160 gs 192 :=
  enlarge_seeds (n:=3) (ws:=words64) level64 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words192 : List (List Nat) := [[193]]
theorem level960 : Covers 1700160 gs 960 :=
  enlarge_seeds (n:=5) (ws:=words192) level192 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words960 : List (List Nat) := [[31, 31], [17, 113]]
theorem level6720 : Covers 1700160 gs 6720 :=
  enlarge_seeds (n:=7) (ws:=words960) level960 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6720 : List (List Nat) := [[17, 59, 67]]
theorem level73920 : Covers 1700160 gs 73920 :=
  enlarge_seeds (n:=11) (ws:=words6720) level6720 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words73920 : List (List Nat) := [[13, 109, 313], [89, 97, 137]]
theorem level1700160 : Covers 1700160 gs 1700160 :=
  enlarge_seeds (n:=23) (ws:=words73920) level73920 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1700160 411 = true := check_of_cover (by decide) level1700160
#print axioms fallback
end Q1700160
namespace Q1709400
def allowed : List Nat := [13, 17, 19, 23, 31, 53, 73, 263, 271, 277, 379]
abbrev gs := gensFor 1709400 411 1709400
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1709400 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level8 : Covers 1709400 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 1709400 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level600 : Covers 1709400 gs 600 :=
  enlarge_seeds (n:=25) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words600 : List (List Nat) := [[13, 277]]
theorem level4200 : Covers 1709400 gs 4200 :=
  enlarge_seeds (n:=7) (ws:=words600) level600 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4200 : List (List Nat) := [[31, 271]]
theorem level46200 : Covers 1709400 gs 46200 :=
  enlarge_seeds (n:=11) (ws:=words4200) level4200 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words46200 : List (List Nat) := [[17, 31, 263], [23, 53, 379]]
theorem level1709400 : Covers 1709400 gs 1709400 :=
  enlarge_seeds (n:=37) (ws:=words46200) level46200 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1709400 411 = true := check_of_cover (by decide) level1709400
#print axioms fallback
end Q1709400
namespace Q1695330
def allowed : List Nat := [11, 29, 47, 53, 71, 73, 107, 163, 251, 257, 293, 353, 383]
abbrev gs := gensFor 1695330 411 1695330
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1695330 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1695330 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level162 : Covers 1695330 gs 162 :=
  enlarge_seeds (n:=81) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words162 : List (List Nat) := [[163]]
theorem level810 : Covers 1695330 gs 810 :=
  enlarge_seeds (n:=5) (ws:=words162) level162 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words810 : List (List Nat) := [[47, 293], [71, 251]]
theorem level5670 : Covers 1695330 gs 5670 :=
  enlarge_seeds (n:=7) (ws:=words810) level810 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5670 : List (List Nat) := [[53, 107], [257, 353]]
theorem level73710 : Covers 1695330 gs 73710 :=
  enlarge_seeds (n:=13) (ws:=words5670) level5670 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words73710 : List (List Nat) := [[29, 73, 383]]
theorem level1695330 : Covers 1695330 gs 1695330 :=
  enlarge_seeds (n:=23) (ws:=words73710) level73710 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1695330 411 = true := check_of_cover (by decide) level1695330
#print axioms fallback
end Q1695330
namespace Q1695750
def allowed : List Nat := [11, 13, 31, 43, 59, 89, 101, 157, 241, 257]
abbrev gs := gensFor 1695750 411 1695750
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1695750 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1695750 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1695750 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level750 : Covers 1695750 gs 750 :=
  enlarge_seeds (n:=125) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words750 : List (List Nat) := [[11, 11, 31], [43, 157]]
theorem level5250 : Covers 1695750 gs 5250 :=
  enlarge_seeds (n:=7) (ws:=words750) level750 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5250 : List (List Nat) := [[59, 89], [11, 13, 257]]
theorem level89250 : Covers 1695750 gs 89250 :=
  enlarge_seeds (n:=17) (ws:=words5250) level5250 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words89250 : List (List Nat) := [[11, 101, 241]]
theorem level1695750 : Covers 1695750 gs 1695750 :=
  enlarge_seeds (n:=19) (ws:=words89250) level89250 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1695750 411 = true := check_of_cover (by decide) level1695750
#print axioms fallback
end Q1695750
namespace Q1741740
def allowed : List Nat := [17, 19, 23, 31, 37, 41, 43, 61, 83, 151, 167, 199, 263, 409]
abbrev gs := gensFor 1741740 412 1741740
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1741740 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 1741740 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 1741740 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 1741740 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 1741740 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[41, 41], [19, 199]]
theorem level4620 : Covers 1741740 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem level60060 : Covers 1741740 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60060 : List (List Nat) := [[37, 43, 151], [23, 83, 409]]
theorem level1741740 : Covers 1741740 gs 1741740 :=
  enlarge_seeds (n:=29) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1741740 412 = true := check_of_cover (by decide) level1741740
#print axioms fallback
end Q1741740
namespace Q1727880
def allowed : List Nat := [13, 19, 29, 31, 41, 59, 73, 241, 271, 389]
abbrev gs := gensFor 1727880 412 1727880
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1727880 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level8 : Covers 1727880 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level24 : Covers 1727880 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 1727880 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[241]]
theorem level840 : Covers 1727880 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words840 : List (List Nat) := [[29, 29], [31, 271]]
theorem level101640 : Covers 1727880 gs 101640 :=
  enlarge_seeds (n:=121) (ws:=words840) level840 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words101640 : List (List Nat) := [[31, 59, 389]]
theorem level1727880 : Covers 1727880 gs 1727880 :=
  enlarge_seeds (n:=17) (ws:=words101640) level101640 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1727880 412 = true := check_of_cover (by decide) level1727880
#print axioms fallback
end Q1727880
namespace Q1718640
def allowed : List Nat := [13, 17, 19, 37, 43, 67, 71, 83, 97, 109, 113, 131, 277, 283, 313]
abbrev gs := gensFor 1718640 412 1718640
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1718640 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level16 : Covers 1718640 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[17], [97]]
theorem level144 : Covers 1718640 gs 144 :=
  enlarge_seeds (n:=9) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words144 : List (List Nat) := [[17, 17], [37, 109]]
theorem level720 : Covers 1718640 gs 720 :=
  enlarge_seeds (n:=5) (ws:=words144) level144 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words720 : List (List Nat) := [[43, 67], [13, 277]]
theorem level5040 : Covers 1718640 gs 5040 :=
  enlarge_seeds (n:=7) (ws:=words720) level720 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5040 : List (List Nat) := [[71, 71], [17, 43, 131]]
theorem level55440 : Covers 1718640 gs 55440 :=
  enlarge_seeds (n:=11) (ws:=words5040) level5040 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words55440 : List (List Nat) := [[13, 109, 313], [13, 13, 83, 83], [17, 67, 113, 283]]
theorem level1718640 : Covers 1718640 gs 1718640 :=
  enlarge_seeds (n:=31) (ws:=words55440) level55440 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1718640 412 = true := check_of_cover (by decide) level1718640
#print axioms fallback
end Q1718640
namespace Q1717170
def allowed : List Nat := [11, 19, 31, 41, 43, 61, 67, 97, 127, 163, 211, 277]
abbrev gs := gensFor 1717170 412 1717170
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1717170 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1717170 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1717170 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [43]]
theorem level30 : Covers 1717170 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1717170 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [41, 41], [31, 61]]
theorem level2730 : Covers 1717170 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem level46410 : Covers 1717170 gs 46410 :=
  enlarge_seeds (n:=17) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words46410 : List (List Nat) := [[19, 97, 277]]
theorem level1717170 : Covers 1717170 gs 1717170 :=
  enlarge_seeds (n:=37) (ws:=words46410) level46410 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1717170 412 = true := check_of_cover (by decide) level1717170
#print axioms fallback
end Q1717170
namespace Q1771770
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 151, 211, 239]
abbrev gs := gensFor 1771770 413 1771770
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1771770 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1771770 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1771770 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 1771770 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1771770 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 1771770 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level30030 : Covers 1771770 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[37, 43, 151]]
theorem level1771770 : Covers 1771770 gs 1771770 :=
  enlarge_seeds (n:=59) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1771770 413 = true := check_of_cover (by decide) level1771770
#print axioms fallback
end Q1771770
namespace Q1767150
def allowed : List Nat := [13, 19, 23, 29, 37, 43, 47, 59, 67, 73, 103, 107, 109, 157, 163, 271, 367]
abbrev gs := gensFor 1767150 413 1767150
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1767150 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1767150 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [23]]
theorem level54 : Covers 1767150 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level1350 : Covers 1767150 gs 1350 :=
  enlarge_seeds (n:=25) (ws:=words54) level54 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1350 : List (List Nat) := [[37, 73], [43, 157]]
theorem level9450 : Covers 1767150 gs 9450 :=
  enlarge_seeds (n:=7) (ws:=words1350) level1350 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words9450 : List (List Nat) := [[103, 367], [23, 47, 271]]
theorem level103950 : Covers 1767150 gs 103950 :=
  enlarge_seeds (n:=11) (ws:=words9450) level9450 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words103950 : List (List Nat) := [[29, 67, 107], [19, 47, 59, 73]]
theorem level1767150 : Covers 1767150 gs 1767150 :=
  enlarge_seeds (n:=17) (ws:=words103950) level103950 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1767150 413 = true := check_of_cover (by decide) level1767150
#print axioms fallback
end Q1767150
namespace Q1755600
def allowed : List Nat := [13, 17, 23, 31, 37, 53, 97, 113, 271, 277, 379]
abbrev gs := gensFor 1755600 413 1755600
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1755600 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [23]]
theorem level16 : Covers 1755600 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 1755600 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words48 : List (List Nat) := [[97]]
theorem level1200 : Covers 1755600 gs 1200 :=
  enlarge_seeds (n:=25) (ws:=words48) level48 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1200 : List (List Nat) := [[13, 277]]
theorem level8400 : Covers 1755600 gs 8400 :=
  enlarge_seeds (n:=7) (ws:=words1200) level1200 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8400 : List (List Nat) := [[31, 271]]
theorem level92400 : Covers 1755600 gs 92400 :=
  enlarge_seeds (n:=11) (ws:=words8400) level8400 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words92400 : List (List Nat) := [[23, 53, 379], [13, 17, 37, 113]]
theorem level1755600 : Covers 1755600 gs 1755600 :=
  enlarge_seeds (n:=19) (ws:=words92400) level92400 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1755600 413 = true := check_of_cover (by decide) level1755600
#print axioms fallback
end Q1755600
namespace Q1753290
def allowed : List Nat := [13, 17, 19, 37, 97, 131, 173, 181, 271]
abbrev gs := gensFor 1753290 413 1753290
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1753290 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1753290 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [17]]
theorem level18 : Covers 1753290 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 1753290 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 1753290 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level76230 : Covers 1753290 gs 76230 :=
  enlarge_seeds (n:=121) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words76230 : List (List Nat) := [[37, 131, 173]]
theorem level1753290 : Covers 1753290 gs 1753290 :=
  enlarge_seeds (n:=23) (ws:=words76230) level76230 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1753290 413 = true := check_of_cover (by decide) level1753290
#print axioms fallback
end Q1753290
namespace Q1763580
def allowed : List Nat := [11, 29, 37, 41, 43, 61, 67, 109, 127, 131, 163, 191, 349, 383]
abbrev gs := gensFor 1763580 413 1763580
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1763580 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 1763580 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 1763580 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 1763580 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 1763580 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[29, 29], [41, 41], [11, 191]]
theorem level5460 : Covers 1763580 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5460 : List (List Nat) := [[43, 127], [67, 163]]
theorem level92820 : Covers 1763580 gs 92820 :=
  enlarge_seeds (n:=17) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words92820 : List (List Nat) := [[37, 131, 383], [61, 109, 349]]
theorem level1763580 : Covers 1763580 gs 1763580 :=
  enlarge_seeds (n:=19) (ws:=words92820) level92820 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1763580 413 = true := check_of_cover (by decide) level1763580
#print axioms fallback
end Q1763580
namespace Q1758120
def allowed : List Nat := [11, 17, 19, 29, 73, 101, 239, 241, 283]
abbrev gs := gensFor 1758120 413 1758120
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1758120 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [29]]
theorem level8 : Covers 1758120 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 1758120 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 1758120 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[11, 11], [241]]
theorem level5880 : Covers 1758120 gs 5880 :=
  enlarge_seeds (n:=49) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5880 : List (List Nat) := [[11, 17, 283]]
theorem level76440 : Covers 1758120 gs 76440 :=
  enlarge_seeds (n:=13) (ws:=words5880) level5880 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words76440 : List (List Nat) := [[19, 101, 239]]
theorem level1758120 : Covers 1758120 gs 1758120 :=
  enlarge_seeds (n:=23) (ws:=words76440) level76440 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1758120 413 = true := check_of_cover (by decide) level1758120
#print axioms fallback
end Q1758120
namespace Q1801800
def allowed : List Nat := [17, 19, 23, 31, 41, 43, 73, 83, 103, 109, 263, 367, 379, 383, 397]
abbrev gs := gensFor 1801800 414 1801800
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1801800 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19], [23]]
theorem level8 : Covers 1801800 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17], [41]]
theorem level72 : Covers 1801800 gs 72 :=
  enlarge_seeds (n:=9) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level1800 : Covers 1801800 gs 1800 :=
  enlarge_seeds (n:=25) (ws:=words72) level72 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1800 : List (List Nat) := [[19, 379]]
theorem level12600 : Covers 1801800 gs 12600 :=
  enlarge_seeds (n:=7) (ws:=words1800) level1800 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12600 : List (List Nat) := [[103, 367], [31, 43, 397]]
theorem level138600 : Covers 1801800 gs 138600 :=
  enlarge_seeds (n:=11) (ws:=words12600) level12600 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words138600 : List (List Nat) := [[17, 31, 263], [83, 109, 383]]
theorem level1801800 : Covers 1801800 gs 1801800 :=
  enlarge_seeds (n:=13) (ws:=words138600) level138600 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1801800 414 = true := check_of_cover (by decide) level1801800
#print axioms fallback
end Q1801800
namespace Q1799490
def allowed : List Nat := [13, 17, 29, 31, 43, 59, 131, 173, 211, 239, 281]
abbrev gs := gensFor 1799490 414 1799490
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1799490 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1799490 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1799490 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 1799490 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1799490 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 1799490 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level43890 : Covers 1799490 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words43890 : List (List Nat) := [[43, 59, 173], [31, 131, 281]]
theorem level1799490 : Covers 1799490 gs 1799490 :=
  enlarge_seeds (n:=41) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1799490 414 = true := check_of_cover (by decide) level1799490
#print axioms fallback
end Q1799490
namespace Q1790250
def allowed : List Nat := [13, 17, 19, 23, 37, 53, 59, 79, 89, 103, 107, 109, 113, 131, 379]
abbrev gs := gensFor 1790250 414 1790250
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1790250 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1790250 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1790250 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level750 : Covers 1790250 gs 750 :=
  enlarge_seeds (n:=125) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words750 : List (List Nat) := [[19, 79]]
theorem level5250 : Covers 1790250 gs 5250 :=
  enlarge_seeds (n:=7) (ws:=words750) level750 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5250 : List (List Nat) := [[59, 89], [17, 17, 109]]
theorem level57750 : Covers 1790250 gs 57750 :=
  enlarge_seeds (n:=11) (ws:=words5250) level5250 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words57750 : List (List Nat) := [[23, 53, 379], [13, 17, 37, 113], [103, 107, 131]]
theorem level1790250 : Covers 1790250 gs 1790250 :=
  enlarge_seeds (n:=31) (ws:=words57750) level57750 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1790250 414 = true := check_of_cover (by decide) level1790250
#print axioms fallback
end Q1790250
namespace Q1831830
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 97, 151, 211, 239, 277]
abbrev gs := gensFor 1831830 415 1831830
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1831830 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1831830 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1831830 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 1831830 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1831830 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 1831830 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level30030 : Covers 1831830 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[37, 43, 151], [19, 97, 277]]
theorem level1831830 : Covers 1831830 gs 1831830 :=
  enlarge_seeds (n:=61) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1831830 415 = true := check_of_cover (by decide) level1831830
#print axioms fallback
end Q1831830
namespace Q1806420
def allowed : List Nat := [13, 19, 29, 41, 59, 61, 71, 83, 97, 101, 167, 191]
abbrev gs := gensFor 1806420 415 1806420
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1806420 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 1806420 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 1806420 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 1806420 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 1806420 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[29, 29], [13, 97]]
theorem level4620 : Covers 1806420 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167]]
theorem level78540 : Covers 1806420 gs 78540 :=
  enlarge_seeds (n:=17) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words78540 : List (List Nat) := [[19, 19, 59, 59], [41, 71, 101, 191]]
theorem level1806420 : Covers 1806420 gs 1806420 :=
  enlarge_seeds (n:=23) (ws:=words78540) level78540 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1806420 415 = true := check_of_cover (by decide) level1806420
#print axioms fallback
end Q1806420
namespace Q1808730
def allowed : List Nat := [13, 17, 23, 53, 71, 107, 163, 211, 251, 317, 347]
abbrev gs := gensFor 1808730 415 1808730
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1808730 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1808730 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [17]]
theorem level162 : Covers 1808730 gs 162 :=
  enlarge_seeds (n:=81) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words162 : List (List Nat) := [[163]]
theorem level810 : Covers 1808730 gs 810 :=
  enlarge_seeds (n:=5) (ws:=words162) level162 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words810 : List (List Nat) := [[23, 317], [71, 251]]
theorem level5670 : Covers 1808730 gs 5670 :=
  enlarge_seeds (n:=7) (ws:=words810) level810 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5670 : List (List Nat) := [[53, 107]]
theorem level62370 : Covers 1808730 gs 62370 :=
  enlarge_seeds (n:=11) (ws:=words5670) level5670 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words62370 : List (List Nat) := [[23, 211, 347]]
theorem level1808730 : Covers 1808730 gs 1808730 :=
  enlarge_seeds (n:=29) (ws:=words62370) level62370 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1808730 415 = true := check_of_cover (by decide) level1808730
#print axioms fallback
end Q1808730
namespace Q1809990
def allowed : List Nat := [11, 19, 29, 31, 37, 43, 61, 67, 109, 163, 181, 271, 277]
abbrev gs := gensFor 1809990 415 1809990
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1809990 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1809990 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 1809990 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 1809990 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 1809990 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[31, 61]]
theorem level106470 : Covers 1809990 gs 106470 :=
  enlarge_seeds (n:=169) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words106470 : List (List Nat) := [[67, 109, 277], [11, 29, 43, 163]]
theorem level1809990 : Covers 1809990 gs 1809990 :=
  enlarge_seeds (n:=17) (ws:=words106470) level106470 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1809990 415 = true := check_of_cover (by decide) level1809990
#print axioms fallback
end Q1809990
namespace Q1815450
def allowed : List Nat := [11, 17, 31, 37, 41, 59, 61, 79, 151, 157, 179, 241]
abbrev gs := gensFor 1815450 415 1815450
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1815450 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1815450 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1815450 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[31], [37]]
theorem level150 : Covers 1815450 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[151], [11, 41]]
theorem level7350 : Covers 1815450 gs 7350 :=
  enlarge_seeds (n:=49) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words7350 : List (List Nat) := [[61, 241]]
theorem level95550 : Covers 1815450 gs 95550 :=
  enlarge_seeds (n:=13) (ws:=words7350) level7350 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words95550 : List (List Nat) := [[41, 59, 79], [17, 157, 179]]
theorem level1815450 : Covers 1815450 gs 1815450 :=
  enlarge_seeds (n:=19) (ws:=words95550) level95550 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1815450 415 = true := check_of_cover (by decide) level1815450
#print axioms fallback
end Q1815450
namespace Q1820910
def allowed : List Nat := [11, 19, 31, 37, 41, 43, 61, 67, 127, 137, 211, 313]
abbrev gs := gensFor 1820910 415 1820910
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1820910 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1820910 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1820910 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 1820910 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1820910 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [41, 41], [31, 61]]
theorem level2730 : Covers 1820910 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127]]
theorem level62790 : Covers 1820910 gs 62790 :=
  enlarge_seeds (n:=23) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words62790 : List (List Nat) := [[41, 137, 313], [37, 43, 43, 67]]
theorem level1820910 : Covers 1820910 gs 1820910 :=
  enlarge_seeds (n:=29) (ws:=words62790) level62790 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1820910 415 = true := check_of_cover (by decide) level1820910
#print axioms fallback
end Q1820910
namespace Q1861860
def allowed : List Nat := [17, 19, 29, 37, 43, 61, 67, 83, 107, 151, 167, 199]
abbrev gs := gensFor 1861860 416 1861860
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1861860 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 1861860 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 1861860 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 1861860 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 1861860 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[29, 29], [19, 199]]
theorem level4620 : Covers 1861860 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167], [29, 67, 107]]
theorem level60060 : Covers 1861860 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60060 : List (List Nat) := [[37, 43, 151]]
theorem level1861860 : Covers 1861860 gs 1861860 :=
  enlarge_seeds (n:=31) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1861860 416 = true := check_of_cover (by decide) level1861860
#print axioms fallback
end Q1861860
namespace Q1845690
def allowed : List Nat := [13, 23, 29, 31, 173, 211, 227, 239]
abbrev gs := gensFor 1845690 416 1845690
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1845690 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1845690 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 1845690 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 1845690 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1845690 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 1845690 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level39270 : Covers 1845690 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words39270 : List (List Nat) := [[173, 227]]
theorem level1845690 : Covers 1845690 gs 1845690 :=
  enlarge_seeds (n:=47) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1845690 416 = true := check_of_cover (by decide) level1845690
#print axioms fallback
end Q1845690
namespace Q1843380
def allowed : List Nat := [13, 17, 23, 37, 53, 59, 73, 83, 167, 181, 191]
abbrev gs := gensFor 1843380 416 1843380
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1843380 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[23]]
theorem level4 : Covers 1843380 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level36 : Covers 1843380 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 1843380 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180 : List (List Nat) := [[181], [17, 53]]
theorem level8820 : Covers 1843380 gs 8820 :=
  enlarge_seeds (n:=49) (ws:=words180) level180 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8820 : List (List Nat) := [[13, 23, 59]]
theorem level97020 : Covers 1843380 gs 97020 :=
  enlarge_seeds (n:=11) (ws:=words8820) level8820 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words97020 : List (List Nat) := [[13, 13, 83, 83], [73, 167, 191]]
theorem level1843380 : Covers 1843380 gs 1843380 :=
  enlarge_seeds (n:=19) (ws:=words97020) level97020 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1843380 416 = true := check_of_cover (by decide) level1843380
#print axioms fallback
end Q1843380
namespace Q1859550
def allowed : List Nat := [13, 17, 19, 29, 31, 53, 61, 71, 151, 233, 241, 347, 359, 389]
abbrev gs := gensFor 1859550 416 1859550
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1859550 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1859550 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1859550 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level150 : Covers 1859550 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[151], [17, 53]]
theorem level7350 : Covers 1859550 gs 7350 :=
  enlarge_seeds (n:=49) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words7350 : List (List Nat) := [[61, 241], [359, 389]]
theorem level80850 : Covers 1859550 gs 80850 :=
  enlarge_seeds (n:=11) (ws:=words7350) level7350 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words80850 : List (List Nat) := [[233, 347], [19, 29, 31, 71]]
theorem level1859550 : Covers 1859550 gs 1859550 :=
  enlarge_seeds (n:=23) (ws:=words80850) level80850 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1859550 416 = true := check_of_cover (by decide) level1859550
#print axioms fallback
end Q1859550
namespace Q1856400
def allowed : List Nat := [11, 19, 23, 29, 31, 43, 53, 67, 97, 113, 149, 211, 271, 317, 337, 379]
abbrev gs := gensFor 1856400 416 1856400
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1856400 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [23]]
theorem level16 : Covers 1856400 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[113]]
theorem level48 : Covers 1856400 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words48 : List (List Nat) := [[97]]
theorem level1200 : Covers 1856400 gs 1200 :=
  enlarge_seeds (n:=25) (ws:=words48) level48 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1200 : List (List Nat) := [[19, 379]]
theorem level8400 : Covers 1856400 gs 8400 :=
  enlarge_seeds (n:=7) (ws:=words1200) level1200 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8400 : List (List Nat) := [[31, 271], [53, 317]]
theorem level109200 : Covers 1856400 gs 109200 :=
  enlarge_seeds (n:=13) (ws:=words8400) level8400 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words109200 : List (List Nat) := [[43, 211, 337], [29, 43, 67, 149]]
theorem level1856400 : Covers 1856400 gs 1856400 :=
  enlarge_seeds (n:=17) (ws:=words109200) level109200 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1856400 416 = true := check_of_cover (by decide) level1856400
#print axioms fallback
end Q1856400
namespace Q1867320
def allowed : List Nat := [11, 17, 23, 37, 41, 47, 59, 71, 83, 89, 103, 199, 283, 307, 367, 397]
abbrev gs := gensFor 1867320 416 1867320
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1867320 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [23]]
theorem level8 : Covers 1867320 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17], [41]]
theorem level216 : Covers 1867320 gs 216 :=
  enlarge_seeds (n:=27) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words216 : List (List Nat) := [[11, 59], [17, 89]]
theorem level1080 : Covers 1867320 gs 1080 :=
  enlarge_seeds (n:=5) (ws:=words216) level216 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1080 : List (List Nat) := [[23, 47]]
theorem level7560 : Covers 1867320 gs 7560 :=
  enlarge_seeds (n:=7) (ws:=words1080) level1080 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words7560 : List (List Nat) := [[103, 367], [11, 17, 283]]
theorem level98280 : Covers 1867320 gs 98280 :=
  enlarge_seeds (n:=13) (ws:=words7560) level7560 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words98280 : List (List Nat) := [[37, 199, 307], [11, 47, 71, 83], [11, 37, 59, 397]]
theorem level1867320 : Covers 1867320 gs 1867320 :=
  enlarge_seeds (n:=19) (ws:=words98280) level98280 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1867320 416 = true := check_of_cover (by decide) level1867320
#print axioms fallback
end Q1867320
namespace Q1891890
def allowed : List Nat := [17, 23, 31, 73, 101, 109, 131, 163, 167, 191, 227, 239, 271, 397]
abbrev gs := gensFor 1891890 417 1891890
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1891890 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1891890 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17], [23]]
theorem level54 : Covers 1891890 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level270 : Covers 1891890 gs 270 :=
  enlarge_seeds (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words270 : List (List Nat) := [[271]]
theorem level13230 : Covers 1891890 gs 13230 :=
  enlarge_seeds (n:=49) (ws:=words270) level270 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words13230 : List (List Nat) := [[101, 131], [23, 31, 167]]
theorem level145530 : Covers 1891890 gs 145530 :=
  enlarge_seeds (n:=11) (ws:=words13230) level13230 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words145530 : List (List Nat) := [[73, 167, 191], [227, 239, 397]]
theorem level1891890 : Covers 1891890 gs 1891890 :=
  enlarge_seeds (n:=13) (ws:=words145530) level145530 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1891890 417 = true := check_of_cover (by decide) level1891890
#print axioms fallback
end Q1891890
namespace Q1884960
def allowed : List Nat := [13, 19, 37, 43, 67, 71, 97, 109, 157, 257, 269, 313, 353, 379, 397]
abbrev gs := gensFor 1884960 417 1884960
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1884960 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level32 : Covers 1884960 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words32 : List (List Nat) := [[97], [257]]
theorem level288 : Covers 1884960 gs 288 :=
  enlarge_seeds (n:=9) (ws:=words32) level32 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words288 : List (List Nat) := [[37, 109]]
theorem level1440 : Covers 1884960 gs 1440 :=
  enlarge_seeds (n:=5) (ws:=words288) level288 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1440 : List (List Nat) := [[43, 67], [19, 379]]
theorem level10080 : Covers 1884960 gs 10080 :=
  enlarge_seeds (n:=7) (ws:=words1440) level1440 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words10080 : List (List Nat) := [[257, 353], [19, 71, 269]]
theorem level110880 : Covers 1884960 gs 110880 :=
  enlarge_seeds (n:=11) (ws:=words10080) level10080 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words110880 : List (List Nat) := [[13, 109, 313], [13, 13, 157, 397]]
theorem level1884960 : Covers 1884960 gs 1884960 :=
  enlarge_seeds (n:=17) (ws:=words110880) level110880 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1884960 417 = true := check_of_cover (by decide) level1884960
#print axioms fallback
end Q1884960
namespace Q1887270
def allowed : List Nat := [13, 17, 29, 31, 37, 53, 131, 167, 211, 239, 281]
abbrev gs := gensFor 1887270 417 1887270
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1887270 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1887270 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1887270 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 1887270 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1887270 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 1887270 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level43890 : Covers 1887270 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words43890 : List (List Nat) := [[31, 131, 281], [13, 37, 53, 167]]
theorem level1887270 : Covers 1887270 gs 1887270 :=
  enlarge_seeds (n:=43) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1887270 417 = true := check_of_cover (by decide) level1887270
#print axioms fallback
end Q1887270
namespace Q1875720
def allowed : List Nat := [13, 17, 19, 23, 31, 47, 59, 73, 167, 191, 241, 347, 349, 389]
abbrev gs := gensFor 1875720 417 1875720
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1875720 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level8 : Covers 1875720 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 1875720 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 1875720 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[241]]
theorem level5880 : Covers 1875720 gs 5880 :=
  enlarge_seeds (n:=49) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5880 : List (List Nat) := [[13, 23, 59]]
theorem level64680 : Covers 1875720 gs 64680 :=
  enlarge_seeds (n:=11) (ws:=words5880) level5880 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words64680 : List (List Nat) := [[31, 59, 389], [73, 167, 191], [47, 347, 349]]
theorem level1875720 : Covers 1875720 gs 1875720 :=
  enlarge_seeds (n:=29) (ws:=words64680) level64680 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1875720 417 = true := check_of_cover (by decide) level1875720
#print axioms fallback
end Q1875720
namespace Q1883700
def allowed : List Nat := [11, 17, 29, 37, 53, 79, 97, 149]
abbrev gs := gensFor 1883700 417 1883700
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1883700 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 1883700 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17], [29]]
theorem level36 : Covers 1883700 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level900 : Covers 1883700 gs 900 :=
  enlarge_seeds (n:=25) (ws:=words36) level36 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words900 : List (List Nat) := [[17, 53]]
theorem level6300 : Covers 1883700 gs 6300 :=
  enlarge_seeds (n:=7) (ws:=words900) level900 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6300 : List (List Nat) := [[11, 29, 79]]
theorem level81900 : Covers 1883700 gs 81900 :=
  enlarge_seeds (n:=13) (ws:=words6300) level6300 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words81900 : List (List Nat) := [[17, 97, 149]]
theorem level1883700 : Covers 1883700 gs 1883700 :=
  enlarge_seeds (n:=23) (ws:=words81900) level81900 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1883700 417 = true := check_of_cover (by decide) level1883700
#print axioms fallback
end Q1883700
namespace Q1874730
def allowed : List Nat := [7, 17, 31, 61, 131, 181, 193, 211, 281, 331]
abbrev gs := gensFor 1874730 417 1874730
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1874730 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1874730 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1874730 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 1874730 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level330 : Covers 1874730 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words330 : List (List Nat) := [[331]]
theorem level4290 : Covers 1874730 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4290 : List (List Nat) := [[61, 211], [131, 131]]
theorem level81510 : Covers 1874730 gs 81510 :=
  enlarge_seeds (n:=19) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words81510 : List (List Nat) := [[7, 181, 193], [31, 131, 281]]
theorem level1874730 : Covers 1874730 gs 1874730 :=
  enlarge_seeds (n:=23) (ws:=words81510) level81510 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1874730 417 = true := check_of_cover (by decide) level1874730
#print axioms fallback
end Q1874730
namespace Q1921920
def allowed : List Nat := [17, 19, 23, 29, 53, 59, 67, 89, 97, 113, 137, 257]
abbrev gs := gensFor 1921920 418 1921920
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1921920 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[17], [19], [23]]
theorem level128 : Covers 1921920 gs 128 :=
  enlarge_seeds (n:=128) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words128 : List (List Nat) := [[257]]
theorem level384 : Covers 1921920 gs 384 :=
  enlarge_seeds (n:=3) (ws:=words128) level128 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words384 : List (List Nat) := [[29, 53]]
theorem level1920 : Covers 1921920 gs 1920 :=
  enlarge_seeds (n:=5) (ws:=words384) level384 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1920 : List (List Nat) := [[17, 113]]
theorem level13440 : Covers 1921920 gs 13440 :=
  enlarge_seeds (n:=7) (ws:=words1920) level1920 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words13440 : List (List Nat) := [[17, 59, 67]]
theorem level147840 : Covers 1921920 gs 147840 :=
  enlarge_seeds (n:=11) (ws:=words13440) level13440 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words147840 : List (List Nat) := [[89, 97, 137]]
theorem level1921920 : Covers 1921920 gs 1921920 :=
  enlarge_seeds (n:=13) (ws:=words147840) level147840 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1921920 418 = true := check_of_cover (by decide) level1921920
#print axioms fallback
end Q1921920
namespace Q1924230
def allowed : List Nat := [13, 23, 31, 41, 43, 47, 53, 61, 73, 97, 149, 163, 251]
abbrev gs := gensFor 1924230 418 1924230
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1924230 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1924230 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 1924230 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 1924230 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level10290 : Covers 1924230 gs 10290 :=
  enlarge_seeds (n:=343) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words10290 : List (List Nat) := [[41, 251]]
theorem level113190 : Covers 1924230 gs 113190 :=
  enlarge_seeds (n:=11) (ws:=words10290) level10290 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words113190 : List (List Nat) := [[43, 53, 149], [47, 47, 73, 73], [23, 47, 97, 163]]
theorem level1924230 : Covers 1924230 gs 1924230 :=
  enlarge_seeds (n:=17) (ws:=words113190) level113190 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1924230 418 = true := check_of_cover (by decide) level1924230
#print axioms fallback
end Q1924230
namespace Q1931160
def allowed : List Nat := [13, 17, 23, 29, 31, 59, 71, 73, 79, 97, 241, 271, 389]
abbrev gs := gensFor 1931160 418 1931160
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1931160 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [23]]
theorem level8 : Covers 1931160 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 1931160 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 1931160 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[241]]
theorem level840 : Covers 1931160 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words840 : List (List Nat) := [[29, 29], [31, 271]]
theorem level101640 : Covers 1931160 gs 101640 :=
  enlarge_seeds (n:=121) (ws:=words840) level840 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words101640 : List (List Nat) := [[31, 59, 389], [17, 71, 79, 97]]
theorem level1931160 : Covers 1931160 gs 1931160 :=
  enlarge_seeds (n:=19) (ws:=words101640) level101640 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1931160 418 = true := check_of_cover (by decide) level1931160
#print axioms fallback
end Q1931160
namespace Q1912680
def allowed : List Nat := [13, 17, 19, 29, 41, 71, 73, 83, 89, 103, 149, 167, 191, 223, 269, 367]
abbrev gs := gensFor 1912680 418 1912680
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1912680 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level8 : Covers 1912680 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17], [41]]
theorem level216 : Covers 1912680 gs 216 :=
  enlarge_seeds (n:=27) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words216 : List (List Nat) := [[17, 89]]
theorem level1080 : Covers 1912680 gs 1080 :=
  enlarge_seeds (n:=5) (ws:=words216) level216 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1080 : List (List Nat) := [[29, 149], [13, 19, 223]]
theorem level7560 : Covers 1912680 gs 7560 :=
  enlarge_seeds (n:=7) (ws:=words1080) level1080 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words7560 : List (List Nat) := [[103, 367], [19, 71, 269]]
theorem level83160 : Covers 1912680 gs 83160 :=
  enlarge_seeds (n:=11) (ws:=words7560) level7560 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words83160 : List (List Nat) := [[13, 13, 83, 83], [73, 167, 191]]
theorem level1912680 : Covers 1912680 gs 1912680 :=
  enlarge_seeds (n:=23) (ws:=words83160) level83160 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1912680 418 = true := check_of_cover (by decide) level1912680
#print axioms fallback
end Q1912680
namespace Q1902810
def allowed : List Nat := [11, 19, 31, 37, 43, 47, 53, 61, 67, 71, 127, 157, 163, 211, 239]
abbrev gs := gensFor 1902810 418 1902810
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1902810 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1902810 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1902810 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 1902810 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1902810 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [31, 61]]
theorem level2730 : Covers 1902810 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem level46410 : Covers 1902810 gs 46410 :=
  enlarge_seeds (n:=17) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words46410 : List (List Nat) := [[37, 53, 71], [47, 157, 239]]
theorem level1902810 : Covers 1902810 gs 1902810 :=
  enlarge_seeds (n:=41) (ws:=words46410) level46410 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1902810 418 = true := check_of_cover (by decide) level1902810
#print axioms fallback
end Q1902810
namespace Q1919190
def allowed : List Nat := [11, 29, 31, 41, 43, 61, 67, 127, 131, 163, 211, 281, 349]
abbrev gs := gensFor 1919190 418 1919190
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1919190 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1919190 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1919190 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[43]]
theorem level30 : Covers 1919190 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1919190 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [41, 41], [31, 61]]
theorem level2730 : Covers 1919190 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem level51870 : Covers 1919190 gs 51870 :=
  enlarge_seeds (n:=19) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words51870 : List (List Nat) := [[29, 41, 349], [31, 131, 281]]
theorem level1919190 : Covers 1919190 gs 1919190 :=
  enlarge_seeds (n:=37) (ws:=words51870) level51870 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1919190 418 = true := check_of_cover (by decide) level1919190
#print axioms fallback
end Q1919190
namespace Q1951950
def allowed : List Nat := [17, 19, 23, 31, 37, 53, 137, 151, 233, 263, 271, 347]
abbrev gs := gensFor 1951950 419 1951950
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1951950 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1951950 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1951950 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level150 : Covers 1951950 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[151], [17, 53]]
theorem level1050 : Covers 1951950 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1050 : List (List Nat) := [[23, 137], [31, 271]]
theorem level11550 : Covers 1951950 gs 11550 :=
  enlarge_seeds (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words11550 : List (List Nat) := [[233, 347], [17, 31, 263]]
theorem level1951950 : Covers 1951950 gs 1951950 :=
  enlarge_seeds (n:=169) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1951950 419 = true := check_of_cover (by decide) level1951950
#print axioms fallback
end Q1951950
namespace Q1963500
def allowed : List Nat := [13, 19, 23, 29, 41, 53, 79, 83, 109, 197, 251, 379, 383]
abbrev gs := gensFor 1963500 419 1963500
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1963500 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 1963500 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 1963500 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level1500 : Covers 1963500 gs 1500 :=
  enlarge_seeds (n:=125) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1500 : List (List Nat) := [[19, 79]]
theorem level10500 : Covers 1963500 gs 10500 :=
  enlarge_seeds (n:=7) (ws:=words1500) level1500 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words10500 : List (List Nat) := [[251, 251], [13, 41, 197]]
theorem level115500 : Covers 1963500 gs 115500 :=
  enlarge_seeds (n:=11) (ws:=words10500) level10500 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words115500 : List (List Nat) := [[23, 53, 379], [83, 109, 383]]
theorem level1963500 : Covers 1963500 gs 1963500 :=
  enlarge_seeds (n:=17) (ws:=words115500) level115500 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1963500 419 = true := check_of_cover (by decide) level1963500
#print axioms fallback
end Q1963500
namespace Q1965810
def allowed : List Nat := [13, 17, 29, 31, 41, 47, 61, 67, 83, 167, 193, 211, 239]
abbrev gs := gensFor 1965810 419 1965810
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1965810 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1965810 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 1965810 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 1965810 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1965810 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 1965810 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem level53130 : Covers 1965810 gs 53130 :=
  enlarge_seeds (n:=23) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words53130 : List (List Nat) := [[13, 61, 67], [41, 47, 193]]
theorem level1965810 : Covers 1965810 gs 1965810 :=
  enlarge_seeds (n:=37) (ws:=words53130) level53130 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1965810 419 = true := check_of_cover (by decide) level1965810
#print axioms fallback
end Q1965810
namespace Q1949220
def allowed : List Nat := [11, 19, 29, 37, 53, 67, 97, 101, 181, 239, 373]
abbrev gs := gensFor 1949220 419 1949220
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1949220 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 1949220 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level36 : Covers 1949220 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 1949220 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180 : List (List Nat) := [[181], [19, 19]]
theorem level8820 : Covers 1949220 gs 8820 :=
  enlarge_seeds (n:=49) (ws:=words180) level180 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8820 : List (List Nat) := [[19, 67, 97]]
theorem level114660 : Covers 1949220 gs 114660 :=
  enlarge_seeds (n:=13) (ws:=words8820) level8820 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words114660 : List (List Nat) := [[19, 101, 239], [29, 53, 373]]
theorem level1949220 : Covers 1949220 gs 1949220 :=
  enlarge_seeds (n:=17) (ws:=words114660) level114660 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1949220 419 = true := check_of_cover (by decide) level1949220
#print axioms fallback
end Q1949220
namespace Q1946490
def allowed : List Nat := [11, 19, 37, 41, 43, 61, 67, 127, 137, 191, 211, 313]
abbrev gs := gensFor 1946490 419 1946490
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1946490 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1946490 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1946490 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 1946490 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level210 : Covers 1946490 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [41, 41], [11, 191]]
theorem level2730 : Covers 1946490 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127]]
theorem level62790 : Covers 1946490 gs 62790 :=
  enlarge_seeds (n:=23) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words62790 : List (List Nat) := [[41, 137, 313], [37, 43, 43, 67]]
theorem level1946490 : Covers 1946490 gs 1946490 :=
  enlarge_seeds (n:=31) (ws:=words62790) level62790 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1946490 419 = true := check_of_cover (by decide) level1946490
#print axioms fallback
end Q1946490
namespace Q1967070
def allowed : List Nat := [11, 13, 23, 31, 37, 53, 71, 109, 127, 149, 193, 211, 233, 379]
abbrev gs := gensFor 1967070 419 1967070
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1967070 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1967070 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1967070 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 1967070 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1967070 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level3570 : Covers 1967070 gs 3570 :=
  enlarge_seeds (n:=17) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3570 : List (List Nat) := [[37, 193], [11, 23, 127]]
theorem level67830 : Covers 1967070 gs 67830 :=
  enlarge_seeds (n:=19) (ws:=words3570) level3570 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words67830 : List (List Nat) := [[71, 109, 149], [53, 233, 379]]
theorem level1967070 : Covers 1967070 gs 1967070 :=
  enlarge_seeds (n:=29) (ws:=words67830) level67830 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1967070 419 = true := check_of_cover (by decide) level1967070
#print axioms fallback
end Q1967070
namespace Q1939938
def allowed : List Nat := [5, 31, 37, 41, 43, 71, 127, 179, 199, 293, 383, 397]
abbrev gs := gensFor 1939938 419 1939938
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1939938 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1939938 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 1939938 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[5, 5], [31]]
theorem level42 : Covers 1939938 gs 42 :=
  enlarge_seeds (n:=7) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words42 : List (List Nat) := [[43], [127]]
theorem level462 : Covers 1939938 gs 462 :=
  enlarge_seeds (n:=11) (ws:=words42) level42 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words462 : List (List Nat) := [[5, 5, 37]]
theorem level6006 : Covers 1939938 gs 6006 :=
  enlarge_seeds (n:=13) (ws:=words462) level462 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6006 : List (List Nat) := [[41, 293]]
theorem level102102 : Covers 1939938 gs 102102 :=
  enlarge_seeds (n:=17) (ws:=words6006) level6006 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words102102 : List (List Nat) := [[71, 199, 383], [5, 5, 5, 179, 397]]
theorem level1939938 : Covers 1939938 gs 1939938 :=
  enlarge_seeds (n:=19) (ws:=words102102) level102102 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1939938 419 = true := check_of_cover (by decide) level1939938
#print axioms fallback
end Q1939938
namespace Q1981980
def allowed : List Nat := [17, 19, 29, 37, 43, 107, 157, 181, 191, 199, 271, 373]
abbrev gs := gensFor 1981980 420 1981980
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1981980 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 1981980 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17], [29]]
theorem level36 : Covers 1981980 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 1981980 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180 : List (List Nat) := [[181], [19, 19]]
theorem level1260 : Covers 1981980 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1260 : List (List Nat) := [[19, 199]]
theorem level152460 : Covers 1981980 gs 152460 :=
  enlarge_seeds (n:=121) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words152460 : List (List Nat) := [[43, 157, 271], [107, 191, 373]]
theorem level1981980 : Covers 1981980 gs 1981980 :=
  enlarge_seeds (n:=13) (ws:=words152460) level152460 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1981980 420 = true := check_of_cover (by decide) level1981980
#print axioms fallback
end Q1981980
namespace Q1975050
def allowed : List Nat := [13, 17, 23, 29, 37, 43, 47, 67, 73, 103, 107, 109, 157, 163, 271, 367]
abbrev gs := gensFor 1975050 420 1975050
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1975050 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1975050 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [17]]
theorem level54 : Covers 1975050 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level1350 : Covers 1975050 gs 1350 :=
  enlarge_seeds (n:=25) (ws:=words54) level54 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1350 : List (List Nat) := [[37, 73], [43, 157]]
theorem level9450 : Covers 1975050 gs 9450 :=
  enlarge_seeds (n:=7) (ws:=words1350) level1350 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words9450 : List (List Nat) := [[103, 367], [23, 47, 271]]
theorem level103950 : Covers 1975050 gs 103950 :=
  enlarge_seeds (n:=11) (ws:=words9450) level9450 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words103950 : List (List Nat) := [[29, 67, 107]]
theorem level1975050 : Covers 1975050 gs 1975050 :=
  enlarge_seeds (n:=19) (ws:=words103950) level103950 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1975050 420 = true := check_of_cover (by decide) level1975050
#print axioms fallback
end Q1975050
namespace Q1995630
def allowed : List Nat := [11, 19, 23, 31, 37, 41, 53, 61, 67, 71, 163, 211, 359]
abbrev gs := gensFor 1995630 420 1995630
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1995630 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 1995630 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 1995630 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 1995630 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 1995630 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [41, 41], [31, 61]]
theorem level2730 : Covers 1995630 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[67, 163]]
theorem level46410 : Covers 1995630 gs 46410 :=
  enlarge_seeds (n:=17) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words46410 : List (List Nat) := [[37, 53, 71], [23, 163, 359]]
theorem level1995630 : Covers 1995630 gs 1995630 :=
  enlarge_seeds (n:=43) (ws:=words46410) level46410 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1995630 420 = true := check_of_cover (by decide) level1995630
#print axioms fallback
end Q1995630
namespace Q1971060
def allowed : List Nat := [11, 17, 29, 37, 41, 43, 61, 67, 127, 163, 191]
abbrev gs := gensFor 1971060 420 1971060
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 1971060 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 1971060 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 1971060 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 1971060 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 1971060 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[29, 29], [41, 41], [11, 191]]
theorem level5460 : Covers 1971060 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5460 : List (List Nat) := [[43, 127], [67, 163]]
theorem level1971060 : Covers 1971060 gs 1971060 :=
  enlarge_seeds (n:=361) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 1971060 420 = true := check_of_cover (by decide) level1971060
#print axioms fallback
end Q1971060
namespace Q2012010
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 151, 211, 239]
abbrev gs := gensFor 2012010 421 2012010
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2012010 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2012010 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 2012010 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 2012010 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2012010 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 2012010 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level30030 : Covers 2012010 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[37, 43, 151]]
theorem level2012010 : Covers 2012010 gs 2012010 :=
  enlarge_seeds (n:=67) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2012010 421 = true := check_of_cover (by decide) level2012010
#print axioms fallback
end Q2012010
namespace Q2002770
def allowed : List Nat := [13, 19, 23, 29, 37, 97, 181, 239, 271]
abbrev gs := gensFor 2002770 421 2002770
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2002770 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2002770 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [23]]
theorem level18 : Covers 2002770 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 2002770 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 2002770 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level6930 : Covers 2002770 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[29, 239]]
theorem level2002770 : Covers 2002770 gs 2002770 :=
  enlarge_seeds (n:=289) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2002770 421 = true := check_of_cover (by decide) level2002770
#print axioms fallback
end Q2002770
namespace Q2018940
def allowed : List Nat := [13, 17, 31, 43, 59, 61, 83, 97, 167, 173, 419, 421]
abbrev gs := gensFor 2018940 421 2018940
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2018940 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[31]]
theorem level4 : Covers 2018940 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 2018940 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 2018940 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 2018940 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [13, 97]]
theorem level4620 : Covers 2018940 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167]]
theorem level87780 : Covers 2018940 gs 87780 :=
  enlarge_seeds (n:=19) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words87780 : List (List Nat) := [[419, 419], [43, 59, 173]]
theorem level2018940 : Covers 2018940 gs 2018940 :=
  enlarge_seeds (n:=23) (ws:=words87780) level87780 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2018940 421 = true := check_of_cover (by decide) level2018940
#print axioms fallback
end Q2018940
namespace Q2022930
def allowed : List Nat := [11, 23, 29, 31, 37, 43, 61, 67, 163, 181, 271]
abbrev gs := gensFor 2022930 421 2022930
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2022930 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2022930 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 2022930 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[37]]
theorem level90 : Covers 2022930 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 2022930 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[31, 61]]
theorem level106470 : Covers 2022930 gs 106470 :=
  enlarge_seeds (n:=169) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words106470 : List (List Nat) := [[11, 29, 43, 163], [11, 23, 31, 31, 67]]
theorem level2022930 : Covers 2022930 gs 2022930 :=
  enlarge_seeds (n:=19) (ws:=words106470) level106470 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2022930 421 = true := check_of_cover (by decide) level2022930
#print axioms fallback
end Q2022930
namespace Q2042040
def allowed : List Nat := [19, 23, 29, 31, 37, 41, 43, 73, 127, 151, 157, 241, 271, 419]
abbrev gs := gensFor 2042040 422 2042040
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2042040 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19], [23]]
theorem level8 : Covers 2042040 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level24 : Covers 2042040 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 2042040 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[241]]
theorem level840 : Covers 2042040 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words840 : List (List Nat) := [[29, 29], [31, 271]]
theorem level9240 : Covers 2042040 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words9240 : List (List Nat) := [[419, 419], [19, 127, 157]]
theorem level120120 : Covers 2042040 gs 120120 :=
  enlarge_seeds (n:=13) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120120 : List (List Nat) := [[37, 43, 151]]
theorem level2042040 : Covers 2042040 gs 2042040 :=
  enlarge_seeds (n:=17) (ws:=words120120) level120120 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2042040 422 = true := check_of_cover (by decide) level2042040
#print axioms fallback
end Q2042040
namespace Q2062830
def allowed : List Nat := [13, 17, 29, 31, 43, 59, 173, 211, 239, 419]
abbrev gs := gensFor 2062830 422 2062830
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2062830 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2062830 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 2062830 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 2062830 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2062830 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 2062830 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level43890 : Covers 2062830 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words43890 : List (List Nat) := [[419, 419], [43, 59, 173]]
theorem level2062830 : Covers 2062830 gs 2062830 :=
  enlarge_seeds (n:=47) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2062830 422 = true := check_of_cover (by decide) level2062830
#print axioms fallback
end Q2062830
namespace Q2072070
def allowed : List Nat := [17, 19, 29, 31, 37, 61, 73, 181, 199, 239, 271, 383]
abbrev gs := gensFor 2072070 423 2072070
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2072070 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2072070 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17], [29]]
theorem level18 : Covers 2072070 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 2072070 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 2072070 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[31, 61], [19, 199]]
theorem level6930 : Covers 2072070 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[29, 239]]
theorem level90090 : Covers 2072070 gs 90090 :=
  enlarge_seeds (n:=13) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90090 : List (List Nat) := [[29, 73, 383]]
theorem level2072070 : Covers 2072070 gs 2072070 :=
  enlarge_seeds (n:=23) (ws:=words90090) level90090 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2072070 423 = true := check_of_cover (by decide) level2072070
#print axioms fallback
end Q2072070
namespace Q2081310
def allowed : List Nat := [13, 23, 29, 31, 173, 211, 227, 239]
abbrev gs := gensFor 2081310 423 2081310
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2081310 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2081310 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 2081310 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 2081310 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2081310 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 2081310 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level39270 : Covers 2081310 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words39270 : List (List Nat) := [[173, 227]]
theorem level2081310 : Covers 2081310 gs 2081310 :=
  enlarge_seeds (n:=53) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2081310 423 = true := check_of_cover (by decide) level2081310
#print axioms fallback
end Q2081310
namespace Q2076690
def allowed : List Nat := [13, 17, 19, 61, 83, 103, 137, 157, 167, 211, 271]
abbrev gs := gensFor 2076690 423 2076690
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2076690 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2076690 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 2076690 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 2076690 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level210 : Covers 2076690 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 2076690 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[83, 167], [103, 157]]
theorem level66990 : Covers 2076690 gs 66990 :=
  enlarge_seeds (n:=29) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words66990 : List (List Nat) := [[17, 17, 19, 61], [83, 137, 271]]
theorem level2076690 : Covers 2076690 gs 2076690 :=
  enlarge_seeds (n:=31) (ws:=words66990) level66990 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2076690 423 = true := check_of_cover (by decide) level2076690
#print axioms fallback
end Q2076690
namespace Q2088450
def allowed : List Nat := [11, 19, 23, 37, 43, 73, 79, 103, 109, 157, 163, 173, 313, 367]
abbrev gs := gensFor 2088450 423 2088450
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2088450 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2088450 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level54 : Covers 2088450 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level1350 : Covers 2088450 gs 1350 :=
  enlarge_seeds (n:=25) (ws:=words54) level54 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1350 : List (List Nat) := [[37, 73], [43, 157]]
theorem level9450 : Covers 2088450 gs 9450 :=
  enlarge_seeds (n:=7) (ws:=words1350) level1350 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words9450 : List (List Nat) := [[103, 367], [19, 23, 173]]
theorem level122850 : Covers 2088450 gs 122850 :=
  enlarge_seeds (n:=13) (ws:=words9450) level9450 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words122850 : List (List Nat) := [[79, 313, 313]]
theorem level2088450 : Covers 2088450 gs 2088450 :=
  enlarge_seeds (n:=17) (ws:=words122850) level122850 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2088450 423 = true := check_of_cover (by decide) level2088450
#print axioms fallback
end Q2088450
namespace Q2074800
def allowed : List Nat := [11, 17, 23, 31, 37, 43, 53, 79, 97, 131, 271, 307, 317, 353, 383]
abbrev gs := gensFor 2074800 423 2074800
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2074800 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [23]]
theorem level16 : Covers 2074800 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 2074800 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words48 : List (List Nat) := [[97]]
theorem level1200 : Covers 2074800 gs 1200 :=
  enlarge_seeds (n:=25) (ws:=words48) level48 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1200 : List (List Nat) := [[17, 353], [43, 307]]
theorem level8400 : Covers 2074800 gs 8400 :=
  enlarge_seeds (n:=7) (ws:=words1200) level1200 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8400 : List (List Nat) := [[31, 271], [53, 317]]
theorem level109200 : Covers 2074800 gs 109200 :=
  enlarge_seeds (n:=13) (ws:=words8400) level8400 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words109200 : List (List Nat) := [[37, 131, 383], [11, 23, 37, 79, 79]]
theorem level2074800 : Covers 2074800 gs 2074800 :=
  enlarge_seeds (n:=19) (ws:=words109200) level109200 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2074800 423 = true := check_of_cover (by decide) level2074800
#print axioms fallback
end Q2074800
end FM06.Lower.C4
