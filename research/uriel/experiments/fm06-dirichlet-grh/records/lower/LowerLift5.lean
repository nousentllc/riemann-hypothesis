import SeedLift
namespace FM06.Lower.C5
open FM06.Search Ankeny.Checker
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
namespace Q2102100
def allowed : List Nat := [17, 19, 29, 37, 53, 61, 73, 109, 131, 137, 241, 419]
abbrev gs := gensFor 2102100 423 2102100
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2102100 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 2102100 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 2102100 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level300 : Covers 2102100 gs 300 :=
  enlarge_seeds (n:=25) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words300 : List (List Nat) := [[17, 53], [37, 73]]
theorem level14700 : Covers 2102100 gs 14700 :=
  enlarge_seeds (n:=49) (ws:=words300) level300 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words14700 : List (List Nat) := [[61, 241], [29, 37, 137]]
theorem level161700 : Covers 2102100 gs 161700 :=
  enlarge_seeds (n:=11) (ws:=words14700) level14700 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words161700 : List (List Nat) := [[109, 131, 419]]
theorem level2102100 : Covers 2102100 gs 2102100 :=
  enlarge_seeds (n:=13) (ws:=words161700) level161700 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2102100 423 = true := check_of_cover (by decide) level2102100
#print axioms fallback
end Q2102100
namespace Q2106720
def allowed : List Nat := [13, 17, 23, 31, 37, 41, 43, 53, 67, 73, 97, 109, 167, 191, 227, 257, 281, 313, 353]
abbrev gs := gensFor 2106720 423 2106720
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2106720 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [23]]
theorem level32 : Covers 2106720 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words32 : List (List Nat) := [[97], [257]]
theorem level288 : Covers 2106720 gs 288 :=
  enlarge_seeds (n:=9) (ws:=words32) level32 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words288 : List (List Nat) := [[17, 17], [37, 109]]
theorem level1440 : Covers 2106720 gs 1440 :=
  enlarge_seeds (n:=5) (ws:=words288) level288 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1440 : List (List Nat) := [[43, 67], [41, 281]]
theorem level10080 : Covers 2106720 gs 10080 :=
  enlarge_seeds (n:=7) (ws:=words1440) level1440 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words10080 : List (List Nat) := [[257, 353], [31, 53, 227]]
theorem level110880 : Covers 2106720 gs 110880 :=
  enlarge_seeds (n:=11) (ws:=words10080) level10080 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words110880 : List (List Nat) := [[13, 109, 313], [73, 167, 191]]
theorem level2106720 : Covers 2106720 gs 2106720 :=
  enlarge_seeds (n:=19) (ws:=words110880) level110880 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2106720 423 = true := check_of_cover (by decide) level2106720
#print axioms fallback
end Q2106720
namespace Q2102730
def allowed : List Nat := [11, 13, 23, 37, 47, 61, 71, 109, 127, 149, 157, 193, 211, 239]
abbrev gs := gensFor 2102730 423 2102730
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2102730 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2102730 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 2102730 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 2102730 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level210 : Covers 2102730 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level3570 : Covers 2102730 gs 3570 :=
  enlarge_seeds (n:=17) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3570 : List (List Nat) := [[37, 193], [11, 23, 127]]
theorem level67830 : Covers 2102730 gs 67830 :=
  enlarge_seeds (n:=19) (ws:=words3570) level3570 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words67830 : List (List Nat) := [[71, 109, 149], [47, 157, 239]]
theorem level2102730 : Covers 2102730 gs 2102730 :=
  enlarge_seeds (n:=31) (ws:=words67830) level67830 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2102730 423 = true := check_of_cover (by decide) level2102730
#print axioms fallback
end Q2102730
namespace Q2132130
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 97, 151, 211, 239, 277]
abbrev gs := gensFor 2132130 424 2132130
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2132130 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2132130 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 2132130 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 2132130 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2132130 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 2132130 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level30030 : Covers 2132130 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[37, 43, 151], [19, 97, 277]]
theorem level2132130 : Covers 2132130 gs 2132130 :=
  enlarge_seeds (n:=71) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2132130 424 = true := check_of_cover (by decide) level2132130
#print axioms fallback
end Q2132130
namespace Q2120580
def allowed : List Nat := [13, 19, 29, 53, 71, 89, 109, 151, 173, 193, 227, 229, 233, 251, 257, 277, 281, 349, 353, 409]
abbrev gs := gensFor 2120580 424 2120580
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2120580 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 2120580 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[13], [29]]
theorem level324 : Covers 2120580 gs 324 :=
  enlarge_seeds (n:=81) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words324 : List (List Nat) := [[13, 349]]
theorem level1620 : Covers 2120580 gs 1620 :=
  enlarge_seeds (n:=5) (ws:=words324) level324 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1620 : List (List Nat) := [[71, 251], [193, 277]]
theorem level11340 : Covers 2120580 gs 11340 :=
  enlarge_seeds (n:=7) (ws:=words1620) level1620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words11340 : List (List Nat) := [[257, 353], [53, 53, 109]]
theorem level124740 : Covers 2120580 gs 124740 :=
  enlarge_seeds (n:=11) (ws:=words11340) level11340 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words124740 : List (List Nat) := [[173, 229, 233], [89, 281, 409], [151, 227, 353]]
theorem level2120580 : Covers 2120580 gs 2120580 :=
  enlarge_seeds (n:=17) (ws:=words124740) level124740 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2120580 424 = true := check_of_cover (by decide) level2120580
#print axioms fallback
end Q2120580
namespace Q2125200
def allowed : List Nat := [13, 17, 19, 31, 37, 79, 97, 107, 113, 271, 277, 317]
abbrev gs := gensFor 2125200 424 2125200
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2125200 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level16 : Covers 2125200 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 2125200 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words48 : List (List Nat) := [[97]]
theorem level1200 : Covers 2125200 gs 1200 :=
  enlarge_seeds (n:=25) (ws:=words48) level48 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1200 : List (List Nat) := [[13, 277]]
theorem level8400 : Covers 2125200 gs 8400 :=
  enlarge_seeds (n:=7) (ws:=words1200) level1200 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8400 : List (List Nat) := [[31, 271]]
theorem level92400 : Covers 2125200 gs 92400 :=
  enlarge_seeds (n:=11) (ws:=words8400) level8400 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words92400 : List (List Nat) := [[13, 17, 37, 113], [79, 107, 317]]
theorem level2125200 : Covers 2125200 gs 2125200 :=
  enlarge_seeds (n:=23) (ws:=words92400) level92400 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2125200 424 = true := check_of_cover (by decide) level2125200
#print axioms fallback
end Q2125200
namespace Q2134860
def allowed : List Nat := [11, 29, 37, 43, 47, 61, 67, 127, 157, 163, 239, 421]
abbrev gs := gensFor 2134860 424 2134860
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2134860 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 2134860 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 2134860 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 2134860 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 2134860 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [29, 29]]
theorem level5460 : Covers 2134860 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5460 : List (List Nat) := [[43, 127], [67, 163]]
theorem level92820 : Covers 2134860 gs 92820 :=
  enlarge_seeds (n:=17) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words92820 : List (List Nat) := [[47, 157, 239]]
theorem level2134860 : Covers 2134860 gs 2134860 :=
  enlarge_seeds (n:=23) (ws:=words92820) level92820 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2134860 424 = true := check_of_cover (by decide) level2134860
#print axioms fallback
end Q2134860
namespace Q2126670
def allowed : List Nat := [11, 31, 37, 43, 67, 127, 131, 163, 211, 281, 421]
abbrev gs := gensFor 2126670 424 2126670
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2126670 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2126670 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 2126670 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[37]]
theorem level30 : Covers 2126670 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2126670 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 2126670 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem level51870 : Covers 2126670 gs 51870 :=
  enlarge_seeds (n:=19) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words51870 : List (List Nat) := [[31, 131, 281]]
theorem level2126670 : Covers 2126670 gs 2126670 :=
  enlarge_seeds (n:=41) (ws:=words51870) level51870 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2126670 424 = true := check_of_cover (by decide) level2126670
#print axioms fallback
end Q2126670
namespace Q2114970
def allowed : List Nat := [7, 19, 23, 31, 37, 47, 53, 61, 97, 109, 211, 277, 331, 401]
abbrev gs := gensFor 2114970 424 2114970
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2114970 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2114970 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 2114970 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 2114970 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level330 : Covers 2114970 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words330 : List (List Nat) := [[331]]
theorem level4290 : Covers 2114970 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4290 : List (List Nat) := [[61, 211], [31, 47, 53]]
theorem level72930 : Covers 2114970 gs 72930 :=
  enlarge_seeds (n:=17) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words72930 : List (List Nat) := [[19, 97, 277], [7, 31, 37, 109], [7, 23, 61, 401]]
theorem level2114970 : Covers 2114970 gs 2114970 :=
  enlarge_seeds (n:=29) (ws:=words72930) level72930 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2114970 424 = true := check_of_cover (by decide) level2114970
#print axioms fallback
end Q2114970
namespace Q2162160
def allowed : List Nat := [17, 19, 23, 29, 41, 43, 71, 97, 137, 149, 157, 173, 269, 271, 293, 317]
abbrev gs := gensFor 2162160 425 2162160
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2162160 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19], [23]]
theorem level16 : Covers 2162160 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[17], [97]]
theorem level432 : Covers 2162160 gs 432 :=
  enlarge_seeds (n:=27) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words432 : List (List Nat) := [[41, 137]]
theorem level2160 : Covers 2162160 gs 2160 :=
  enlarge_seeds (n:=5) (ws:=words432) level432 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2160 : List (List Nat) := [[29, 149], [293, 317]]
theorem level15120 : Covers 2162160 gs 15120 :=
  enlarge_seeds (n:=7) (ws:=words2160) level2160 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words15120 : List (List Nat) := [[19, 23, 173], [19, 71, 269]]
theorem level166320 : Covers 2162160 gs 166320 :=
  enlarge_seeds (n:=11) (ws:=words15120) level15120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words166320 : List (List Nat) := [[43, 157, 271], [17, 19, 19, 29, 157]]
theorem level2162160 : Covers 2162160 gs 2162160 :=
  enlarge_seeds (n:=13) (ws:=words166320) level166320 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2162160 425 = true := check_of_cover (by decide) level2162160
#print axioms fallback
end Q2162160
namespace Q2159850
def allowed : List Nat := [13, 19, 23, 29, 31, 79, 107, 109, 137, 151, 191, 271, 373]
abbrev gs := gensFor 2159850 425 2159850
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2159850 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2159850 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 2159850 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level150 : Covers 2159850 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[151], [19, 79]]
theorem level1050 : Covers 2159850 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1050 : List (List Nat) := [[23, 137], [31, 271]]
theorem level127050 : Covers 2159850 gs 127050 :=
  enlarge_seeds (n:=121) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words127050 : List (List Nat) := [[29, 29, 79, 109], [107, 191, 373]]
theorem level2159850 : Covers 2159850 gs 2159850 :=
  enlarge_seeds (n:=17) (ws:=words127050) level127050 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2159850 425 = true := check_of_cover (by decide) level2159850
#print axioms fallback
end Q2159850
namespace Q2150610
def allowed : List Nat := [13, 17, 31, 41, 43, 53, 61, 149, 251]
abbrev gs := gensFor 2150610 425 2150610
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2150610 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2150610 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 2150610 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 2150610 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level10290 : Covers 2150610 gs 10290 :=
  enlarge_seeds (n:=343) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words10290 : List (List Nat) := [[41, 251]]
theorem level113190 : Covers 2150610 gs 113190 :=
  enlarge_seeds (n:=11) (ws:=words10290) level10290 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words113190 : List (List Nat) := [[43, 53, 149]]
theorem level2150610 : Covers 2150610 gs 2150610 :=
  enlarge_seeds (n:=19) (ws:=words113190) level113190 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2150610 425 = true := check_of_cover (by decide) level2150610
#print axioms fallback
end Q2150610
namespace Q2178330
def allowed : List Nat := [13, 17, 29, 31, 61, 67, 83, 137, 167, 211, 239, 271]
abbrev gs := gensFor 2178330 425 2178330
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2178330 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2178330 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 2178330 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 2178330 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2178330 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 2178330 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem level53130 : Covers 2178330 gs 53130 :=
  enlarge_seeds (n:=23) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words53130 : List (List Nat) := [[13, 61, 67], [83, 137, 271]]
theorem level2178330 : Covers 2178330 gs 2178330 :=
  enlarge_seeds (n:=41) (ws:=words53130) level53130 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2178330 425 = true := check_of_cover (by decide) level2178330
#print axioms fallback
end Q2178330
namespace Q2192190
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 97, 151, 211, 239, 277]
abbrev gs := gensFor 2192190 426 2192190
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2192190 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2192190 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 2192190 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 2192190 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2192190 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 2192190 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level30030 : Covers 2192190 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[37, 43, 151], [19, 97, 277]]
theorem level2192190 : Covers 2192190 gs 2192190 :=
  enlarge_seeds (n:=73) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2192190 426 = true := check_of_cover (by decide) level2192190
#print axioms fallback
end Q2192190
namespace Q2199120
def allowed : List Nat := [13, 19, 31, 37, 47, 59, 73, 83, 97, 113, 167, 191, 241, 347, 349]
abbrev gs := gensFor 2199120 426 2199120
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2199120 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level16 : Covers 2199120 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[113]]
theorem level48 : Covers 2199120 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words48 : List (List Nat) := [[97]]
theorem level240 : Covers 2199120 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words240 : List (List Nat) := [[241]]
theorem level11760 : Covers 2199120 gs 11760 :=
  enlarge_seeds (n:=49) (ws:=words240) level240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words11760 : List (List Nat) := [[31, 47, 113], [37, 59, 167]]
theorem level129360 : Covers 2199120 gs 129360 :=
  enlarge_seeds (n:=11) (ws:=words11760) level11760 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words129360 : List (List Nat) := [[13, 13, 83, 83], [73, 167, 191], [47, 347, 349]]
theorem level2199120 : Covers 2199120 gs 2199120 :=
  enlarge_seeds (n:=17) (ws:=words129360) level129360 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2199120 426 = true := check_of_cover (by decide) level2199120
#print axioms fallback
end Q2199120
namespace Q2194500
def allowed : List Nat := [13, 17, 23, 37, 53, 101, 109, 113, 353, 379, 401]
abbrev gs := gensFor 2194500 426 2194500
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2194500 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[23]]
theorem level4 : Covers 2194500 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 2194500 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level1500 : Covers 2194500 gs 1500 :=
  enlarge_seeds (n:=125) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1500 : List (List Nat) := [[17, 353], [101, 401]]
theorem level10500 : Covers 2194500 gs 10500 :=
  enlarge_seeds (n:=7) (ws:=words1500) level1500 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words10500 : List (List Nat) := [[17, 17, 109]]
theorem level115500 : Covers 2194500 gs 115500 :=
  enlarge_seeds (n:=11) (ws:=words10500) level10500 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words115500 : List (List Nat) := [[23, 53, 379], [13, 17, 37, 113]]
theorem level2194500 : Covers 2194500 gs 2194500 :=
  enlarge_seeds (n:=19) (ws:=words115500) level115500 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2194500 426 = true := check_of_cover (by decide) level2194500
#print axioms fallback
end Q2194500
namespace Q2181270
def allowed : List Nat := [11, 19, 31, 37, 43, 53, 67, 71, 97, 127, 163, 211, 277, 421]
abbrev gs := gensFor 2181270 426 2181270
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2181270 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2181270 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 2181270 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 2181270 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2181270 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 2181270 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem level46410 : Covers 2181270 gs 46410 :=
  enlarge_seeds (n:=17) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words46410 : List (List Nat) := [[37, 53, 71], [19, 97, 277]]
theorem level2181270 : Covers 2181270 gs 2181270 :=
  enlarge_seeds (n:=47) (ws:=words46410) level46410 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2181270 426 = true := check_of_cover (by decide) level2181270
#print axioms fallback
end Q2181270
namespace Q2222220
def allowed : List Nat := [17, 19, 23, 31, 61, 73, 83, 131, 167, 199, 263, 281, 409, 421]
abbrev gs := gensFor 2222220 427 2222220
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2222220 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 2222220 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 2222220 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[73]]
theorem level60 : Covers 2222220 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 2222220 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [19, 199]]
theorem level4620 : Covers 2222220 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem level60060 : Covers 2222220 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60060 : List (List Nat) := [[23, 83, 409], [31, 131, 281]]
theorem level2222220 : Covers 2222220 gs 2222220 :=
  enlarge_seeds (n:=37) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2222220 427 = true := check_of_cover (by decide) level2222220
#print axioms fallback
end Q2222220
namespace Q2252250
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 43, 71, 109, 157]
abbrev gs := gensFor 2252250 427 2252250
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2252250 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2252250 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17], [23]]
theorem level18 : Covers 2252250 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level2250 : Covers 2252250 gs 2250 :=
  enlarge_seeds (n:=125) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2250 : List (List Nat) := [[43, 157]]
theorem level15750 : Covers 2252250 gs 15750 :=
  enlarge_seeds (n:=7) (ws:=words2250) level2250 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words15750 : List (List Nat) := [[17, 17, 109]]
theorem level173250 : Covers 2252250 gs 173250 :=
  enlarge_seeds (n:=11) (ws:=words15750) level15750 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words173250 : List (List Nat) := [[19, 29, 31, 71]]
theorem level2252250 : Covers 2252250 gs 2252250 :=
  enlarge_seeds (n:=13) (ws:=words173250) level173250 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2252250 427 = true := check_of_cover (by decide) level2252250
#print axioms fallback
end Q2252250
namespace Q2238390
def allowed : List Nat := [13, 23, 29, 37, 47, 83, 97, 151, 181, 239, 271]
abbrev gs := gensFor 2238390 427 2238390
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2238390 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2238390 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [23]]
theorem level18 : Covers 2238390 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[37]]
theorem level90 : Covers 2238390 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 2238390 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level6930 : Covers 2238390 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[29, 239]]
theorem level117810 : Covers 2238390 gs 117810 :=
  enlarge_seeds (n:=17) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words117810 : List (List Nat) := [[47, 83, 151]]
theorem level2238390 : Covers 2238390 gs 2238390 :=
  enlarge_seeds (n:=19) (ws:=words117810) level117810 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2238390 427 = true := check_of_cover (by decide) level2238390
#print axioms fallback
end Q2238390
namespace Q2227680
def allowed : List Nat := [11, 23, 37, 43, 47, 67, 97, 109, 131, 167, 257, 353]
abbrev gs := gensFor 2227680 427 2227680
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2227680 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [23]]
theorem level32 : Covers 2227680 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words32 : List (List Nat) := [[97], [257]]
theorem level288 : Covers 2227680 gs 288 :=
  enlarge_seeds (n:=9) (ws:=words32) level32 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words288 : List (List Nat) := [[37, 109]]
theorem level1440 : Covers 2227680 gs 1440 :=
  enlarge_seeds (n:=5) (ws:=words288) level288 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1440 : List (List Nat) := [[11, 131], [43, 67]]
theorem level10080 : Covers 2227680 gs 10080 :=
  enlarge_seeds (n:=7) (ws:=words1440) level1440 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words10080 : List (List Nat) := [[257, 353]]
theorem level131040 : Covers 2227680 gs 131040 :=
  enlarge_seeds (n:=13) (ws:=words10080) level10080 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words131040 : List (List Nat) := [[37, 37, 47, 167]]
theorem level2227680 : Covers 2227680 gs 2227680 :=
  enlarge_seeds (n:=17) (ws:=words131040) level131040 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2227680 427 = true := check_of_cover (by decide) level2227680
#print axioms fallback
end Q2227680
namespace Q2230410
def allowed : List Nat := [11, 29, 31, 37, 41, 67, 131, 163, 211, 281, 349, 421]
abbrev gs := gensFor 2230410 427 2230410
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2230410 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2230410 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 2230410 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[37]]
theorem level30 : Covers 2230410 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2230410 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 2230410 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[67, 163]]
theorem level51870 : Covers 2230410 gs 51870 :=
  enlarge_seeds (n:=19) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words51870 : List (List Nat) := [[29, 41, 349], [31, 131, 281]]
theorem level2230410 : Covers 2230410 gs 2230410 :=
  enlarge_seeds (n:=43) (ws:=words51870) level51870 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2230410 427 = true := check_of_cover (by decide) level2230410
#print axioms fallback
end Q2230410
namespace Q2282280
def allowed : List Nat := [17, 23, 29, 31, 37, 43, 73, 127, 137, 151, 241, 263, 271, 359, 419]
abbrev gs := gensFor 2282280 428 2282280
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2282280 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[23], [29]]
theorem level8 : Covers 2282280 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 2282280 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 2282280 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[241]]
theorem level840 : Covers 2282280 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words840 : List (List Nat) := [[29, 29], [31, 271]]
theorem level9240 : Covers 2282280 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words9240 : List (List Nat) := [[17, 31, 263], [419, 419]]
theorem level120120 : Covers 2282280 gs 120120 :=
  enlarge_seeds (n:=13) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120120 : List (List Nat) := [[37, 43, 151], [127, 137, 359]]
theorem level2282280 : Covers 2282280 gs 2282280 :=
  enlarge_seeds (n:=19) (ws:=words120120) level120120 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2282280 428 = true := check_of_cover (by decide) level2282280
#print axioms fallback
end Q2282280
namespace Q2277660
def allowed : List Nat := [13, 19, 41, 59, 61, 79, 83, 97, 167, 263, 421]
abbrev gs := gensFor 2277660 428 2277660
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2277660 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 2277660 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[41]]
theorem level12 : Covers 2277660 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 2277660 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 2277660 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [13, 97]]
theorem level4620 : Covers 2277660 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167]]
theorem level78540 : Covers 2277660 gs 78540 :=
  enlarge_seeds (n:=17) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words78540 : List (List Nat) := [[19, 19, 59, 59], [13, 41, 79, 263]]
theorem level2277660 : Covers 2277660 gs 2277660 :=
  enlarge_seeds (n:=29) (ws:=words78540) level78540 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2277660 428 = true := check_of_cover (by decide) level2277660
#print axioms fallback
end Q2277660
namespace Q2284590
def allowed : List Nat := [13, 17, 29, 31, 61, 67, 83, 167, 211, 239]
abbrev gs := gensFor 2284590 428 2284590
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2284590 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2284590 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 2284590 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 2284590 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2284590 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 2284590 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem level53130 : Covers 2284590 gs 53130 :=
  enlarge_seeds (n:=23) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words53130 : List (List Nat) := [[13, 61, 67]]
theorem level2284590 : Covers 2284590 gs 2284590 :=
  enlarge_seeds (n:=43) (ws:=words53130) level53130 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2284590 428 = true := check_of_cover (by decide) level2284590
#print axioms fallback
end Q2284590
namespace Q2260830
def allowed : List Nat := [7, 19, 23, 29, 61, 79, 97, 191, 211, 277, 317, 331]
abbrev gs := gensFor 2260830 428 2260830
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2260830 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2260830 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 2260830 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 2260830 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level330 : Covers 2260830 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words330 : List (List Nat) := [[331]]
theorem level4290 : Covers 2260830 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4290 : List (List Nat) := [[61, 211], [7, 29, 317]]
theorem level72930 : Covers 2260830 gs 72930 :=
  enlarge_seeds (n:=17) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words72930 : List (List Nat) := [[29, 79, 191], [19, 97, 277]]
theorem level2260830 : Covers 2260830 gs 2260830 :=
  enlarge_seeds (n:=31) (ws:=words72930) level72930 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2260830 428 = true := check_of_cover (by decide) level2260830
#print axioms fallback
end Q2260830
namespace Q2312310
def allowed : List Nat := [17, 19, 31, 37, 41, 59, 61, 157, 173, 251, 277, 389, 409]
abbrev gs := gensFor 2312310 429 2312310
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2312310 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2312310 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 2312310 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 2312310 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level1470 : Covers 2312310 gs 1470 :=
  enlarge_seeds (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1470 : List (List Nat) := [[17, 173], [41, 251]]
theorem level177870 : Covers 2312310 gs 177870 :=
  enlarge_seeds (n:=121) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words177870 : List (List Nat) := [[31, 59, 389], [157, 277, 409]]
theorem level2312310 : Covers 2312310 gs 2312310 :=
  enlarge_seeds (n:=13) (ws:=words177870) level177870 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2312310 429 = true := check_of_cover (by decide) level2312310
#print axioms fallback
end Q2312310
namespace Q2316930
def allowed : List Nat := [13, 19, 23, 29, 31, 97, 173, 211, 227, 239, 277]
abbrev gs := gensFor 2316930 429 2316930
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2316930 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2316930 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 2316930 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 2316930 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2316930 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 2316930 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level39270 : Covers 2316930 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words39270 : List (List Nat) := [[173, 227], [19, 97, 277]]
theorem level2316930 : Covers 2316930 gs 2316930 :=
  enlarge_seeds (n:=59) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2316930 429 = true := check_of_cover (by decide) level2316930
#print axioms fallback
end Q2316930
namespace Q2326170
def allowed : List Nat := [13, 17, 29, 31, 43, 59, 173, 211, 239, 419]
abbrev gs := gensFor 2326170 429 2326170
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2326170 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2326170 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 2326170 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 2326170 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2326170 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 2326170 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level43890 : Covers 2326170 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words43890 : List (List Nat) := [[419, 419], [43, 59, 173]]
theorem level2326170 : Covers 2326170 gs 2326170 :=
  enlarge_seeds (n:=53) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2326170 429 = true := check_of_cover (by decide) level2326170
#print axioms fallback
end Q2326170
namespace Q2323230
def allowed : List Nat := [11, 19, 31, 41, 43, 127, 137, 211, 251, 313, 421]
abbrev gs := gensFor 2323230 429 2323230
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2323230 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2323230 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 2323230 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [43]]
theorem level30 : Covers 2323230 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2323230 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 2323230 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127]]
theorem level62790 : Covers 2323230 gs 62790 :=
  enlarge_seeds (n:=23) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words62790 : List (List Nat) := [[41, 137, 313], [41, 251, 421]]
theorem level2323230 : Covers 2323230 gs 2323230 :=
  enlarge_seeds (n:=37) (ws:=words62790) level62790 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2323230 429 = true := check_of_cover (by decide) level2323230
#print axioms fallback
end Q2323230
namespace Q2372370
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 43, 83, 151, 211, 239, 409]
abbrev gs := gensFor 2372370 430 2372370
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2372370 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2372370 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 2372370 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 2372370 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2372370 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 2372370 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level30030 : Covers 2372370 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[37, 43, 151], [23, 83, 409]]
theorem level2372370 : Covers 2372370 gs 2372370 :=
  enlarge_seeds (n:=79) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2372370 430 = true := check_of_cover (by decide) level2372370
#print axioms fallback
end Q2372370
namespace Q2342340
def allowed : List Nat := [17, 19, 29, 31, 37, 83, 167, 181, 199, 263]
abbrev gs := gensFor 2342340 430 2342340
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2342340 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 2342340 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17], [29]]
theorem level36 : Covers 2342340 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 2342340 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180 : List (List Nat) := [[181], [19, 19]]
theorem level1260 : Covers 2342340 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1260 : List (List Nat) := [[19, 199]]
theorem level13860 : Covers 2342340 gs 13860 :=
  enlarge_seeds (n:=11) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words13860 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem level2342340 : Covers 2342340 gs 2342340 :=
  enlarge_seeds (n:=169) (ws:=words13860) level13860 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2342340 430 = true := check_of_cover (by decide) level2342340
#print axioms fallback
end Q2342340
namespace Q2356200
def allowed : List Nat := [13, 19, 31, 41, 43, 73, 83, 103, 109, 277, 367, 383, 397]
abbrev gs := gensFor 2356200 430 2356200
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2356200 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level8 : Covers 2356200 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level72 : Covers 2356200 gs 72 :=
  enlarge_seeds (n:=9) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level1800 : Covers 2356200 gs 1800 :=
  enlarge_seeds (n:=25) (ws:=words72) level72 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1800 : List (List Nat) := [[13, 277]]
theorem level12600 : Covers 2356200 gs 12600 :=
  enlarge_seeds (n:=7) (ws:=words1800) level1800 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12600 : List (List Nat) := [[103, 367], [31, 43, 397]]
theorem level138600 : Covers 2356200 gs 138600 :=
  enlarge_seeds (n:=11) (ws:=words12600) level12600 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words138600 : List (List Nat) := [[83, 109, 383]]
theorem level2356200 : Covers 2356200 gs 2356200 :=
  enlarge_seeds (n:=17) (ws:=words138600) level138600 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2356200 430 = true := check_of_cover (by decide) level2356200
#print axioms fallback
end Q2356200
namespace Q2370060
def allowed : List Nat := [13, 17, 23, 31, 53, 71, 83, 109, 173, 229, 233, 251, 257, 349, 353]
abbrev gs := gensFor 2370060 430 2370060
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2370060 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[23]]
theorem level4 : Covers 2370060 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level324 : Covers 2370060 gs 324 :=
  enlarge_seeds (n:=81) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words324 : List (List Nat) := [[13, 349]]
theorem level1620 : Covers 2370060 gs 1620 :=
  enlarge_seeds (n:=5) (ws:=words324) level324 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1620 : List (List Nat) := [[71, 251], [17, 31, 83]]
theorem level11340 : Covers 2370060 gs 11340 :=
  enlarge_seeds (n:=7) (ws:=words1620) level1620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words11340 : List (List Nat) := [[257, 353], [53, 53, 109]]
theorem level124740 : Covers 2370060 gs 124740 :=
  enlarge_seeds (n:=11) (ws:=words11340) level11340 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words124740 : List (List Nat) := [[173, 229, 233]]
theorem level2370060 : Covers 2370060 gs 2370060 :=
  enlarge_seeds (n:=19) (ws:=words124740) level124740 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2370060 430 = true := check_of_cover (by decide) level2370060
#print axioms fallback
end Q2370060
namespace Q2363790
def allowed : List Nat := [7, 17, 31, 61, 131, 181, 193, 211, 331]
abbrev gs := gensFor 2363790 430 2363790
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2363790 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2363790 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 2363790 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 2363790 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level330 : Covers 2363790 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words330 : List (List Nat) := [[331]]
theorem level4290 : Covers 2363790 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4290 : List (List Nat) := [[61, 211], [131, 131]]
theorem level81510 : Covers 2363790 gs 81510 :=
  enlarge_seeds (n:=19) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words81510 : List (List Nat) := [[7, 181, 193]]
theorem level2363790 : Covers 2363790 gs 2363790 :=
  enlarge_seeds (n:=29) (ws:=words81510) level81510 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2363790 430 = true := check_of_cover (by decide) level2363790
#print axioms fallback
end Q2363790
namespace Q2348346
def allowed : List Nat := [5, 19, 37, 41, 43, 97, 127, 179, 277, 293, 397]
abbrev gs := gensFor 2348346 430 2348346
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2348346 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2348346 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 2348346 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19]]
theorem level42 : Covers 2348346 gs 42 :=
  enlarge_seeds (n:=7) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words42 : List (List Nat) := [[43], [127]]
theorem level462 : Covers 2348346 gs 462 :=
  enlarge_seeds (n:=11) (ws:=words42) level42 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words462 : List (List Nat) := [[5, 5, 37]]
theorem level6006 : Covers 2348346 gs 6006 :=
  enlarge_seeds (n:=13) (ws:=words462) level462 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6006 : List (List Nat) := [[41, 293]]
theorem level102102 : Covers 2348346 gs 102102 :=
  enlarge_seeds (n:=17) (ws:=words6006) level6006 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words102102 : List (List Nat) := [[19, 97, 277], [5, 5, 5, 179, 397]]
theorem level2348346 : Covers 2348346 gs 2348346 :=
  enlarge_seeds (n:=23) (ws:=words102102) level102102 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2348346 430 = true := check_of_cover (by decide) level2348346
#print axioms fallback
end Q2348346
namespace Q2402400
def allowed : List Nat := [17, 19, 23, 41, 53, 59, 67, 97, 257, 307, 317, 379]
abbrev gs := gensFor 2402400 431 2402400
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2402400 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[17], [19], [23]]
theorem level32 : Covers 2402400 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words32 : List (List Nat) := [[257]]
theorem level96 : Covers 2402400 gs 96 :=
  enlarge_seeds (n:=3) (ws:=words32) level32 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words96 : List (List Nat) := [[97]]
theorem level2400 : Covers 2402400 gs 2400 :=
  enlarge_seeds (n:=25) (ws:=words96) level96 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2400 : List (List Nat) := [[19, 379]]
theorem level16800 : Covers 2402400 gs 16800 :=
  enlarge_seeds (n:=7) (ws:=words2400) level2400 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16800 : List (List Nat) := [[53, 317], [17, 59, 67]]
theorem level184800 : Covers 2402400 gs 184800 :=
  enlarge_seeds (n:=11) (ws:=words16800) level16800 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words184800 : List (List Nat) := [[17, 19, 41, 307]]
theorem level2402400 : Covers 2402400 gs 2402400 :=
  enlarge_seeds (n:=13) (ws:=words184800) level184800 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2402400 431 = true := check_of_cover (by decide) level2402400
#print axioms fallback
end Q2402400
namespace Q2395470
def allowed : List Nat := [13, 19, 23, 29, 31, 97, 173, 211, 227, 239, 277]
abbrev gs := gensFor 2395470 431 2395470
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2395470 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2395470 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 2395470 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 2395470 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2395470 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 2395470 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level39270 : Covers 2395470 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words39270 : List (List Nat) := [[173, 227], [19, 97, 277]]
theorem level2395470 : Covers 2395470 gs 2395470 :=
  enlarge_seeds (n:=61) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2395470 431 = true := check_of_cover (by decide) level2395470
#print axioms fallback
end Q2395470
namespace Q2413950
def allowed : List Nat := [13, 17, 23, 31, 53, 59, 107, 137, 151, 157, 191, 239, 271, 277, 373, 409]
abbrev gs := gensFor 2413950 431 2413950
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2413950 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2413950 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 2413950 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level150 : Covers 2413950 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[151], [17, 53]]
theorem level1050 : Covers 2413950 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1050 : List (List Nat) := [[23, 137], [31, 271]]
theorem level127050 : Covers 2413950 gs 127050 :=
  enlarge_seeds (n:=121) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words127050 : List (List Nat) := [[107, 191, 373], [17, 53, 59, 239], [157, 277, 409]]
theorem level2413950 : Covers 2413950 gs 2413950 :=
  enlarge_seeds (n:=19) (ws:=words127050) level127050 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2413950 431 = true := check_of_cover (by decide) level2413950
#print axioms fallback
end Q2413950
namespace Q2386020
def allowed : List Nat := [11, 17, 29, 31, 37, 41, 43, 61, 67, 127, 131, 163, 281, 349, 421]
abbrev gs := gensFor 2386020 431 2386020
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2386020 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 2386020 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 2386020 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 2386020 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 2386020 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [29, 29]]
theorem level5460 : Covers 2386020 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5460 : List (List Nat) := [[43, 127], [67, 163]]
theorem level103740 : Covers 2386020 gs 103740 :=
  enlarge_seeds (n:=19) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words103740 : List (List Nat) := [[29, 41, 349], [31, 131, 281]]
theorem level2386020 : Covers 2386020 gs 2386020 :=
  enlarge_seeds (n:=23) (ws:=words103740) level103740 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2386020 431 = true := check_of_cover (by decide) level2386020
#print axioms fallback
end Q2386020
namespace Q2381190
def allowed : List Nat := [11, 13, 31, 37, 61, 193, 211, 331]
abbrev gs := gensFor 2381190 431 2381190
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2381190 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2381190 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 2381190 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 2381190 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2381190 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level3570 : Covers 2381190 gs 3570 :=
  enlarge_seeds (n:=17) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3570 : List (List Nat) := [[37, 193]]
theorem level82110 : Covers 2381190 gs 82110 :=
  enlarge_seeds (n:=23) (ws:=words3570) level3570 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words82110 : List (List Nat) := [[61, 61, 331]]
theorem level2381190 : Covers 2381190 gs 2381190 :=
  enlarge_seeds (n:=29) (ws:=words82110) level82110 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2381190 431 = true := check_of_cover (by decide) level2381190
#print axioms fallback
end Q2381190
namespace Q2432430
def allowed : List Nat := [17, 23, 29, 31, 41, 61, 73, 83, 131, 167, 211, 317, 347, 419]
abbrev gs := gensFor 2432430 432 2432430
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2432430 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2432430 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17], [23]]
theorem level486 : Covers 2432430 gs 486 :=
  enlarge_seeds (n:=243) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words486 : List (List Nat) := [[41, 83]]
theorem level2430 : Covers 2432430 gs 2430 :=
  enlarge_seeds (n:=5) (ws:=words486) level486 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2430 : List (List Nat) := [[23, 317], [29, 419]]
theorem level17010 : Covers 2432430 gs 17010 :=
  enlarge_seeds (n:=7) (ws:=words2430) level2430 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words17010 : List (List Nat) := [[23, 31, 167]]
theorem level187110 : Covers 2432430 gs 187110 :=
  enlarge_seeds (n:=11) (ws:=words17010) level17010 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words187110 : List (List Nat) := [[23, 211, 347], [17, 61, 73, 131]]
theorem level2432430 : Covers 2432430 gs 2432430 :=
  enlarge_seeds (n:=13) (ws:=words187110) level187110 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2432430 432 = true := check_of_cover (by decide) level2432430
#print axioms fallback
end Q2432430
namespace Q2434740
def allowed : List Nat := [13, 19, 29, 41, 59, 61, 71, 83, 97, 167, 223, 421]
abbrev gs := gensFor 2434740 432 2434740
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2434740 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 2434740 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 2434740 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 2434740 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 2434740 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [13, 97]]
theorem level4620 : Covers 2434740 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167]]
theorem level78540 : Covers 2434740 gs 78540 :=
  enlarge_seeds (n:=17) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words78540 : List (List Nat) := [[19, 19, 59, 59], [29, 29, 41, 41], [13, 29, 71, 223]]
theorem level2434740 : Covers 2434740 gs 2434740 :=
  enlarge_seeds (n:=31) (ws:=words78540) level78540 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2434740 432 = true := check_of_cover (by decide) level2434740
#print axioms fallback
end Q2434740
namespace Q2437890
def allowed : List Nat := [11, 29, 31, 37, 41, 43, 67, 127, 163, 211, 349, 421]
abbrev gs := gensFor 2437890 432 2437890
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2437890 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2437890 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 2437890 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[37]]
theorem level30 : Covers 2437890 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2437890 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 2437890 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem level51870 : Covers 2437890 gs 51870 :=
  enlarge_seeds (n:=19) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words51870 : List (List Nat) := [[29, 41, 349]]
theorem level2437890 : Covers 2437890 gs 2437890 :=
  enlarge_seeds (n:=47) (ws:=words51870) level51870 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2437890 432 = true := check_of_cover (by decide) level2437890
#print axioms fallback
end Q2437890
namespace Q2454270
def allowed : List Nat := [11, 17, 19, 37, 43, 61, 67, 71, 127, 163, 211, 233, 269, 277, 421]
abbrev gs := gensFor 2454270 432 2454270
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2454270 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2454270 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 2454270 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 2454270 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level210 : Covers 2454270 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 2454270 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem level79170 : Covers 2454270 gs 79170 :=
  enlarge_seeds (n:=29) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words79170 : List (List Nat) := [[67, 71, 233], [17, 269, 277]]
theorem level2454270 : Covers 2454270 gs 2454270 :=
  enlarge_seeds (n:=31) (ws:=words79170) level79170 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2454270 432 = true := check_of_cover (by decide) level2454270
#print axioms fallback
end Q2454270
namespace Q2451570
def allowed : List Nat := [7, 13, 29, 31, 43, 47, 53, 61, 97, 101, 109, 181, 239, 311, 331]
abbrev gs := gensFor 2451570 432 2451570
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2451570 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2451570 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[29]]
theorem level6 : Covers 2451570 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 2451570 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level330 : Covers 2451570 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words330 : List (List Nat) := [[331], [29, 239]]
theorem level5610 : Covers 2451570 gs 5610 :=
  enlarge_seeds (n:=17) (ws:=words330) level330 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5610 : List (List Nat) := [[31, 181], [13, 47, 101]]
theorem level106590 : Covers 2451570 gs 106590 :=
  enlarge_seeds (n:=19) (ws:=words5610) level5610 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words106590 : List (List Nat) := [[53, 97, 311], [7, 7, 43, 97, 109]]
theorem level2451570 : Covers 2451570 gs 2451570 :=
  enlarge_seeds (n:=23) (ws:=words106590) level106590 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2451570 432 = true := check_of_cover (by decide) level2451570
#print axioms fallback
end Q2451570
namespace Q2462460
def allowed : List Nat := [17, 19, 31, 37, 43, 61, 83, 151, 167, 199, 263, 421]
abbrev gs := gensFor 2462460 433 2462460
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2462460 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 2462460 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 2462460 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 2462460 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 2462460 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [19, 199]]
theorem level4620 : Covers 2462460 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem level60060 : Covers 2462460 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60060 : List (List Nat) := [[37, 43, 151]]
theorem level2462460 : Covers 2462460 gs 2462460 :=
  enlarge_seeds (n:=41) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2462460 433 = true := check_of_cover (by decide) level2462460
#print axioms fallback
end Q2462460
namespace Q2492490
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 151, 211, 239]
abbrev gs := gensFor 2492490 433 2492490
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2492490 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2492490 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 2492490 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 2492490 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2492490 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 2492490 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level30030 : Covers 2492490 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[37, 43, 151]]
theorem level2492490 : Covers 2492490 gs 2492490 :=
  enlarge_seeds (n:=83) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2492490 433 = true := check_of_cover (by decide) level2492490
#print axioms fallback
end Q2492490
namespace Q2474010
def allowed : List Nat := [13, 23, 31, 73, 83, 101, 107, 109, 131, 137, 163, 167, 191, 271, 433]
abbrev gs := gensFor 2474010 433 2474010
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2474010 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2474010 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [23]]
theorem level54 : Covers 2474010 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level270 : Covers 2474010 gs 270 :=
  enlarge_seeds (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words270 : List (List Nat) := [[271]]
theorem level13230 : Covers 2474010 gs 13230 :=
  enlarge_seeds (n:=49) (ws:=words270) level270 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words13230 : List (List Nat) := [[101, 131], [23, 31, 167]]
theorem level145530 : Covers 2474010 gs 145530 :=
  enlarge_seeds (n:=11) (ws:=words13230) level13230 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words145530 : List (List Nat) := [[13, 13, 83, 83], [73, 167, 191], [13, 107, 137, 433]]
theorem level2474010 : Covers 2474010 gs 2474010 :=
  enlarge_seeds (n:=17) (ws:=words145530) level145530 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2474010 433 = true := check_of_cover (by decide) level2474010
#print axioms fallback
end Q2474010
namespace Q2497110
def allowed : List Nat := [13, 17, 29, 31, 61, 67, 83, 137, 167, 211, 239, 271]
abbrev gs := gensFor 2497110 433 2497110
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2497110 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2497110 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 2497110 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 2497110 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2497110 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 2497110 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem level53130 : Covers 2497110 gs 53130 :=
  enlarge_seeds (n:=23) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words53130 : List (List Nat) := [[13, 61, 67], [83, 137, 271]]
theorem level2497110 : Covers 2497110 gs 2497110 :=
  enlarge_seeds (n:=47) (ws:=words53130) level53130 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2497110 433 = true := check_of_cover (by decide) level2497110
#print axioms fallback
end Q2497110
namespace Q2478630
def allowed : List Nat := [13, 17, 19, 31, 59, 61, 83, 89, 103, 157, 167, 211, 421]
abbrev gs := gensFor 2478630 433 2478630
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2478630 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2478630 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 2478630 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 2478630 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2478630 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 2478630 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[83, 167], [103, 157]]
theorem level66990 : Covers 2478630 gs 66990 :=
  enlarge_seeds (n:=29) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words66990 : List (List Nat) := [[17, 17, 19, 61], [59, 89, 421]]
theorem level2478630 : Covers 2478630 gs 2478630 :=
  enlarge_seeds (n:=37) (ws:=words66990) level66990 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2478630 433 = true := check_of_cover (by decide) level2478630
#print axioms fallback
end Q2478630
namespace Q2459730
def allowed : List Nat := [11, 19, 23, 31, 37, 43, 67, 97, 127, 131, 163, 211, 277, 359, 383, 421]
abbrev gs := gensFor 2459730 433 2459730
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2459730 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2459730 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 2459730 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 2459730 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2459730 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 2459730 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem level46410 : Covers 2459730 gs 46410 :=
  enlarge_seeds (n:=17) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words46410 : List (List Nat) := [[19, 97, 277], [23, 163, 359], [37, 131, 383]]
theorem level2459730 : Covers 2459730 gs 2459730 :=
  enlarge_seeds (n:=53) (ws:=words46410) level46410 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2459730 433 = true := check_of_cover (by decide) level2459730
#print axioms fallback
end Q2459730
namespace Q2522520
def allowed : List Nat := [17, 19, 23, 41, 47, 67, 73, 97, 167, 191, 227, 239, 397]
abbrev gs := gensFor 2522520 434 2522520
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2522520 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19], [23]]
theorem level8 : Covers 2522520 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17], [41]]
theorem level72 : Covers 2522520 gs 72 :=
  enlarge_seeds (n:=9) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level360 : Covers 2522520 gs 360 :=
  enlarge_seeds (n:=5) (ws:=words72) level72 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words360 : List (List Nat) := [[19, 19], [23, 47]]
theorem level17640 : Covers 2522520 gs 17640 :=
  enlarge_seeds (n:=49) (ws:=words360) level360 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words17640 : List (List Nat) := [[19, 67, 97]]
theorem level194040 : Covers 2522520 gs 194040 :=
  enlarge_seeds (n:=11) (ws:=words17640) level17640 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words194040 : List (List Nat) := [[73, 167, 191], [227, 239, 397]]
theorem level2522520 : Covers 2522520 gs 2522520 :=
  enlarge_seeds (n:=13) (ws:=words194040) level194040 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2522520 434 = true := check_of_cover (by decide) level2522520
#print axioms fallback
end Q2522520
namespace Q2513280
def allowed : List Nat := [13, 19, 23, 29, 31, 53, 71, 89, 97, 109, 137, 167, 257, 269, 313]
abbrev gs := gensFor 2513280 434 2513280
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2513280 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level128 : Covers 2513280 gs 128 :=
  enlarge_seeds (n:=128) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words128 : List (List Nat) := [[257]]
theorem level384 : Covers 2513280 gs 384 :=
  enlarge_seeds (n:=3) (ws:=words128) level128 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words384 : List (List Nat) := [[29, 53]]
theorem level1920 : Covers 2513280 gs 1920 :=
  enlarge_seeds (n:=5) (ws:=words384) level384 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1920 : List (List Nat) := [[23, 167]]
theorem level13440 : Covers 2513280 gs 13440 :=
  enlarge_seeds (n:=7) (ws:=words1920) level1920 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words13440 : List (List Nat) := [[13, 23, 29, 31], [19, 71, 269]]
theorem level147840 : Covers 2513280 gs 147840 :=
  enlarge_seeds (n:=11) (ws:=words13440) level13440 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words147840 : List (List Nat) := [[13, 109, 313], [89, 97, 137]]
theorem level2513280 : Covers 2513280 gs 2513280 :=
  enlarge_seeds (n:=17) (ws:=words147840) level147840 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2513280 434 = true := check_of_cover (by decide) level2513280
#print axioms fallback
end Q2513280
namespace Q2509710
def allowed : List Nat := [11, 13, 23, 31, 47, 67, 71, 109, 127, 149, 157, 211, 239, 373]
abbrev gs := gensFor 2509710 434 2509710
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2509710 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2509710 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 2509710 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 2509710 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2509710 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level3570 : Covers 2509710 gs 3570 :=
  enlarge_seeds (n:=17) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3570 : List (List Nat) := [[67, 373], [11, 23, 127]]
theorem level67830 : Covers 2509710 gs 67830 :=
  enlarge_seeds (n:=19) (ws:=words3570) level3570 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words67830 : List (List Nat) := [[71, 109, 149], [47, 157, 239]]
theorem level2509710 : Covers 2509710 gs 2509710 :=
  enlarge_seeds (n:=37) (ws:=words67830) level67830 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2509710 434 = true := check_of_cover (by decide) level2509710
#print axioms fallback
end Q2509710
namespace Q2526810
def allowed : List Nat := [7, 17, 61, 131, 181, 193, 211, 331]
abbrev gs := gensFor 2526810 434 2526810
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2526810 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2526810 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 2526810 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 2526810 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level330 : Covers 2526810 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words330 : List (List Nat) := [[331]]
theorem level4290 : Covers 2526810 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4290 : List (List Nat) := [[61, 211], [131, 131]]
theorem level81510 : Covers 2526810 gs 81510 :=
  enlarge_seeds (n:=19) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words81510 : List (List Nat) := [[7, 181, 193]]
theorem level2526810 : Covers 2526810 gs 2526810 :=
  enlarge_seeds (n:=31) (ws:=words81510) level81510 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2526810 434 = true := check_of_cover (by decide) level2526810
#print axioms fallback
end Q2526810
namespace Q2552550
def allowed : List Nat := [19, 23, 29, 31, 37, 41, 67, 79, 107, 137, 151, 157, 233, 271, 347]
abbrev gs := gensFor 2552550 435 2552550
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2552550 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2552550 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 2552550 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level150 : Covers 2552550 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[151], [19, 79]]
theorem level1050 : Covers 2552550 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1050 : List (List Nat) := [[23, 137], [31, 271]]
theorem level11550 : Covers 2552550 gs 11550 :=
  enlarge_seeds (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words11550 : List (List Nat) := [[233, 347], [29, 67, 107]]
theorem level150150 : Covers 2552550 gs 150150 :=
  enlarge_seeds (n:=13) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150150 : List (List Nat) := [[29, 37, 41, 157]]
theorem level2552550 : Covers 2552550 gs 2552550 :=
  enlarge_seeds (n:=17) (ws:=words150150) level150150 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2552550 435 = true := check_of_cover (by decide) level2552550
#print axioms fallback
end Q2552550
namespace Q2582580
def allowed : List Nat := [17, 19, 23, 31, 37, 61, 83, 167, 199, 263, 409, 421]
abbrev gs := gensFor 2582580 435 2582580
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2582580 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 2582580 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 2582580 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 2582580 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 2582580 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [19, 199]]
theorem level4620 : Covers 2582580 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem level60060 : Covers 2582580 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60060 : List (List Nat) := [[23, 83, 409]]
theorem level2582580 : Covers 2582580 gs 2582580 :=
  enlarge_seeds (n:=43) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2582580 435 = true := check_of_cover (by decide) level2582580
#print axioms fallback
end Q2582580
namespace Q2545620
def allowed : List Nat := [13, 17, 23, 47, 61, 83, 97, 167, 419, 421, 431]
abbrev gs := gensFor 2545620 435 2545620
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2545620 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[23]]
theorem level4 : Covers 2545620 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 2545620 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 2545620 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 2545620 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [13, 97]]
theorem level4620 : Covers 2545620 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167]]
theorem level87780 : Covers 2545620 gs 87780 :=
  enlarge_seeds (n:=19) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words87780 : List (List Nat) := [[419, 419], [13, 47, 431]]
theorem level2545620 : Covers 2545620 gs 2545620 :=
  enlarge_seeds (n:=29) (ws:=words87780) level87780 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2545620 435 = true := check_of_cover (by decide) level2545620
#print axioms fallback
end Q2545620
namespace Q2574390
def allowed : List Nat := [11, 19, 31, 37, 43, 127, 199, 211, 307, 421]
abbrev gs := gensFor 2574390 435 2574390
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2574390 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2574390 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 2574390 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 2574390 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2574390 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 2574390 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127]]
theorem level62790 : Covers 2574390 gs 62790 :=
  enlarge_seeds (n:=23) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words62790 : List (List Nat) := [[37, 199, 307]]
theorem level2574390 : Covers 2574390 gs 2574390 :=
  enlarge_seeds (n:=41) (ws:=words62790) level62790 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2574390 435 = true := check_of_cover (by decide) level2574390
#print axioms fallback
end Q2574390
namespace Q2545410
def allowed : List Nat := [11, 13, 37, 61, 193, 211, 331]
abbrev gs := gensFor 2545410 435 2545410
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2545410 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2545410 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 2545410 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 2545410 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level210 : Covers 2545410 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level3570 : Covers 2545410 gs 3570 :=
  enlarge_seeds (n:=17) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3570 : List (List Nat) := [[37, 193]]
theorem level82110 : Covers 2545410 gs 82110 :=
  enlarge_seeds (n:=23) (ws:=words3570) level3570 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words82110 : List (List Nat) := [[61, 61, 331]]
theorem level2545410 : Covers 2545410 gs 2545410 :=
  enlarge_seeds (n:=31) (ws:=words82110) level82110 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2545410 435 = true := check_of_cover (by decide) level2545410
#print axioms fallback
end Q2545410
namespace Q2612610
def allowed : List Nat := [17, 19, 23, 31, 37, 61, 83, 107, 127, 137, 139, 167, 179, 181, 271, 349]
abbrev gs := gensFor 2612610 436 2612610
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2612610 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2612610 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17], [23]]
theorem level18 : Covers 2612610 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 2612610 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 2612610 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[31, 61], [23, 137]]
theorem level6930 : Covers 2612610 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[83, 167], [139, 349]]
theorem level90090 : Covers 2612610 gs 90090 :=
  enlarge_seeds (n:=13) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90090 : List (List Nat) := [[107, 127, 179]]
theorem level2612610 : Covers 2612610 gs 2612610 :=
  enlarge_seeds (n:=29) (ws:=words90090) level90090 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2612610 436 = true := check_of_cover (by decide) level2612610
#print axioms fallback
end Q2612610
namespace Q2589510
def allowed : List Nat := [13, 17, 29, 31, 47, 211, 239, 419, 431]
abbrev gs := gensFor 2589510 436 2589510
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2589510 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2589510 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 2589510 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 2589510 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2589510 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 2589510 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level43890 : Covers 2589510 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words43890 : List (List Nat) := [[419, 419], [13, 47, 431]]
theorem level2589510 : Covers 2589510 gs 2589510 :=
  enlarge_seeds (n:=59) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2589510 436 = true := check_of_cover (by decide) level2589510
#print axioms fallback
end Q2589510
namespace Q2624622
def allowed : List Nat := [5, 17, 31, 37, 41, 43, 67, 131, 251, 281, 293]
abbrev gs := gensFor 2624622 436 2624622
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2624622 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2624622 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 2624622 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[5, 5], [31]]
theorem level42 : Covers 2624622 gs 42 :=
  enlarge_seeds (n:=7) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words42 : List (List Nat) := [[43], [5, 17]]
theorem level462 : Covers 2624622 gs 462 :=
  enlarge_seeds (n:=11) (ws:=words42) level42 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words462 : List (List Nat) := [[5, 5, 37]]
theorem level6006 : Covers 2624622 gs 6006 :=
  enlarge_seeds (n:=13) (ws:=words462) level462 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6006 : List (List Nat) := [[41, 293], [5, 67, 251]]
theorem level114114 : Covers 2624622 gs 114114 :=
  enlarge_seeds (n:=19) (ws:=words6006) level6006 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words114114 : List (List Nat) := [[31, 131, 281]]
theorem level2624622 : Covers 2624622 gs 2624622 :=
  enlarge_seeds (n:=23) (ws:=words114114) level114114 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2624622 436 = true := check_of_cover (by decide) level2624622
#print axioms fallback
end Q2624622
namespace Q2672670
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 151, 211, 239]
abbrev gs := gensFor 2672670 437 2672670
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2672670 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2672670 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 2672670 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 2672670 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2672670 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 2672670 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level30030 : Covers 2672670 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[37, 43, 151]]
theorem level2672670 : Covers 2672670 gs 2672670 :=
  enlarge_seeds (n:=89) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2672670 437 = true := check_of_cover (by decide) level2672670
#print axioms fallback
end Q2672670
namespace Q2642640
def allowed : List Nat := [17, 19, 23, 31, 41, 43, 97, 157, 241, 271, 307]
abbrev gs := gensFor 2642640 437 2642640
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2642640 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19], [23]]
theorem level16 : Covers 2642640 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 2642640 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words48 : List (List Nat) := [[97]]
theorem level240 : Covers 2642640 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words240 : List (List Nat) := [[241]]
theorem level1680 : Covers 2642640 gs 1680 :=
  enlarge_seeds (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1680 : List (List Nat) := [[41, 41], [31, 271]]
theorem level203280 : Covers 2642640 gs 203280 :=
  enlarge_seeds (n:=121) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words203280 : List (List Nat) := [[43, 157, 271], [17, 19, 41, 307]]
theorem level2642640 : Covers 2642640 gs 2642640 :=
  enlarge_seeds (n:=13) (ws:=words203280) level203280 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2642640 437 = true := check_of_cover (by decide) level2642640
#print axioms fallback
end Q2642640
namespace Q2631090
def allowed : List Nat := [13, 19, 23, 29, 31, 97, 173, 211, 227, 239, 277]
abbrev gs := gensFor 2631090 437 2631090
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2631090 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2631090 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 2631090 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 2631090 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2631090 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 2631090 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level39270 : Covers 2631090 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words39270 : List (List Nat) := [[173, 227], [19, 97, 277]]
theorem level2631090 : Covers 2631090 gs 2631090 :=
  enlarge_seeds (n:=67) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2631090 437 = true := check_of_cover (by decide) level2631090
#print axioms fallback
end Q2631090
namespace Q2649570
def allowed : List Nat := [13, 17, 23, 29, 59, 61, 139, 149, 211, 239, 277, 281, 349]
abbrev gs := gensFor 2649570 437 2649570
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2649570 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2649570 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 2649570 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 2649570 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level210 : Covers 2649570 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 2649570 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239], [139, 349]]
theorem level71610 : Covers 2649570 gs 71610 :=
  enlarge_seeds (n:=31) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words71610 : List (List Nat) := [[23, 277, 281], [17, 23, 59, 149]]
theorem level2649570 : Covers 2649570 gs 2649570 :=
  enlarge_seeds (n:=37) (ws:=words71610) level71610 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2649570 437 = true := check_of_cover (by decide) level2649570
#print axioms fallback
end Q2649570
namespace Q2645370
def allowed : List Nat := [11, 23, 31, 37, 53, 61, 67, 71, 157, 181, 271, 313]
abbrev gs := gensFor 2645370 437 2645370
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2645370 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2645370 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 2645370 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[37]]
theorem level90 : Covers 2645370 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 2645370 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[31, 61]]
theorem level8190 : Covers 2645370 gs 8190 :=
  enlarge_seeds (n:=13) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8190 : List (List Nat) := [[181, 181], [157, 313]]
theorem level139230 : Covers 2645370 gs 139230 :=
  enlarge_seeds (n:=17) (ws:=words8190) level8190 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words139230 : List (List Nat) := [[37, 53, 71], [11, 23, 31, 31, 67]]
theorem level2645370 : Covers 2645370 gs 2645370 :=
  enlarge_seeds (n:=19) (ws:=words139230) level139230 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2645370 437 = true := check_of_cover (by decide) level2645370
#print axioms fallback
end Q2645370
namespace Q2661330
def allowed : List Nat := [11, 13, 31, 71, 83, 107, 211, 281, 307]
abbrev gs := gensFor 2661330 437 2661330
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2661330 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2661330 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 2661330 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 2661330 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2661330 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level3990 : Covers 2661330 gs 3990 :=
  enlarge_seeds (n:=19) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3990 : List (List Nat) := [[13, 307], [71, 281]]
theorem level91770 : Covers 2661330 gs 91770 :=
  enlarge_seeds (n:=23) (ws:=words3990) level3990 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words91770 : List (List Nat) := [[31, 83, 107]]
theorem level2661330 : Covers 2661330 gs 2661330 :=
  enlarge_seeds (n:=29) (ws:=words91770) level91770 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2661330 437 = true := check_of_cover (by decide) level2661330
#print axioms fallback
end Q2661330
namespace Q2702700
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 43, 67, 73, 103, 107, 109, 197, 233, 263, 367, 397, 433]
abbrev gs := gensFor 2702700 438 2702700
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2702700 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 2702700 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17], [29]]
theorem level108 : Covers 2702700 gs 108 :=
  enlarge_seeds (n:=27) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words108 : List (List Nat) := [[109], [433]]
theorem level2700 : Covers 2702700 gs 2700 :=
  enlarge_seeds (n:=25) (ws:=words108) level108 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2700 : List (List Nat) := [[37, 73], [197, 233]]
theorem level18900 : Covers 2702700 gs 18900 :=
  enlarge_seeds (n:=7) (ws:=words2700) level2700 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18900 : List (List Nat) := [[103, 367], [31, 43, 397]]
theorem level207900 : Covers 2702700 gs 207900 :=
  enlarge_seeds (n:=11) (ws:=words18900) level18900 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words207900 : List (List Nat) := [[29, 67, 107], [23, 23, 263, 263]]
theorem level2702700 : Covers 2702700 gs 2702700 :=
  enlarge_seeds (n:=13) (ws:=words207900) level207900 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2702700 438 = true := check_of_cover (by decide) level2702700
#print axioms fallback
end Q2702700
namespace Q2709630
def allowed : List Nat := [13, 19, 29, 37, 47, 83, 97, 151, 181, 239, 271]
abbrev gs := gensFor 2709630 438 2709630
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2709630 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2709630 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [29]]
theorem level18 : Covers 2709630 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 2709630 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 2709630 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level6930 : Covers 2709630 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[29, 239]]
theorem level117810 : Covers 2709630 gs 117810 :=
  enlarge_seeds (n:=17) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words117810 : List (List Nat) := [[47, 83, 151]]
theorem level2709630 : Covers 2709630 gs 2709630 :=
  enlarge_seeds (n:=23) (ws:=words117810) level117810 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2709630 438 = true := check_of_cover (by decide) level2709630
#print axioms fallback
end Q2709630
namespace Q2721180
def allowed : List Nat := [13, 17, 23, 43, 47, 59, 61, 83, 97, 167, 173, 419, 421, 431]
abbrev gs := gensFor 2721180 438 2721180
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2721180 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[23]]
theorem level4 : Covers 2721180 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 2721180 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 2721180 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 2721180 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [13, 97]]
theorem level4620 : Covers 2721180 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167]]
theorem level87780 : Covers 2721180 gs 87780 :=
  enlarge_seeds (n:=19) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words87780 : List (List Nat) := [[419, 419], [13, 47, 431], [43, 59, 173]]
theorem level2721180 : Covers 2721180 gs 2721180 :=
  enlarge_seeds (n:=31) (ws:=words87780) level87780 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2721180 438 = true := check_of_cover (by decide) level2721180
#print axioms fallback
end Q2721180
namespace Q2677290
def allowed : List Nat := [13, 17, 29, 31, 43, 47, 59, 173, 211, 239, 419, 431]
abbrev gs := gensFor 2677290 438 2677290
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2677290 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2677290 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 2677290 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 2677290 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2677290 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 2677290 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level43890 : Covers 2677290 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words43890 : List (List Nat) := [[419, 419], [13, 47, 431], [43, 59, 173]]
theorem level2677290 : Covers 2677290 gs 2677290 :=
  enlarge_seeds (n:=61) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2677290 438 = true := check_of_cover (by decide) level2677290
#print axioms fallback
end Q2677290
namespace Q2691780
def allowed : List Nat := [11, 37, 41, 43, 47, 61, 67, 109, 127, 157, 163, 239, 349, 421]
abbrev gs := gensFor 2691780 438 2691780
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2691780 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 2691780 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[41]]
theorem level12 : Covers 2691780 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 2691780 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 2691780 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [41, 41]]
theorem level5460 : Covers 2691780 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5460 : List (List Nat) := [[43, 127], [67, 163]]
theorem level92820 : Covers 2691780 gs 92820 :=
  enlarge_seeds (n:=17) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words92820 : List (List Nat) := [[47, 157, 239], [61, 109, 349]]
theorem level2691780 : Covers 2691780 gs 2691780 :=
  enlarge_seeds (n:=29) (ws:=words92820) level92820 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2691780 438 = true := check_of_cover (by decide) level2691780
#print axioms fallback
end Q2691780
namespace Q2699970
def allowed : List Nat := [11, 19, 31, 37, 41, 67, 137, 163, 211, 251, 313, 421]
abbrev gs := gensFor 2699970 438 2699970
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2699970 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2699970 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 2699970 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 2699970 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2699970 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 2699970 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[67, 163]]
theorem level62790 : Covers 2699970 gs 62790 :=
  enlarge_seeds (n:=23) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words62790 : List (List Nat) := [[41, 137, 313], [41, 251, 421]]
theorem level2699970 : Covers 2699970 gs 2699970 :=
  enlarge_seeds (n:=43) (ws:=words62790) level62790 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2699970 438 = true := check_of_cover (by decide) level2699970
#print axioms fallback
end Q2699970
namespace Q2698410
def allowed : List Nat := [7, 23, 29, 31, 61, 79, 191, 211, 317, 331]
abbrev gs := gensFor 2698410 438 2698410
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2698410 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2698410 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 2698410 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 2698410 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level330 : Covers 2698410 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words330 : List (List Nat) := [[331]]
theorem level4290 : Covers 2698410 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4290 : List (List Nat) := [[61, 211], [7, 29, 317]]
theorem level72930 : Covers 2698410 gs 72930 :=
  enlarge_seeds (n:=17) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words72930 : List (List Nat) := [[29, 79, 191]]
theorem level2698410 : Covers 2698410 gs 2698410 :=
  enlarge_seeds (n:=37) (ws:=words72930) level72930 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2698410 438 = true := check_of_cover (by decide) level2698410
#print axioms fallback
end Q2698410
namespace Q2762760
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 71, 73, 79, 97, 151, 241, 263, 271, 419]
abbrev gs := gensFor 2762760 439 2762760
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2762760 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19], [29]]
theorem level8 : Covers 2762760 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 2762760 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 2762760 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[241]]
theorem level840 : Covers 2762760 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words840 : List (List Nat) := [[29, 29], [31, 271]]
theorem level9240 : Covers 2762760 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words9240 : List (List Nat) := [[17, 31, 263], [419, 419]]
theorem level120120 : Covers 2762760 gs 120120 :=
  enlarge_seeds (n:=13) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120120 : List (List Nat) := [[37, 43, 151], [17, 71, 79, 97]]
theorem level2762760 : Covers 2762760 gs 2762760 :=
  enlarge_seeds (n:=23) (ws:=words120120) level120120 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2762760 439 = true := check_of_cover (by decide) level2762760
#print axioms fallback
end Q2762760
namespace Q2732730
def allowed : List Nat := [17, 19, 31, 37, 41, 61, 103, 139, 157, 173, 233, 251, 347, 349]
abbrev gs := gensFor 2732730 439 2732730
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2732730 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2732730 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 2732730 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 2732730 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level1470 : Covers 2732730 gs 1470 :=
  enlarge_seeds (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1470 : List (List Nat) := [[17, 173], [41, 251]]
theorem level16170 : Covers 2732730 gs 16170 :=
  enlarge_seeds (n:=11) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16170 : List (List Nat) := [[103, 157], [139, 349], [233, 347]]
theorem level2732730 : Covers 2732730 gs 2732730 :=
  enlarge_seeds (n:=169) (ws:=words16170) level16170 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2732730 439 = true := check_of_cover (by decide) level2732730
#print axioms fallback
end Q2732730
namespace Q2746590
def allowed : List Nat := [13, 17, 19, 31, 61, 83, 103, 157, 167, 211]
abbrev gs := gensFor 2746590 439 2746590
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2746590 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2746590 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 2746590 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 2746590 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2746590 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 2746590 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[83, 167], [103, 157]]
theorem level66990 : Covers 2746590 gs 66990 :=
  enlarge_seeds (n:=29) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words66990 : List (List Nat) := [[17, 17, 19, 61]]
theorem level2746590 : Covers 2746590 gs 2746590 :=
  enlarge_seeds (n:=41) (ws:=words66990) level66990 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2746590 439 = true := check_of_cover (by decide) level2746590
#print axioms fallback
end Q2746590
namespace Q2738190
def allowed : List Nat := [11, 19, 31, 37, 43, 53, 67, 71, 127, 163, 211, 421]
abbrev gs := gensFor 2738190 439 2738190
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2738190 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2738190 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 2738190 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 2738190 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2738190 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 2738190 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem level46410 : Covers 2738190 gs 46410 :=
  enlarge_seeds (n:=17) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words46410 : List (List Nat) := [[37, 53, 71]]
theorem level2738190 : Covers 2738190 gs 2738190 :=
  enlarge_seeds (n:=59) (ws:=words46410) level46410 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2738190 439 = true := check_of_cover (by decide) level2738190
#print axioms fallback
end Q2738190
namespace Q2749110
def allowed : List Nat := [11, 29, 31, 37, 41, 43, 67, 127, 131, 163, 211, 281, 349, 421]
abbrev gs := gensFor 2749110 439 2749110
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2749110 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2749110 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 2749110 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[37]]
theorem level30 : Covers 2749110 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2749110 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 2749110 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem level51870 : Covers 2749110 gs 51870 :=
  enlarge_seeds (n:=19) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words51870 : List (List Nat) := [[29, 41, 349], [31, 131, 281]]
theorem level2749110 : Covers 2749110 gs 2749110 :=
  enlarge_seeds (n:=53) (ws:=words51870) level51870 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2749110 439 = true := check_of_cover (by decide) level2749110
#print axioms fallback
end Q2749110
namespace Q2792790
def allowed : List Nat := [17, 19, 23, 29, 37, 73, 107, 127, 137, 179, 181, 199, 239, 271, 383]
abbrev gs := gensFor 2792790 440 2792790
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2792790 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2792790 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17], [23]]
theorem level18 : Covers 2792790 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 2792790 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 2792790 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[23, 137], [19, 199]]
theorem level6930 : Covers 2792790 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[29, 239]]
theorem level90090 : Covers 2792790 gs 90090 :=
  enlarge_seeds (n:=13) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90090 : List (List Nat) := [[29, 73, 383], [107, 127, 179]]
theorem level2792790 : Covers 2792790 gs 2792790 :=
  enlarge_seeds (n:=31) (ws:=words90090) level90090 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2792790 440 = true := check_of_cover (by decide) level2792790
#print axioms fallback
end Q2792790
namespace Q2788170
def allowed : List Nat := [13, 19, 23, 29, 31, 97, 173, 211, 227, 239, 277]
abbrev gs := gensFor 2788170 440 2788170
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2788170 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2788170 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 2788170 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 2788170 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2788170 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 2788170 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level39270 : Covers 2788170 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words39270 : List (List Nat) := [[173, 227], [19, 97, 277]]
theorem level2788170 : Covers 2788170 gs 2788170 :=
  enlarge_seeds (n:=71) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2788170 440 = true := check_of_cover (by decide) level2788170
#print axioms fallback
end Q2788170
namespace Q2815890
def allowed : List Nat := [13, 17, 29, 31, 41, 61, 67, 83, 167, 197, 211, 239]
abbrev gs := gensFor 2815890 440 2815890
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2815890 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2815890 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 2815890 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 2815890 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2815890 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 2815890 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem level53130 : Covers 2815890 gs 53130 :=
  enlarge_seeds (n:=23) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words53130 : List (List Nat) := [[13, 61, 67], [13, 41, 197, 211]]
theorem level2815890 : Covers 2815890 gs 2815890 :=
  enlarge_seeds (n:=53) (ws:=words53130) level53130 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2815890 440 = true := check_of_cover (by decide) level2815890
#print axioms fallback
end Q2815890
namespace Q2781030
def allowed : List Nat := [11, 13, 23, 31, 37, 47, 71, 109, 127, 149, 157, 193, 211, 239]
abbrev gs := gensFor 2781030 440 2781030
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2781030 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2781030 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 2781030 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 2781030 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2781030 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level3570 : Covers 2781030 gs 3570 :=
  enlarge_seeds (n:=17) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3570 : List (List Nat) := [[37, 193], [11, 23, 127]]
theorem level67830 : Covers 2781030 gs 67830 :=
  enlarge_seeds (n:=19) (ws:=words3570) level3570 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words67830 : List (List Nat) := [[71, 109, 149], [47, 157, 239]]
theorem level2781030 : Covers 2781030 gs 2781030 :=
  enlarge_seeds (n:=41) (ws:=words67830) level67830 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2781030 440 = true := check_of_cover (by decide) level2781030
#print axioms fallback
end Q2781030
namespace Q2771340
def allowed : List Nat := [7, 23, 29, 31, 37, 41, 47, 53, 61, 79, 109, 131, 191, 283]
abbrev gs := gensFor 2771340 440 2771340
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2771340 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 2771340 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 2771340 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 2771340 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level660 : Covers 2771340 gs 660 :=
  enlarge_seeds (n:=11) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words660 : List (List Nat) := [[7, 283], [7, 23, 41]]
theorem level8580 : Covers 2771340 gs 8580 :=
  enlarge_seeds (n:=13) (ws:=words660) level660 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8580 : List (List Nat) := [[131, 131], [31, 47, 53]]
theorem level145860 : Covers 2771340 gs 145860 :=
  enlarge_seeds (n:=17) (ws:=words8580) level8580 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words145860 : List (List Nat) := [[29, 79, 191], [7, 31, 37, 109]]
theorem level2771340 : Covers 2771340 gs 2771340 :=
  enlarge_seeds (n:=19) (ws:=words145860) level145860 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2771340 440 = true := check_of_cover (by decide) level2771340
#print axioms fallback
end Q2771340
namespace Q2852850
def allowed : List Nat := [17, 23, 29, 31, 37, 41, 53, 137, 151, 157, 233, 263, 271, 347]
abbrev gs := gensFor 2852850 441 2852850
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2852850 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2852850 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 2852850 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[31], [37]]
theorem level150 : Covers 2852850 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[151], [17, 53]]
theorem level1050 : Covers 2852850 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1050 : List (List Nat) := [[23, 137], [31, 271]]
theorem level11550 : Covers 2852850 gs 11550 :=
  enlarge_seeds (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words11550 : List (List Nat) := [[233, 347], [17, 31, 263]]
theorem level150150 : Covers 2852850 gs 150150 :=
  enlarge_seeds (n:=13) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150150 : List (List Nat) := [[29, 37, 41, 157]]
theorem level2852850 : Covers 2852850 gs 2852850 :=
  enlarge_seeds (n:=19) (ws:=words150150) level150150 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2852850 441 = true := check_of_cover (by decide) level2852850
#print axioms fallback
end Q2852850
namespace Q2822820
def allowed : List Nat := [17, 19, 31, 37, 43, 61, 83, 127, 137, 151, 167, 199, 263, 359, 421]
abbrev gs := gensFor 2822820 441 2822820
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2822820 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 2822820 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 2822820 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 2822820 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 2822820 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [19, 199]]
theorem level4620 : Covers 2822820 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem level60060 : Covers 2822820 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60060 : List (List Nat) := [[37, 43, 151], [127, 137, 359]]
theorem level2822820 : Covers 2822820 gs 2822820 :=
  enlarge_seeds (n:=47) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2822820 441 = true := check_of_cover (by decide) level2822820
#print axioms fallback
end Q2822820
namespace Q2831010
def allowed : List Nat := [11, 19, 31, 37, 43, 53, 67, 71, 97, 127, 163, 211, 277, 421]
abbrev gs := gensFor 2831010 441 2831010
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2831010 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2831010 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 2831010 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 2831010 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2831010 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 2831010 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem level46410 : Covers 2831010 gs 46410 :=
  enlarge_seeds (n:=17) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words46410 : List (List Nat) := [[37, 53, 71], [19, 97, 277]]
theorem level2831010 : Covers 2831010 gs 2831010 :=
  enlarge_seeds (n:=61) (ws:=words46410) level46410 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2831010 441 = true := check_of_cover (by decide) level2831010
#print axioms fallback
end Q2831010
namespace Q2844870
def allowed : List Nat := [11, 13, 17, 53, 61, 71, 151, 211, 233, 281, 307, 379]
abbrev gs := gensFor 2844870 441 2844870
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2844870 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2844870 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 2844870 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 2844870 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level210 : Covers 2844870 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level3990 : Covers 2844870 gs 3990 :=
  enlarge_seeds (n:=19) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3990 : List (List Nat) := [[13, 307], [71, 281]]
theorem level91770 : Covers 2844870 gs 91770 :=
  enlarge_seeds (n:=23) (ws:=words3990) level3990 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words91770 : List (List Nat) := [[11, 13, 17, 151], [53, 233, 379]]
theorem level2844870 : Covers 2844870 gs 2844870 :=
  enlarge_seeds (n:=31) (ws:=words91770) level91770 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2844870 441 = true := check_of_cover (by decide) level2844870
#print axioms fallback
end Q2844870
namespace Q2882880
def allowed : List Nat := [17, 19, 23, 29, 37, 41, 43, 67, 71, 101, 109, 131, 137, 157, 193, 257, 269, 281]
abbrev gs := gensFor 2882880 442 2882880
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2882880 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[17], [19], [23]]
theorem level64 : Covers 2882880 gs 64 :=
  enlarge_seeds (n:=64) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words64 : List (List Nat) := [[193], [257]]
theorem level576 : Covers 2882880 gs 576 :=
  enlarge_seeds (n:=9) (ws:=words64) level64 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words576 : List (List Nat) := [[37, 109]]
theorem level2880 : Covers 2882880 gs 2880 :=
  enlarge_seeds (n:=5) (ws:=words576) level576 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2880 : List (List Nat) := [[43, 67], [41, 281]]
theorem level20160 : Covers 2882880 gs 20160 :=
  enlarge_seeds (n:=7) (ws:=words2880) level2880 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words20160 : List (List Nat) := [[19, 71, 269]]
theorem level221760 : Covers 2882880 gs 221760 :=
  enlarge_seeds (n:=11) (ws:=words20160) level20160 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words221760 : List (List Nat) := [[17, 19, 19, 29, 157], [23, 101, 131, 137]]
theorem level2882880 : Covers 2882880 gs 2882880 :=
  enlarge_seeds (n:=13) (ws:=words221760) level221760 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2882880 442 = true := check_of_cover (by decide) level2882880
#print axioms fallback
end Q2882880
namespace Q2905980
def allowed : List Nat := [13, 19, 29, 41, 59, 61, 83, 97, 167, 199, 233, 421]
abbrev gs := gensFor 2905980 442 2905980
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2905980 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 2905980 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 2905980 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 2905980 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 2905980 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [13, 97]]
theorem level4620 : Covers 2905980 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167]]
theorem level78540 : Covers 2905980 gs 78540 :=
  enlarge_seeds (n:=17) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words78540 : List (List Nat) := [[19, 19, 59, 59], [29, 29, 41, 41], [83, 199, 233]]
theorem level2905980 : Covers 2905980 gs 2905980 :=
  enlarge_seeds (n:=37) (ws:=words78540) level78540 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2905980 442 = true := check_of_cover (by decide) level2905980
#print axioms fallback
end Q2905980
namespace Q2866710
def allowed : List Nat := [13, 19, 23, 29, 31, 47, 83, 97, 151, 173, 211, 227, 239, 277]
abbrev gs := gensFor 2866710 442 2866710
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2866710 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2866710 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 2866710 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 2866710 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2866710 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 2866710 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level39270 : Covers 2866710 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words39270 : List (List Nat) := [[173, 227], [19, 97, 277], [47, 83, 151]]
theorem level2866710 : Covers 2866710 gs 2866710 :=
  enlarge_seeds (n:=73) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2866710 442 = true := check_of_cover (by decide) level2866710
#print axioms fallback
end Q2866710
namespace Q2880570
def allowed : List Nat := [13, 17, 19, 31, 61, 83, 103, 137, 157, 167, 211, 271]
abbrev gs := gensFor 2880570 442 2880570
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2880570 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2880570 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 2880570 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 2880570 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2880570 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 2880570 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[83, 167], [103, 157]]
theorem level66990 : Covers 2880570 gs 66990 :=
  enlarge_seeds (n:=29) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words66990 : List (List Nat) := [[17, 17, 19, 61], [83, 137, 271]]
theorem level2880570 : Covers 2880570 gs 2880570 :=
  enlarge_seeds (n:=43) (ws:=words66990) level66990 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2880570 442 = true := check_of_cover (by decide) level2880570
#print axioms fallback
end Q2880570
namespace Q2877420
def allowed : List Nat := [11, 29, 37, 43, 47, 61, 67, 127, 157, 163, 239, 421]
abbrev gs := gensFor 2877420 442 2877420
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2877420 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 2877420 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 2877420 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 2877420 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 2877420 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [29, 29]]
theorem level5460 : Covers 2877420 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5460 : List (List Nat) := [[43, 127], [67, 163]]
theorem level92820 : Covers 2877420 gs 92820 :=
  enlarge_seeds (n:=17) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words92820 : List (List Nat) := [[47, 157, 239]]
theorem level2877420 : Covers 2877420 gs 2877420 :=
  enlarge_seeds (n:=31) (ws:=words92820) level92820 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2877420 442 = true := check_of_cover (by decide) level2877420
#print axioms fallback
end Q2877420
namespace Q2861430
def allowed : List Nat := [7, 17, 31, 61, 211, 331, 439]
abbrev gs := gensFor 2861430 442 2861430
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2861430 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2861430 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 2861430 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 2861430 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level330 : Covers 2861430 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words330 : List (List Nat) := [[331]]
theorem level4290 : Covers 2861430 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4290 : List (List Nat) := [[61, 211]]
theorem level98670 : Covers 2861430 gs 98670 :=
  enlarge_seeds (n:=23) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words98670 : List (List Nat) := [[7, 7, 211, 439]]
theorem level2861430 : Covers 2861430 gs 2861430 :=
  enlarge_seeds (n:=29) (ws:=words98670) level98670 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2861430 442 = true := check_of_cover (by decide) level2861430
#print axioms fallback
end Q2861430
namespace Q2897310
def allowed : List Nat := [7, 11, 29, 31, 47, 59, 61, 71, 89, 149, 157, 223, 239, 269, 419]
abbrev gs := gensFor 2897310 442 2897310
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2897310 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2897310 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 2897310 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 2897310 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level390 : Covers 2897310 gs 390 :=
  enlarge_seeds (n:=13) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words390 : List (List Nat) := [[11, 71], [7, 223]]
theorem level6630 : Covers 2897310 gs 6630 :=
  enlarge_seeds (n:=17) (ws:=words390) level390 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6630 : List (List Nat) := [[89, 149], [29, 31, 59], [269, 419]]
theorem level125970 : Covers 2897310 gs 125970 :=
  enlarge_seeds (n:=19) (ws:=words6630) level6630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words125970 : List (List Nat) := [[47, 157, 239]]
theorem level2897310 : Covers 2897310 gs 2897310 :=
  enlarge_seeds (n:=23) (ws:=words125970) level125970 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2897310 442 = true := check_of_cover (by decide) level2897310
#print axioms fallback
end Q2897310
namespace Q2912910
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 151, 211, 239, 251, 373]
abbrev gs := gensFor 2912910 443 2912910
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2912910 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2912910 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 2912910 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 2912910 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2912910 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 2912910 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level30030 : Covers 2912910 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[37, 43, 151], [17, 251, 373]]
theorem level2912910 : Covers 2912910 gs 2912910 :=
  enlarge_seeds (n:=97) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2912910 443 = true := check_of_cover (by decide) level2912910
#print axioms fallback
end Q2912910
namespace Q2942940
def allowed : List Nat := [17, 19, 37, 61, 83, 191, 199, 233, 431]
abbrev gs := gensFor 2942940 443 2942940
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2942940 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 2942940 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 2942940 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 2942940 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level20580 : Covers 2942940 gs 20580 :=
  enlarge_seeds (n:=343) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words20580 : List (List Nat) := [[191, 431]]
theorem level226380 : Covers 2942940 gs 226380 :=
  enlarge_seeds (n:=11) (ws:=words20580) level20580 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words226380 : List (List Nat) := [[83, 199, 233]]
theorem level2942940 : Covers 2942940 gs 2942940 :=
  enlarge_seeds (n:=13) (ws:=words226380) level226380 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2942940 443 = true := check_of_cover (by decide) level2942940
#print axioms fallback
end Q2942940
namespace Q2940630
def allowed : List Nat := [13, 17, 29, 31, 47, 211, 239, 419, 431]
abbrev gs := gensFor 2940630 443 2940630
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2940630 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2940630 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 2940630 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 2940630 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2940630 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 2940630 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level43890 : Covers 2940630 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words43890 : List (List Nat) := [[419, 419], [13, 47, 431]]
theorem level2940630 : Covers 2940630 gs 2940630 :=
  enlarge_seeds (n:=67) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2940630 443 = true := check_of_cover (by decide) level2940630
#print axioms fallback
end Q2940630
namespace Q2936010
def allowed : List Nat := [13, 17, 23, 29, 59, 61, 139, 149, 211, 239, 277, 281, 349]
abbrev gs := gensFor 2936010 443 2936010
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2936010 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2936010 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 2936010 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 2936010 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level210 : Covers 2936010 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 2936010 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239], [139, 349]]
theorem level71610 : Covers 2936010 gs 71610 :=
  enlarge_seeds (n:=31) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words71610 : List (List Nat) := [[23, 277, 281], [17, 23, 59, 149]]
theorem level2936010 : Covers 2936010 gs 2936010 :=
  enlarge_seeds (n:=41) (ws:=words71610) level71610 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2936010 443 = true := check_of_cover (by decide) level2936010
#print axioms fallback
end Q2936010
namespace Q2951130
def allowed : List Nat := [11, 19, 31, 37, 41, 43, 127, 137, 211, 313, 421]
abbrev gs := gensFor 2951130 443 2951130
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2951130 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2951130 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 2951130 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 2951130 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2951130 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 2951130 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127]]
theorem level62790 : Covers 2951130 gs 62790 :=
  enlarge_seeds (n:=23) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words62790 : List (List Nat) := [[41, 137, 313]]
theorem level2951130 : Covers 2951130 gs 2951130 :=
  enlarge_seeds (n:=47) (ws:=words62790) level62790 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2951130 443 = true := check_of_cover (by decide) level2951130
#print axioms fallback
end Q2951130
namespace Q2929290
def allowed : List Nat := [11, 19, 31, 43, 67, 71, 127, 163, 211, 233, 353, 367, 421]
abbrev gs := gensFor 2929290 443 2929290
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2929290 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2929290 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 2929290 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [43]]
theorem level30 : Covers 2929290 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2929290 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 2929290 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem level79170 : Covers 2929290 gs 79170 :=
  enlarge_seeds (n:=29) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words79170 : List (List Nat) := [[67, 71, 233], [11, 353, 367]]
theorem level2929290 : Covers 2929290 gs 2929290 :=
  enlarge_seeds (n:=37) (ws:=words79170) level79170 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2929290 443 = true := check_of_cover (by decide) level2929290
#print axioms fallback
end Q2929290
namespace Q2916690
def allowed : List Nat := [11, 13, 23, 31, 37, 47, 71, 109, 127, 149, 157, 193, 211, 239]
abbrev gs := gensFor 2916690 443 2916690
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2916690 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2916690 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 2916690 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 2916690 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 2916690 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level3570 : Covers 2916690 gs 3570 :=
  enlarge_seeds (n:=17) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3570 : List (List Nat) := [[37, 193], [11, 23, 127]]
theorem level67830 : Covers 2916690 gs 67830 :=
  enlarge_seeds (n:=19) (ws:=words3570) level3570 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words67830 : List (List Nat) := [[71, 109, 149], [47, 157, 239]]
theorem level2916690 : Covers 2916690 gs 2916690 :=
  enlarge_seeds (n:=43) (ws:=words67830) level67830 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2916690 443 = true := check_of_cover (by decide) level2916690
#print axioms fallback
end Q2916690
namespace Q2972970
def allowed : List Nat := [17, 19, 23, 29, 31, 43, 47, 61, 109, 157, 163, 199, 271]
abbrev gs := gensFor 2972970 444 2972970
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2972970 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2972970 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17], [23]]
theorem level54 : Covers 2972970 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level270 : Covers 2972970 gs 270 :=
  enlarge_seeds (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words270 : List (List Nat) := [[271]]
theorem level1890 : Covers 2972970 gs 1890 :=
  enlarge_seeds (n:=7) (ws:=words270) level270 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1890 : List (List Nat) := [[31, 61], [19, 199]]
theorem level228690 : Covers 2972970 gs 228690 :=
  enlarge_seeds (n:=121) (ws:=words1890) level1890 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words228690 : List (List Nat) := [[43, 157, 271], [29, 43, 47, 199]]
theorem level2972970 : Covers 2972970 gs 2972970 :=
  enlarge_seeds (n:=13) (ws:=words228690) level228690 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2972970 444 = true := check_of_cover (by decide) level2972970
#print axioms fallback
end Q2972970
namespace Q3003000
def allowed : List Nat := [17, 19, 23, 29, 37, 53, 73, 97, 137, 179, 353, 379, 419, 433]
abbrev gs := gensFor 3003000 444 3003000
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3003000 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19], [23]]
theorem level8 : Covers 3003000 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 3003000 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level3000 : Covers 3003000 gs 3000 :=
  enlarge_seeds (n:=125) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3000 : List (List Nat) := [[17, 353], [179, 419]]
theorem level21000 : Covers 3003000 gs 21000 :=
  enlarge_seeds (n:=7) (ws:=words3000) level3000 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words21000 : List (List Nat) := [[97, 433], [29, 37, 137]]
theorem level231000 : Covers 3003000 gs 231000 :=
  enlarge_seeds (n:=11) (ws:=words21000) level21000 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words231000 : List (List Nat) := [[23, 53, 379]]
theorem level3003000 : Covers 3003000 gs 3003000 :=
  enlarge_seeds (n:=13) (ws:=words231000) level231000 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3003000 444 = true := check_of_cover (by decide) level3003000
#print axioms fallback
end Q3003000
namespace Q2984520
def allowed : List Nat := [13, 23, 29, 31, 37, 41, 43, 47, 53, 61, 73, 97, 151, 241, 271, 281, 283, 419]
abbrev gs := gensFor 2984520 444 2984520
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2984520 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [23]]
theorem level8 : Covers 2984520 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level24 : Covers 2984520 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 2984520 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[241]]
theorem level840 : Covers 2984520 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words840 : List (List Nat) := [[29, 29], [31, 271]]
theorem level9240 : Covers 2984520 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words9240 : List (List Nat) := [[419, 419], [37, 43, 151]]
theorem level157080 : Covers 2984520 gs 157080 :=
  enlarge_seeds (n:=17) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words157080 : List (List Nat) := [[29, 29, 41, 41], [13, 13, 29, 47, 283], [53, 61, 97, 281]]
theorem level2984520 : Covers 2984520 gs 2984520 :=
  enlarge_seeds (n:=19) (ws:=words157080) level157080 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2984520 444 = true := check_of_cover (by decide) level2984520
#print axioms fallback
end Q2984520
namespace Q3008460
def allowed : List Nat := [11, 17, 23, 31, 37, 41, 43, 47, 61, 67, 109, 127, 131, 157, 163, 239, 281, 421]
abbrev gs := gensFor 3008460 444 3008460
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3008460 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 3008460 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 3008460 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 3008460 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 3008460 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [41, 41]]
theorem level5460 : Covers 3008460 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5460 : List (List Nat) := [[43, 127], [67, 163]]
theorem level103740 : Covers 3008460 gs 103740 :=
  enlarge_seeds (n:=19) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words103740 : List (List Nat) := [[31, 131, 281], [47, 157, 239], [23, 43, 109, 281]]
theorem level3008460 : Covers 3008460 gs 3008460 :=
  enlarge_seeds (n:=29) (ws:=words103740) level103740 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3008460 444 = true := check_of_cover (by decide) level3008460
#print axioms fallback
end Q3008460
namespace Q2990130
def allowed : List Nat := [7, 23, 29, 31, 61, 79, 191, 211, 317, 331]
abbrev gs := gensFor 2990130 444 2990130
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2990130 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2990130 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 2990130 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 2990130 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level330 : Covers 2990130 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words330 : List (List Nat) := [[331]]
theorem level4290 : Covers 2990130 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4290 : List (List Nat) := [[61, 211], [7, 29, 317]]
theorem level72930 : Covers 2990130 gs 72930 :=
  enlarge_seeds (n:=17) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words72930 : List (List Nat) := [[29, 79, 191]]
theorem level2990130 : Covers 2990130 gs 2990130 :=
  enlarge_seeds (n:=41) (ws:=words72930) level72930 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2990130 444 = true := check_of_cover (by decide) level2990130
#print axioms fallback
end Q2990130
namespace Q2960958
def allowed : List Nat := [5, 19, 37, 41, 43, 97, 109, 127, 197, 277, 293]
abbrev gs := gensFor 2960958 444 2960958
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 2960958 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 2960958 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 2960958 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19]]
theorem level42 : Covers 2960958 gs 42 :=
  enlarge_seeds (n:=7) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words42 : List (List Nat) := [[43], [127]]
theorem level462 : Covers 2960958 gs 462 :=
  enlarge_seeds (n:=11) (ws:=words42) level42 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words462 : List (List Nat) := [[5, 5, 37]]
theorem level6006 : Covers 2960958 gs 6006 :=
  enlarge_seeds (n:=13) (ws:=words462) level462 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6006 : List (List Nat) := [[41, 293]]
theorem level102102 : Covers 2960958 gs 102102 :=
  enlarge_seeds (n:=17) (ws:=words6006) level6006 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words102102 : List (List Nat) := [[19, 97, 277], [5, 97, 109, 197]]
theorem level2960958 : Covers 2960958 gs 2960958 :=
  enlarge_seeds (n:=29) (ws:=words102102) level102102 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 2960958 444 = true := check_of_cover (by decide) level2960958
#print axioms fallback
end Q2960958
namespace Q3033030
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 151, 211, 239]
abbrev gs := gensFor 3033030 445 3033030
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3033030 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3033030 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 3033030 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 3033030 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3033030 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 3033030 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level30030 : Covers 3033030 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[37, 43, 151]]
theorem level3033030 : Covers 3033030 gs 3033030 :=
  enlarge_seeds (n:=101) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3033030 445 = true := check_of_cover (by decide) level3033030
#print axioms fallback
end Q3033030
namespace Q3028410
def allowed : List Nat := [13, 17, 29, 37, 47, 97, 181, 239, 271, 431]
abbrev gs := gensFor 3028410 445 3028410
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3028410 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3028410 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [17]]
theorem level18 : Covers 3028410 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[37]]
theorem level90 : Covers 3028410 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 3028410 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level6930 : Covers 3028410 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[29, 239]]
theorem level131670 : Covers 3028410 gs 131670 :=
  enlarge_seeds (n:=19) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words131670 : List (List Nat) := [[13, 47, 431]]
theorem level3028410 : Covers 3028410 gs 3028410 :=
  enlarge_seeds (n:=23) (ws:=words131670) level131670 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3028410 445 = true := check_of_cover (by decide) level3028410
#print axioms fallback
end Q3028410
namespace Q3060330
def allowed : List Nat := [11, 29, 31, 37, 41, 43, 67, 127, 163, 211, 349, 421]
abbrev gs := gensFor 3060330 445 3060330
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3060330 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3060330 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 3060330 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[37]]
theorem level30 : Covers 3060330 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3060330 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 3060330 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem level51870 : Covers 3060330 gs 51870 :=
  enlarge_seeds (n:=19) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words51870 : List (List Nat) := [[29, 41, 349]]
theorem level3060330 : Covers 3060330 gs 3060330 :=
  enlarge_seeds (n:=59) (ws:=words51870) level51870 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3060330 445 = true := check_of_cover (by decide) level3060330
#print axioms fallback
end Q3060330
namespace Q3038070
def allowed : List Nat := [11, 13, 31, 61, 67, 173, 211, 227, 331, 373]
abbrev gs := gensFor 3038070 445 3038070
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3038070 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3038070 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 3038070 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 3038070 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3038070 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level3570 : Covers 3038070 gs 3570 :=
  enlarge_seeds (n:=17) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3570 : List (List Nat) := [[67, 373], [173, 227]]
theorem level82110 : Covers 3038070 gs 82110 :=
  enlarge_seeds (n:=23) (ws:=words3570) level3570 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words82110 : List (List Nat) := [[61, 61, 331]]
theorem level3038070 : Covers 3038070 gs 3038070 :=
  enlarge_seeds (n:=37) (ws:=words82110) level82110 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3038070 445 = true := check_of_cover (by decide) level3038070
#print axioms fallback
end Q3038070
namespace Q3015870
def allowed : List Nat := [7, 17, 31, 61, 131, 181, 193, 211, 331]
abbrev gs := gensFor 3015870 445 3015870
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3015870 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3015870 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 3015870 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 3015870 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level330 : Covers 3015870 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words330 : List (List Nat) := [[331]]
theorem level4290 : Covers 3015870 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4290 : List (List Nat) := [[61, 211], [131, 131]]
theorem level81510 : Covers 3015870 gs 81510 :=
  enlarge_seeds (n:=19) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words81510 : List (List Nat) := [[7, 181, 193]]
theorem level3015870 : Covers 3015870 gs 3015870 :=
  enlarge_seeds (n:=37) (ws:=words81510) level81510 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3015870 445 = true := check_of_cover (by decide) level3015870
#print axioms fallback
end Q3015870
namespace Q3058770
def allowed : List Nat := [7, 17, 61, 83, 107, 211, 331, 439]
abbrev gs := gensFor 3058770 445 3058770
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3058770 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3058770 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 3058770 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 3058770 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level330 : Covers 3058770 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words330 : List (List Nat) := [[331]]
theorem level4290 : Covers 3058770 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4290 : List (List Nat) := [[61, 211]]
theorem level98670 : Covers 3058770 gs 98670 :=
  enlarge_seeds (n:=23) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words98670 : List (List Nat) := [[7, 7, 211, 439], [17, 83, 83, 107]]
theorem level3058770 : Covers 3058770 gs 3058770 :=
  enlarge_seeds (n:=31) (ws:=words98670) level98670 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3058770 445 = true := check_of_cover (by decide) level3058770
#print axioms fallback
end Q3058770
namespace Q3063060
def allowed : List Nat := [19, 23, 29, 37, 43, 67, 83, 107, 127, 163, 167, 181, 199, 211, 241, 257, 383, 439]
abbrev gs := gensFor 3063060 446 3063060
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3063060 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 3063060 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level36 : Covers 3063060 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 3063060 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180 : List (List Nat) := [[181], [19, 19]]
theorem level1260 : Covers 3063060 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1260 : List (List Nat) := [[19, 199]]
theorem level13860 : Covers 3063060 gs 13860 :=
  enlarge_seeds (n:=11) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words13860 : List (List Nat) := [[83, 167], [29, 67, 107]]
theorem level180180 : Covers 3063060 gs 180180 :=
  enlarge_seeds (n:=13) (ws:=words13860) level13860 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180180 : List (List Nat) := [[19, 37, 67, 241], [107, 257, 439], [19, 23, 211, 383], [43, 67, 127, 163]]
theorem level3063060 : Covers 3063060 gs 3063060 :=
  enlarge_seeds (n:=17) (ws:=words180180) level180180 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3063060 446 = true := check_of_cover (by decide) level3063060
#print axioms fallback
end Q3063060
namespace Q3093090
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 151, 211, 239]
abbrev gs := gensFor 3093090 446 3093090
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3093090 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3093090 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 3093090 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 3093090 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3093090 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 3093090 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level30030 : Covers 3093090 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[37, 43, 151]]
theorem level3093090 : Covers 3093090 gs 3093090 :=
  enlarge_seeds (n:=103) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3093090 446 = true := check_of_cover (by decide) level3093090
#print axioms fallback
end Q3093090
namespace Q3102330
def allowed : List Nat := [13, 19, 23, 29, 31, 47, 83, 97, 151, 173, 211, 227, 239, 277]
abbrev gs := gensFor 3102330 446 3102330
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3102330 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3102330 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 3102330 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 3102330 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3102330 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 3102330 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level39270 : Covers 3102330 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words39270 : List (List Nat) := [[173, 227], [19, 97, 277], [47, 83, 151]]
theorem level3102330 : Covers 3102330 gs 3102330 :=
  enlarge_seeds (n:=79) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3102330 446 = true := check_of_cover (by decide) level3102330
#print axioms fallback
end Q3102330
namespace Q3081540
def allowed : List Nat := [13, 17, 19, 31, 43, 47, 61, 79, 83, 97, 139, 167, 223, 269, 421]
abbrev gs := gensFor 3081540 446 3081540
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3081540 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 3081540 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 3081540 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 3081540 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 3081540 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [13, 97]]
theorem level4620 : Covers 3081540 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167]]
theorem level106260 : Covers 3081540 gs 106260 :=
  enlarge_seeds (n:=23) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words106260 : List (List Nat) := [[13, 47, 139, 269], [31, 43, 79, 223]]
theorem level3081540 : Covers 3081540 gs 3081540 :=
  enlarge_seeds (n:=29) (ws:=words106260) level106260 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3081540 446 = true := check_of_cover (by decide) level3081540
#print axioms fallback
end Q3081540
namespace Q3079230
def allowed : List Nat := [13, 17, 23, 29, 59, 61, 139, 149, 211, 239, 277, 281, 349]
abbrev gs := gensFor 3079230 446 3079230
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3079230 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3079230 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 3079230 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 3079230 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level210 : Covers 3079230 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 3079230 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239], [139, 349]]
theorem level71610 : Covers 3079230 gs 71610 :=
  enlarge_seeds (n:=31) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words71610 : List (List Nat) := [[23, 277, 281], [17, 23, 59, 149]]
theorem level3079230 : Covers 3079230 gs 3079230 :=
  enlarge_seeds (n:=43) (ws:=words71610) level71610 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3079230 446 = true := check_of_cover (by decide) level3079230
#print axioms fallback
end Q3079230
namespace Q3109470
def allowed : List Nat := [11, 19, 31, 37, 43, 53, 71, 97, 127, 157, 181, 211, 277, 313, 421]
abbrev gs := gensFor 3109470 446 3109470
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3109470 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3109470 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 3109470 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 3109470 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3109470 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 3109470 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [181, 181], [157, 313]]
theorem level46410 : Covers 3109470 gs 46410 :=
  enlarge_seeds (n:=17) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words46410 : List (List Nat) := [[37, 53, 71], [19, 97, 277]]
theorem level3109470 : Covers 3109470 gs 3109470 :=
  enlarge_seeds (n:=67) (ws:=words46410) level46410 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3109470 446 = true := check_of_cover (by decide) level3109470
#print axioms fallback
end Q3109470
namespace Q3091110
def allowed : List Nat := [7, 13, 23, 31, 41, 47, 61, 101, 103, 173, 181, 211, 331, 433]
abbrev gs := gensFor 3091110 446 3091110
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3091110 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3091110 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 3091110 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 3091110 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level330 : Covers 3091110 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words330 : List (List Nat) := [[331], [7, 23, 41]]
theorem level5610 : Covers 3091110 gs 5610 :=
  enlarge_seeds (n:=17) (ws:=words330) level330 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5610 : List (List Nat) := [[31, 181], [13, 47, 101]]
theorem level106590 : Covers 3091110 gs 106590 :=
  enlarge_seeds (n:=19) (ws:=words5610) level5610 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words106590 : List (List Nat) := [[7, 211, 433], [7, 47, 103, 173]]
theorem level3091110 : Covers 3091110 gs 3091110 :=
  enlarge_seeds (n:=29) (ws:=words106590) level106590 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3091110 446 = true := check_of_cover (by decide) level3091110
#print axioms fallback
end Q3091110
namespace Q3116190
def allowed : List Nat := [13, 17, 29, 31, 127, 211, 233, 239, 419]
abbrev gs := gensFor 3116190 447 3116190
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3116190 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3116190 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 3116190 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 3116190 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3116190 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 3116190 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level43890 : Covers 3116190 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words43890 : List (List Nat) := [[419, 419], [13, 17, 127, 233]]
theorem level3116190 : Covers 3116190 gs 3116190 :=
  enlarge_seeds (n:=71) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3116190 447 = true := check_of_cover (by decide) level3116190
#print axioms fallback
end Q3116190
namespace Q3134670
def allowed : List Nat := [13, 17, 29, 31, 61, 67, 83, 167, 211, 239]
abbrev gs := gensFor 3134670 447 3134670
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3134670 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3134670 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 3134670 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 3134670 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3134670 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 3134670 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem level53130 : Covers 3134670 gs 53130 :=
  enlarge_seeds (n:=23) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words53130 : List (List Nat) := [[13, 61, 67]]
theorem level3134670 : Covers 3134670 gs 3134670 :=
  enlarge_seeds (n:=59) (ws:=words53130) level53130 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3134670 447 = true := check_of_cover (by decide) level3134670
#print axioms fallback
end Q3134670
namespace Q3131310
def allowed : List Nat := [11, 17, 19, 23, 43, 47, 59, 61, 67, 71, 73, 83, 127, 139, 163, 211, 281, 421, 439]
abbrev gs := gensFor 3131310 447 3131310
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3131310 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3131310 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 3131310 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [43]]
theorem level30 : Covers 3131310 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level210 : Covers 3131310 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 3131310 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [67, 163], [11, 17, 73]]
theorem level84630 : Covers 3131310 gs 84630 :=
  enlarge_seeds (n:=31) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words84630 : List (List Nat) := [[11, 47, 71, 83], [23, 23, 61, 139], [59, 281, 439]]
theorem level3131310 : Covers 3131310 gs 3131310 :=
  enlarge_seeds (n:=37) (ws:=words84630) level84630 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3131310 447 = true := check_of_cover (by decide) level3131310
#print axioms fallback
end Q3131310
namespace Q3120180
def allowed : List Nat := [11, 13, 29, 37, 47, 61, 97, 157, 179, 193, 239, 359, 421]
abbrev gs := gensFor 3120180 447 3120180
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3120180 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 3120180 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 3120180 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 3120180 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 3120180 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [29, 29], [13, 97]]
theorem level7140 : Covers 3120180 gs 7140 :=
  enlarge_seeds (n:=17) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words7140 : List (List Nat) := [[37, 193], [179, 359]]
theorem level135660 : Covers 3120180 gs 135660 :=
  enlarge_seeds (n:=19) (ws:=words7140) level7140 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words135660 : List (List Nat) := [[47, 157, 239]]
theorem level3120180 : Covers 3120180 gs 3120180 :=
  enlarge_seeds (n:=23) (ws:=words135660) level135660 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3120180 447 = true := check_of_cover (by decide) level3120180
#print axioms fallback
end Q3120180
namespace Q3135990
def allowed : List Nat := [7, 23, 29, 31, 37, 61, 79, 83, 127, 191, 211, 317, 331]
abbrev gs := gensFor 3135990 447 3135990
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3135990 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3135990 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 3135990 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 3135990 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level330 : Covers 3135990 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words330 : List (List Nat) := [[331]]
theorem level4290 : Covers 3135990 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4290 : List (List Nat) := [[61, 211], [7, 29, 317]]
theorem level72930 : Covers 3135990 gs 72930 :=
  enlarge_seeds (n:=17) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words72930 : List (List Nat) := [[29, 79, 191], [23, 37, 83, 127]]
theorem level3135990 : Covers 3135990 gs 3135990 :=
  enlarge_seeds (n:=43) (ws:=words72930) level72930 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3135990 447 = true := check_of_cover (by decide) level3135990
#print axioms fallback
end Q3135990
end FM06.Lower.C5
