import SeedLift
namespace FM06.Lower.C6
open FM06.Search Ankeny.Checker
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
namespace Q3148530
def allowed : List Nat := [13, 17, 19, 31, 61, 83, 103, 157, 167, 211]
abbrev gs := gensFor 3148530 447 3148530
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3148530 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3148530 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 3148530 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 3148530 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3148530 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 3148530 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[83, 167], [103, 157]]
theorem level66990 : Covers 3148530 gs 66990 :=
  enlarge_seeds (n:=29) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words66990 : List (List Nat) := [[17, 17, 19, 61]]
theorem level3148530 : Covers 3148530 gs 3148530 :=
  enlarge_seeds (n:=47) (ws:=words66990) level66990 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3148530 447 = true := check_of_cover (by decide) level3148530
#print axioms fallback
end Q3148530
namespace Q3164070
def allowed : List Nat := [11, 29, 31, 37, 41, 43, 47, 67, 127, 157, 163, 211, 239, 349, 421]
abbrev gs := gensFor 3164070 447 3164070
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3164070 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3164070 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 3164070 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[37]]
theorem level30 : Covers 3164070 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3164070 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 3164070 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem level51870 : Covers 3164070 gs 51870 :=
  enlarge_seeds (n:=19) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words51870 : List (List Nat) := [[29, 41, 349], [47, 157, 239]]
theorem level3164070 : Covers 3164070 gs 3164070 :=
  enlarge_seeds (n:=61) (ws:=words51870) level51870 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3164070 447 = true := check_of_cover (by decide) level3164070
#print axioms fallback
end Q3164070
namespace Q3183180
def allowed : List Nat := [17, 19, 31, 37, 43, 61, 83, 151, 167, 199, 263, 421]
abbrev gs := gensFor 3183180 448 3183180
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3183180 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 3183180 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 3183180 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 3183180 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 3183180 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [19, 199]]
theorem level4620 : Covers 3183180 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem level60060 : Covers 3183180 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60060 : List (List Nat) := [[37, 43, 151]]
theorem level3183180 : Covers 3183180 gs 3183180 :=
  enlarge_seeds (n:=53) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3183180 448 = true := check_of_cover (by decide) level3183180
#print axioms fallback
end Q3183180
namespace Q3213210
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 151, 211, 239]
abbrev gs := gensFor 3213210 448 3213210
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3213210 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3213210 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 3213210 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 3213210 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3213210 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 3213210 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level30030 : Covers 3213210 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[37, 43, 151]]
theorem level3213210 : Covers 3213210 gs 3213210 :=
  enlarge_seeds (n:=107) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3213210 448 = true := check_of_cover (by decide) level3213210
#print axioms fallback
end Q3213210
namespace Q3203970
def allowed : List Nat := [13, 17, 29, 31, 47, 211, 239, 419, 431]
abbrev gs := gensFor 3203970 448 3203970
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3203970 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3203970 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 3203970 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 3203970 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3203970 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 3203970 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level43890 : Covers 3203970 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words43890 : List (List Nat) := [[419, 419], [13, 47, 431]]
theorem level3203970 : Covers 3203970 gs 3203970 :=
  enlarge_seeds (n:=73) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3203970 448 = true := check_of_cover (by decide) level3203970
#print axioms fallback
end Q3203970
namespace Q3202290
def allowed : List Nat := [11, 19, 29, 31, 37, 53, 61, 71, 97, 107, 157, 181, 241, 271, 313]
abbrev gs := gensFor 3202290 448 3202290
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3202290 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3202290 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 3202290 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 3202290 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 3202290 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[31, 61]]
theorem level8190 : Covers 3202290 gs 8190 :=
  enlarge_seeds (n:=13) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8190 : List (List Nat) := [[181, 181], [157, 313]]
theorem level139230 : Covers 3202290 gs 139230 :=
  enlarge_seeds (n:=17) (ws:=words8190) level8190 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words139230 : List (List Nat) := [[37, 53, 71], [29, 97, 107, 241]]
theorem level3202290 : Covers 3202290 gs 3202290 :=
  enlarge_seeds (n:=23) (ws:=words139230) level139230 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3202290 448 = true := check_of_cover (by decide) level3202290
#print axioms fallback
end Q3202290
namespace Q3215940
def allowed : List Nat := [11, 17, 29, 37, 41, 43, 47, 61, 67, 127, 157, 163, 239, 349, 421]
abbrev gs := gensFor 3215940 448 3215940
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3215940 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 3215940 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 3215940 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 3215940 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 3215940 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [29, 29]]
theorem level5460 : Covers 3215940 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5460 : List (List Nat) := [[43, 127], [67, 163]]
theorem level103740 : Covers 3215940 gs 103740 :=
  enlarge_seeds (n:=19) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words103740 : List (List Nat) := [[29, 41, 349], [47, 157, 239]]
theorem level3215940 : Covers 3215940 gs 3215940 :=
  enlarge_seeds (n:=31) (ws:=words103740) level103740 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3215940 448 = true := check_of_cover (by decide) level3215940
#print axioms fallback
end Q3215940
namespace Q3188010
def allowed : List Nat := [11, 13, 23, 31, 37, 71, 109, 127, 149, 193, 211]
abbrev gs := gensFor 3188010 448 3188010
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3188010 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3188010 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 3188010 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 3188010 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3188010 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level3570 : Covers 3188010 gs 3570 :=
  enlarge_seeds (n:=17) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3570 : List (List Nat) := [[37, 193], [11, 23, 127]]
theorem level67830 : Covers 3188010 gs 67830 :=
  enlarge_seeds (n:=19) (ws:=words3570) level3570 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words67830 : List (List Nat) := [[71, 109, 149]]
theorem level3188010 : Covers 3188010 gs 3188010 :=
  enlarge_seeds (n:=47) (ws:=words67830) level67830 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3188010 448 = true := check_of_cover (by decide) level3188010
#print axioms fallback
end Q3188010
namespace Q3209430
def allowed : List Nat := [11, 13, 37, 61, 67, 149, 151, 193, 211, 331, 373, 379]
abbrev gs := gensFor 3209430 448 3209430
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3209430 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3209430 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 3209430 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 3209430 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level210 : Covers 3209430 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level3570 : Covers 3209430 gs 3570 :=
  enlarge_seeds (n:=17) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3570 : List (List Nat) := [[37, 193], [67, 373], [151, 331]]
theorem level103530 : Covers 3209430 gs 103530 :=
  enlarge_seeds (n:=29) (ws:=words3570) level3570 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words103530 : List (List Nat) := [[11, 149, 379]]
theorem level3209430 : Covers 3209430 gs 3209430 :=
  enlarge_seeds (n:=31) (ws:=words103530) level103530 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3209430 448 = true := check_of_cover (by decide) level3209430
#print axioms fallback
end Q3209430
namespace Q3220140
def allowed : List Nat := [13, 19, 29, 59, 61, 71, 83, 97, 167, 199, 223, 233, 421]
abbrev gs := gensFor 3220140 449 3220140
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3220140 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 3220140 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 3220140 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 3220140 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 3220140 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [13, 97]]
theorem level4620 : Covers 3220140 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167]]
theorem level78540 : Covers 3220140 gs 78540 :=
  enlarge_seeds (n:=17) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words78540 : List (List Nat) := [[19, 19, 59, 59], [83, 199, 233], [13, 29, 71, 223]]
theorem level3220140 : Covers 3220140 gs 3220140 :=
  enlarge_seeds (n:=41) (ws:=words78540) level78540 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3220140 449 = true := check_of_cover (by decide) level3220140
#print axioms fallback
end Q3220140
namespace Q3259410
def allowed : List Nat := [13, 23, 29, 31, 71, 173, 211, 223, 227, 239]
abbrev gs := gensFor 3259410 449 3259410
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3259410 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3259410 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 3259410 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 3259410 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3259410 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 3259410 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level39270 : Covers 3259410 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words39270 : List (List Nat) := [[173, 227], [13, 29, 71, 223]]
theorem level3259410 : Covers 3259410 gs 3259410 :=
  enlarge_seeds (n:=83) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3259410 449 = true := check_of_cover (by decide) level3259410
#print axioms fallback
end Q3259410
namespace Q3247860
def allowed : List Nat := [13, 17, 23, 31, 61, 83, 97, 131, 167, 281, 419, 421]
abbrev gs := gensFor 3247860 449 3247860
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3247860 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[23]]
theorem level4 : Covers 3247860 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 3247860 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 3247860 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 3247860 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [13, 97]]
theorem level4620 : Covers 3247860 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167]]
theorem level87780 : Covers 3247860 gs 87780 :=
  enlarge_seeds (n:=19) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words87780 : List (List Nat) := [[419, 419], [31, 131, 281]]
theorem level3247860 : Covers 3247860 gs 3247860 :=
  enlarge_seeds (n:=37) (ws:=words87780) level87780 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3247860 449 = true := check_of_cover (by decide) level3247860
#print axioms fallback
end Q3247860
namespace Q3240930
def allowed : List Nat := [13, 17, 29, 31, 41, 47, 83, 167, 193, 211, 239]
abbrev gs := gensFor 3240930 449 3240930
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3240930 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3240930 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 3240930 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 3240930 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3240930 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 3240930 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem level53130 : Covers 3240930 gs 53130 :=
  enlarge_seeds (n:=23) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words53130 : List (List Nat) := [[41, 47, 193]]
theorem level3240930 : Covers 3240930 gs 3240930 :=
  enlarge_seeds (n:=61) (ws:=words53130) level53130 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3240930 449 = true := check_of_cover (by decide) level3240930
#print axioms fallback
end Q3240930
namespace Q3245970
def allowed : List Nat := [11, 19, 31, 37, 43, 67, 71, 127, 163, 211, 233, 421]
abbrev gs := gensFor 3245970 449 3245970
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3245970 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3245970 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 3245970 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 3245970 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3245970 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 3245970 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem level79170 : Covers 3245970 gs 79170 :=
  enlarge_seeds (n:=29) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words79170 : List (List Nat) := [[67, 71, 233]]
theorem level3245970 : Covers 3245970 gs 3245970 :=
  enlarge_seeds (n:=41) (ws:=words79170) level79170 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3245970 449 = true := check_of_cover (by decide) level3245970
#print axioms fallback
end Q3245970
namespace Q3273270
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 43, 83, 97, 151, 211, 239, 277, 409]
abbrev gs := gensFor 3273270 450 3273270
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3273270 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3273270 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 3273270 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 3273270 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3273270 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 3273270 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level30030 : Covers 3273270 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[37, 43, 151], [19, 97, 277], [23, 83, 409]]
theorem level3273270 : Covers 3273270 gs 3273270 :=
  enlarge_seeds (n:=109) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3273270 450 = true := check_of_cover (by decide) level3273270
#print axioms fallback
end Q3273270
namespace Q3294060
def allowed : List Nat := [13, 17, 19, 61, 83, 97, 137, 167, 271, 421]
abbrev gs := gensFor 3294060 450 3294060
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3294060 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 3294060 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 3294060 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 3294060 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 3294060 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [13, 97]]
theorem level4620 : Covers 3294060 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167]]
theorem level106260 : Covers 3294060 gs 106260 :=
  enlarge_seeds (n:=23) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words106260 : List (List Nat) := [[83, 137, 271]]
theorem level3294060 : Covers 3294060 gs 3294060 :=
  enlarge_seeds (n:=31) (ws:=words106260) level106260 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3294060 450 = true := check_of_cover (by decide) level3294060
#print axioms fallback
end Q3294060
namespace Q3295110
def allowed : List Nat := [11, 19, 31, 37, 43, 67, 97, 127, 163, 211, 277, 421]
abbrev gs := gensFor 3295110 450 3295110
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3295110 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3295110 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 3295110 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 3295110 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3295110 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 3295110 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem level46410 : Covers 3295110 gs 46410 :=
  enlarge_seeds (n:=17) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words46410 : List (List Nat) := [[19, 97, 277]]
theorem level3295110 : Covers 3295110 gs 3295110 :=
  enlarge_seeds (n:=71) (ws:=words46410) level46410 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3295110 450 = true := check_of_cover (by decide) level3295110
#print axioms fallback
end Q3295110
namespace Q3304290
def allowed : List Nat := [7, 13, 23, 41, 47, 61, 101, 173, 211, 227, 229, 331, 433]
abbrev gs := gensFor 3304290 450 3304290
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3304290 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3304290 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 3304290 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 3304290 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level330 : Covers 3304290 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words330 : List (List Nat) := [[331], [7, 23, 41]]
theorem level5610 : Covers 3304290 gs 5610 :=
  enlarge_seeds (n:=17) (ws:=words330) level330 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5610 : List (List Nat) := [[7, 7, 229], [173, 227], [13, 47, 101]]
theorem level106590 : Covers 3304290 gs 106590 :=
  enlarge_seeds (n:=19) (ws:=words5610) level5610 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words106590 : List (List Nat) := [[7, 211, 433]]
theorem level3304290 : Covers 3304290 gs 3304290 :=
  enlarge_seeds (n:=31) (ws:=words106590) level106590 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3304290 450 = true := check_of_cover (by decide) level3304290
#print axioms fallback
end Q3304290
namespace Q3333330
def allowed : List Nat := [17, 19, 23, 29, 31, 61, 73, 107, 127, 137, 179, 181, 239, 271, 383]
abbrev gs := gensFor 3333330 451 3333330
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3333330 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3333330 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17], [23]]
theorem level18 : Covers 3333330 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [73]]
theorem level90 : Covers 3333330 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 3333330 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[31, 61], [23, 137]]
theorem level6930 : Covers 3333330 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[29, 239]]
theorem level90090 : Covers 3333330 gs 90090 :=
  enlarge_seeds (n:=13) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90090 : List (List Nat) := [[29, 73, 383], [107, 127, 179]]
theorem level3333330 : Covers 3333330 gs 3333330 :=
  enlarge_seeds (n:=37) (ws:=words90090) level90090 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3333330 451 = true := check_of_cover (by decide) level3333330
#print axioms fallback
end Q3333330
namespace Q3377220
def allowed : List Nat := [13, 19, 29, 59, 61, 71, 83, 97, 167, 223, 421]
abbrev gs := gensFor 3377220 451 3377220
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3377220 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 3377220 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 3377220 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 3377220 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 3377220 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [13, 97]]
theorem level4620 : Covers 3377220 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167]]
theorem level78540 : Covers 3377220 gs 78540 :=
  enlarge_seeds (n:=17) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words78540 : List (List Nat) := [[19, 19, 59, 59], [13, 29, 71, 223]]
theorem level3377220 : Covers 3377220 gs 3377220 :=
  enlarge_seeds (n:=43) (ws:=words78540) level78540 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3377220 451 = true := check_of_cover (by decide) level3377220
#print axioms fallback
end Q3377220
namespace Q3365670
def allowed : List Nat := [13, 17, 23, 29, 59, 61, 139, 149, 211, 239, 277, 281, 349]
abbrev gs := gensFor 3365670 451 3365670
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3365670 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3365670 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 3365670 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 3365670 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level210 : Covers 3365670 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 3365670 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239], [139, 349]]
theorem level71610 : Covers 3365670 gs 71610 :=
  enlarge_seeds (n:=31) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words71610 : List (List Nat) := [[23, 277, 281], [17, 23, 59, 149]]
theorem level3365670 : Covers 3365670 gs 3365670 :=
  enlarge_seeds (n:=47) (ws:=words71610) level71610 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3365670 451 = true := check_of_cover (by decide) level3365670
#print axioms fallback
end Q3365670
namespace Q3327870
def allowed : List Nat := [11, 19, 31, 37, 41, 43, 127, 137, 211, 313, 421]
abbrev gs := gensFor 3327870 451 3327870
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3327870 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3327870 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 3327870 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 3327870 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3327870 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 3327870 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127]]
theorem level62790 : Covers 3327870 gs 62790 :=
  enlarge_seeds (n:=23) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words62790 : List (List Nat) := [[41, 137, 313]]
theorem level3327870 : Covers 3327870 gs 3327870 :=
  enlarge_seeds (n:=53) (ws:=words62790) level62790 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3327870 451 = true := check_of_cover (by decide) level3327870
#print axioms fallback
end Q3327870
namespace Q3366510
def allowed : List Nat := [11, 13, 31, 37, 61, 193, 211, 331]
abbrev gs := gensFor 3366510 451 3366510
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3366510 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3366510 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 3366510 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 3366510 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3366510 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level3570 : Covers 3366510 gs 3570 :=
  enlarge_seeds (n:=17) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3570 : List (List Nat) := [[37, 193]]
theorem level82110 : Covers 3366510 gs 82110 :=
  enlarge_seeds (n:=23) (ws:=words3570) level3570 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words82110 : List (List Nat) := [[61, 61, 331]]
theorem level3366510 : Covers 3366510 gs 3366510 :=
  enlarge_seeds (n:=41) (ws:=words82110) level82110 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3366510 451 = true := check_of_cover (by decide) level3366510
#print axioms fallback
end Q3366510
namespace Q3354780
def allowed : List Nat := [7, 19, 29, 31, 37, 47, 53, 61, 79, 109, 131, 139, 191, 283]
abbrev gs := gensFor 3354780 451 3354780
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3354780 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 3354780 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 3354780 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 3354780 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level660 : Covers 3354780 gs 660 :=
  enlarge_seeds (n:=11) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words660 : List (List Nat) := [[7, 283], [19, 139]]
theorem level8580 : Covers 3354780 gs 8580 :=
  enlarge_seeds (n:=13) (ws:=words660) level660 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8580 : List (List Nat) := [[131, 131], [31, 47, 53]]
theorem level145860 : Covers 3354780 gs 145860 :=
  enlarge_seeds (n:=17) (ws:=words8580) level8580 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words145860 : List (List Nat) := [[29, 79, 191], [7, 31, 37, 109]]
theorem level3354780 : Covers 3354780 gs 3354780 :=
  enlarge_seeds (n:=23) (ws:=words145860) level145860 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3354780 451 = true := check_of_cover (by decide) level3354780
#print axioms fallback
end Q3354780
namespace Q3341910
def allowed : List Nat := [7, 17, 31, 61, 131, 181, 193, 211, 331]
abbrev gs := gensFor 3341910 451 3341910
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3341910 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3341910 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 3341910 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 3341910 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level330 : Covers 3341910 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words330 : List (List Nat) := [[331]]
theorem level4290 : Covers 3341910 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4290 : List (List Nat) := [[61, 211], [131, 131]]
theorem level81510 : Covers 3341910 gs 81510 :=
  enlarge_seeds (n:=19) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words81510 : List (List Nat) := [[7, 181, 193]]
theorem level3341910 : Covers 3341910 gs 3341910 :=
  enlarge_seeds (n:=41) (ws:=words81510) level81510 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3341910 451 = true := check_of_cover (by decide) level3341910
#print axioms fallback
end Q3341910
namespace Q3423420
def allowed : List Nat := [17, 23, 29, 31, 37, 43, 53, 67, 71, 73, 83, 107, 127, 163, 167, 181, 257, 263, 397, 439]
abbrev gs := gensFor 3423420 452 3423420
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3423420 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[23]]
theorem level4 : Covers 3423420 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17], [29]]
theorem level36 : Covers 3423420 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 3423420 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180 : List (List Nat) := [[181], [17, 53]]
theorem level1260 : Covers 3423420 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1260 : List (List Nat) := [[71, 71], [73, 397]]
theorem level13860 : Covers 3423420 gs 13860 :=
  enlarge_seeds (n:=11) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words13860 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem level180180 : Covers 3423420 gs 180180 :=
  enlarge_seeds (n:=13) (ws:=words13860) level13860 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180180 : List (List Nat) := [[107, 257, 439], [43, 67, 127, 163]]
theorem level3423420 : Covers 3423420 gs 3423420 :=
  enlarge_seeds (n:=19) (ws:=words180180) level180180 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3423420 452 = true := check_of_cover (by decide) level3423420
#print axioms fallback
end Q3423420
namespace Q3393390
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 151, 211, 239]
abbrev gs := gensFor 3393390 452 3393390
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3393390 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3393390 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 3393390 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 3393390 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3393390 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 3393390 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level30030 : Covers 3393390 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[37, 43, 151]]
theorem level3393390 : Covers 3393390 gs 3393390 :=
  enlarge_seeds (n:=113) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3393390 452 = true := check_of_cover (by decide) level3393390
#print axioms fallback
end Q3393390
namespace Q3416490
def allowed : List Nat := [13, 19, 23, 37, 47, 83, 97, 151, 167, 181, 271]
abbrev gs := gensFor 3416490 452 3416490
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3416490 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3416490 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [23]]
theorem level18 : Covers 3416490 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 3416490 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 3416490 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level6930 : Covers 3416490 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[83, 167]]
theorem level117810 : Covers 3416490 gs 117810 :=
  enlarge_seeds (n:=17) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words117810 : List (List Nat) := [[47, 83, 151]]
theorem level3416490 : Covers 3416490 gs 3416490 :=
  enlarge_seeds (n:=29) (ws:=words117810) level117810 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3416490 452 = true := check_of_cover (by decide) level3416490
#print axioms fallback
end Q3416490
namespace Q3434340
def allowed : List Nat := [11, 29, 43, 47, 61, 67, 73, 127, 157, 163, 239, 421]
abbrev gs := gensFor 3434340 452 3434340
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3434340 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 3434340 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 3434340 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[73]]
theorem level60 : Covers 3434340 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 3434340 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [29, 29]]
theorem level5460 : Covers 3434340 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5460 : List (List Nat) := [[43, 127], [67, 163]]
theorem level92820 : Covers 3434340 gs 92820 :=
  enlarge_seeds (n:=17) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words92820 : List (List Nat) := [[47, 157, 239]]
theorem level3434340 : Covers 3434340 gs 3434340 :=
  enlarge_seeds (n:=37) (ws:=words92820) level92820 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3434340 452 = true := check_of_cover (by decide) level3434340
#print axioms fallback
end Q3434340
namespace Q3387930
def allowed : List Nat := [11, 19, 31, 37, 43, 53, 67, 71, 127, 163, 211, 421]
abbrev gs := gensFor 3387930 452 3387930
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3387930 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3387930 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 3387930 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 3387930 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3387930 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 3387930 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem level46410 : Covers 3387930 gs 46410 :=
  enlarge_seeds (n:=17) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words46410 : List (List Nat) := [[37, 53, 71]]
theorem level3387930 : Covers 3387930 gs 3387930 :=
  enlarge_seeds (n:=73) (ws:=words46410) level46410 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3387930 452 = true := check_of_cover (by decide) level3387930
#print axioms fallback
end Q3387930
namespace Q3404310
def allowed : List Nat := [11, 17, 19, 31, 37, 67, 71, 73, 163, 211, 233, 269, 277, 421]
abbrev gs := gensFor 3404310 452 3404310
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3404310 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3404310 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 3404310 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 3404310 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3404310 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 3404310 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[67, 163], [11, 17, 73]]
theorem level79170 : Covers 3404310 gs 79170 :=
  enlarge_seeds (n:=29) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words79170 : List (List Nat) := [[67, 71, 233], [17, 269, 277]]
theorem level3404310 : Covers 3404310 gs 3404310 :=
  enlarge_seeds (n:=43) (ws:=words79170) level79170 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3404310 452 = true := check_of_cover (by decide) level3404310
#print axioms fallback
end Q3404310
namespace Q3395490
def allowed : List Nat := [11, 13, 17, 31, 71, 83, 107, 151, 211, 281, 307]
abbrev gs := gensFor 3395490 452 3395490
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3395490 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3395490 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 3395490 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 3395490 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3395490 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level3990 : Covers 3395490 gs 3990 :=
  enlarge_seeds (n:=19) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3990 : List (List Nat) := [[13, 307], [71, 281]]
theorem level91770 : Covers 3395490 gs 91770 :=
  enlarge_seeds (n:=23) (ws:=words3990) level3990 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words91770 : List (List Nat) := [[31, 83, 107], [11, 13, 17, 151]]
theorem level3395490 : Covers 3395490 gs 3395490 :=
  enlarge_seeds (n:=37) (ws:=words91770) level91770 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3395490 452 = true := check_of_cover (by decide) level3395490
#print axioms fallback
end Q3395490
namespace Q3427710
def allowed : List Nat := [7, 23, 29, 31, 61, 79, 191, 211, 317, 331]
abbrev gs := gensFor 3427710 452 3427710
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3427710 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3427710 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 3427710 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 3427710 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level330 : Covers 3427710 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words330 : List (List Nat) := [[331]]
theorem level4290 : Covers 3427710 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4290 : List (List Nat) := [[61, 211], [7, 29, 317]]
theorem level72930 : Covers 3427710 gs 72930 :=
  enlarge_seeds (n:=17) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words72930 : List (List Nat) := [[29, 79, 191]]
theorem level3427710 : Covers 3427710 gs 3427710 :=
  enlarge_seeds (n:=47) (ws:=words72930) level72930 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3427710 452 = true := check_of_cover (by decide) level3427710
#print axioms fallback
end Q3427710
namespace Q3453450
def allowed : List Nat := [17, 19, 31, 37, 53, 59, 61, 89, 151, 233, 263, 271, 347, 383]
abbrev gs := gensFor 3453450 453 3453450
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3453450 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3453450 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 3453450 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level150 : Covers 3453450 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[151], [17, 53]]
theorem level1050 : Covers 3453450 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1050 : List (List Nat) := [[59, 89], [31, 271]]
theorem level11550 : Covers 3453450 gs 11550 :=
  enlarge_seeds (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words11550 : List (List Nat) := [[233, 347], [17, 31, 263]]
theorem level150150 : Covers 3453450 gs 150150 :=
  enlarge_seeds (n:=13) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150150 : List (List Nat) := [[17, 31, 61, 383]]
theorem level3453450 : Covers 3453450 gs 3453450 :=
  enlarge_seeds (n:=23) (ws:=words150150) level150150 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3453450 453 = true := check_of_cover (by decide) level3453450
#print axioms fallback
end Q3453450
namespace Q3483480
def allowed : List Nat := [17, 19, 23, 31, 37, 41, 43, 73, 127, 137, 151, 241, 263, 271, 359, 419]
abbrev gs := gensFor 3483480 453 3483480
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3483480 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19], [23]]
theorem level8 : Covers 3483480 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 3483480 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 3483480 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[241]]
theorem level840 : Covers 3483480 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words840 : List (List Nat) := [[41, 41], [31, 271]]
theorem level9240 : Covers 3483480 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words9240 : List (List Nat) := [[17, 31, 263], [419, 419]]
theorem level120120 : Covers 3483480 gs 120120 :=
  enlarge_seeds (n:=13) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120120 : List (List Nat) := [[37, 43, 151], [127, 137, 359]]
theorem level3483480 : Covers 3483480 gs 3483480 :=
  enlarge_seeds (n:=29) (ws:=words120120) level120120 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3483480 453 = true := check_of_cover (by decide) level3483480
#print axioms fallback
end Q3483480
namespace Q3495030
def allowed : List Nat := [13, 19, 23, 29, 31, 97, 173, 211, 227, 239, 277]
abbrev gs := gensFor 3495030 453 3495030
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3495030 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3495030 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 3495030 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 3495030 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3495030 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 3495030 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level39270 : Covers 3495030 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words39270 : List (List Nat) := [[173, 227], [19, 97, 277]]
theorem level3495030 : Covers 3495030 gs 3495030 :=
  enlarge_seeds (n:=89) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3495030 453 = true := check_of_cover (by decide) level3495030
#print axioms fallback
end Q3495030
namespace Q3467310
def allowed : List Nat := [13, 17, 29, 31, 47, 211, 239, 419, 431]
abbrev gs := gensFor 3467310 453 3467310
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3467310 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3467310 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 3467310 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 3467310 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3467310 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 3467310 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level43890 : Covers 3467310 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words43890 : List (List Nat) := [[419, 419], [13, 47, 431]]
theorem level3467310 : Covers 3467310 gs 3467310 :=
  enlarge_seeds (n:=79) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3467310 453 = true := check_of_cover (by decide) level3467310
#print axioms fallback
end Q3467310
namespace Q3475290
def allowed : List Nat := [11, 17, 29, 31, 37, 41, 43, 73, 127, 131, 211, 281, 349, 421]
abbrev gs := gensFor 3475290 453 3475290
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3475290 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3475290 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 3475290 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[37]]
theorem level30 : Covers 3475290 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3475290 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 3475290 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [11, 17, 73]]
theorem level51870 : Covers 3475290 gs 51870 :=
  enlarge_seeds (n:=19) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words51870 : List (List Nat) := [[29, 41, 349], [31, 131, 281]]
theorem level3475290 : Covers 3475290 gs 3475290 :=
  enlarge_seeds (n:=67) (ws:=words51870) level51870 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3475290 453 = true := check_of_cover (by decide) level3475290
#print axioms fallback
end Q3475290
namespace Q3469830
def allowed : List Nat := [11, 17, 19, 37, 43, 47, 61, 67, 71, 73, 83, 89, 127, 163, 211, 257, 421]
abbrev gs := gensFor 3469830 453 3469830
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3469830 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3469830 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 3469830 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 3469830 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level210 : Covers 3469830 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 3469830 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [67, 163], [11, 17, 73]]
theorem level84630 : Covers 3469830 gs 84630 :=
  enlarge_seeds (n:=31) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words84630 : List (List Nat) := [[37, 89, 257], [11, 47, 71, 83]]
theorem level3469830 : Covers 3469830 gs 3469830 :=
  enlarge_seeds (n:=41) (ws:=words84630) level84630 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3469830 453 = true := check_of_cover (by decide) level3469830
#print axioms fallback
end Q3469830
namespace Q3543540
def allowed : List Nat := [17, 19, 31, 37, 43, 61, 83, 151, 167, 199, 263, 421]
abbrev gs := gensFor 3543540 454 3543540
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3543540 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 3543540 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 3543540 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 3543540 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 3543540 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [19, 199]]
theorem level4620 : Covers 3543540 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem level60060 : Covers 3543540 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60060 : List (List Nat) := [[37, 43, 151]]
theorem level3543540 : Covers 3543540 gs 3543540 :=
  enlarge_seeds (n:=59) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3543540 454 = true := check_of_cover (by decide) level3543540
#print axioms fallback
end Q3543540
namespace Q3550470
def allowed : List Nat := [13, 17, 19, 31, 59, 61, 83, 89, 103, 157, 167, 211, 421]
abbrev gs := gensFor 3550470 454 3550470
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3550470 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3550470 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 3550470 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 3550470 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3550470 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 3550470 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[83, 167], [103, 157]]
theorem level66990 : Covers 3550470 gs 66990 :=
  enlarge_seeds (n:=29) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words66990 : List (List Nat) := [[17, 17, 19, 61], [59, 89, 421]]
theorem level3550470 : Covers 3550470 gs 3550470 :=
  enlarge_seeds (n:=53) (ws:=words66990) level66990 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3550470 454 = true := check_of_cover (by decide) level3550470
#print axioms fallback
end Q3550470
namespace Q3504270
def allowed : List Nat := [13, 17, 29, 31, 79, 83, 149, 167, 211, 239, 349, 353]
abbrev gs := gensFor 3504270 454 3504270
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3504270 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3504270 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 3504270 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 3504270 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3504270 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 3504270 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem level85470 : Covers 3504270 gs 85470 :=
  enlarge_seeds (n:=37) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words85470 : List (List Nat) := [[13, 149, 353], [31, 79, 349]]
theorem level3504270 : Covers 3504270 gs 3504270 :=
  enlarge_seeds (n:=41) (ws:=words85470) level85470 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3504270 454 = true := check_of_cover (by decide) level3504270
#print axioms fallback
end Q3504270
namespace Q3527160
def allowed : List Nat := [11, 23, 29, 37, 41, 53, 67, 73, 107, 131, 163, 211, 241, 317, 383]
abbrev gs := gensFor 3527160 454 3527160
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3527160 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [23]]
theorem level8 : Covers 3527160 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level24 : Covers 3527160 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 3527160 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[11, 11], [241]]
theorem level840 : Covers 3527160 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words840 : List (List Nat) := [[29, 29], [41, 41], [53, 317]]
theorem level10920 : Covers 3527160 gs 10920 :=
  enlarge_seeds (n:=13) (ws:=words840) level840 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words10920 : List (List Nat) := [[67, 163]]
theorem level185640 : Covers 3527160 gs 185640 :=
  enlarge_seeds (n:=17) (ws:=words10920) level10920 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words185640 : List (List Nat) := [[37, 131, 383], [41, 73, 107, 211]]
theorem level3527160 : Covers 3527160 gs 3527160 :=
  enlarge_seeds (n:=19) (ws:=words185640) level185640 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3527160 454 = true := check_of_cover (by decide) level3527160
#print axioms fallback
end Q3527160
namespace Q3530730
def allowed : List Nat := [11, 13, 31, 37, 61, 193, 211, 331, 337, 443]
abbrev gs := gensFor 3530730 454 3530730
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3530730 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3530730 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 3530730 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 3530730 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3530730 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level3570 : Covers 3530730 gs 3570 :=
  enlarge_seeds (n:=17) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3570 : List (List Nat) := [[37, 193]]
theorem level82110 : Covers 3530730 gs 82110 :=
  enlarge_seeds (n:=23) (ws:=words3570) level3570 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words82110 : List (List Nat) := [[61, 61, 331], [11, 337, 443]]
theorem level3530730 : Covers 3530730 gs 3530730 :=
  enlarge_seeds (n:=43) (ws:=words82110) level82110 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3530730 454 = true := check_of_cover (by decide) level3530730
#print axioms fallback
end Q3530730
namespace Q3504930
def allowed : List Nat := [7, 17, 31, 61, 131, 181, 193, 211, 331]
abbrev gs := gensFor 3504930 454 3504930
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3504930 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3504930 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 3504930 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 3504930 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level330 : Covers 3504930 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words330 : List (List Nat) := [[331]]
theorem level4290 : Covers 3504930 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4290 : List (List Nat) := [[61, 211], [131, 131]]
theorem level81510 : Covers 3504930 gs 81510 :=
  enlarge_seeds (n:=19) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words81510 : List (List Nat) := [[7, 181, 193]]
theorem level3504930 : Covers 3504930 gs 3504930 :=
  enlarge_seeds (n:=43) (ws:=words81510) level81510 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3504930 454 = true := check_of_cover (by decide) level3504930
#print axioms fallback
end Q3504930
namespace Q3573570
def allowed : List Nat := [19, 23, 31, 37, 41, 47, 59, 61, 67, 73, 103, 139, 157, 193, 233, 241, 251, 347, 349]
abbrev gs := gensFor 3573570 455 3573570
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3573570 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3573570 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 3573570 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 3573570 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level1470 : Covers 3573570 gs 1470 :=
  enlarge_seeds (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1470 : List (List Nat) := [[41, 251]]
theorem level16170 : Covers 3573570 gs 16170 :=
  enlarge_seeds (n:=11) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16170 : List (List Nat) := [[103, 157], [139, 349], [233, 347]]
theorem level210210 : Covers 3573570 gs 210210 :=
  enlarge_seeds (n:=13) (ws:=words16170) level16170 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210210 : List (List Nat) := [[19, 37, 67, 241], [47, 47, 73, 73], [23, 59, 61, 193]]
theorem level3573570 : Covers 3573570 gs 3573570 :=
  enlarge_seeds (n:=17) (ws:=words210210) level210210 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3573570 455 = true := check_of_cover (by decide) level3573570
#print axioms fallback
end Q3573570
namespace Q3612840
def allowed : List Nat := [13, 19, 29, 31, 37, 41, 43, 47, 59, 73, 151, 241, 271, 283, 419]
abbrev gs := gensFor 3612840 455 3612840
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3612840 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level8 : Covers 3612840 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level24 : Covers 3612840 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 3612840 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[241]]
theorem level840 : Covers 3612840 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words840 : List (List Nat) := [[29, 29], [31, 271]]
theorem level9240 : Covers 3612840 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words9240 : List (List Nat) := [[419, 419], [37, 43, 151]]
theorem level157080 : Covers 3612840 gs 157080 :=
  enlarge_seeds (n:=17) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words157080 : List (List Nat) := [[19, 19, 59, 59], [13, 13, 29, 47, 283]]
theorem level3612840 : Covers 3612840 gs 3612840 :=
  enlarge_seeds (n:=23) (ws:=words157080) level157080 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3612840 455 = true := check_of_cover (by decide) level3612840
#print axioms fallback
end Q3612840
namespace Q3598980
def allowed : List Nat := [13, 17, 23, 31, 47, 61, 83, 97, 131, 167, 281, 419, 421, 431]
abbrev gs := gensFor 3598980 455 3598980
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3598980 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[23]]
theorem level4 : Covers 3598980 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 3598980 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 3598980 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 3598980 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [13, 97]]
theorem level4620 : Covers 3598980 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167]]
theorem level87780 : Covers 3598980 gs 87780 :=
  enlarge_seeds (n:=19) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words87780 : List (List Nat) := [[419, 419], [13, 47, 431], [31, 131, 281]]
theorem level3598980 : Covers 3598980 gs 3598980 :=
  enlarge_seeds (n:=41) (ws:=words87780) level87780 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3598980 455 = true := check_of_cover (by decide) level3598980
#print axioms fallback
end Q3598980
namespace Q3559710
def allowed : List Nat := [13, 17, 29, 31, 41, 47, 83, 167, 193, 211, 239]
abbrev gs := gensFor 3559710 455 3559710
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3559710 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3559710 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 3559710 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 3559710 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3559710 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 3559710 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem level53130 : Covers 3559710 gs 53130 :=
  enlarge_seeds (n:=23) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words53130 : List (List Nat) := [[41, 47, 193]]
theorem level3559710 : Covers 3559710 gs 3559710 :=
  enlarge_seeds (n:=67) (ws:=words53130) level53130 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3559710 455 = true := check_of_cover (by decide) level3559710
#print axioms fallback
end Q3559710
namespace Q3579030
def allowed : List Nat := [11, 29, 31, 37, 43, 53, 61, 67, 71, 109, 149, 181, 271, 277]
abbrev gs := gensFor 3579030 455 3579030
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3579030 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3579030 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 3579030 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[37]]
theorem level90 : Covers 3579030 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 3579030 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[31, 61]]
theorem level8190 : Covers 3579030 gs 8190 :=
  enlarge_seeds (n:=13) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8190 : List (List Nat) := [[181, 181], [37, 53, 71]]
theorem level155610 : Covers 3579030 gs 155610 :=
  enlarge_seeds (n:=19) (ws:=words8190) level8190 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words155610 : List (List Nat) := [[67, 109, 277], [29, 43, 67, 149]]
theorem level3579030 : Covers 3579030 gs 3579030 :=
  enlarge_seeds (n:=23) (ws:=words155610) level155610 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3579030 455 = true := check_of_cover (by decide) level3579030
#print axioms fallback
end Q3579030
namespace Q3594990
def allowed : List Nat := [11, 13, 23, 31, 37, 71, 89, 109, 127, 149, 163, 173, 193, 211]
abbrev gs := gensFor 3594990 455 3594990
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3594990 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3594990 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 3594990 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 3594990 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3594990 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level3570 : Covers 3594990 gs 3570 :=
  enlarge_seeds (n:=17) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3570 : List (List Nat) := [[37, 193], [11, 23, 127]]
theorem level67830 : Covers 3594990 gs 67830 :=
  enlarge_seeds (n:=19) (ws:=words3570) level3570 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words67830 : List (List Nat) := [[71, 109, 149], [89, 163, 173]]
theorem level3594990 : Covers 3594990 gs 3594990 :=
  enlarge_seeds (n:=53) (ws:=words67830) level67830 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3594990 455 = true := check_of_cover (by decide) level3594990
#print axioms fallback
end Q3594990
namespace Q3587010
def allowed : List Nat := [11, 13, 23, 41, 61, 103, 137, 167, 211, 241, 307]
abbrev gs := gensFor 3587010 455 3587010
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3587010 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3587010 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 3587010 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 3587010 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level210 : Covers 3587010 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level3990 : Covers 3587010 gs 3990 :=
  enlarge_seeds (n:=19) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3990 : List (List Nat) := [[13, 307]]
theorem level115710 : Covers 3587010 gs 115710 :=
  enlarge_seeds (n:=29) (ws:=words3990) level3990 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words115710 : List (List Nat) := [[41, 103, 137], [23, 167, 241]]
theorem level3587010 : Covers 3587010 gs 3587010 :=
  enlarge_seeds (n:=31) (ws:=words115710) level115710 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3587010 455 = true := check_of_cover (by decide) level3587010
#print axioms fallback
end Q3587010
namespace Q3663660
def allowed : List Nat := [17, 19, 23, 31, 37, 43, 83, 151, 167, 181, 199, 241, 263, 409, 421]
abbrev gs := gensFor 3663660 456 3663660
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3663660 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 3663660 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 3663660 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 3663660 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[181], [241]]
theorem level420 : Covers 3663660 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [19, 199]]
theorem level4620 : Covers 3663660 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem level60060 : Covers 3663660 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60060 : List (List Nat) := [[37, 43, 151], [23, 83, 409]]
theorem level3663660 : Covers 3663660 gs 3663660 :=
  enlarge_seeds (n:=61) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3663660 456 = true := check_of_cover (by decide) level3663660
#print axioms fallback
end Q3663660
namespace Q3652110
def allowed : List Nat := [13, 19, 23, 29, 37, 47, 83, 97, 127, 151, 173, 181, 239, 271, 311]
abbrev gs := gensFor 3652110 456 3652110
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3652110 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3652110 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [23]]
theorem level18 : Covers 3652110 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 3652110 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 3652110 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level6930 : Covers 3652110 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[29, 239]]
theorem level117810 : Covers 3652110 gs 117810 :=
  enlarge_seeds (n:=17) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words117810 : List (List Nat) := [[47, 83, 151], [127, 173, 311]]
theorem level3652110 : Covers 3652110 gs 3652110 :=
  enlarge_seeds (n:=31) (ws:=words117810) level117810 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3652110 456 = true := check_of_cover (by decide) level3652110
#print axioms fallback
end Q3652110
namespace Q3642870
def allowed : List Nat := [13, 17, 29, 31, 43, 59, 173, 211, 239, 419]
abbrev gs := gensFor 3642870 456 3642870
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3642870 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3642870 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 3642870 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 3642870 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3642870 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 3642870 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level43890 : Covers 3642870 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words43890 : List (List Nat) := [[419, 419], [43, 59, 173]]
theorem level3642870 : Covers 3642870 gs 3642870 :=
  enlarge_seeds (n:=83) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3642870 456 = true := check_of_cover (by decide) level3642870
#print axioms fallback
end Q3642870
namespace Q3666390
def allowed : List Nat := [11, 19, 31, 37, 43, 53, 67, 71, 97, 127, 163, 211, 277, 421]
abbrev gs := gensFor 3666390 456 3666390
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3666390 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3666390 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 3666390 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 3666390 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3666390 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 3666390 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem level46410 : Covers 3666390 gs 46410 :=
  enlarge_seeds (n:=17) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words46410 : List (List Nat) := [[37, 53, 71], [19, 97, 277]]
theorem level3666390 : Covers 3666390 gs 3666390 :=
  enlarge_seeds (n:=79) (ws:=words46410) level46410 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3666390 456 = true := check_of_cover (by decide) level3666390
#print axioms fallback
end Q3666390
namespace Q3641820
def allowed : List Nat := [11, 17, 31, 37, 41, 43, 61, 79, 127, 137, 223, 257, 313, 421]
abbrev gs := gensFor 3641820 456 3641820
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3641820 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 3641820 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 3641820 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 3641820 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 3641820 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [41, 41]]
theorem level5460 : Covers 3641820 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5460 : List (List Nat) := [[43, 127]]
theorem level125580 : Covers 3641820 gs 125580 :=
  enlarge_seeds (n:=23) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words125580 : List (List Nat) := [[41, 137, 313], [17, 17, 257, 257], [31, 43, 79, 223]]
theorem level3641820 : Covers 3641820 gs 3641820 :=
  enlarge_seeds (n:=29) (ws:=words125580) level125580 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3641820 456 = true := check_of_cover (by decide) level3641820
#print axioms fallback
end Q3641820
namespace Q3639090
def allowed : List Nat := [11, 17, 19, 37, 61, 67, 73, 89, 163, 211, 257, 421]
abbrev gs := gensFor 3639090 456 3639090
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3639090 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3639090 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 3639090 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 3639090 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level210 : Covers 3639090 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 3639090 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[67, 163], [11, 17, 73]]
theorem level84630 : Covers 3639090 gs 84630 :=
  enlarge_seeds (n:=31) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words84630 : List (List Nat) := [[37, 89, 257]]
theorem level3639090 : Covers 3639090 gs 3639090 :=
  enlarge_seeds (n:=43) (ws:=words84630) level84630 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3639090 456 = true := check_of_cover (by decide) level3639090
#print axioms fallback
end Q3639090
namespace Q3723720
def allowed : List Nat := [17, 19, 23, 29, 37, 43, 73, 127, 137, 151, 157, 233, 241, 419]
abbrev gs := gensFor 3723720 457 3723720
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3723720 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19], [23]]
theorem level8 : Covers 3723720 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 3723720 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 3723720 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[241]]
theorem level840 : Covers 3723720 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words840 : List (List Nat) := [[29, 29], [137, 233]]
theorem level9240 : Covers 3723720 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words9240 : List (List Nat) := [[419, 419], [19, 127, 157]]
theorem level120120 : Covers 3723720 gs 120120 :=
  enlarge_seeds (n:=13) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120120 : List (List Nat) := [[37, 43, 151]]
theorem level3723720 : Covers 3723720 gs 3723720 :=
  enlarge_seeds (n:=31) (ws:=words120120) level120120 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3723720 457 = true := check_of_cover (by decide) level3723720
#print axioms fallback
end Q3723720
namespace Q3693690
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 61, 73, 107, 127, 137, 179, 181, 239, 271, 383]
abbrev gs := gensFor 3693690 457 3693690
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3693690 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3693690 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17], [23]]
theorem level18 : Covers 3693690 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 3693690 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 3693690 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[31, 61], [23, 137]]
theorem level6930 : Covers 3693690 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[29, 239]]
theorem level90090 : Covers 3693690 gs 90090 :=
  enlarge_seeds (n:=13) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90090 : List (List Nat) := [[29, 73, 383], [107, 127, 179]]
theorem level3693690 : Covers 3693690 gs 3693690 :=
  enlarge_seeds (n:=41) (ws:=words90090) level90090 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3693690 457 = true := check_of_cover (by decide) level3693690
#print axioms fallback
end Q3693690
namespace Q3730650
def allowed : List Nat := [13, 23, 29, 31, 43, 47, 59, 67, 83, 107, 127, 137, 151, 173, 233, 271, 347]
abbrev gs := gensFor 3730650 457 3730650
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3730650 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3730650 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 3730650 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level150 : Covers 3730650 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[151], [13, 127]]
theorem level1050 : Covers 3730650 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1050 : List (List Nat) := [[23, 137], [31, 271]]
theorem level11550 : Covers 3730650 gs 11550 :=
  enlarge_seeds (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words11550 : List (List Nat) := [[233, 347], [29, 67, 107], [43, 59, 173]]
theorem level196350 : Covers 3730650 gs 196350 :=
  enlarge_seeds (n:=17) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words196350 : List (List Nat) := [[47, 83, 151]]
theorem level3730650 : Covers 3730650 gs 3730650 :=
  enlarge_seeds (n:=19) (ws:=words196350) level196350 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3730650 457 = true := check_of_cover (by decide) level3730650
#print axioms fallback
end Q3730650
namespace Q3691380
def allowed : List Nat := [13, 19, 29, 59, 61, 71, 83, 97, 167, 223, 421]
abbrev gs := gensFor 3691380 457 3691380
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3691380 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 3691380 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 3691380 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 3691380 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 3691380 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [13, 97]]
theorem level4620 : Covers 3691380 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167]]
theorem level78540 : Covers 3691380 gs 78540 :=
  enlarge_seeds (n:=17) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words78540 : List (List Nat) := [[19, 19, 59, 59], [13, 29, 71, 223]]
theorem level3691380 : Covers 3691380 gs 3691380 :=
  enlarge_seeds (n:=47) (ws:=words78540) level78540 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3691380 457 = true := check_of_cover (by decide) level3691380
#print axioms fallback
end Q3691380
namespace Q3675210
def allowed : List Nat := [13, 17, 29, 31, 83, 149, 167, 211, 239, 353]
abbrev gs := gensFor 3675210 457 3675210
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3675210 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3675210 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 3675210 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 3675210 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3675210 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 3675210 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem level85470 : Covers 3675210 gs 85470 :=
  enlarge_seeds (n:=37) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words85470 : List (List Nat) := [[13, 149, 353]]
theorem level3675210 : Covers 3675210 gs 3675210 :=
  enlarge_seeds (n:=43) (ws:=words85470) level85470 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3675210 457 = true := check_of_cover (by decide) level3675210
#print axioms fallback
end Q3675210
namespace Q3682770
def allowed : List Nat := [11, 29, 31, 37, 41, 43, 67, 109, 127, 131, 163, 211, 277, 281, 349, 421]
abbrev gs := gensFor 3682770 457 3682770
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3682770 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3682770 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 3682770 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[37]]
theorem level30 : Covers 3682770 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3682770 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 3682770 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem level51870 : Covers 3682770 gs 51870 :=
  enlarge_seeds (n:=19) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words51870 : List (List Nat) := [[29, 41, 349], [31, 131, 281], [67, 109, 277]]
theorem level3682770 : Covers 3682770 gs 3682770 :=
  enlarge_seeds (n:=71) (ws:=words51870) level51870 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3682770 457 = true := check_of_cover (by decide) level3682770
#print axioms fallback
end Q3682770
namespace Q3704610
def allowed : List Nat := [11, 19, 31, 37, 41, 43, 127, 137, 211, 313, 421]
abbrev gs := gensFor 3704610 457 3704610
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3704610 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3704610 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 3704610 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 3704610 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3704610 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 3704610 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127]]
theorem level62790 : Covers 3704610 gs 62790 :=
  enlarge_seeds (n:=23) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words62790 : List (List Nat) := [[41, 137, 313]]
theorem level3704610 : Covers 3704610 gs 3704610 :=
  enlarge_seeds (n:=59) (ws:=words62790) level62790 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3704610 457 = true := check_of_cover (by decide) level3704610
#print axioms fallback
end Q3704610
namespace Q3720990
def allowed : List Nat := [11, 19, 23, 31, 37, 43, 67, 71, 127, 163, 211, 233, 359, 421]
abbrev gs := gensFor 3720990 457 3720990
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3720990 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3720990 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 3720990 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 3720990 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3720990 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 3720990 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem level79170 : Covers 3720990 gs 79170 :=
  enlarge_seeds (n:=29) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words79170 : List (List Nat) := [[67, 71, 233], [23, 163, 359]]
theorem level3720990 : Covers 3720990 gs 3720990 :=
  enlarge_seeds (n:=47) (ws:=words79170) level79170 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3720990 457 = true := check_of_cover (by decide) level3720990
#print axioms fallback
end Q3720990
namespace Q3774540
def allowed : List Nat := [13, 17, 23, 31, 47, 61, 83, 97, 131, 167, 281, 419, 421, 431]
abbrev gs := gensFor 3774540 458 3774540
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3774540 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[23]]
theorem level4 : Covers 3774540 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 3774540 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 3774540 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 3774540 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [13, 97]]
theorem level4620 : Covers 3774540 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167]]
theorem level87780 : Covers 3774540 gs 87780 :=
  enlarge_seeds (n:=19) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words87780 : List (List Nat) := [[419, 419], [13, 47, 431], [31, 131, 281]]
theorem level3774540 : Covers 3774540 gs 3774540 :=
  enlarge_seeds (n:=43) (ws:=words87780) level87780 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3774540 458 = true := check_of_cover (by decide) level3774540
#print axioms fallback
end Q3774540
namespace Q3772230
def allowed : List Nat := [13, 17, 29, 31, 41, 47, 61, 67, 83, 167, 193, 211, 239]
abbrev gs := gensFor 3772230 458 3772230
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3772230 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3772230 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 3772230 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 3772230 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3772230 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 3772230 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem level53130 : Covers 3772230 gs 53130 :=
  enlarge_seeds (n:=23) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words53130 : List (List Nat) := [[13, 61, 67], [41, 47, 193]]
theorem level3772230 : Covers 3772230 gs 3772230 :=
  enlarge_seeds (n:=71) (ws:=words53130) level53130 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3772230 458 = true := check_of_cover (by decide) level3772230
#print axioms fallback
end Q3772230
namespace Q3795330
def allowed : List Nat := [13, 17, 23, 29, 59, 61, 139, 149, 211, 239, 277, 281, 349]
abbrev gs := gensFor 3795330 458 3795330
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3795330 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3795330 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 3795330 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 3795330 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level210 : Covers 3795330 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 3795330 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239], [139, 349]]
theorem level71610 : Covers 3795330 gs 71610 :=
  enlarge_seeds (n:=31) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words71610 : List (List Nat) := [[23, 277, 281], [17, 23, 59, 149]]
theorem level3795330 : Covers 3795330 gs 3795330 :=
  enlarge_seeds (n:=53) (ws:=words71610) level71610 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3795330 458 = true := check_of_cover (by decide) level3795330
#print axioms fallback
end Q3795330
namespace Q3786510
def allowed : List Nat := [11, 29, 31, 37, 41, 43, 67, 127, 163, 211, 349, 421]
abbrev gs := gensFor 3786510 458 3786510
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3786510 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3786510 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 3786510 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[37]]
theorem level30 : Covers 3786510 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3786510 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 3786510 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem level51870 : Covers 3786510 gs 51870 :=
  enlarge_seeds (n:=19) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words51870 : List (List Nat) := [[29, 41, 349]]
theorem level3786510 : Covers 3786510 gs 3786510 :=
  enlarge_seeds (n:=73) (ws:=words51870) level51870 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3786510 458 = true := check_of_cover (by decide) level3786510
#print axioms fallback
end Q3786510
namespace Q3762570
def allowed : List Nat := [11, 13, 17, 31, 71, 73, 83, 89, 107, 113, 151, 211, 281, 307]
abbrev gs := gensFor 3762570 458 3762570
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3762570 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3762570 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 3762570 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 3762570 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3762570 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level3990 : Covers 3762570 gs 3990 :=
  enlarge_seeds (n:=19) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3990 : List (List Nat) := [[13, 307], [71, 281]]
theorem level91770 : Covers 3762570 gs 91770 :=
  enlarge_seeds (n:=23) (ws:=words3990) level3990 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words91770 : List (List Nat) := [[31, 83, 107], [11, 13, 17, 151], [73, 89, 113]]
theorem level3762570 : Covers 3762570 gs 3762570 :=
  enlarge_seeds (n:=41) (ws:=words91770) level91770 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3762570 458 = true := check_of_cover (by decide) level3762570
#print axioms fallback
end Q3762570
namespace Q3749460
def allowed : List Nat := [7, 17, 31, 37, 61, 97, 131, 139, 233, 281, 283]
abbrev gs := gensFor 3749460 458 3749460
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3749460 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 3749460 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 3749460 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 3749460 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level660 : Covers 3749460 gs 660 :=
  enlarge_seeds (n:=11) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words660 : List (List Nat) := [[7, 283], [17, 233]]
theorem level8580 : Covers 3749460 gs 8580 :=
  enlarge_seeds (n:=13) (ws:=words660) level660 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8580 : List (List Nat) := [[131, 131], [7, 97, 139]]
theorem level163020 : Covers 3749460 gs 163020 :=
  enlarge_seeds (n:=19) (ws:=words8580) level8580 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words163020 : List (List Nat) := [[31, 131, 281]]
theorem level3749460 : Covers 3749460 gs 3749460 :=
  enlarge_seeds (n:=23) (ws:=words163020) level163020 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3749460 458 = true := check_of_cover (by decide) level3749460
#print axioms fallback
end Q3749460
namespace Q3813810
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 43, 83, 151, 211, 239, 409]
abbrev gs := gensFor 3813810 459 3813810
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3813810 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3813810 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 3813810 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 3813810 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3813810 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 3813810 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level30030 : Covers 3813810 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[37, 43, 151], [23, 83, 409]]
theorem level3813810 : Covers 3813810 gs 3813810 :=
  enlarge_seeds (n:=127) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3813810 459 = true := check_of_cover (by decide) level3813810
#print axioms fallback
end Q3813810
namespace Q3809190
def allowed : List Nat := [13, 23, 29, 31, 173, 211, 227, 239]
abbrev gs := gensFor 3809190 459 3809190
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3809190 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3809190 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 3809190 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 3809190 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3809190 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 3809190 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level39270 : Covers 3809190 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words39270 : List (List Nat) := [[173, 227]]
theorem level3809190 : Covers 3809190 gs 3809190 :=
  enlarge_seeds (n:=97) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3809190 459 = true := check_of_cover (by decide) level3809190
#print axioms fallback
end Q3809190
namespace Q3818430
def allowed : List Nat := [13, 17, 37, 47, 83, 97, 167, 181, 271, 431]
abbrev gs := gensFor 3818430 459 3818430
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3818430 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3818430 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [17]]
theorem level18 : Covers 3818430 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[37]]
theorem level90 : Covers 3818430 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 3818430 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level6930 : Covers 3818430 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[83, 167]]
theorem level131670 : Covers 3818430 gs 131670 :=
  enlarge_seeds (n:=19) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words131670 : List (List Nat) := [[13, 47, 431]]
theorem level3818430 : Covers 3818430 gs 3818430 :=
  enlarge_seeds (n:=29) (ws:=words131670) level131670 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3818430 459 = true := check_of_cover (by decide) level3818430
#print axioms fallback
end Q3818430
namespace Q3805620
def allowed : List Nat := [11, 29, 37, 43, 47, 61, 67, 127, 157, 163, 239, 421]
abbrev gs := gensFor 3805620 459 3805620
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3805620 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 3805620 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 3805620 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 3805620 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 3805620 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [29, 29]]
theorem level5460 : Covers 3805620 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5460 : List (List Nat) := [[43, 127], [67, 163]]
theorem level92820 : Covers 3805620 gs 92820 :=
  enlarge_seeds (n:=17) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words92820 : List (List Nat) := [[47, 157, 239]]
theorem level3805620 : Covers 3805620 gs 3805620 :=
  enlarge_seeds (n:=41) (ws:=words92820) level92820 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3805620 459 = true := check_of_cover (by decide) level3805620
#print axioms fallback
end Q3805620
namespace Q3852030
def allowed : List Nat := [11, 19, 23, 31, 37, 43, 53, 67, 71, 127, 163, 211, 359, 421]
abbrev gs := gensFor 3852030 459 3852030
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3852030 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3852030 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 3852030 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 3852030 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3852030 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 3852030 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem level46410 : Covers 3852030 gs 46410 :=
  enlarge_seeds (n:=17) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words46410 : List (List Nat) := [[37, 53, 71], [23, 163, 359]]
theorem level3852030 : Covers 3852030 gs 3852030 :=
  enlarge_seeds (n:=83) (ws:=words46410) level46410 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3852030 459 = true := check_of_cover (by decide) level3852030
#print axioms fallback
end Q3852030
namespace Q3838380
def allowed : List Nat := [11, 17, 29, 31, 41, 43, 61, 67, 73, 127, 131, 163, 281, 349, 421]
abbrev gs := gensFor 3838380 459 3838380
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3838380 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 3838380 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 3838380 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[73]]
theorem level60 : Covers 3838380 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 3838380 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [29, 29]]
theorem level5460 : Covers 3838380 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5460 : List (List Nat) := [[43, 127], [67, 163]]
theorem level103740 : Covers 3838380 gs 103740 :=
  enlarge_seeds (n:=19) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words103740 : List (List Nat) := [[29, 41, 349], [31, 131, 281]]
theorem level3838380 : Covers 3838380 gs 3838380 :=
  enlarge_seeds (n:=37) (ws:=words103740) level103740 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3838380 459 = true := check_of_cover (by decide) level3838380
#print axioms fallback
end Q3838380
namespace Q3830190
def allowed : List Nat := [11, 19, 31, 37, 41, 43, 127, 137, 199, 211, 307, 313, 421]
abbrev gs := gensFor 3830190 459 3830190
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3830190 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3830190 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 3830190 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 3830190 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3830190 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 3830190 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127]]
theorem level62790 : Covers 3830190 gs 62790 :=
  enlarge_seeds (n:=23) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words62790 : List (List Nat) := [[41, 137, 313], [37, 199, 307]]
theorem level3830190 : Covers 3830190 gs 3830190 :=
  enlarge_seeds (n:=61) (ws:=words62790) level62790 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3830190 459 = true := check_of_cover (by decide) level3830190
#print axioms fallback
end Q3830190
namespace Q3859170
def allowed : List Nat := [11, 13, 31, 37, 43, 61, 127, 193, 211, 331, 421]
abbrev gs := gensFor 3859170 459 3859170
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3859170 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3859170 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 3859170 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 3859170 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3859170 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level3570 : Covers 3859170 gs 3570 :=
  enlarge_seeds (n:=17) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3570 : List (List Nat) := [[37, 193]]
theorem level82110 : Covers 3859170 gs 82110 :=
  enlarge_seeds (n:=23) (ws:=words3570) level3570 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words82110 : List (List Nat) := [[61, 61, 331], [43, 127, 421]]
theorem level3859170 : Covers 3859170 gs 3859170 :=
  enlarge_seeds (n:=47) (ws:=words82110) level82110 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3859170 459 = true := check_of_cover (by decide) level3859170
#print axioms fallback
end Q3859170
namespace Q3873870
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 61, 73, 137, 181, 239, 271, 383]
abbrev gs := gensFor 3873870 460 3873870
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3873870 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3873870 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17], [23]]
theorem level18 : Covers 3873870 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 3873870 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 3873870 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[31, 61], [23, 137]]
theorem level6930 : Covers 3873870 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[29, 239]]
theorem level90090 : Covers 3873870 gs 90090 :=
  enlarge_seeds (n:=13) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90090 : List (List Nat) := [[29, 73, 383]]
theorem level3873870 : Covers 3873870 gs 3873870 :=
  enlarge_seeds (n:=43) (ws:=words90090) level90090 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3873870 460 = true := check_of_cover (by decide) level3873870
#print axioms fallback
end Q3873870
namespace Q3906210
def allowed : List Nat := [13, 17, 29, 31, 41, 191, 211, 239, 241, 419]
abbrev gs := gensFor 3906210 460 3906210
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3906210 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3906210 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 3906210 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 3906210 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3906210 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 3906210 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level43890 : Covers 3906210 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words43890 : List (List Nat) := [[419, 419], [41, 191, 241]]
theorem level3906210 : Covers 3906210 gs 3906210 :=
  enlarge_seeds (n:=89) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3906210 460 = true := check_of_cover (by decide) level3906210
#print axioms fallback
end Q3906210
namespace Q3878490
def allowed : List Nat := [13, 17, 29, 31, 61, 67, 83, 167, 211, 239]
abbrev gs := gensFor 3878490 460 3878490
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3878490 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3878490 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 3878490 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 3878490 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3878490 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 3878490 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem level53130 : Covers 3878490 gs 53130 :=
  enlarge_seeds (n:=23) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words53130 : List (List Nat) := [[13, 61, 67]]
theorem level3878490 : Covers 3878490 gs 3878490 :=
  enlarge_seeds (n:=73) (ws:=words53130) level53130 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3878490 460 = true := check_of_cover (by decide) level3878490
#print axioms fallback
end Q3878490
namespace Q3892980
def allowed : List Nat := [11, 17, 19, 29, 37, 41, 43, 61, 127, 137, 149, 313, 421, 439]
abbrev gs := gensFor 3892980 460 3892980
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3892980 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 3892980 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 3892980 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 3892980 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 3892980 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [29, 29]]
theorem level5460 : Covers 3892980 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5460 : List (List Nat) := [[43, 127]]
theorem level125580 : Covers 3892980 gs 125580 :=
  enlarge_seeds (n:=23) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words125580 : List (List Nat) := [[41, 137, 313], [19, 29, 149, 439]]
theorem level3892980 : Covers 3892980 gs 3892980 :=
  enlarge_seeds (n:=31) (ws:=words125580) level125580 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3892980 460 = true := check_of_cover (by decide) level3892980
#print axioms fallback
end Q3892980
namespace Q3879876
def allowed : List Nat := [5, 23, 31, 37, 41, 43, 61, 79, 97, 109, 163, 197, 223, 293, 311, 337]
abbrev gs := gensFor 3879876 460 3879876
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3879876 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[23]]
theorem level4 : Covers 3879876 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 3879876 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[5, 5], [61]]
theorem level84 : Covers 3879876 gs 84 :=
  enlarge_seeds (n:=7) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words84 : List (List Nat) := [[337]]
theorem level924 : Covers 3879876 gs 924 :=
  enlarge_seeds (n:=11) (ws:=words84) level84 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words924 : List (List Nat) := [[5, 5, 37]]
theorem level12012 : Covers 3879876 gs 12012 :=
  enlarge_seeds (n:=13) (ws:=words924) level924 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12012 : List (List Nat) := [[41, 293]]
theorem level204204 : Covers 3879876 gs 204204 :=
  enlarge_seeds (n:=17) (ws:=words12012) level12012 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words204204 : List (List Nat) := [[5, 97, 109, 197], [31, 43, 79, 223], [23, 31, 163, 311]]
theorem level3879876 : Covers 3879876 gs 3879876 :=
  enlarge_seeds (n:=19) (ws:=words204204) level204204 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3879876 460 = true := check_of_cover (by decide) level3879876
#print axioms fallback
end Q3879876
namespace Q3933930
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 151, 211, 239]
abbrev gs := gensFor 3933930 461 3933930
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3933930 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3933930 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 3933930 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 3933930 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3933930 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 3933930 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level30030 : Covers 3933930 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[37, 43, 151]]
theorem level3933930 : Covers 3933930 gs 3933930 :=
  enlarge_seeds (n:=131) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3933930 461 = true := check_of_cover (by decide) level3933930
#print axioms fallback
end Q3933930
namespace Q3966270
def allowed : List Nat := [13, 23, 29, 31, 173, 211, 227, 239]
abbrev gs := gensFor 3966270 461 3966270
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3966270 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3966270 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 3966270 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 3966270 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3966270 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 3966270 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level39270 : Covers 3966270 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words39270 : List (List Nat) := [[173, 227]]
theorem level3966270 : Covers 3966270 gs 3966270 :=
  enlarge_seeds (n:=101) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3966270 461 = true := check_of_cover (by decide) level3966270
#print axioms fallback
end Q3966270
namespace Q3931620
def allowed : List Nat := [13, 17, 19, 47, 61, 83, 97, 139, 167, 269, 421, 461]
abbrev gs := gensFor 3931620 461 3931620
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3931620 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 3931620 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 3931620 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 3931620 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 3931620 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [13, 97]]
theorem level4620 : Covers 3931620 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167]]
theorem level106260 : Covers 3931620 gs 106260 :=
  enlarge_seeds (n:=23) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words106260 : List (List Nat) := [[461, 461], [13, 47, 139, 269]]
theorem level3931620 : Covers 3931620 gs 3931620 :=
  enlarge_seeds (n:=37) (ws:=words106260) level106260 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3931620 461 = true := check_of_cover (by decide) level3931620
#print axioms fallback
end Q3931620
namespace Q3952410
def allowed : List Nat := [13, 17, 19, 31, 61, 83, 103, 157, 167, 211]
abbrev gs := gensFor 3952410 461 3952410
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3952410 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3952410 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 3952410 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 3952410 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 3952410 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 3952410 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[83, 167], [103, 157]]
theorem level66990 : Covers 3952410 gs 66990 :=
  enlarge_seeds (n:=29) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words66990 : List (List Nat) := [[17, 17, 19, 61]]
theorem level3952410 : Covers 3952410 gs 3952410 :=
  enlarge_seeds (n:=59) (ws:=words66990) level66990 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3952410 461 = true := check_of_cover (by decide) level3952410
#print axioms fallback
end Q3952410
namespace Q3991260
def allowed : List Nat := [11, 29, 37, 47, 61, 67, 131, 157, 163, 239, 383, 421]
abbrev gs := gensFor 3991260 461 3991260
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3991260 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 3991260 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 3991260 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 3991260 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 3991260 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [29, 29]]
theorem level5460 : Covers 3991260 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5460 : List (List Nat) := [[67, 163]]
theorem level92820 : Covers 3991260 gs 92820 :=
  enlarge_seeds (n:=17) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words92820 : List (List Nat) := [[47, 157, 239], [37, 131, 383]]
theorem level3991260 : Covers 3991260 gs 3991260 :=
  enlarge_seeds (n:=43) (ws:=words92820) level92820 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3991260 461 = true := check_of_cover (by decide) level3991260
#print axioms fallback
end Q3991260
namespace Q3977610
def allowed : List Nat := [11, 17, 19, 37, 43, 61, 67, 73, 89, 127, 163, 211, 257, 421]
abbrev gs := gensFor 3977610 461 3977610
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3977610 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3977610 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 3977610 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 3977610 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level210 : Covers 3977610 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 3977610 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [67, 163], [11, 17, 73]]
theorem level84630 : Covers 3977610 gs 84630 :=
  enlarge_seeds (n:=31) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words84630 : List (List Nat) := [[37, 89, 257]]
theorem level3977610 : Covers 3977610 gs 3977610 :=
  enlarge_seeds (n:=47) (ws:=words84630) level84630 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3977610 461 = true := check_of_cover (by decide) level3977610
#print axioms fallback
end Q3977610
namespace Q3934140
def allowed : List Nat := [11, 13, 37, 41, 47, 61, 83, 97, 157, 179, 193, 239, 359, 421]
abbrev gs := gensFor 3934140 461 3934140
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3934140 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 3934140 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[41]]
theorem level12 : Covers 3934140 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 3934140 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 3934140 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [13, 97]]
theorem level7140 : Covers 3934140 gs 7140 :=
  enlarge_seeds (n:=17) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words7140 : List (List Nat) := [[37, 193], [179, 359]]
theorem level135660 : Covers 3934140 gs 135660 :=
  enlarge_seeds (n:=19) (ws:=words7140) level7140 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words135660 : List (List Nat) := [[47, 157, 239], [47, 61, 61, 83]]
theorem level3934140 : Covers 3934140 gs 3934140 :=
  enlarge_seeds (n:=29) (ws:=words135660) level135660 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3934140 461 = true := check_of_cover (by decide) level3934140
#print axioms fallback
end Q3934140
namespace Q3993990
def allowed : List Nat := [17, 31, 37, 41, 61, 71, 79, 97, 103, 139, 157, 173, 233, 251, 347, 349]
abbrev gs := gensFor 3993990 462 3993990
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 3993990 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 3993990 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 3993990 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[37]]
theorem level30 : Covers 3993990 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level1470 : Covers 3993990 gs 1470 :=
  enlarge_seeds (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1470 : List (List Nat) := [[17, 173], [41, 251]]
theorem level16170 : Covers 3993990 gs 16170 :=
  enlarge_seeds (n:=11) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16170 : List (List Nat) := [[103, 157], [139, 349], [233, 347]]
theorem level210210 : Covers 3993990 gs 210210 :=
  enlarge_seeds (n:=13) (ws:=words16170) level16170 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210210 : List (List Nat) := [[17, 71, 79, 97]]
theorem level3993990 : Covers 3993990 gs 3993990 :=
  enlarge_seeds (n:=19) (ws:=words210210) level210210 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 3993990 462 = true := check_of_cover (by decide) level3993990
#print axioms fallback
end Q3993990
namespace Q4024020
def allowed : List Nat := [17, 19, 31, 37, 43, 61, 83, 151, 167, 199, 263, 421]
abbrev gs := gensFor 4024020 462 4024020
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4024020 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 4024020 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 4024020 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 4024020 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 4024020 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [19, 199]]
theorem level4620 : Covers 4024020 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem level60060 : Covers 4024020 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60060 : List (List Nat) := [[37, 43, 151]]
theorem level4024020 : Covers 4024020 gs 4024020 :=
  enlarge_seeds (n:=67) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4024020 462 = true := check_of_cover (by decide) level4024020
#print axioms fallback
end Q4024020
namespace Q4044810
def allowed : List Nat := [13, 19, 23, 29, 31, 97, 173, 211, 227, 239, 277]
abbrev gs := gensFor 4044810 462 4044810
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4044810 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4044810 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 4044810 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 4044810 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 4044810 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 4044810 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level39270 : Covers 4044810 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words39270 : List (List Nat) := [[173, 227], [19, 97, 277]]
theorem level4044810 : Covers 4044810 gs 4044810 :=
  enlarge_seeds (n:=103) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4044810 462 = true := check_of_cover (by decide) level4044810
#print axioms fallback
end Q4044810
namespace Q4037880
def allowed : List Nat := [13, 17, 29, 31, 73, 157, 241, 263, 271, 397, 419]
abbrev gs := gensFor 4037880 462 4037880
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4037880 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [31]]
theorem level8 : Covers 4037880 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 4037880 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 4037880 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[241]]
theorem level840 : Covers 4037880 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words840 : List (List Nat) := [[29, 29], [31, 271]]
theorem level9240 : Covers 4037880 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words9240 : List (List Nat) := [[17, 31, 263]]
theorem level175560 : Covers 4037880 gs 175560 :=
  enlarge_seeds (n:=19) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words175560 : List (List Nat) := [[419, 419], [13, 13, 157, 397]]
theorem level4037880 : Covers 4037880 gs 4037880 :=
  enlarge_seeds (n:=23) (ws:=words175560) level175560 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4037880 462 = true := check_of_cover (by decide) level4037880
#print axioms fallback
end Q4037880
namespace Q4017090
def allowed : List Nat := [13, 17, 29, 31, 83, 149, 167, 211, 239, 353]
abbrev gs := gensFor 4017090 462 4017090
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4017090 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4017090 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 4017090 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 4017090 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 4017090 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 4017090 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem level85470 : Covers 4017090 gs 85470 :=
  enlarge_seeds (n:=37) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words85470 : List (List Nat) := [[13, 149, 353]]
theorem level4017090 : Covers 4017090 gs 4017090 :=
  enlarge_seeds (n:=47) (ws:=words85470) level85470 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4017090 462 = true := check_of_cover (by decide) level4017090
#print axioms fallback
end Q4017090
namespace Q4037670
def allowed : List Nat := [11, 19, 31, 37, 53, 61, 71, 157, 181, 271, 313]
abbrev gs := gensFor 4037670 462 4037670
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4037670 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4037670 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 4037670 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 4037670 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 4037670 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[31, 61]]
theorem level8190 : Covers 4037670 gs 8190 :=
  enlarge_seeds (n:=13) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8190 : List (List Nat) := [[181, 181], [157, 313]]
theorem level139230 : Covers 4037670 gs 139230 :=
  enlarge_seeds (n:=17) (ws:=words8190) level8190 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words139230 : List (List Nat) := [[37, 53, 71]]
theorem level4037670 : Covers 4037670 gs 4037670 :=
  enlarge_seeds (n:=29) (ws:=words139230) level139230 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4037670 462 = true := check_of_cover (by decide) level4037670
#print axioms fallback
end Q4037670
namespace Q4084080
def allowed : List Nat := [19, 23, 31, 37, 41, 43, 53, 97, 113, 151, 241, 271, 379]
abbrev gs := gensFor 4084080 463 4084080
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4084080 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19], [23]]
theorem level16 : Covers 4084080 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[113]]
theorem level48 : Covers 4084080 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words48 : List (List Nat) := [[97]]
theorem level240 : Covers 4084080 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words240 : List (List Nat) := [[241]]
theorem level1680 : Covers 4084080 gs 1680 :=
  enlarge_seeds (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1680 : List (List Nat) := [[41, 41], [31, 271]]
theorem level18480 : Covers 4084080 gs 18480 :=
  enlarge_seeds (n:=11) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18480 : List (List Nat) := [[23, 53, 379]]
theorem level240240 : Covers 4084080 gs 240240 :=
  enlarge_seeds (n:=13) (ws:=words18480) level18480 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words240240 : List (List Nat) := [[37, 43, 151]]
theorem level4084080 : Covers 4084080 gs 4084080 :=
  enlarge_seeds (n:=17) (ws:=words240240) level240240 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4084080 463 = true := check_of_cover (by decide) level4084080
#print axioms fallback
end Q4084080
namespace Q4114110
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 151, 211, 239]
abbrev gs := gensFor 4114110 463 4114110
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4114110 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4114110 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 4114110 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 4114110 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 4114110 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 4114110 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level30030 : Covers 4114110 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[37, 43, 151]]
theorem level4114110 : Covers 4114110 gs 4114110 :=
  enlarge_seeds (n:=137) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4114110 463 = true := check_of_cover (by decide) level4114110
#print axioms fallback
end Q4114110
namespace Q4081770
def allowed : List Nat := [13, 17, 29, 37, 47, 79, 97, 109, 181, 239, 271, 431]
abbrev gs := gensFor 4081770 463 4081770
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4081770 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4081770 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [17]]
theorem level18 : Covers 4081770 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[37]]
theorem level90 : Covers 4081770 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 4081770 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level6930 : Covers 4081770 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[29, 239]]
theorem level131670 : Covers 4081770 gs 131670 :=
  enlarge_seeds (n:=19) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words131670 : List (List Nat) := [[13, 47, 431], [29, 29, 79, 109]]
theorem level4081770 : Covers 4081770 gs 4081770 :=
  enlarge_seeds (n:=31) (ws:=words131670) level131670 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4081770 463 = true := check_of_cover (by decide) level4081770
#print axioms fallback
end Q4081770
namespace Q4086390
def allowed : List Nat := [13, 17, 31, 59, 83, 89, 103, 157, 167, 211, 421]
abbrev gs := gensFor 4086390 463 4086390
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4086390 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4086390 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 4086390 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 4086390 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 4086390 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 4086390 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[83, 167], [103, 157]]
theorem level66990 : Covers 4086390 gs 66990 :=
  enlarge_seeds (n:=29) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words66990 : List (List Nat) := [[59, 89, 421]]
theorem level4086390 : Covers 4086390 gs 4086390 :=
  enlarge_seeds (n:=61) (ws:=words66990) level66990 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4086390 463 = true := check_of_cover (by decide) level4086390
#print axioms fallback
end Q4086390
namespace Q4072530
def allowed : List Nat := [13, 17, 19, 29, 31, 83, 89, 127, 139, 157, 167, 197, 211, 239, 281, 409]
abbrev gs := gensFor 4072530 463 4072530
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4072530 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4072530 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 4072530 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 4072530 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 4072530 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 4072530 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem level94710 : Covers 4072530 gs 94710 :=
  enlarge_seeds (n:=41) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words94710 : List (List Nat) := [[19, 127, 157], [89, 281, 409], [13, 29, 139, 197]]
theorem level4072530 : Covers 4072530 gs 4072530 :=
  enlarge_seeds (n:=43) (ws:=words94710) level94710 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4072530 463 = true := check_of_cover (by decide) level4072530
#print axioms fallback
end Q4072530
namespace Q4097730
def allowed : List Nat := [11, 29, 31, 37, 41, 43, 67, 127, 163, 211, 349, 421]
abbrev gs := gensFor 4097730 463 4097730
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4097730 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4097730 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 4097730 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[37]]
theorem level30 : Covers 4097730 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 4097730 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 4097730 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem level51870 : Covers 4097730 gs 51870 :=
  enlarge_seeds (n:=19) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words51870 : List (List Nat) := [[29, 41, 349]]
theorem level4097730 : Covers 4097730 gs 4097730 :=
  enlarge_seeds (n:=79) (ws:=words51870) level51870 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4097730 463 = true := check_of_cover (by decide) level4097730
#print axioms fallback
end Q4097730
namespace Q4144140
def allowed : List Nat := [17, 19, 29, 31, 37, 67, 83, 107, 167, 181, 199, 241, 257, 263, 439]
abbrev gs := gensFor 4144140 464 4144140
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4144140 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 4144140 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17], [29]]
theorem level36 : Covers 4144140 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 4144140 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180 : List (List Nat) := [[181], [19, 19]]
theorem level1260 : Covers 4144140 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1260 : List (List Nat) := [[19, 199]]
theorem level13860 : Covers 4144140 gs 13860 :=
  enlarge_seeds (n:=11) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words13860 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem level180180 : Covers 4144140 gs 180180 :=
  enlarge_seeds (n:=13) (ws:=words13860) level13860 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180180 : List (List Nat) := [[19, 37, 67, 241], [107, 257, 439]]
theorem level4144140 : Covers 4144140 gs 4144140 :=
  enlarge_seeds (n:=23) (ws:=words180180) level180180 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4144140 464 = true := check_of_cover (by decide) level4144140
#print axioms fallback
end Q4144140
namespace Q4174170
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 97, 151, 211, 239, 277]
abbrev gs := gensFor 4174170 464 4174170
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4174170 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4174170 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 4174170 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 4174170 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 4174170 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 4174170 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level30030 : Covers 4174170 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[37, 43, 151], [19, 97, 277]]
theorem level4174170 : Covers 4174170 gs 4174170 :=
  enlarge_seeds (n:=139) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4174170 464 = true := check_of_cover (by decide) level4174170
#print axioms fallback
end Q4174170
namespace Q4162620
def allowed : List Nat := [13, 19, 29, 59, 61, 71, 83, 97, 167, 223, 421]
abbrev gs := gensFor 4162620 464 4162620
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4162620 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 4162620 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 4162620 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 4162620 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 4162620 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [13, 97]]
theorem level4620 : Covers 4162620 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167]]
theorem level78540 : Covers 4162620 gs 78540 :=
  enlarge_seeds (n:=17) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words78540 : List (List Nat) := [[19, 19, 59, 59], [13, 29, 71, 223]]
theorem level4162620 : Covers 4162620 gs 4162620 :=
  enlarge_seeds (n:=53) (ws:=words78540) level78540 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4162620 464 = true := check_of_cover (by decide) level4162620
#print axioms fallback
end Q4162620
namespace Q4125660
def allowed : List Nat := [13, 17, 23, 43, 59, 61, 83, 97, 167, 173, 419, 421]
abbrev gs := gensFor 4125660 464 4125660
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4125660 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[23]]
theorem level4 : Covers 4125660 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 4125660 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 4125660 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 4125660 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [13, 97]]
theorem level4620 : Covers 4125660 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167]]
theorem level87780 : Covers 4125660 gs 87780 :=
  enlarge_seeds (n:=19) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words87780 : List (List Nat) := [[419, 419], [43, 59, 173]]
theorem level4125660 : Covers 4125660 gs 4125660 :=
  enlarge_seeds (n:=47) (ws:=words87780) level87780 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4125660 464 = true := check_of_cover (by decide) level4125660
#print axioms fallback
end Q4125660
namespace Q4153380
def allowed : List Nat := [13, 17, 19, 53, 61, 79, 83, 97, 107, 137, 167, 241, 271, 317, 419, 421]
abbrev gs := gensFor 4153380 464 4153380
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4153380 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 4153380 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 4153380 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 4153380 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 4153380 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [13, 97]]
theorem level4620 : Covers 4153380 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167], [419, 419], [17, 53, 241]]
theorem level133980 : Covers 4153380 gs 133980 :=
  enlarge_seeds (n:=29) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words133980 : List (List Nat) := [[79, 107, 317], [83, 137, 271]]
theorem level4153380 : Covers 4153380 gs 4153380 :=
  enlarge_seeds (n:=31) (ws:=words133980) level133980 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4153380 464 = true := check_of_cover (by decide) level4153380
#print axioms fallback
end Q4153380
namespace Q4130490
def allowed : List Nat := [11, 19, 31, 37, 43, 53, 67, 71, 127, 163, 211, 421]
abbrev gs := gensFor 4130490 464 4130490
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4130490 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4130490 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 4130490 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 4130490 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 4130490 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211], [421]]
theorem level2730 : Covers 4130490 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[43, 127], [67, 163]]
theorem level46410 : Covers 4130490 gs 46410 :=
  enlarge_seeds (n:=17) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words46410 : List (List Nat) := [[37, 53, 71]]
theorem level4130490 : Covers 4130490 gs 4130490 :=
  enlarge_seeds (n:=89) (ws:=words46410) level46410 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4130490 464 = true := check_of_cover (by decide) level4130490
#print axioms fallback
end Q4130490
namespace Q4157010
def allowed : List Nat := [7, 23, 29, 31, 37, 61, 79, 109, 181, 191, 211, 239, 271, 283, 317]
abbrev gs := gensFor 4157010 464 4157010
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4157010 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4157010 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[7], [23]]
theorem level18 : Covers 4157010 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[37]]
theorem level90 : Covers 4157010 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level990 : Covers 4157010 gs 990 :=
  enlarge_seeds (n:=11) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words990 : List (List Nat) := [[7, 283], [29, 239]]
theorem level12870 : Covers 4157010 gs 12870 :=
  enlarge_seeds (n:=13) (ws:=words990) level990 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12870 : List (List Nat) := [[61, 211], [7, 29, 317]]
theorem level218790 : Covers 4157010 gs 218790 :=
  enlarge_seeds (n:=17) (ws:=words12870) level12870 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words218790 : List (List Nat) := [[29, 79, 191], [7, 31, 37, 109]]
theorem level4157010 : Covers 4157010 gs 4157010 :=
  enlarge_seeds (n:=19) (ws:=words218790) level218790 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4157010 464 = true := check_of_cover (by decide) level4157010
#print axioms fallback
end Q4157010
end FM06.Lower.C6
