import SeedLift
namespace FM06.Lower.C7
open FM06.Search Ankeny.Checker
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
namespace Q4234230
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 61, 73, 107, 127, 137, 179, 181, 239, 271, 383]
abbrev gs := gensFor 4234230 465 4234230
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4234230 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4234230 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17], [23]]
theorem level18 : Covers 4234230 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 4234230 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 4234230 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[31, 61], [23, 137]]
theorem level6930 : Covers 4234230 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[29, 239]]
theorem level90090 : Covers 4234230 gs 90090 :=
  enlarge_seeds (n:=13) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90090 : List (List Nat) := [[29, 73, 383], [107, 127, 179]]
theorem level4234230 : Covers 4234230 gs 4234230 :=
  enlarge_seeds (n:=47) (ws:=words90090) level90090 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4234230 465 = true := check_of_cover (by decide) level4234230
#print axioms fallback
end Q4234230
namespace Q4201890
def allowed : List Nat := [13, 23, 29, 31, 173, 211, 227, 239]
abbrev gs := gensFor 4201890 465 4201890
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4201890 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4201890 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 4201890 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 4201890 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 4201890 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 4201890 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level39270 : Covers 4201890 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words39270 : List (List Nat) := [[173, 227]]
theorem level4201890 : Covers 4201890 gs 4201890 :=
  enlarge_seeds (n:=107) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4201890 465 = true := check_of_cover (by decide) level4201890
#print axioms fallback
end Q4201890
namespace Q4257330
def allowed : List Nat := [13, 17, 29, 31, 47, 211, 239, 419, 431]
abbrev gs := gensFor 4257330 465 4257330
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4257330 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4257330 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 4257330 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 4257330 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 4257330 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 4257330 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level43890 : Covers 4257330 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words43890 : List (List Nat) := [[419, 419], [13, 47, 431]]
theorem level4257330 : Covers 4257330 gs 4257330 :=
  enlarge_seeds (n:=97) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4257330 465 = true := check_of_cover (by decide) level4257330
#print axioms fallback
end Q4257330
namespace Q4197270
def allowed : List Nat := [13, 17, 29, 31, 61, 67, 83, 167, 211, 239]
abbrev gs := gensFor 4197270 465 4197270
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4197270 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4197270 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 4197270 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 4197270 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 4197270 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 4197270 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239], [83, 167]]
theorem level53130 : Covers 4197270 gs 53130 :=
  enlarge_seeds (n:=23) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words53130 : List (List Nat) := [[13, 61, 67]]
theorem level4197270 : Covers 4197270 gs 4197270 :=
  enlarge_seeds (n:=79) (ws:=words53130) level53130 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4197270 465 = true := check_of_cover (by decide) level4197270
#print axioms fallback
end Q4197270
namespace Q4253340
def allowed : List Nat := [11, 17, 29, 31, 37, 43, 61, 67, 127, 131, 163, 281, 421]
abbrev gs := gensFor 4253340 465 4253340
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4253340 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 4253340 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 4253340 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 4253340 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 4253340 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [29, 29]]
theorem level5460 : Covers 4253340 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5460 : List (List Nat) := [[43, 127], [67, 163]]
theorem level103740 : Covers 4253340 gs 103740 :=
  enlarge_seeds (n:=19) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words103740 : List (List Nat) := [[31, 131, 281]]
theorem level4253340 : Covers 4253340 gs 4253340 :=
  enlarge_seeds (n:=41) (ws:=words103740) level103740 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4253340 465 = true := check_of_cover (by decide) level4253340
#print axioms fallback
end Q4253340
namespace Q4205460
def allowed : List Nat := [11, 13, 29, 37, 47, 61, 97, 157, 179, 193, 239, 359, 421]
abbrev gs := gensFor 4205460 465 4205460
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4205460 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 4205460 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 4205460 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 4205460 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 4205460 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [29, 29], [13, 97]]
theorem level7140 : Covers 4205460 gs 7140 :=
  enlarge_seeds (n:=17) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words7140 : List (List Nat) := [[37, 193], [179, 359]]
theorem level135660 : Covers 4205460 gs 135660 :=
  enlarge_seeds (n:=19) (ws:=words7140) level7140 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words135660 : List (List Nat) := [[47, 157, 239]]
theorem level4205460 : Covers 4205460 gs 4205460 :=
  enlarge_seeds (n:=31) (ws:=words135660) level135660 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4205460 465 = true := check_of_cover (by decide) level4205460
#print axioms fallback
end Q4205460
namespace Q4229940
def allowed : List Nat := [7, 19, 23, 31, 37, 41, 47, 53, 61, 109, 131, 139, 269, 283, 401]
abbrev gs := gensFor 4229940 465 4229940
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4229940 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 4229940 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[41]]
theorem level12 : Covers 4229940 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 4229940 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level660 : Covers 4229940 gs 660 :=
  enlarge_seeds (n:=11) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words660 : List (List Nat) := [[7, 283], [19, 139]]
theorem level8580 : Covers 4229940 gs 8580 :=
  enlarge_seeds (n:=13) (ws:=words660) level660 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8580 : List (List Nat) := [[131, 131], [31, 47, 53]]
theorem level145860 : Covers 4229940 gs 145860 :=
  enlarge_seeds (n:=17) (ws:=words8580) level8580 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words145860 : List (List Nat) := [[7, 31, 37, 109], [7, 19, 53, 269], [7, 23, 61, 401]]
theorem level4229940 : Covers 4229940 gs 4229940 :=
  enlarge_seeds (n:=29) (ws:=words145860) level145860 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4229940 465 = true := check_of_cover (by decide) level4229940
#print axioms fallback
end Q4229940
namespace Q4264260
def allowed : List Nat := [17, 19, 23, 31, 37, 43, 61, 83, 151, 167, 199, 263, 409, 421]
abbrev gs := gensFor 4264260 466 4264260
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4264260 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 4264260 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 4264260 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 4264260 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 4264260 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [19, 199]]
theorem level4620 : Covers 4264260 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem level60060 : Covers 4264260 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60060 : List (List Nat) := [[37, 43, 151], [23, 83, 409]]
theorem level4264260 : Covers 4264260 gs 4264260 :=
  enlarge_seeds (n:=71) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4264260 466 = true := check_of_cover (by decide) level4264260
#print axioms fallback
end Q4264260
namespace Q4280430
def allowed : List Nat := [13, 23, 29, 31, 83, 173, 199, 211, 227, 233, 239]
abbrev gs := gensFor 4280430 466 4280430
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4280430 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4280430 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 4280430 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 4280430 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 4280430 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 4280430 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level39270 : Covers 4280430 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words39270 : List (List Nat) := [[173, 227], [83, 199, 233]]
theorem level4280430 : Covers 4280430 gs 4280430 :=
  enlarge_seeds (n:=109) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4280430 466 = true := check_of_cover (by decide) level4280430
#print axioms fallback
end Q4280430
namespace Q4269720
def allowed : List Nat := [11, 19, 29, 37, 41, 53, 67, 73, 79, 131, 157, 163, 193, 241, 317, 383]
abbrev gs := gensFor 4269720 466 4269720
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4269720 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [29]]
theorem level8 : Covers 4269720 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level24 : Covers 4269720 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 4269720 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[11, 11], [241]]
theorem level840 : Covers 4269720 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words840 : List (List Nat) := [[29, 29], [41, 41], [53, 317]]
theorem level10920 : Covers 4269720 gs 10920 :=
  enlarge_seeds (n:=13) (ws:=words840) level840 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words10920 : List (List Nat) := [[67, 163]]
theorem level185640 : Covers 4269720 gs 185640 :=
  enlarge_seeds (n:=17) (ws:=words10920) level10920 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words185640 : List (List Nat) := [[37, 131, 383], [19, 79, 157, 193]]
theorem level4269720 : Covers 4269720 gs 4269720 :=
  enlarge_seeds (n:=23) (ws:=words185640) level185640 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4269720 466 = true := check_of_cover (by decide) level4269720
#print axioms fallback
end Q4269720
namespace Q4316130
def allowed : List Nat := [11, 19, 23, 37, 41, 53, 71, 137, 157, 181, 199, 271, 313, 373]
abbrev gs := gensFor 4316130 466 4316130
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4316130 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4316130 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 4316130 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 4316130 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 4316130 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[23, 137], [19, 199]]
theorem level8190 : Covers 4316130 gs 8190 :=
  enlarge_seeds (n:=13) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8190 : List (List Nat) := [[181, 181], [157, 313]]
theorem level139230 : Covers 4316130 gs 139230 :=
  enlarge_seeds (n:=17) (ws:=words8190) level8190 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words139230 : List (List Nat) := [[37, 53, 71], [19, 23, 41, 373]]
theorem level4316130 : Covers 4316130 gs 4316130 :=
  enlarge_seeds (n:=31) (ws:=words139230) level139230 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4316130 466 = true := check_of_cover (by decide) level4316130
#print axioms fallback
end Q4316130
namespace Q4354350
def allowed : List Nat := [17, 19, 23, 31, 37, 53, 61, 109, 137, 151, 229, 233, 263, 271, 347, 383]
abbrev gs := gensFor 4354350 467 4354350
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4354350 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4354350 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 4354350 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level150 : Covers 4354350 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[151], [17, 53]]
theorem level1050 : Covers 4354350 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1050 : List (List Nat) := [[23, 137], [31, 271]]
theorem level11550 : Covers 4354350 gs 11550 :=
  enlarge_seeds (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words11550 : List (List Nat) := [[233, 347], [17, 31, 263]]
theorem level150150 : Covers 4354350 gs 150150 :=
  enlarge_seeds (n:=13) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150150 : List (List Nat) := [[17, 23, 109, 229], [17, 31, 61, 383]]
theorem level4354350 : Covers 4354350 gs 4354350 :=
  enlarge_seeds (n:=29) (ws:=words150150) level150150 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4354350 467 = true := check_of_cover (by decide) level4354350
#print axioms fallback
end Q4354350
namespace Q4384380
def allowed : List Nat := [17, 19, 23, 31, 37, 43, 61, 83, 131, 151, 167, 199, 263, 281, 409, 421]
abbrev gs := gensFor 4384380 467 4384380
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4384380 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 4384380 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 4384380 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 4384380 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 4384380 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [19, 199]]
theorem level4620 : Covers 4384380 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem level60060 : Covers 4384380 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60060 : List (List Nat) := [[37, 43, 151], [23, 83, 409], [31, 131, 281]]
theorem level4384380 : Covers 4384380 gs 4384380 :=
  enlarge_seeds (n:=73) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4384380 467 = true := check_of_cover (by decide) level4384380
#print axioms fallback
end Q4384380
namespace Q4358970
def allowed : List Nat := [13, 19, 23, 29, 41, 47, 73, 83, 97, 127, 151, 173, 181, 239, 271, 311]
abbrev gs := gensFor 4358970 467 4358970
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4358970 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4358970 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [23]]
theorem level18 : Covers 4358970 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [73]]
theorem level90 : Covers 4358970 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 4358970 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level6930 : Covers 4358970 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[29, 239]]
theorem level117810 : Covers 4358970 gs 117810 :=
  enlarge_seeds (n:=17) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words117810 : List (List Nat) := [[47, 83, 151], [29, 29, 41, 41], [127, 173, 311]]
theorem level4358970 : Covers 4358970 gs 4358970 :=
  enlarge_seeds (n:=37) (ws:=words117810) level117810 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4358970 467 = true := check_of_cover (by decide) level4358970
#print axioms fallback
end Q4358970
namespace Q4356660
def allowed : List Nat := [13, 17, 19, 61, 83, 97, 137, 167, 271, 421, 461]
abbrev gs := gensFor 4356660 467 4356660
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4356660 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 4356660 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 4356660 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 4356660 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 4356660 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [13, 97]]
theorem level4620 : Covers 4356660 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167]]
theorem level106260 : Covers 4356660 gs 106260 :=
  enlarge_seeds (n:=23) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words106260 : List (List Nat) := [[461, 461], [83, 137, 271]]
theorem level4356660 : Covers 4356660 gs 4356660 :=
  enlarge_seeds (n:=41) (ws:=words106260) level106260 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4356660 467 = true := check_of_cover (by decide) level4356660
#print axioms fallback
end Q4356660
namespace Q4362540
def allowed : List Nat := [11, 29, 37, 43, 61, 67, 73, 127, 131, 163, 283, 383, 421]
abbrev gs := gensFor 4362540 467 4362540
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4362540 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 4362540 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 4362540 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 4362540 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 4362540 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [29, 29]]
theorem level5460 : Covers 4362540 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5460 : List (List Nat) := [[43, 127], [67, 163]]
theorem level92820 : Covers 4362540 gs 92820 :=
  enlarge_seeds (n:=17) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words92820 : List (List Nat) := [[37, 131, 383], [11, 29, 73, 283]]
theorem level4362540 : Covers 4362540 gs 4362540 :=
  enlarge_seeds (n:=47) (ws:=words92820) level92820 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4362540 467 = true := check_of_cover (by decide) level4362540
#print axioms fallback
end Q4362540
namespace Q4444440
def allowed : List Nat := [17, 19, 23, 29, 31, 71, 73, 79, 97, 127, 137, 241, 263, 271, 359, 419]
abbrev gs := gensFor 4444440 468 4444440
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4444440 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19], [23]]
theorem level8 : Covers 4444440 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 4444440 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 4444440 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[241]]
theorem level840 : Covers 4444440 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words840 : List (List Nat) := [[29, 29], [31, 271]]
theorem level9240 : Covers 4444440 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words9240 : List (List Nat) := [[17, 31, 263], [419, 419]]
theorem level120120 : Covers 4444440 gs 120120 :=
  enlarge_seeds (n:=13) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120120 : List (List Nat) := [[127, 137, 359], [17, 71, 79, 97]]
theorem level4444440 : Covers 4444440 gs 4444440 :=
  enlarge_seeds (n:=37) (ws:=words120120) level120120 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4444440 468 = true := check_of_cover (by decide) level4444440
#print axioms fallback
end Q4444440
namespace Q4437510
def allowed : List Nat := [13, 19, 23, 29, 31, 97, 173, 211, 227, 239, 277]
abbrev gs := gensFor 4437510 468 4437510
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4437510 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4437510 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 4437510 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 4437510 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 4437510 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 4437510 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level39270 : Covers 4437510 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words39270 : List (List Nat) := [[173, 227], [19, 97, 277]]
theorem level4437510 : Covers 4437510 gs 4437510 :=
  enlarge_seeds (n:=113) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4437510 468 = true := check_of_cover (by decide) level4437510
#print axioms fallback
end Q4437510
namespace Q4432890
def allowed : List Nat := [13, 17, 29, 31, 47, 211, 239, 419, 431]
abbrev gs := gensFor 4432890 468 4432890
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4432890 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4432890 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 4432890 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 4432890 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 4432890 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 4432890 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level43890 : Covers 4432890 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words43890 : List (List Nat) := [[419, 419], [13, 47, 431]]
theorem level4432890 : Covers 4432890 gs 4432890 :=
  enlarge_seeds (n:=101) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4432890 468 = true := check_of_cover (by decide) level4432890
#print axioms fallback
end Q4432890
namespace Q4408950
def allowed : List Nat := [11, 29, 31, 37, 41, 61, 109, 131, 151, 191, 211, 271, 349, 383]
abbrev gs := gensFor 4408950 468 4408950
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4408950 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4408950 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 4408950 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[31], [37]]
theorem level150 : Covers 4408950 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[151], [11, 41]]
theorem level1050 : Covers 4408950 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1050 : List (List Nat) := [[11, 191], [31, 271]]
theorem level13650 : Covers 4408950 gs 13650 :=
  enlarge_seeds (n:=13) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words13650 : List (List Nat) := [[29, 29, 211]]
theorem level232050 : Covers 4408950 gs 232050 :=
  enlarge_seeds (n:=17) (ws:=words13650) level13650 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words232050 : List (List Nat) := [[37, 131, 383], [61, 109, 349]]
theorem level4408950 : Covers 4408950 gs 4408950 :=
  enlarge_seeds (n:=19) (ws:=words232050) level232050 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4408950 468 = true := check_of_cover (by decide) level4408950
#print axioms fallback
end Q4408950
namespace Q4460820
def allowed : List Nat := [11, 17, 29, 31, 37, 41, 61, 67, 131, 163, 281, 349, 421]
abbrev gs := gensFor 4460820 468 4460820
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4460820 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 4460820 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 4460820 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 4460820 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 4460820 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [29, 29]]
theorem level5460 : Covers 4460820 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5460 : List (List Nat) := [[67, 163]]
theorem level103740 : Covers 4460820 gs 103740 :=
  enlarge_seeds (n:=19) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words103740 : List (List Nat) := [[29, 41, 349], [31, 131, 281]]
theorem level4460820 : Covers 4460820 gs 4460820 :=
  enlarge_seeds (n:=43) (ws:=words103740) level103740 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4460820 468 = true := check_of_cover (by decide) level4460820
#print axioms fallback
end Q4460820
namespace Q4474470
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 43, 83, 151, 211, 239, 409]
abbrev gs := gensFor 4474470 469 4474470
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4474470 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4474470 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 4474470 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 4474470 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 4474470 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 4474470 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level30030 : Covers 4474470 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[37, 43, 151], [23, 83, 409]]
theorem level4474470 : Covers 4474470 gs 4474470 :=
  enlarge_seeds (n:=149) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4474470 469 = true := check_of_cover (by decide) level4474470
#print axioms fallback
end Q4474470
namespace Q4534530
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 83, 97, 211, 239, 277, 409]
abbrev gs := gensFor 4534530 469 4534530
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4534530 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4534530 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 4534530 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 4534530 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 4534530 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 4534530 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level30030 : Covers 4534530 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[19, 97, 277], [23, 83, 409]]
theorem level4534530 : Covers 4534530 gs 4534530 :=
  enlarge_seeds (n:=151) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4534530 469 = true := check_of_cover (by decide) level4534530
#print axioms fallback
end Q4534530
namespace Q4476780
def allowed : List Nat := [13, 23, 29, 37, 41, 47, 79, 83, 97, 167, 181, 263]
abbrev gs := gensFor 4476780 469 4476780
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4476780 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[23]]
theorem level4 : Covers 4476780 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[13], [29]]
theorem level36 : Covers 4476780 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 4476780 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180 : List (List Nat) := [[181], [23, 47]]
theorem level1260 : Covers 4476780 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1260 : List (List Nat) := [[13, 97]]
theorem level13860 : Covers 4476780 gs 13860 :=
  enlarge_seeds (n:=11) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words13860 : List (List Nat) := [[83, 167]]
theorem level235620 : Covers 4476780 gs 235620 :=
  enlarge_seeds (n:=17) (ws:=words13860) level13860 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words235620 : List (List Nat) := [[29, 29, 41, 41], [13, 41, 79, 263]]
theorem level4476780 : Covers 4476780 gs 4476780 :=
  enlarge_seeds (n:=19) (ws:=words235620) level235620 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4476780 469 = true := check_of_cover (by decide) level4476780
#print axioms fallback
end Q4476780
namespace Q4516050
def allowed : List Nat := [13, 19, 29, 31, 43, 47, 59, 67, 79, 83, 89, 107, 151, 173, 233, 271, 347]
abbrev gs := gensFor 4516050 469 4516050
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4516050 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4516050 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[29]]
theorem level6 : Covers 4516050 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level150 : Covers 4516050 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[151], [19, 79]]
theorem level1050 : Covers 4516050 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1050 : List (List Nat) := [[59, 89], [31, 271]]
theorem level11550 : Covers 4516050 gs 11550 :=
  enlarge_seeds (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words11550 : List (List Nat) := [[233, 347], [29, 67, 107], [43, 59, 173]]
theorem level196350 : Covers 4516050 gs 196350 :=
  enlarge_seeds (n:=17) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words196350 : List (List Nat) := [[47, 83, 151]]
theorem level4516050 : Covers 4516050 gs 4516050 :=
  enlarge_seeds (n:=23) (ws:=words196350) level196350 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4516050 469 = true := check_of_cover (by decide) level4516050
#print axioms fallback
end Q4516050
namespace Q4520670
def allowed : List Nat := [13, 17, 29, 31, 47, 211, 239, 419, 431]
abbrev gs := gensFor 4520670 469 4520670
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4520670 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4520670 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 4520670 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 4520670 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 4520670 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 4520670 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level43890 : Covers 4520670 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words43890 : List (List Nat) := [[419, 419], [13, 47, 431]]
theorem level4520670 : Covers 4520670 gs 4520670 :=
  enlarge_seeds (n:=103) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4520670 469 = true := check_of_cover (by decide) level4520670
#print axioms fallback
end Q4520670
namespace Q4512690
def allowed : List Nat := [11, 31, 37, 53, 61, 67, 71, 109, 113, 173, 181, 199, 271, 277]
abbrev gs := gensFor 4512690 469 4512690
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4512690 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4512690 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 4512690 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[37]]
theorem level90 : Covers 4512690 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 4512690 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[31, 61]]
theorem level8190 : Covers 4512690 gs 8190 :=
  enlarge_seeds (n:=13) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8190 : List (List Nat) := [[181, 181], [37, 53, 71]]
theorem level155610 : Covers 4512690 gs 155610 :=
  enlarge_seeds (n:=19) (ws:=words8190) level8190 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words155610 : List (List Nat) := [[67, 109, 277], [113, 173, 199]]
theorem level4512690 : Covers 4512690 gs 4512690 :=
  enlarge_seeds (n:=29) (ws:=words155610) level155610 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4512690 469 = true := check_of_cover (by decide) level4512690
#print axioms fallback
end Q4512690
namespace Q4594590
def allowed : List Nat := [19, 23, 29, 31, 41, 61, 67, 73, 107, 109, 127, 163, 179, 199, 271, 383]
abbrev gs := gensFor 4594590 470 4594590
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4594590 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4594590 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[19], [23]]
theorem level54 : Covers 4594590 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level270 : Covers 4594590 gs 270 :=
  enlarge_seeds (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words270 : List (List Nat) := [[271]]
theorem level1890 : Covers 4594590 gs 1890 :=
  enlarge_seeds (n:=7) (ws:=words270) level270 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1890 : List (List Nat) := [[31, 61], [19, 199]]
theorem level20790 : Covers 4594590 gs 20790 :=
  enlarge_seeds (n:=11) (ws:=words1890) level1890 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words20790 : List (List Nat) := [[29, 67, 107], [29, 29, 41, 41]]
theorem level270270 : Covers 4594590 gs 270270 :=
  enlarge_seeds (n:=13) (ws:=words20790) level20790 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words270270 : List (List Nat) := [[29, 73, 383], [107, 127, 179]]
theorem level4594590 : Covers 4594590 gs 4594590 :=
  enlarge_seeds (n:=17) (ws:=words270270) level270270 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4594590 470 = true := check_of_cover (by decide) level4594590
#print axioms fallback
end Q4594590
namespace Q4564560
def allowed : List Nat := [17, 23, 29, 31, 37, 41, 43, 53, 97, 127, 137, 151, 241, 271, 359, 379]
abbrev gs := gensFor 4564560 470 4564560
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4564560 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[23], [29]]
theorem level16 : Covers 4564560 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 4564560 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words48 : List (List Nat) := [[97]]
theorem level240 : Covers 4564560 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words240 : List (List Nat) := [[241]]
theorem level1680 : Covers 4564560 gs 1680 :=
  enlarge_seeds (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1680 : List (List Nat) := [[41, 41], [31, 271]]
theorem level18480 : Covers 4564560 gs 18480 :=
  enlarge_seeds (n:=11) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18480 : List (List Nat) := [[23, 53, 379]]
theorem level240240 : Covers 4564560 gs 240240 :=
  enlarge_seeds (n:=13) (ws:=words18480) level18480 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words240240 : List (List Nat) := [[37, 43, 151], [127, 137, 359]]
theorem level4564560 : Covers 4564560 gs 4564560 :=
  enlarge_seeds (n:=19) (ws:=words240240) level240240 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4564560 470 = true := check_of_cover (by decide) level4564560
#print axioms fallback
end Q4564560
namespace Q4555320
def allowed : List Nat := [13, 19, 31, 37, 41, 43, 47, 59, 71, 73, 151, 229, 241, 271, 419]
abbrev gs := gensFor 4555320 470 4555320
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4555320 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level8 : Covers 4555320 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level24 : Covers 4555320 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 4555320 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[241]]
theorem level840 : Covers 4555320 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words840 : List (List Nat) := [[41, 41], [31, 271]]
theorem level9240 : Covers 4555320 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words9240 : List (List Nat) := [[419, 419], [37, 43, 151]]
theorem level157080 : Covers 4555320 gs 157080 :=
  enlarge_seeds (n:=17) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words157080 : List (List Nat) := [[19, 19, 59, 59], [37, 47, 71, 229]]
theorem level4555320 : Covers 4555320 gs 4555320 :=
  enlarge_seeds (n:=29) (ws:=words157080) level157080 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4555320 470 = true := check_of_cover (by decide) level4555320
#print axioms fallback
end Q4555320
namespace Q4622310
def allowed : List Nat := [13, 17, 19, 37, 41, 83, 97, 167, 181, 197, 211, 271, 463]
abbrev gs := gensFor 4622310 470 4622310
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4622310 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4622310 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [17]]
theorem level18 : Covers 4622310 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 4622310 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 4622310 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level6930 : Covers 4622310 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[83, 167]]
theorem level159390 : Covers 4622310 gs 159390 :=
  enlarge_seeds (n:=23) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words159390 : List (List Nat) := [[97, 181, 463], [13, 41, 197, 211]]
theorem level4622310 : Covers 4622310 gs 4622310 :=
  enlarge_seeds (n:=29) (ws:=words159390) level159390 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4622310 470 = true := check_of_cover (by decide) level4622310
#print axioms fallback
end Q4622310
namespace Q4569180
def allowed : List Nat := [13, 17, 19, 61, 83, 97, 137, 167, 271, 421, 461]
abbrev gs := gensFor 4569180 470 4569180
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4569180 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 4569180 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 4569180 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 4569180 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 4569180 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [13, 97]]
theorem level4620 : Covers 4569180 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167]]
theorem level106260 : Covers 4569180 gs 106260 :=
  enlarge_seeds (n:=23) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words106260 : List (List Nat) := [[461, 461], [83, 137, 271]]
theorem level4569180 : Covers 4569180 gs 4569180 :=
  enlarge_seeds (n:=43) (ws:=words106260) level106260 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4569180 470 = true := check_of_cover (by decide) level4569180
#print axioms fallback
end Q4569180
namespace Q4654650
def allowed : List Nat := [17, 19, 23, 29, 37, 41, 53, 67, 71, 107, 109, 137, 151, 157, 229, 233, 281, 347]
abbrev gs := gensFor 4654650 471 4654650
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4654650 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4654650 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 4654650 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level150 : Covers 4654650 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[151], [17, 53]]
theorem level1050 : Covers 4654650 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1050 : List (List Nat) := [[23, 137], [71, 281]]
theorem level11550 : Covers 4654650 gs 11550 :=
  enlarge_seeds (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words11550 : List (List Nat) := [[233, 347], [29, 67, 107]]
theorem level150150 : Covers 4654650 gs 150150 :=
  enlarge_seeds (n:=13) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150150 : List (List Nat) := [[29, 37, 41, 157], [17, 23, 109, 229]]
theorem level4654650 : Covers 4654650 gs 4654650 :=
  enlarge_seeds (n:=31) (ws:=words150150) level150150 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4654650 471 = true := check_of_cover (by decide) level4654650
#print axioms fallback
end Q4654650
namespace Q4633860
def allowed : List Nat := [13, 19, 29, 41, 61, 71, 83, 97, 167, 223, 421]
abbrev gs := gensFor 4633860 471 4633860
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4633860 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 4633860 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 4633860 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 4633860 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 4633860 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [13, 97]]
theorem level4620 : Covers 4633860 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167]]
theorem level78540 : Covers 4633860 gs 78540 :=
  enlarge_seeds (n:=17) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words78540 : List (List Nat) := [[29, 29, 41, 41], [13, 29, 71, 223]]
theorem level4633860 : Covers 4633860 gs 4633860 :=
  enlarge_seeds (n:=59) (ws:=words78540) level78540 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4633860 471 = true := check_of_cover (by decide) level4633860
#print axioms fallback
end Q4633860
namespace Q4652340
def allowed : List Nat := [13, 17, 23, 43, 59, 61, 83, 97, 167, 173, 419, 421]
abbrev gs := gensFor 4652340 471 4652340
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4652340 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[23]]
theorem level4 : Covers 4652340 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 4652340 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 4652340 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 4652340 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [13, 97]]
theorem level4620 : Covers 4652340 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167]]
theorem level87780 : Covers 4652340 gs 87780 :=
  enlarge_seeds (n:=19) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words87780 : List (List Nat) := [[419, 419], [43, 59, 173]]
theorem level4652340 : Covers 4652340 gs 4652340 :=
  enlarge_seeds (n:=53) (ws:=words87780) level87780 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4652340 471 = true := check_of_cover (by decide) level4652340
#print axioms fallback
end Q4652340
namespace Q4646460
def allowed : List Nat := [11, 17, 29, 41, 43, 61, 73, 127, 137, 257, 313, 421]
abbrev gs := gensFor 4646460 471 4646460
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4646460 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 4646460 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 4646460 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[73]]
theorem level60 : Covers 4646460 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 4646460 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [29, 29]]
theorem level5460 : Covers 4646460 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5460 : List (List Nat) := [[43, 127]]
theorem level125580 : Covers 4646460 gs 125580 :=
  enlarge_seeds (n:=23) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words125580 : List (List Nat) := [[41, 137, 313], [17, 17, 257, 257]]
theorem level4646460 : Covers 4646460 gs 4646460 :=
  enlarge_seeds (n:=37) (ws:=words125580) level125580 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4646460 471 = true := check_of_cover (by decide) level4646460
#print axioms fallback
end Q4646460
namespace Q4680270
def allowed : List Nat := [11, 13, 37, 47, 73, 89, 97, 179, 181, 271, 283, 359, 373]
abbrev gs := gensFor 4680270 471 4680270
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4680270 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4680270 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 4680270 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[37]]
theorem level90 : Covers 4680270 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 4680270 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level10710 : Covers 4680270 gs 10710 :=
  enlarge_seeds (n:=17) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words10710 : List (List Nat) := [[179, 359]]
theorem level203490 : Covers 4680270 gs 203490 :=
  enlarge_seeds (n:=19) (ws:=words10710) level10710 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words203490 : List (List Nat) := [[11, 11, 11, 47, 283], [11, 73, 89, 373]]
theorem level4680270 : Covers 4680270 gs 4680270 :=
  enlarge_seeds (n:=23) (ws:=words203490) level203490 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4680270 471 = true := check_of_cover (by decide) level4680270
#print axioms fallback
end Q4680270
namespace Q4774770
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 61, 73, 107, 137, 181, 239, 257, 271, 383, 439]
abbrev gs := gensFor 4774770 472 4774770
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4774770 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4774770 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17], [23]]
theorem level18 : Covers 4774770 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 4774770 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 4774770 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[31, 61], [23, 137]]
theorem level6930 : Covers 4774770 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[29, 239]]
theorem level90090 : Covers 4774770 gs 90090 :=
  enlarge_seeds (n:=13) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90090 : List (List Nat) := [[29, 73, 383], [107, 257, 439]]
theorem level4774770 : Covers 4774770 gs 4774770 :=
  enlarge_seeds (n:=53) (ws:=words90090) level90090 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4774770 472 = true := check_of_cover (by decide) level4774770
#print axioms fallback
end Q4774770
namespace Q4744740
def allowed : List Nat := [17, 19, 23, 31, 37, 43, 61, 83, 151, 167, 199, 263, 409, 421]
abbrev gs := gensFor 4744740 472 4744740
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4744740 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 4744740 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 4744740 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 4744740 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 4744740 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [19, 199]]
theorem level4620 : Covers 4744740 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem level60060 : Covers 4744740 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60060 : List (List Nat) := [[37, 43, 151], [23, 83, 409]]
theorem level4744740 : Covers 4744740 gs 4744740 :=
  enlarge_seeds (n:=79) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4744740 472 = true := check_of_cover (by decide) level4744740
#print axioms fallback
end Q4744740
namespace Q4714710
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 97, 151, 211, 239, 277]
abbrev gs := gensFor 4714710 472 4714710
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4714710 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4714710 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 4714710 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 4714710 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 4714710 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 4714710 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level30030 : Covers 4714710 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[37, 43, 151], [19, 97, 277]]
theorem level4714710 : Covers 4714710 gs 4714710 :=
  enlarge_seeds (n:=157) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4714710 472 = true := check_of_cover (by decide) level4714710
#print axioms fallback
end Q4714710
namespace Q4772040
def allowed : List Nat := [11, 17, 29, 41, 43, 53, 67, 73, 149, 163, 241, 317, 349]
abbrev gs := gensFor 4772040 472 4772040
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4772040 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [29]]
theorem level8 : Covers 4772040 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 4772040 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 4772040 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[11, 11], [241]]
theorem level840 : Covers 4772040 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words840 : List (List Nat) := [[29, 29], [41, 41], [53, 317]]
theorem level10920 : Covers 4772040 gs 10920 :=
  enlarge_seeds (n:=13) (ws:=words840) level840 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words10920 : List (List Nat) := [[67, 163]]
theorem level207480 : Covers 4772040 gs 207480 :=
  enlarge_seeds (n:=19) (ws:=words10920) level10920 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words207480 : List (List Nat) := [[29, 41, 349], [29, 43, 67, 149]]
theorem level4772040 : Covers 4772040 gs 4772040 :=
  enlarge_seeds (n:=23) (ws:=words207480) level207480 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4772040 472 = true := check_of_cover (by decide) level4772040
#print axioms fallback
end Q4772040
namespace Q4834830
def allowed : List Nat := [17, 19, 31, 37, 41, 61, 71, 79, 97, 103, 139, 157, 173, 233, 251, 347, 349]
abbrev gs := gensFor 4834830 473 4834830
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4834830 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4834830 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 4834830 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 4834830 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level1470 : Covers 4834830 gs 1470 :=
  enlarge_seeds (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1470 : List (List Nat) := [[17, 173], [41, 251]]
theorem level16170 : Covers 4834830 gs 16170 :=
  enlarge_seeds (n:=11) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16170 : List (List Nat) := [[103, 157], [139, 349], [233, 347]]
theorem level210210 : Covers 4834830 gs 210210 :=
  enlarge_seeds (n:=13) (ws:=words16170) level16170 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210210 : List (List Nat) := [[17, 71, 79, 97]]
theorem level4834830 : Covers 4834830 gs 4834830 :=
  enlarge_seeds (n:=23) (ws:=words210210) level210210 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4834830 473 = true := check_of_cover (by decide) level4834830
#print axioms fallback
end Q4834830
namespace Q4830210
def allowed : List Nat := [13, 19, 23, 29, 37, 47, 83, 97, 127, 151, 173, 181, 239, 271, 311]
abbrev gs := gensFor 4830210 473 4830210
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4830210 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4830210 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [23]]
theorem level18 : Covers 4830210 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 4830210 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 4830210 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level6930 : Covers 4830210 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[29, 239]]
theorem level117810 : Covers 4830210 gs 117810 :=
  enlarge_seeds (n:=17) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words117810 : List (List Nat) := [[47, 83, 151], [127, 173, 311]]
theorem level4830210 : Covers 4830210 gs 4830210 :=
  enlarge_seeds (n:=41) (ws:=words117810) level117810 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4830210 473 = true := check_of_cover (by decide) level4830210
#print axioms fallback
end Q4830210
namespace Q4790940
def allowed : List Nat := [13, 19, 29, 41, 59, 83, 97, 167, 181, 199, 233, 241, 421]
abbrev gs := gensFor 4790940 473 4790940
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4790940 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 4790940 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 4790940 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 4790940 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[181], [241]]
theorem level420 : Covers 4790940 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [13, 97]]
theorem level4620 : Covers 4790940 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167]]
theorem level78540 : Covers 4790940 gs 78540 :=
  enlarge_seeds (n:=17) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words78540 : List (List Nat) := [[19, 19, 59, 59], [29, 29, 41, 41], [83, 199, 233]]
theorem level4790940 : Covers 4790940 gs 4790940 :=
  enlarge_seeds (n:=61) (ws:=words78540) level78540 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4790940 473 = true := check_of_cover (by decide) level4790940
#print axioms fallback
end Q4790940
namespace Q4823910
def allowed : List Nat := [11, 23, 29, 37, 43, 53, 67, 71, 109, 137, 149, 181, 271, 277, 401]
abbrev gs := gensFor 4823910 473 4823910
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4823910 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4823910 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 4823910 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[37]]
theorem level90 : Covers 4823910 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 4823910 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[23, 137], [11, 401]]
theorem level8190 : Covers 4823910 gs 8190 :=
  enlarge_seeds (n:=13) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8190 : List (List Nat) := [[181, 181], [37, 53, 71]]
theorem level155610 : Covers 4823910 gs 155610 :=
  enlarge_seeds (n:=19) (ws:=words8190) level8190 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words155610 : List (List Nat) := [[67, 109, 277], [29, 43, 67, 149]]
theorem level4823910 : Covers 4823910 gs 4823910 :=
  enlarge_seeds (n:=31) (ws:=words155610) level155610 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4823910 473 = true := check_of_cover (by decide) level4823910
#print axioms fallback
end Q4823910
namespace Q4924920
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 43, 73, 151, 241, 263, 271, 419]
abbrev gs := gensFor 4924920 474 4924920
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4924920 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19], [23]]
theorem level8 : Covers 4924920 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 4924920 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 4924920 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[241]]
theorem level840 : Covers 4924920 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words840 : List (List Nat) := [[29, 29], [31, 271]]
theorem level9240 : Covers 4924920 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words9240 : List (List Nat) := [[17, 31, 263], [419, 419]]
theorem level120120 : Covers 4924920 gs 120120 :=
  enlarge_seeds (n:=13) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120120 : List (List Nat) := [[37, 43, 151]]
theorem level4924920 : Covers 4924920 gs 4924920 :=
  enlarge_seeds (n:=41) (ws:=words120120) level120120 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4924920 474 = true := check_of_cover (by decide) level4924920
#print axioms fallback
end Q4924920
namespace Q4894890
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 43, 83, 151, 211, 239, 409]
abbrev gs := gensFor 4894890 474 4894890
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4894890 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4894890 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 4894890 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 4894890 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 4894890 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 4894890 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level30030 : Covers 4894890 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[37, 43, 151], [23, 83, 409]]
theorem level4894890 : Covers 4894890 gs 4894890 :=
  enlarge_seeds (n:=163) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4894890 474 = true := check_of_cover (by decide) level4894890
#print axioms fallback
end Q4894890
namespace Q4869480
def allowed : List Nat := [13, 19, 23, 29, 37, 41, 43, 59, 71, 73, 151, 223, 241, 419]
abbrev gs := gensFor 4869480 474 4869480
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4869480 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level8 : Covers 4869480 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level24 : Covers 4869480 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 4869480 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[241]]
theorem level840 : Covers 4869480 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words840 : List (List Nat) := [[29, 29], [13, 23, 59]]
theorem level9240 : Covers 4869480 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words9240 : List (List Nat) := [[419, 419], [37, 43, 151]]
theorem level157080 : Covers 4869480 gs 157080 :=
  enlarge_seeds (n:=17) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words157080 : List (List Nat) := [[19, 19, 59, 59], [29, 29, 41, 41], [13, 29, 71, 223]]
theorem level4869480 : Covers 4869480 gs 4869480 :=
  enlarge_seeds (n:=31) (ws:=words157080) level157080 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4869480 474 = true := check_of_cover (by decide) level4869480
#print axioms fallback
end Q4869480
namespace Q4871790
def allowed : List Nat := [13, 17, 23, 29, 47, 73, 97, 181, 239, 271, 283, 431]
abbrev gs := gensFor 4871790 474 4871790
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4871790 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4871790 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [17]]
theorem level18 : Covers 4871790 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[73]]
theorem level90 : Covers 4871790 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 4871790 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level6930 : Covers 4871790 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[29, 239]]
theorem level131670 : Covers 4871790 gs 131670 :=
  enlarge_seeds (n:=19) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words131670 : List (List Nat) := [[13, 47, 431], [23, 23, 73, 283]]
theorem level4871790 : Covers 4871790 gs 4871790 :=
  enlarge_seeds (n:=37) (ws:=words131670) level131670 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4871790 474 = true := check_of_cover (by decide) level4871790
#print axioms fallback
end Q4871790
namespace Q4919460
def allowed : List Nat := [11, 29, 37, 43, 47, 61, 67, 127, 131, 157, 163, 239, 383, 421]
abbrev gs := gensFor 4919460 474 4919460
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4919460 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 4919460 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 4919460 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 4919460 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 4919460 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [29, 29]]
theorem level5460 : Covers 4919460 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5460 : List (List Nat) := [[43, 127], [67, 163]]
theorem level92820 : Covers 4919460 gs 92820 :=
  enlarge_seeds (n:=17) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words92820 : List (List Nat) := [[47, 157, 239], [37, 131, 383]]
theorem level4919460 : Covers 4919460 gs 4919460 :=
  enlarge_seeds (n:=53) (ws:=words92820) level92820 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4919460 474 = true := check_of_cover (by decide) level4919460
#print axioms fallback
end Q4919460
namespace Q4875780
def allowed : List Nat := [11, 17, 29, 37, 41, 43, 61, 67, 127, 163, 349, 421]
abbrev gs := gensFor 4875780 474 4875780
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4875780 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 4875780 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 4875780 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 4875780 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 4875780 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [29, 29]]
theorem level5460 : Covers 4875780 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words5460 : List (List Nat) := [[43, 127], [67, 163]]
theorem level103740 : Covers 4875780 gs 103740 :=
  enlarge_seeds (n:=19) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words103740 : List (List Nat) := [[29, 41, 349]]
theorem level4875780 : Covers 4875780 gs 4875780 :=
  enlarge_seeds (n:=47) (ws:=words103740) level103740 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4875780 474 = true := check_of_cover (by decide) level4875780
#print axioms fallback
end Q4875780
namespace Q4984980
def allowed : List Nat := [17, 19, 31, 37, 43, 61, 151, 199, 263, 419, 421]
abbrev gs := gensFor 4984980 475 4984980
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4984980 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 4984980 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 4984980 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 4984980 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 4984980 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [19, 199]]
theorem level4620 : Covers 4984980 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[17, 31, 263], [419, 419]]
theorem level60060 : Covers 4984980 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60060 : List (List Nat) := [[37, 43, 151]]
theorem level4984980 : Covers 4984980 gs 4984980 :=
  enlarge_seeds (n:=83) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4984980 475 = true := check_of_cover (by decide) level4984980
#print axioms fallback
end Q4984980
namespace Q4941090
def allowed : List Nat := [13, 17, 19, 29, 37, 43, 83, 97, 157, 167, 181, 239, 271, 379, 463]
abbrev gs := gensFor 4941090 475 4941090
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4941090 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4941090 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [17]]
theorem level18 : Covers 4941090 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 4941090 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 4941090 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level6930 : Covers 4941090 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[29, 239], [83, 167]]
theorem level159390 : Covers 4941090 gs 159390 :=
  enlarge_seeds (n:=23) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words159390 : List (List Nat) := [[97, 181, 463], [19, 43, 157, 379]]
theorem level4941090 : Covers 4941090 gs 4941090 :=
  enlarge_seeds (n:=31) (ws:=words159390) level159390 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4941090 475 = true := check_of_cover (by decide) level4941090
#print axioms fallback
end Q4941090
namespace Q4994220
def allowed : List Nat := [13, 17, 19, 61, 83, 97, 137, 167, 271, 421, 461]
abbrev gs := gensFor 4994220 475 4994220
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4994220 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 4994220 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 4994220 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 4994220 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 4994220 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [13, 97]]
theorem level4620 : Covers 4994220 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167]]
theorem level106260 : Covers 4994220 gs 106260 :=
  enlarge_seeds (n:=23) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words106260 : List (List Nat) := [[461, 461], [83, 137, 271]]
theorem level4994220 : Covers 4994220 gs 4994220 :=
  enlarge_seeds (n:=47) (ws:=words106260) level106260 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4994220 475 = true := check_of_cover (by decide) level4994220
#print axioms fallback
end Q4994220
namespace Q4957260
def allowed : List Nat := [13, 17, 19, 31, 61, 79, 83, 97, 107, 167, 263, 317, 421]
abbrev gs := gensFor 4957260 475 4957260
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 4957260 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 4957260 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 4957260 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 4957260 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 4957260 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [13, 97]]
theorem level4620 : Covers 4957260 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem level133980 : Covers 4957260 gs 133980 :=
  enlarge_seeds (n:=29) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words133980 : List (List Nat) := [[79, 107, 317]]
theorem level4957260 : Covers 4957260 gs 4957260 :=
  enlarge_seeds (n:=37) (ws:=words133980) level133980 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 4957260 475 = true := check_of_cover (by decide) level4957260
#print axioms fallback
end Q4957260
namespace Q5015010
def allowed : List Nat := [17, 19, 29, 31, 37, 43, 151, 211, 239]
abbrev gs := gensFor 5015010 476 5015010
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5015010 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 5015010 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 5015010 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 5015010 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 5015010 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level2310 : Covers 5015010 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[29, 239]]
theorem level30030 : Covers 5015010 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[37, 43, 151]]
theorem level5015010 : Covers 5015010 gs 5015010 :=
  enlarge_seeds (n:=167) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5015010 476 = true := check_of_cover (by decide) level5015010
#print axioms fallback
end Q5015010
namespace Q5065830
def allowed : List Nat := [13, 19, 23, 29, 37, 41, 47, 83, 97, 151, 181, 239, 271]
abbrev gs := gensFor 5065830 476 5065830
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5065830 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 5065830 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [23]]
theorem level18 : Covers 5065830 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 5065830 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 5065830 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level6930 : Covers 5065830 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[29, 239]]
theorem level117810 : Covers 5065830 gs 117810 :=
  enlarge_seeds (n:=17) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words117810 : List (List Nat) := [[47, 83, 151], [29, 29, 41, 41]]
theorem level5065830 : Covers 5065830 gs 5065830 :=
  enlarge_seeds (n:=43) (ws:=words117810) level117810 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5065830 476 = true := check_of_cover (by decide) level5065830
#print axioms fallback
end Q5065830
namespace Q5047350
def allowed : List Nat := [13, 17, 31, 43, 53, 59, 89, 151, 173, 233, 263, 271, 347]
abbrev gs := gensFor 5047350 476 5047350
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5047350 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 5047350 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 5047350 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level150 : Covers 5047350 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[151], [17, 53]]
theorem level1050 : Covers 5047350 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1050 : List (List Nat) := [[59, 89], [31, 271]]
theorem level11550 : Covers 5047350 gs 11550 :=
  enlarge_seeds (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words11550 : List (List Nat) := [[233, 347], [17, 31, 263]]
theorem level219450 : Covers 5047350 gs 219450 :=
  enlarge_seeds (n:=19) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words219450 : List (List Nat) := [[43, 59, 173]]
theorem level5047350 : Covers 5047350 gs 5047350 :=
  enlarge_seeds (n:=23) (ws:=words219450) level219450 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5047350 476 = true := check_of_cover (by decide) level5047350
#print axioms fallback
end Q5047350
namespace Q5091240
def allowed : List Nat := [13, 17, 23, 31, 41, 53, 73, 83, 157, 241, 263, 271, 397, 419, 439]
abbrev gs := gensFor 5091240 476 5091240
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5091240 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [23]]
theorem level8 : Covers 5091240 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 5091240 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 5091240 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[241]]
theorem level840 : Covers 5091240 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words840 : List (List Nat) := [[41, 41], [31, 271]]
theorem level9240 : Covers 5091240 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words9240 : List (List Nat) := [[17, 31, 263]]
theorem level175560 : Covers 5091240 gs 175560 :=
  enlarge_seeds (n:=19) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words175560 : List (List Nat) := [[419, 419], [53, 83, 439], [13, 13, 157, 397]]
theorem level5091240 : Covers 5091240 gs 5091240 :=
  enlarge_seeds (n:=29) (ws:=words175560) level175560 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5091240 476 = true := check_of_cover (by decide) level5091240
#print axioms fallback
end Q5091240
namespace Q5032170
def allowed : List Nat := [7, 19, 29, 31, 37, 61, 79, 109, 181, 191, 211, 239, 271, 283, 317]
abbrev gs := gensFor 5032170 476 5032170
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5032170 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 5032170 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[7], [29]]
theorem level18 : Covers 5032170 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 5032170 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level990 : Covers 5032170 gs 990 :=
  enlarge_seeds (n:=11) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words990 : List (List Nat) := [[7, 283], [29, 239]]
theorem level12870 : Covers 5032170 gs 12870 :=
  enlarge_seeds (n:=13) (ws:=words990) level990 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12870 : List (List Nat) := [[61, 211], [7, 29, 317]]
theorem level218790 : Covers 5032170 gs 218790 :=
  enlarge_seeds (n:=17) (ws:=words12870) level12870 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words218790 : List (List Nat) := [[29, 79, 191], [7, 31, 37, 109]]
theorem level5032170 : Covers 5032170 gs 5032170 :=
  enlarge_seeds (n:=23) (ws:=words218790) level218790 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5032170 476 = true := check_of_cover (by decide) level5032170
#print axioms fallback
end Q5032170
namespace Q5105100
def allowed : List Nat := [19, 23, 29, 31, 37, 41, 53, 67, 79, 107, 157, 271, 379]
abbrev gs := gensFor 5105100 477 5105100
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5105100 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 5105100 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 5105100 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level300 : Covers 5105100 gs 300 :=
  enlarge_seeds (n:=25) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words300 : List (List Nat) := [[19, 79]]
theorem level2100 : Covers 5105100 gs 2100 :=
  enlarge_seeds (n:=7) (ws:=words300) level300 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2100 : List (List Nat) := [[31, 271]]
theorem level23100 : Covers 5105100 gs 23100 :=
  enlarge_seeds (n:=11) (ws:=words2100) level2100 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words23100 : List (List Nat) := [[29, 67, 107], [23, 53, 379]]
theorem level300300 : Covers 5105100 gs 300300 :=
  enlarge_seeds (n:=13) (ws:=words23100) level23100 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words300300 : List (List Nat) := [[29, 37, 41, 157]]
theorem level5105100 : Covers 5105100 gs 5105100 :=
  enlarge_seeds (n:=17) (ws:=words300300) level300300 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5105100 477 = true := check_of_cover (by decide) level5105100
#print axioms fallback
end Q5105100
namespace Q5135130
def allowed : List Nat := [17, 23, 29, 31, 41, 53, 61, 67, 73, 107, 109, 127, 163, 179, 271, 383]
abbrev gs := gensFor 5135130 477 5135130
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5135130 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 5135130 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17], [23]]
theorem level54 : Covers 5135130 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level270 : Covers 5135130 gs 270 :=
  enlarge_seeds (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words270 : List (List Nat) := [[271]]
theorem level1890 : Covers 5135130 gs 1890 :=
  enlarge_seeds (n:=7) (ws:=words270) level270 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1890 : List (List Nat) := [[31, 61], [53, 107]]
theorem level20790 : Covers 5135130 gs 20790 :=
  enlarge_seeds (n:=11) (ws:=words1890) level1890 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words20790 : List (List Nat) := [[29, 67, 107], [29, 29, 41, 41]]
theorem level270270 : Covers 5135130 gs 270270 :=
  enlarge_seeds (n:=13) (ws:=words20790) level20790 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words270270 : List (List Nat) := [[29, 73, 383], [107, 127, 179]]
theorem level5135130 : Covers 5135130 gs 5135130 :=
  enlarge_seeds (n:=19) (ws:=words270270) level270270 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5135130 477 = true := check_of_cover (by decide) level5135130
#print axioms fallback
end Q5135130
namespace Q5165160
def allowed : List Nat := [17, 19, 23, 29, 31, 73, 127, 137, 241, 263, 271, 359, 419]
abbrev gs := gensFor 5165160 477 5165160
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5165160 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19], [23]]
theorem level8 : Covers 5165160 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 5165160 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 5165160 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[241]]
theorem level840 : Covers 5165160 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words840 : List (List Nat) := [[29, 29], [31, 271]]
theorem level9240 : Covers 5165160 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words9240 : List (List Nat) := [[17, 31, 263], [419, 419]]
theorem level120120 : Covers 5165160 gs 120120 :=
  enlarge_seeds (n:=13) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120120 : List (List Nat) := [[127, 137, 359]]
theorem level5165160 : Covers 5165160 gs 5165160 :=
  enlarge_seeds (n:=43) (ws:=words120120) level120120 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5165160 477 = true := check_of_cover (by decide) level5165160
#print axioms fallback
end Q5165160
namespace Q5151510
def allowed : List Nat := [11, 19, 23, 31, 41, 61, 67, 73, 157, 181, 271, 313, 373]
abbrev gs := gensFor 5151510 477 5151510
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5151510 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 5151510 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 5151510 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [73]]
theorem level90 : Covers 5151510 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 5151510 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[31, 61]]
theorem level8190 : Covers 5151510 gs 8190 :=
  enlarge_seeds (n:=13) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8190 : List (List Nat) := [[181, 181], [157, 313]]
theorem level139230 : Covers 5151510 gs 139230 :=
  enlarge_seeds (n:=17) (ws:=words8190) level8190 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words139230 : List (List Nat) := [[19, 23, 41, 373], [11, 23, 31, 31, 67]]
theorem level5151510 : Covers 5151510 gs 5151510 :=
  enlarge_seeds (n:=37) (ws:=words139230) level139230 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5151510 477 = true := check_of_cover (by decide) level5151510
#print axioms fallback
end Q5151510
namespace Q5225220
def allowed : List Nat := [17, 19, 31, 37, 41, 43, 67, 83, 107, 127, 163, 167, 181, 199, 241, 257, 263, 439]
abbrev gs := gensFor 5225220 478 5225220
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5225220 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 5225220 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17], [41]]
theorem level36 : Covers 5225220 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 5225220 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180 : List (List Nat) := [[181], [19, 19]]
theorem level1260 : Covers 5225220 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1260 : List (List Nat) := [[19, 199]]
theorem level13860 : Covers 5225220 gs 13860 :=
  enlarge_seeds (n:=11) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words13860 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem level180180 : Covers 5225220 gs 180180 :=
  enlarge_seeds (n:=13) (ws:=words13860) level13860 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180180 : List (List Nat) := [[19, 37, 67, 241], [107, 257, 439], [43, 67, 127, 163]]
theorem level5225220 : Covers 5225220 gs 5225220 :=
  enlarge_seeds (n:=29) (ws:=words180180) level180180 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5225220 478 = true := check_of_cover (by decide) level5225220
#print axioms fallback
end Q5225220
namespace Q5222910
def allowed : List Nat := [13, 23, 31, 41, 61, 83, 103, 139, 157, 199, 233, 251, 349, 379, 419]
abbrev gs := gensFor 5222910 478 5222910
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5222910 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 5222910 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 5222910 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 5222910 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level1470 : Covers 5222910 gs 1470 :=
  enlarge_seeds (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1470 : List (List Nat) := [[41, 251]]
theorem level16170 : Covers 5222910 gs 16170 :=
  enlarge_seeds (n:=11) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16170 : List (List Nat) := [[103, 157], [139, 349]]
theorem level274890 : Covers 5222910 gs 274890 :=
  enlarge_seeds (n:=17) (ws:=words16170) level16170 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words274890 : List (List Nat) := [[83, 199, 233], [251, 379, 419]]
theorem level5222910 : Covers 5222910 gs 5222910 :=
  enlarge_seeds (n:=19) (ws:=words274890) level274890 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5222910 478 = true := check_of_cover (by decide) level5222910
#print axioms fallback
end Q5222910
namespace Q5262180
def allowed : List Nat := [13, 19, 29, 59, 61, 83, 97, 167, 199, 233, 421]
abbrev gs := gensFor 5262180 478 5262180
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5262180 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 5262180 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level12 : Covers 5262180 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 5262180 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 5262180 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [13, 97]]
theorem level4620 : Covers 5262180 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167]]
theorem level78540 : Covers 5262180 gs 78540 :=
  enlarge_seeds (n:=17) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words78540 : List (List Nat) := [[19, 19, 59, 59], [83, 199, 233]]
theorem level5262180 : Covers 5262180 gs 5262180 :=
  enlarge_seeds (n:=67) (ws:=words78540) level78540 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5262180 478 = true := check_of_cover (by decide) level5262180
#print axioms fallback
end Q5262180
namespace Q5179020
def allowed : List Nat := [13, 17, 23, 47, 61, 83, 97, 167, 419, 421, 431]
abbrev gs := gensFor 5179020 478 5179020
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5179020 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[23]]
theorem level4 : Covers 5179020 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 5179020 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 5179020 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 5179020 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [13, 97]]
theorem level4620 : Covers 5179020 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167]]
theorem level87780 : Covers 5179020 gs 87780 :=
  enlarge_seeds (n:=19) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words87780 : List (List Nat) := [[419, 419], [13, 47, 431]]
theorem level5179020 : Covers 5179020 gs 5179020 :=
  enlarge_seeds (n:=59) (ws:=words87780) level87780 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5179020 478 = true := check_of_cover (by decide) level5179020
#print axioms fallback
end Q5179020
namespace Q5315310
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 61, 73, 137, 181, 239, 271, 383]
abbrev gs := gensFor 5315310 479 5315310
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5315310 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 5315310 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17], [23]]
theorem level18 : Covers 5315310 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 5315310 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 5315310 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[31, 61], [23, 137]]
theorem level6930 : Covers 5315310 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[29, 239]]
theorem level90090 : Covers 5315310 gs 90090 :=
  enlarge_seeds (n:=13) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90090 : List (List Nat) := [[29, 73, 383]]
theorem level5315310 : Covers 5315310 gs 5315310 :=
  enlarge_seeds (n:=59) (ws:=words90090) level90090 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5315310 479 = true := check_of_cover (by decide) level5315310
#print axioms fallback
end Q5315310
namespace Q5345340
def allowed : List Nat := [17, 19, 31, 37, 43, 61, 83, 151, 167, 199, 263, 421]
abbrev gs := gensFor 5345340 479 5345340
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5345340 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 5345340 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 5345340 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 5345340 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 5345340 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [19, 199]]
theorem level4620 : Covers 5345340 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem level60060 : Covers 5345340 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60060 : List (List Nat) := [[37, 43, 151]]
theorem level5345340 : Covers 5345340 gs 5345340 :=
  enlarge_seeds (n:=89) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5345340 479 = true := check_of_cover (by decide) level5345340
#print axioms fallback
end Q5345340
namespace Q5290740
def allowed : List Nat := [11, 23, 29, 37, 47, 71, 83, 89, 157, 181, 269, 313, 397, 421]
abbrev gs := gensFor 5290740 479 5290740
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5290740 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 5290740 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[29]]
theorem level36 : Covers 5290740 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 5290740 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180 : List (List Nat) := [[181], [23, 47]]
theorem level1260 : Covers 5290740 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1260 : List (List Nat) := [[71, 71], [89, 269]]
theorem level16380 : Covers 5290740 gs 16380 :=
  enlarge_seeds (n:=13) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16380 : List (List Nat) := [[181, 181], [157, 313]]
theorem level278460 : Covers 5290740 gs 278460 :=
  enlarge_seeds (n:=17) (ws:=words16380) level16380 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words278460 : List (List Nat) := [[11, 83, 397, 421]]
theorem level5290740 : Covers 5290740 gs 5290740 :=
  enlarge_seeds (n:=19) (ws:=words278460) level278460 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5290740 479 = true := check_of_cover (by decide) level5290740
#print axioms fallback
end Q5290740
namespace Q5337150
def allowed : List Nat := [11, 19, 31, 37, 41, 47, 107, 131, 151, 191, 233, 271, 383]
abbrev gs := gensFor 5337150 479 5337150
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5337150 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 5337150 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 5337150 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level150 : Covers 5337150 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[151], [11, 41]]
theorem level1050 : Covers 5337150 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1050 : List (List Nat) := [[11, 191], [31, 271]]
theorem level13650 : Covers 5337150 gs 13650 :=
  enlarge_seeds (n:=13) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words13650 : List (List Nat) := [[19, 47, 107]]
theorem level232050 : Covers 5337150 gs 232050 :=
  enlarge_seeds (n:=17) (ws:=words13650) level13650 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words232050 : List (List Nat) := [[37, 131, 383], [11, 11, 107, 233]]
theorem level5337150 : Covers 5337150 gs 5337150 :=
  enlarge_seeds (n:=23) (ws:=words232050) level232050 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5337150 479 = true := check_of_cover (by decide) level5337150
#print axioms fallback
end Q5337150
namespace Q5419260
def allowed : List Nat := [13, 19, 29, 37, 41, 47, 59, 67, 83, 97, 167, 181, 331]
abbrev gs := gensFor 5419260 480 5419260
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5419260 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 5419260 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[13], [29]]
theorem level36 : Covers 5419260 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 5419260 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180 : List (List Nat) := [[181], [19, 19]]
theorem level1260 : Covers 5419260 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1260 : List (List Nat) := [[13, 97]]
theorem level13860 : Covers 5419260 gs 13860 :=
  enlarge_seeds (n:=11) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words13860 : List (List Nat) := [[83, 167]]
theorem level235620 : Covers 5419260 gs 235620 :=
  enlarge_seeds (n:=17) (ws:=words13860) level13860 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words235620 : List (List Nat) := [[29, 29, 41, 41], [47, 59, 67, 331]]
theorem level5419260 : Covers 5419260 gs 5419260 :=
  enlarge_seeds (n:=23) (ws:=words235620) level235620 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5419260 480 = true := check_of_cover (by decide) level5419260
#print axioms fallback
end Q5419260
namespace Q5398470
def allowed : List Nat := [13, 17, 29, 37, 47, 83, 97, 181, 239, 271, 293, 379, 431]
abbrev gs := gensFor 5398470 480 5398470
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5398470 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 5398470 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [17]]
theorem level18 : Covers 5398470 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[37]]
theorem level90 : Covers 5398470 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 5398470 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level6930 : Covers 5398470 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[29, 239]]
theorem level131670 : Covers 5398470 gs 131670 :=
  enlarge_seeds (n:=19) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words131670 : List (List Nat) := [[13, 47, 431], [83, 293, 379]]
theorem level5398470 : Covers 5398470 gs 5398470 :=
  enlarge_seeds (n:=41) (ws:=words131670) level131670 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5398470 480 = true := check_of_cover (by decide) level5398470
#print axioms fallback
end Q5398470
namespace Q5383560
def allowed : List Nat := [11, 23, 37, 41, 53, 67, 73, 107, 131, 163, 211, 241, 317, 331, 383]
abbrev gs := gensFor 5383560 480 5383560
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5383560 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [23]]
theorem level8 : Covers 5383560 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level24 : Covers 5383560 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 5383560 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[11, 11], [241]]
theorem level840 : Covers 5383560 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words840 : List (List Nat) := [[41, 41], [53, 317]]
theorem level10920 : Covers 5383560 gs 10920 :=
  enlarge_seeds (n:=13) (ws:=words840) level840 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words10920 : List (List Nat) := [[67, 163]]
theorem level185640 : Covers 5383560 gs 185640 :=
  enlarge_seeds (n:=17) (ws:=words10920) level10920 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words185640 : List (List Nat) := [[37, 131, 383], [23, 317, 331], [41, 73, 107, 211]]
theorem level5383560 : Covers 5383560 gs 5383560 :=
  enlarge_seeds (n:=29) (ws:=words185640) level185640 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5383560 480 = true := check_of_cover (by decide) level5383560
#print axioms fallback
end Q5383560
namespace Q5525520
def allowed : List Nat := [17, 19, 29, 31, 37, 41, 43, 61, 89, 97, 127, 137, 151, 241, 271, 457]
abbrev gs := gensFor 5525520 481 5525520
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5525520 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19], [29]]
theorem level16 : Covers 5525520 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 5525520 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words48 : List (List Nat) := [[97]]
theorem level240 : Covers 5525520 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words240 : List (List Nat) := [[241]]
theorem level1680 : Covers 5525520 gs 1680 :=
  enlarge_seeds (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1680 : List (List Nat) := [[41, 41], [31, 271]]
theorem level18480 : Covers 5525520 gs 18480 :=
  enlarge_seeds (n:=11) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18480 : List (List Nat) := [[89, 97, 137]]
theorem level240240 : Covers 5525520 gs 240240 :=
  enlarge_seeds (n:=13) (ws:=words18480) level18480 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words240240 : List (List Nat) := [[37, 43, 151], [19, 61, 127, 457]]
theorem level5525520 : Covers 5525520 gs 5525520 :=
  enlarge_seeds (n:=23) (ws:=words240240) level240240 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5525520 481 = true := check_of_cover (by decide) level5525520
#print axioms fallback
end Q5525520
namespace Q5495490
def allowed : List Nat := [17, 19, 23, 29, 37, 41, 73, 107, 127, 137, 179, 181, 199, 239, 271, 383, 409]
abbrev gs := gensFor 5495490 481 5495490
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5495490 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 5495490 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17], [23]]
theorem level18 : Covers 5495490 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 5495490 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 5495490 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[23, 137], [19, 199]]
theorem level6930 : Covers 5495490 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[29, 239]]
theorem level90090 : Covers 5495490 gs 90090 :=
  enlarge_seeds (n:=13) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90090 : List (List Nat) := [[29, 73, 383], [107, 127, 179], [19, 41, 41, 409]]
theorem level5495490 : Covers 5495490 gs 5495490 :=
  enlarge_seeds (n:=61) (ws:=words90090) level90090 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5495490 481 = true := check_of_cover (by decide) level5495490
#print axioms fallback
end Q5495490
namespace Q5442360
def allowed : List Nat := [13, 17, 23, 29, 59, 71, 73, 149, 223, 241, 353, 419, 461]
abbrev gs := gensFor 5442360 481 5442360
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5442360 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [23]]
theorem level8 : Covers 5442360 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 5442360 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 5442360 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[241]]
theorem level840 : Covers 5442360 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words840 : List (List Nat) := [[29, 29], [13, 23, 59]]
theorem level9240 : Covers 5442360 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words9240 : List (List Nat) := [[461, 461], [13, 149, 353]]
theorem level175560 : Covers 5442360 gs 175560 :=
  enlarge_seeds (n:=19) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words175560 : List (List Nat) := [[419, 419], [13, 29, 71, 223]]
theorem level5442360 : Covers 5442360 gs 5442360 :=
  enlarge_seeds (n:=31) (ws:=words175560) level175560 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5442360 481 = true := check_of_cover (by decide) level5442360
#print axioms fallback
end Q5442360
namespace Q5462730
def allowed : List Nat := [11, 17, 19, 31, 37, 41, 61, 97, 149, 181, 199, 251, 271, 307, 421]
abbrev gs := gensFor 5462730 481 5462730
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5462730 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 5462730 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 5462730 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 5462730 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 5462730 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[31, 61]]
theorem level8190 : Covers 5462730 gs 8190 :=
  enlarge_seeds (n:=13) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8190 : List (List Nat) := [[181, 181], [17, 97, 149]]
theorem level188370 : Covers 5462730 gs 188370 :=
  enlarge_seeds (n:=23) (ws:=words8190) level8190 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words188370 : List (List Nat) := [[37, 199, 307], [41, 251, 421]]
theorem level5462730 : Covers 5462730 gs 5462730 :=
  enlarge_seeds (n:=29) (ws:=words188370) level188370 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5462730 481 = true := check_of_cover (by decide) level5462730
#print axioms fallback
end Q5462730
namespace Q5585580
def allowed : List Nat := [17, 19, 29, 37, 59, 67, 83, 107, 167, 181, 199, 227, 241]
abbrev gs := gensFor 5585580 482 5585580
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5585580 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 5585580 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17], [29]]
theorem level36 : Covers 5585580 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 5585580 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180 : List (List Nat) := [[181], [19, 19]]
theorem level1260 : Covers 5585580 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1260 : List (List Nat) := [[19, 199]]
theorem level13860 : Covers 5585580 gs 13860 :=
  enlarge_seeds (n:=11) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words13860 : List (List Nat) := [[83, 167], [29, 67, 107]]
theorem level180180 : Covers 5585580 gs 180180 :=
  enlarge_seeds (n:=13) (ws:=words13860) level13860 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180180 : List (List Nat) := [[19, 37, 67, 241], [59, 59, 83, 227]]
theorem level5585580 : Covers 5585580 gs 5585580 :=
  enlarge_seeds (n:=31) (ws:=words180180) level180180 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5585580 482 = true := check_of_cover (by decide) level5585580
#print axioms fallback
end Q5585580
namespace Q5555550
def allowed : List Nat := [17, 19, 23, 31, 43, 53, 109, 137, 151, 229, 233, 263, 271, 347]
abbrev gs := gensFor 5555550 482 5555550
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5555550 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 5555550 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 5555550 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [43]]
theorem level150 : Covers 5555550 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[151], [17, 53]]
theorem level1050 : Covers 5555550 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1050 : List (List Nat) := [[23, 137], [31, 271]]
theorem level11550 : Covers 5555550 gs 11550 :=
  enlarge_seeds (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words11550 : List (List Nat) := [[233, 347], [17, 31, 263]]
theorem level150150 : Covers 5555550 gs 150150 :=
  enlarge_seeds (n:=13) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150150 : List (List Nat) := [[17, 23, 109, 229]]
theorem level5555550 : Covers 5555550 gs 5555550 :=
  enlarge_seeds (n:=37) (ws:=words150150) level150150 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5555550 482 = true := check_of_cover (by decide) level5555550
#print axioms fallback
end Q5555550
namespace Q5537070
def allowed : List Nat := [13, 19, 23, 29, 37, 41, 97, 181, 239, 271, 409]
abbrev gs := gensFor 5537070 482 5537070
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5537070 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 5537070 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [23]]
theorem level18 : Covers 5537070 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 5537070 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 5537070 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level6930 : Covers 5537070 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[29, 239]]
theorem level117810 : Covers 5537070 gs 117810 :=
  enlarge_seeds (n:=17) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words117810 : List (List Nat) := [[29, 29, 41, 41], [13, 13, 271, 409]]
theorem level5537070 : Covers 5537070 gs 5537070 :=
  enlarge_seeds (n:=47) (ws:=words117810) level117810 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5537070 482 = true := check_of_cover (by decide) level5537070
#print axioms fallback
end Q5537070
namespace Q5542680
def allowed : List Nat := [7, 23, 29, 31, 37, 41, 59, 73, 103, 109, 131, 179, 241, 283]
abbrev gs := gensFor 5542680 482 5542680
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5542680 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [29]]
theorem level8 : Covers 5542680 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level24 : Covers 5542680 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[7, 7], [73]]
theorem level120 : Covers 5542680 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[241], [7, 103]]
theorem level1320 : Covers 5542680 gs 1320 :=
  enlarge_seeds (n:=11) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1320 : List (List Nat) := [[7, 23, 41], [59, 179]]
theorem level17160 : Covers 5542680 gs 17160 :=
  enlarge_seeds (n:=13) (ws:=words1320) level1320 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words17160 : List (List Nat) := [[131, 131], [23, 29, 283]]
theorem level291720 : Covers 5542680 gs 291720 :=
  enlarge_seeds (n:=17) (ws:=words17160) level17160 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words291720 : List (List Nat) := [[7, 31, 37, 109]]
theorem level5542680 : Covers 5542680 gs 5542680 :=
  enlarge_seeds (n:=19) (ws:=words291720) level291720 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5542680 482 = true := check_of_cover (by decide) level5542680
#print axioms fallback
end Q5542680
namespace Q5615610
def allowed : List Nat := [19, 23, 31, 37, 59, 73, 131, 173, 211, 281, 389, 467]
abbrev gs := gensFor 5615610 483 5615610
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5615610 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 5615610 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 5615610 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 5615610 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 5615610 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level25410 : Covers 5615610 gs 25410 :=
  enlarge_seeds (n:=121) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words25410 : List (List Nat) := [[31, 59, 389], [37, 131, 173]]
theorem level330330 : Covers 5615610 gs 330330 :=
  enlarge_seeds (n:=13) (ws:=words25410) level25410 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words330330 : List (List Nat) := [[73, 281, 467]]
theorem level5615610 : Covers 5615610 gs 5615610 :=
  enlarge_seeds (n:=17) (ws:=words330330) level330330 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5615610 483 = true := check_of_cover (by decide) level5615610
#print axioms fallback
end Q5615610
namespace Q5645640
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 43, 73, 127, 137, 151, 241, 263, 271, 359, 419]
abbrev gs := gensFor 5645640 483 5645640
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5645640 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19], [23]]
theorem level8 : Covers 5645640 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 5645640 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 5645640 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[241]]
theorem level840 : Covers 5645640 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words840 : List (List Nat) := [[29, 29], [31, 271]]
theorem level9240 : Covers 5645640 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words9240 : List (List Nat) := [[17, 31, 263], [419, 419]]
theorem level120120 : Covers 5645640 gs 120120 :=
  enlarge_seeds (n:=13) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120120 : List (List Nat) := [[37, 43, 151], [127, 137, 359]]
theorem level5645640 : Covers 5645640 gs 5645640 :=
  enlarge_seeds (n:=47) (ws:=words120120) level120120 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5645640 483 = true := check_of_cover (by decide) level5645640
#print axioms fallback
end Q5645640
namespace Q5694150
def allowed : List Nat := [13, 19, 23, 31, 43, 47, 59, 79, 83, 137, 151, 173, 233, 271, 347]
abbrev gs := gensFor 5694150 483 5694150
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5694150 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 5694150 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 5694150 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level150 : Covers 5694150 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[151], [19, 79]]
theorem level1050 : Covers 5694150 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1050 : List (List Nat) := [[23, 137], [31, 271]]
theorem level11550 : Covers 5694150 gs 11550 :=
  enlarge_seeds (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words11550 : List (List Nat) := [[233, 347], [43, 59, 173]]
theorem level196350 : Covers 5694150 gs 196350 :=
  enlarge_seeds (n:=17) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words196350 : List (List Nat) := [[47, 83, 151]]
theorem level5694150 : Covers 5694150 gs 5694150 :=
  enlarge_seeds (n:=29) (ws:=words196350) level196350 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5694150 483 = true := check_of_cover (by decide) level5694150
#print axioms fallback
end Q5694150
namespace Q5661810
def allowed : List Nat := [13, 17, 29, 37, 47, 97, 157, 181, 239, 271, 397, 431]
abbrev gs := gensFor 5661810 483 5661810
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5661810 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 5661810 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[13], [17]]
theorem level18 : Covers 5661810 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[37]]
theorem level90 : Covers 5661810 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 5661810 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level6930 : Covers 5661810 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[29, 239]]
theorem level131670 : Covers 5661810 gs 131670 :=
  enlarge_seeds (n:=19) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words131670 : List (List Nat) := [[13, 47, 431], [13, 13, 157, 397]]
theorem level5661810 : Covers 5661810 gs 5661810 :=
  enlarge_seeds (n:=43) (ws:=words131670) level131670 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5661810 483 = true := check_of_cover (by decide) level5661810
#print axioms fallback
end Q5661810
namespace Q5705700
def allowed : List Nat := [17, 23, 29, 31, 37, 41, 53, 157, 263, 271, 379]
abbrev gs := gensFor 5705700 484 5705700
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5705700 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[23]]
theorem level4 : Covers 5705700 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 5705700 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level300 : Covers 5705700 gs 300 :=
  enlarge_seeds (n:=25) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words300 : List (List Nat) := [[17, 53]]
theorem level2100 : Covers 5705700 gs 2100 :=
  enlarge_seeds (n:=7) (ws:=words300) level300 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2100 : List (List Nat) := [[31, 271]]
theorem level23100 : Covers 5705700 gs 23100 :=
  enlarge_seeds (n:=11) (ws:=words2100) level2100 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words23100 : List (List Nat) := [[17, 31, 263], [23, 53, 379]]
theorem level300300 : Covers 5705700 gs 300300 :=
  enlarge_seeds (n:=13) (ws:=words23100) level23100 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words300300 : List (List Nat) := [[29, 37, 41, 157]]
theorem level5705700 : Covers 5705700 gs 5705700 :=
  enlarge_seeds (n:=19) (ws:=words300300) level300300 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5705700 484 = true := check_of_cover (by decide) level5705700
#print axioms fallback
end Q5705700
namespace Q5754840
def allowed : List Nat := [11, 19, 23, 29, 37, 41, 53, 67, 73, 131, 163, 241, 317, 373, 383]
abbrev gs := gensFor 5754840 484 5754840
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5754840 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [23]]
theorem level8 : Covers 5754840 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level24 : Covers 5754840 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 5754840 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[11, 11], [241]]
theorem level840 : Covers 5754840 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words840 : List (List Nat) := [[29, 29], [41, 41], [53, 317]]
theorem level10920 : Covers 5754840 gs 10920 :=
  enlarge_seeds (n:=13) (ws:=words840) level840 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words10920 : List (List Nat) := [[67, 163]]
theorem level185640 : Covers 5754840 gs 185640 :=
  enlarge_seeds (n:=17) (ws:=words10920) level10920 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words185640 : List (List Nat) := [[37, 131, 383], [19, 23, 41, 373]]
theorem level5754840 : Covers 5754840 gs 5754840 :=
  enlarge_seeds (n:=31) (ws:=words185640) level185640 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5754840 484 = true := check_of_cover (by decide) level5754840
#print axioms fallback
end Q5754840
namespace Q5825820
def allowed : List Nat := [17, 19, 31, 37, 43, 61, 83, 127, 137, 151, 167, 199, 263, 359, 421]
abbrev gs := gensFor 5825820 485 5825820
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5825820 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 5825820 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 5825820 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 5825820 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 5825820 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[421], [19, 199]]
theorem level4620 : Covers 5825820 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[83, 167], [17, 31, 263]]
theorem level60060 : Covers 5825820 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60060 : List (List Nat) := [[37, 43, 151], [127, 137, 359]]
theorem level5825820 : Covers 5825820 gs 5825820 :=
  enlarge_seeds (n:=97) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5825820 485 = true := check_of_cover (by decide) level5825820
#print axioms fallback
end Q5825820
namespace Q5811960
def allowed : List Nat := [13, 19, 29, 31, 41, 53, 59, 61, 73, 97, 191, 227, 241, 271, 281, 419]
abbrev gs := gensFor 5811960 485 5811960
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5811960 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level8 : Covers 5811960 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level24 : Covers 5811960 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 5811960 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[241]]
theorem level840 : Covers 5811960 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words840 : List (List Nat) := [[29, 29], [31, 271]]
theorem level9240 : Covers 5811960 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words9240 : List (List Nat) := [[419, 419], [13, 191, 227]]
theorem level157080 : Covers 5811960 gs 157080 :=
  enlarge_seeds (n:=17) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words157080 : List (List Nat) := [[19, 19, 59, 59], [29, 29, 41, 41], [53, 61, 97, 281]]
theorem level5811960 : Covers 5811960 gs 5811960 :=
  enlarge_seeds (n:=37) (ws:=words157080) level157080 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5811960 485 = true := check_of_cover (by decide) level5811960
#print axioms fallback
end Q5811960
namespace Q5969040
def allowed : List Nat := [13, 23, 31, 37, 41, 43, 47, 59, 71, 97, 109, 113, 151, 191, 229, 241, 257, 271, 397]
abbrev gs := gensFor 5969040 486 5969040
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5969040 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [23]]
theorem level16 : Covers 5969040 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[113]]
theorem level48 : Covers 5969040 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words48 : List (List Nat) := [[97]]
theorem level240 : Covers 5969040 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words240 : List (List Nat) := [[241]]
theorem level1680 : Covers 5969040 gs 1680 :=
  enlarge_seeds (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1680 : List (List Nat) := [[41, 41], [31, 271]]
theorem level18480 : Covers 5969040 gs 18480 :=
  enlarge_seeds (n:=11) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18480 : List (List Nat) := [[37, 43, 151]]
theorem level314160 : Covers 5969040 gs 314160 :=
  enlarge_seeds (n:=17) (ws:=words18480) level18480 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words314160 : List (List Nat) := [[37, 47, 71, 229], [43, 109, 113, 191], [31, 59, 257, 397]]
theorem level5969040 : Covers 5969040 gs 5969040 :=
  enlarge_seeds (n:=19) (ws:=words314160) level314160 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5969040 486 = true := check_of_cover (by decide) level5969040
#print axioms fallback
end Q5969040
namespace Q5965050
def allowed : List Nat := [11, 17, 29, 31, 37, 41, 43, 67, 73, 149, 151, 191, 211, 271, 293, 311]
abbrev gs := gensFor 5965050 486 5965050
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 5965050 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 5965050 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 5965050 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[31], [37]]
theorem level150 : Covers 5965050 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[151], [11, 41]]
theorem level1050 : Covers 5965050 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1050 : List (List Nat) := [[11, 191], [31, 271]]
theorem level13650 : Covers 5965050 gs 13650 :=
  enlarge_seeds (n:=13) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words13650 : List (List Nat) := [[11, 17, 73], [29, 29, 211]]
theorem level259350 : Covers 5965050 gs 259350 :=
  enlarge_seeds (n:=19) (ws:=words13650) level13650 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words259350 : List (List Nat) := [[37, 293, 311], [29, 43, 67, 149]]
theorem level5965050 : Covers 5965050 gs 5965050 :=
  enlarge_seeds (n:=23) (ws:=words259350) level259350 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 5965050 486 = true := check_of_cover (by decide) level5965050
#print axioms fallback
end Q5965050
namespace Q6036030
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 61, 73, 137, 181, 239, 271, 383]
abbrev gs := gensFor 6036030 487 6036030
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 6036030 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 6036030 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17], [23]]
theorem level18 : Covers 6036030 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 6036030 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 6036030 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[31, 61], [23, 137]]
theorem level6930 : Covers 6036030 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[29, 239]]
theorem level90090 : Covers 6036030 gs 90090 :=
  enlarge_seeds (n:=13) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90090 : List (List Nat) := [[29, 73, 383]]
theorem level6036030 : Covers 6036030 gs 6036030 :=
  enlarge_seeds (n:=67) (ws:=words90090) level90090 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 6036030 487 = true := check_of_cover (by decide) level6036030
#print axioms fallback
end Q6036030
namespace Q6056820
def allowed : List Nat := [13, 17, 31, 37, 47, 53, 83, 97, 167, 181, 431]
abbrev gs := gensFor 6056820 487 6056820
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 6056820 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[31]]
theorem level4 : Covers 6056820 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level36 : Covers 6056820 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 6056820 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180 : List (List Nat) := [[181], [17, 53]]
theorem level1260 : Covers 6056820 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1260 : List (List Nat) := [[13, 97]]
theorem level13860 : Covers 6056820 gs 13860 :=
  enlarge_seeds (n:=11) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words13860 : List (List Nat) := [[83, 167]]
theorem level263340 : Covers 6056820 gs 263340 :=
  enlarge_seeds (n:=19) (ws:=words13860) level13860 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words263340 : List (List Nat) := [[13, 47, 431]]
theorem level6056820 : Covers 6056820 gs 6056820 :=
  enlarge_seeds (n:=23) (ws:=words263340) level263340 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 6056820 487 = true := check_of_cover (by decide) level6056820
#print axioms fallback
end Q6056820
namespace Q6016920
def allowed : List Nat := [11, 17, 23, 41, 53, 59, 61, 67, 73, 163, 181, 193, 241, 307, 317, 463]
abbrev gs := gensFor 6016920 487 6016920
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 6016920 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [23]]
theorem level8 : Covers 6016920 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 6016920 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 6016920 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[11, 11], [241]]
theorem level840 : Covers 6016920 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words840 : List (List Nat) := [[41, 41], [53, 317]]
theorem level10920 : Covers 6016920 gs 10920 :=
  enlarge_seeds (n:=13) (ws:=words840) level840 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words10920 : List (List Nat) := [[67, 163]]
theorem level207480 : Covers 6016920 gs 207480 :=
  enlarge_seeds (n:=19) (ws:=words10920) level10920 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words207480 : List (List Nat) := [[23, 59, 61, 193], [181, 307, 463]]
theorem level6016920 : Covers 6016920 gs 6016920 :=
  enlarge_seeds (n:=29) (ws:=words207480) level207480 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 6016920 487 = true := check_of_cover (by decide) level6016920
#print axioms fallback
end Q6016920
namespace Q6126120
def allowed : List Nat := [19, 23, 29, 41, 43, 47, 59, 71, 73, 83, 149, 157, 211, 227, 271, 383, 389]
abbrev gs := gensFor 6126120 488 6126120
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 6126120 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19], [23]]
theorem level8 : Covers 6126120 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level72 : Covers 6126120 gs 72 :=
  enlarge_seeds (n:=9) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level360 : Covers 6126120 gs 360 :=
  enlarge_seeds (n:=5) (ws:=words72) level72 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words360 : List (List Nat) := [[19, 19], [23, 47]]
theorem level2520 : Covers 6126120 gs 2520 :=
  enlarge_seeds (n:=7) (ws:=words360) level360 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2520 : List (List Nat) := [[71, 71], [149, 389]]
theorem level27720 : Covers 6126120 gs 27720 :=
  enlarge_seeds (n:=11) (ws:=words2520) level2520 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words27720 : List (List Nat) := [[29, 29, 41, 41], [43, 157, 271]]
theorem level360360 : Covers 6126120 gs 360360 :=
  enlarge_seeds (n:=13) (ws:=words27720) level27720 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words360360 : List (List Nat) := [[19, 23, 211, 383], [59, 59, 83, 227]]
theorem level6126120 : Covers 6126120 gs 6126120 :=
  enlarge_seeds (n:=17) (ws:=words360360) level360360 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 6126120 488 = true := check_of_cover (by decide) level6126120
#print axioms fallback
end Q6126120
namespace Q6096090
def allowed : List Nat := [17, 19, 31, 37, 41, 61, 71, 79, 97, 103, 139, 157, 173, 233, 251, 347, 349, 479]
abbrev gs := gensFor 6096090 488 6096090
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 6096090 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 6096090 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 6096090 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level30 : Covers 6096090 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level1470 : Covers 6096090 gs 1470 :=
  enlarge_seeds (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1470 : List (List Nat) := [[17, 173], [41, 251]]
theorem level16170 : Covers 6096090 gs 16170 :=
  enlarge_seeds (n:=11) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16170 : List (List Nat) := [[103, 157], [139, 349], [233, 347]]
theorem level210210 : Covers 6096090 gs 210210 :=
  enlarge_seeds (n:=13) (ws:=words16170) level16170 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210210 : List (List Nat) := [[17, 17, 41, 479], [17, 71, 79, 97]]
theorem level6096090 : Covers 6096090 gs 6096090 :=
  enlarge_seeds (n:=29) (ws:=words210210) level210210 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 6096090 488 = true := check_of_cover (by decide) level6096090
#print axioms fallback
end Q6096090
namespace Q6156150
def allowed : List Nat := [17, 19, 23, 31, 37, 53, 109, 137, 151, 229, 233, 263, 271, 347]
abbrev gs := gensFor 6156150 488 6156150
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 6156150 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 6156150 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 6156150 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[19], [37]]
theorem level150 : Covers 6156150 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[151], [17, 53]]
theorem level1050 : Covers 6156150 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1050 : List (List Nat) := [[23, 137], [31, 271]]
theorem level11550 : Covers 6156150 gs 11550 :=
  enlarge_seeds (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words11550 : List (List Nat) := [[233, 347], [17, 31, 263]]
theorem level150150 : Covers 6156150 gs 150150 :=
  enlarge_seeds (n:=13) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150150 : List (List Nat) := [[17, 23, 109, 229]]
theorem level6156150 : Covers 6156150 gs 6156150 :=
  enlarge_seeds (n:=41) (ws:=words150150) level150150 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 6156150 488 = true := check_of_cover (by decide) level6156150
#print axioms fallback
end Q6156150
namespace Q6086850
def allowed : List Nat := [13, 19, 23, 29, 43, 47, 59, 67, 71, 79, 83, 107, 127, 137, 151, 173, 233, 281, 307, 347]
abbrev gs := gensFor 6086850 488 6086850
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 6086850 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 6086850 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[23]]
theorem level6 : Covers 6086850 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level150 : Covers 6086850 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[151], [19, 79]]
theorem level1050 : Covers 6086850 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1050 : List (List Nat) := [[23, 137], [71, 281]]
theorem level11550 : Covers 6086850 gs 11550 :=
  enlarge_seeds (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words11550 : List (List Nat) := [[233, 347], [29, 67, 107], [43, 59, 173]]
theorem level196350 : Covers 6086850 gs 196350 :=
  enlarge_seeds (n:=17) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words196350 : List (List Nat) := [[47, 83, 151], [13, 43, 127, 307]]
theorem level6086850 : Covers 6086850 gs 6086850 :=
  enlarge_seeds (n:=31) (ws:=words196350) level196350 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 6086850 488 = true := check_of_cover (by decide) level6086850
#print axioms fallback
end Q6086850
namespace Q6163080
def allowed : List Nat := [13, 17, 19, 31, 41, 73, 109, 149, 167, 241, 263, 271, 353, 461, 467]
abbrev gs := gensFor 6163080 488 6163080
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 6163080 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[13], [19]]
theorem level8 : Covers 6163080 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 6163080 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 6163080 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[241]]
theorem level840 : Covers 6163080 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words840 : List (List Nat) := [[41, 41], [31, 271]]
theorem level9240 : Covers 6163080 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words9240 : List (List Nat) := [[17, 31, 263], [13, 149, 353]]
theorem level212520 : Covers 6163080 gs 212520 :=
  enlarge_seeds (n:=23) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words212520 : List (List Nat) := [[461, 461], [109, 167, 467]]
theorem level6163080 : Covers 6163080 gs 6163080 :=
  enlarge_seeds (n:=29) (ws:=words212520) level212520 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 6163080 488 = true := check_of_cover (by decide) level6163080
#print axioms fallback
end Q6163080
namespace Q6172530
def allowed : List Nat := [11, 29, 31, 37, 41, 53, 59, 61, 79, 151, 251, 257, 293, 373, 401]
abbrev gs := gensFor 6172530 488 6172530
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 6172530 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 6172530 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 6172530 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[37]]
theorem level30 : Covers 6172530 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level1470 : Covers 6172530 gs 1470 :=
  enlarge_seeds (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1470 : List (List Nat) := [[11, 401], [41, 251]]
theorem level19110 : Covers 6172530 gs 19110 :=
  enlarge_seeds (n:=13) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words19110 : List (List Nat) := [[41, 59, 79], [29, 53, 373]]
theorem level324870 : Covers 6172530 gs 324870 :=
  enlarge_seeds (n:=17) (ws:=words19110) level19110 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words324870 : List (List Nat) := [[151, 257, 293]]
theorem level6172530 : Covers 6172530 gs 6172530 :=
  enlarge_seeds (n:=19) (ws:=words324870) level324870 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 6172530 488 = true := check_of_cover (by decide) level6172530
#print axioms fallback
end Q6172530
namespace Q6276270
def allowed : List Nat := [17, 31, 37, 59, 71, 79, 97, 131, 173, 211, 389]
abbrev gs := gensFor 6276270 489 6276270
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 6276270 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 6276270 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 6276270 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[37]]
theorem level30 : Covers 6276270 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 6276270 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[211]]
theorem level25410 : Covers 6276270 gs 25410 :=
  enlarge_seeds (n:=121) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words25410 : List (List Nat) := [[31, 59, 389], [37, 131, 173]]
theorem level330330 : Covers 6276270 gs 330330 :=
  enlarge_seeds (n:=13) (ws:=words25410) level25410 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words330330 : List (List Nat) := [[17, 71, 79, 97]]
theorem level6276270 : Covers 6276270 gs 6276270 :=
  enlarge_seeds (n:=19) (ws:=words330330) level330330 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 6276270 489 = true := check_of_cover (by decide) level6276270
#print axioms fallback
end Q6276270
namespace Q6216210
def allowed : List Nat := [17, 19, 29, 31, 41, 61, 67, 73, 107, 109, 163, 199, 271, 383]
abbrev gs := gensFor 6216210 489 6216210
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 6216210 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 6216210 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[17], [29]]
theorem level54 : Covers 6216210 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words54 : List (List Nat) := [[109], [163]]
theorem level270 : Covers 6216210 gs 270 :=
  enlarge_seeds (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words270 : List (List Nat) := [[271]]
theorem level1890 : Covers 6216210 gs 1890 :=
  enlarge_seeds (n:=7) (ws:=words270) level270 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1890 : List (List Nat) := [[31, 61], [19, 199]]
theorem level20790 : Covers 6216210 gs 20790 :=
  enlarge_seeds (n:=11) (ws:=words1890) level1890 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words20790 : List (List Nat) := [[29, 67, 107], [29, 29, 41, 41]]
theorem level270270 : Covers 6216210 gs 270270 :=
  enlarge_seeds (n:=13) (ws:=words20790) level20790 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words270270 : List (List Nat) := [[29, 73, 383]]
theorem level6216210 : Covers 6216210 gs 6216210 :=
  enlarge_seeds (n:=23) (ws:=words270270) level270270 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 6216210 489 = true := check_of_cover (by decide) level6216210
#print axioms fallback
end Q6216210
end FM06.Lower.C7
