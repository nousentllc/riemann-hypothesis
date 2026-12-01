import UnitLift
namespace FM06.C10Pilot
open FM06.Search Ankeny.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace Q17160990
def allowed : List Nat := [13, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 113, 127, 131, 137, 139, 149, 151, 157, 167, 173, 179, 181, 191, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 263, 269, 271, 281, 283, 293, 307, 313, 331, 337, 347, 349, 353, 367, 379, 383, 409, 419, 421, 431, 443, 449, 467, 499, 503, 509]
abbrev gs := gensFor 17160990 554 17160990
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 17160990 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 17160990 gs 2 :=
  enlarge (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [29]]
theorem level6 : Covers 17160990 gs 6 :=
  enlarge (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [37], [13], [79]]
theorem level30 : Covers 17160990 gs 30 :=
  enlarge (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [331], [31], [151], [61], [181]]
theorem level210 : Covers 17160990 gs 210 :=
  enlarge (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[], [211], [421], [59, 89], [29, 29], [53, 107], [13, 97], [31, 271], [41, 41], [31, 61]]
theorem level2310 : Covers 17160990 gs 2310 :=
  enlarge (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[], [419, 419], [37, 47, 89], [103, 157], [37, 101, 293], [83, 167], [67, 113, 191], [29, 67, 107], [59, 509], [139, 349], [13, 47, 431], [29, 239], [43, 53, 149], [37, 43, 151], [29, 43, 113], [233, 347]]
theorem level39270 : Covers 17160990 gs 39270 :=
  enlarge (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words39270 : List (List Nat) := [[], [53, 313, 419], [29, 43, 47, 199], [43, 61, 101, 197], [13, 73, 83, 173], [31, 59, 83, 283], [29, 29, 41, 41], [13, 43, 127, 307], [29, 67, 101, 367], [13, 41, 79, 263], [83, 199, 233], [31, 43, 79, 223], [47, 83, 151], [13, 13, 271, 409], [251, 379, 419], [29, 73, 157, 179], [173, 227], [131, 139, 179]]
theorem level746130 : Covers 17160990 gs 746130 :=
  enlarge (n:=19) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words746130 : List (List Nat) := [[], [13, 31, 79, 233, 431], [31, 71, 107, 151, 313], [29, 37, 271, 467], [31, 53, 157, 211, 281], [41, 233, 443, 509], [67, 149, 251, 307], [103, 229, 251, 383], [43, 43, 71, 449], [47, 137, 181, 379], [103, 199, 269, 467], [13, 29, 71, 223], [13, 41, 67, 101, 241], [149, 337, 409, 503], [43, 179, 199, 227], [43, 83, 139, 167, 223], [137, 173, 409, 499], [37, 67, 73, 83, 191], [43, 151, 271, 307], [37, 41, 41, 107, 149], [13, 13, 103, 367, 379], [13, 31, 157, 197, 353]]
theorem level17160990 : Covers 17160990 gs 17160990 :=
  enlarge (n:=23) (ws:=words746130) level746130 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 17160990 554 = true := check_of_cover (by decide) level17160990
#print axioms fallback
end Q17160990
namespace Q17687670
def allowed : List Nat := [17, 23, 29, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 113, 127, 131, 137, 139, 149, 151, 157, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 331, 347, 349, 359, 367, 373, 379, 383, 397, 401, 409, 419, 421, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 509, 521, 523, 541, 547]
abbrev gs := gensFor 17687670 556 17687670
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 17687670 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 17687670 gs 2 :=
  enlarge (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [17]]
theorem level6 : Covers 17687670 gs 6 :=
  enlarge (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [37], [43], [79]]
theorem level30 : Covers 17687670 gs 30 :=
  enlarge (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [331], [241], [151], [61], [181]]
theorem level210 : Covers 17687670 gs 210 :=
  enlarge (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[], [211], [421], [17, 173], [29, 29], [53, 107], [149, 179], [29, 449], [41, 41], [17, 383]]
theorem level2310 : Covers 17687670 gs 2310 :=
  enlarge (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[], [29, 239], [83, 167], [233, 347], [29, 67, 107], [37, 47, 89], [41, 47, 193], [139, 349], [419, 419], [461, 461], [173, 227], [103, 157]]
theorem level30030 : Covers 17687670 gs 30030 :=
  enlarge (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[], [29, 37, 41, 157], [43, 241, 397], [17, 41, 241, 283], [37, 43, 151], [179, 199, 521], [47, 47, 73, 73], [79, 137, 197], [23, 61, 83, 499], [17, 17, 41, 479], [59, 509], [107, 257, 439], [107, 127, 179], [23, 83, 409], [37, 47, 103, 113], [17, 313, 491], [17, 23, 127, 433], [17, 251, 373]]
theorem level570570 : Covers 17687670 gs 570570 :=
  enlarge (n:=19) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words570570 : List (List Nat) := [[], [29, 83, 83, 83, 97], [53, 61, 113, 139], [41, 89, 151, 379], [149, 281, 419, 521], [29, 37, 271, 467], [17, 59, 277, 421], [17, 53, 71, 233, 397], [179, 179, 227, 293], [97, 181, 199, 397], [131, 463, 467, 541], [113, 233, 359, 401], [23, 43, 59, 149, 269], [47, 241, 311, 523], [17, 53, 83, 101, 307], [83, 113, 193, 313], [79, 127, 241, 307], [23, 59, 61, 193], [59, 59, 73, 131, 137], [83, 131, 151, 547], [17, 37, 101, 107, 197], [23, 43, 113, 181, 283], [29, 43, 149, 167, 311], [37, 191, 421, 443], [17, 223, 263, 487], [17, 47, 67, 173, 419], [17, 97, 157, 227], [73, 277, 367, 463], [241, 277, 439, 457], [37, 53, 103, 107, 271]]
theorem level17687670 : Covers 17687670 gs 17687670 :=
  enlarge (n:=31) (ws:=words570570) level570570 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 17687670 556 = true := check_of_cover (by decide) level17687670
#print axioms fallback
end Q17687670
namespace Q18888870
def allowed : List Nat := [19, 23, 29, 31, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 257, 263, 269, 277, 281, 283, 307, 311, 331, 337, 347, 349, 359, 367, 379, 383, 389, 401, 409, 419, 421, 433, 439, 443, 449, 461, 467, 487, 491, 499, 503, 509, 523, 541, 547, 557]
abbrev gs := gensFor 18888870 561 18888870
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 18888870 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 18888870 gs 2 :=
  enlarge (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [23]]
theorem level6 : Covers 18888870 gs 6 :=
  enlarge (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [67], [43], [19]]
theorem level30 : Covers 18888870 gs 30 :=
  enlarge (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [331], [31], [151], [61], [181]]
theorem level210 : Covers 18888870 gs 210 :=
  enlarge (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[], [211], [421], [59, 89], [29, 29], [53, 107], [23, 557], [19, 199], [41, 41], [31, 61]]
theorem level2310 : Covers 18888870 gs 2310 :=
  enlarge (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[], [29, 239], [83, 167], [233, 347], [29, 67, 107], [23, 103, 509], [41, 47, 193], [139, 349], [419, 419], [461, 461], [173, 227], [103, 157]]
theorem level30030 : Covers 18888870 gs 30030 :=
  enlarge (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[], [19, 23, 199, 557], [107, 127, 179], [89, 227, 547], [23, 83, 409], [83, 113, 349], [23, 59, 61, 193], [79, 137, 197], [59, 509], [67, 73, 83, 137], [191, 263, 547], [23, 23, 157, 367], [29, 73, 383], [53, 61, 113, 139], [103, 151, 307], [31, 131, 281]]
theorem level510510 : Covers 18888870 gs 510510 :=
  enlarge (n:=17) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words510510 : List (List Nat) := [[], [23, 31, 233, 269, 281], [19, 67, 181, 233, 389], [113, 149, 179, 197], [31, 43, 79, 223], [43, 47, 79, 101, 109], [71, 71, 127, 137, 149], [61, 167, 229, 467], [43, 383, 401, 439], [23, 43, 79, 257, 433], [197, 283, 419, 499], [23, 29, 53, 491], [43, 53, 103, 223, 281], [19, 19, 179, 401, 499], [101, 107, 149, 227], [23, 29, 89, 193, 269], [41, 71, 101, 191], [101, 311, 331, 541], [19, 179, 197, 227, 359], [73, 127, 181, 331], [101, 167, 173, 461], [19, 97, 277], [23, 31, 59, 71, 73, 101], [61, 139, 257, 257], [19, 23, 61, 107, 109], [151, 157, 331, 523], [379, 379, 449, 449], [53, 137, 227, 503], [31, 61, 443, 557], [47, 149, 241, 487], [31, 41, 59, 109, 181], [23, 29, 47, 157, 557], [19, 31, 179, 191, 211], [47, 181, 283, 461], [19, 269, 349, 419], [79, 211, 277, 337]]
theorem level18888870 : Covers 18888870 gs 18888870 :=
  enlarge (n:=37) (ws:=words510510) level510510 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 18888870 561 = true := check_of_cover (by decide) level18888870
#print axioms fallback
end Q18888870
namespace Q19399380
def allowed : List Nat := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 73, 79, 83, 89, 101, 103, 107, 109, 127, 131, 137, 149, 151, 157, 163, 167, 173, 179, 181, 193, 199, 223, 227, 229, 233, 241, 271, 281, 283, 293, 307, 317, 331, 347, 367, 379, 389, 397, 401, 409, 419, 421, 439, 443, 461, 463, 467, 487, 491, 509, 521, 523, 541, 547, 557, 563]
abbrev gs := gensFor 19399380 563 19399380
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 19399380 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[], [23]]
theorem level4 : Covers 19399380 gs 4 :=
  enlarge (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[], [29]]
theorem level12 : Covers 19399380 gs 12 :=
  enlarge (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[], [37], [73], [109]]
theorem level60 : Covers 19399380 gs 60 :=
  enlarge (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[], [541], [241], [23, 107], [61], [181]]
theorem level420 : Covers 19399380 gs 420 :=
  enlarge (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[], [37, 193], [421], [53, 317], [29, 29], [23, 347], [73, 397], [31, 271], [41, 41], [137, 233]]
theorem level4620 : Covers 19399380 gs 4620 :=
  enlarge (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[], [79, 107, 317], [83, 167], [31, 59, 389], [29, 67, 107], [23, 103, 509], [23, 53, 379], [43, 59, 173], [419, 419], [461, 461], [53, 83, 439], [43, 101, 467]]
theorem level60060 : Covers 19399380 gs 60060 :=
  enlarge (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60060 : List (List Nat) := [[], [29, 79, 163, 317], [307, 401, 563], [89, 227, 547], [23, 83, 409], [29, 41, 199, 331], [29, 103, 563], [37, 73, 79, 199], [47, 47, 73, 73], [67, 73, 83, 137], [43, 67, 127, 163], [47, 73, 173, 367], [53, 53, 167, 227], [37, 43, 151], [179, 199, 521], [31, 131, 281]]
theorem level1021020 : Covers 19399380 gs 1021020 :=
  enlarge (n:=17) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1021020 : List (List Nat) := [[], [31, 61, 227, 293, 541], [29, 41, 61, 223, 283], [23, 103, 107, 107, 521], [23, 29, 53, 491], [47, 149, 241, 487], [101, 107, 149, 227], [23, 29, 47, 157, 557], [59, 101, 137, 173, 199], [31, 41, 59, 109, 181], [37, 37, 487, 487], [31, 43, 79, 223], [43, 193, 347, 557], [61, 167, 229, 467], [73, 127, 181, 331], [409, 463, 523], [53, 53, 467, 467], [31, 61, 443, 557]]
theorem level19399380 : Covers 19399380 gs 19399380 :=
  enlarge (n:=19) (ws:=words1021020) level1021020 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 19399380 563 = true := check_of_cover (by decide) level19399380
#print axioms fallback
end Q19399380
namespace Q20030010
def allowed : List Nat := [17, 19, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 241, 251, 257, 263, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 347, 349, 373, 383, 389, 397, 401, 419, 421, 431, 439, 449, 461, 467, 479, 487, 491, 509, 521, 523, 547, 557]
abbrev gs := gensFor 20030010 565 20030010
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 20030010 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 20030010 gs 2 :=
  enlarge (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [17]]
theorem level6 : Covers 20030010 gs 6 :=
  enlarge (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [37], [43], [19]]
theorem level30 : Covers 20030010 gs 30 :=
  enlarge (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [331], [31], [151], [61], [181]]
theorem level210 : Covers 20030010 gs 210 :=
  enlarge (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[], [211], [421], [17, 173], [43, 127], [53, 107], [149, 179], [19, 199], [41, 41], [31, 61]]
theorem level2310 : Covers 20030010 gs 2310 :=
  enlarge (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[], [17, 53, 241], [83, 167], [233, 347], [37, 131, 173], [37, 47, 89], [41, 47, 193], [139, 349], [419, 419], [461, 461], [173, 227], [103, 157]]
theorem level30030 : Covers 20030010 gs 30030 :=
  enlarge (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[], [73, 281, 467], [19, 97, 277], [43, 67, 97, 523], [107, 257, 439], [37, 43, 151], [17, 17, 41, 479], [79, 137, 197], [43, 241, 397], [17, 31, 61, 383], [17, 19, 223, 419], [37, 101, 109, 257], [19, 37, 67, 241], [17, 251, 373], [53, 53, 167, 227], [59, 509], [103, 151, 307], [17, 313, 491], [31, 131, 281], [107, 127, 179], [31, 31, 37, 163], [43, 43, 137, 317]]
theorem level690690 : Covers 20030010 gs 690690 :=
  enlarge (n:=23) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words690690 : List (List Nat) := [[], [17, 67, 67, 199, 233], [227, 233, 311, 401], [37, 41, 43, 167, 193], [43, 191, 283, 419], [17, 41, 167, 349, 401], [17, 31, 137, 229, 241], [17, 107, 283, 373], [17, 223, 263, 487], [17, 79, 193, 199, 431], [89, 227, 547], [19, 109, 173, 347], [31, 47, 313, 521], [17, 53, 71, 179, 349], [31, 43, 79, 223], [59, 89, 167, 293], [163, 251, 263, 349], [41, 41, 67, 83, 131], [59, 113, 449, 467], [19, 131, 181, 509], [73, 89, 193, 401], [67, 97, 389, 521], [97, 113, 523, 557], [17, 19, 37, 73, 181, 197], [131, 229, 307, 467], [79, 193, 271, 283], [47, 149, 241, 487], [71, 79, 199, 461]]
theorem level20030010 : Covers 20030010 gs 20030010 :=
  enlarge (n:=29) (ws:=words690690) level690690 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 20030010 565 = true := check_of_cover (by decide) level20030010
#print axioms fallback
end Q20030010
namespace Q20281170
def allowed : List Nat := [11, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 89, 97, 103, 107, 109, 113, 127, 131, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 199, 211, 227, 229, 233, 239, 241, 257, 263, 269, 271, 277, 283, 293, 311, 313, 347, 349, 359, 379, 383, 389, 397, 409, 421, 439, 449, 457, 463, 467, 479, 487, 491, 499, 509, 521, 523, 541, 547, 557, 563]
abbrev gs := gensFor 20281170 566 20281170
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 20281170 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 20281170 gs 2 :=
  enlarge (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [11]]
theorem level6 : Covers 20281170 gs 6 :=
  enlarge (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [37], [43], [79]]
theorem level30 : Covers 20281170 gs 30 :=
  enlarge (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [11, 11], [31], [151], [61], [181]]
theorem level210 : Covers 20281170 gs 210 :=
  enlarge (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[], [29, 239], [211], [41, 41], [421], [31, 61], [11, 29, 79], [11, 191], [29, 29], [71, 71], [61, 241], [59, 89]]
theorem level2730 : Covers 20281170 gs 2730 :=
  enlarge (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2730 : List (List Nat) := [[], [181, 181], [11, 11, 29, 389], [43, 127], [29, 29, 211], [11, 41, 67, 73], [67, 163], [29, 41, 349], [59, 509], [41, 71, 181], [157, 313], [11, 241, 311], [131, 521], [11, 67, 263], [199, 439], [47, 59, 127]]
theorem level46410 : Covers 20281170 gs 46410 :=
  enlarge (n:=17) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words46410 : List (List Nat) := [[], [11, 11, 107, 233], [29, 59, 227, 263], [11, 67, 131, 523], [167, 541, 563], [37, 131, 383], [31, 61, 61, 241], [151, 167, 173], [71, 271, 521], [157, 379, 397], [11, 59, 269, 491], [61, 109, 349], [11, 149, 151, 499], [11, 29, 73, 283], [151, 257, 293], [11, 61, 127, 293], [181, 277, 523], [37, 53, 71]]
theorem level881790 : Covers 20281170 gs 881790 :=
  enlarge (n:=19) (ws:=words46410) level46410 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words881790 : List (List Nat) := [[], [11, 41, 61, 239, 449], [11, 11, 11, 11, 179, 179], [29, 37, 271, 467], [103, 167, 347, 463], [89, 157, 229, 563], [29, 31, 31, 73, 293], [151, 151, 229, 229], [127, 487, 499], [47, 157, 239], [29, 163, 347, 379], [131, 229, 277, 557], [11, 41, 257, 397, 479], [11, 11, 11, 43, 263, 499], [97, 349, 547], [37, 37, 227, 227], [53, 73, 113, 181, 193], [199, 271, 277, 457], [29, 47, 173, 359], [11, 67, 73, 179, 229], [11, 11, 257, 409, 557], [11, 67, 149, 157, 241]]
theorem level20281170 : Covers 20281170 gs 20281170 :=
  enlarge (n:=23) (ws:=words881790) level881790 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 20281170 566 = true := check_of_cover (by decide) level20281170
#print axioms fallback
end Q20281170
namespace Q20930910
def allowed : List Nat := [19, 23, 29, 31, 37, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 257, 263, 269, 271, 277, 281, 283, 307, 317, 331, 337, 347, 349, 367, 379, 383, 389, 397, 401, 409, 419, 421, 433, 443, 449, 457, 461, 463, 467, 487, 491, 503, 509, 523, 547, 557, 563]
abbrev gs := gensFor 20930910 568 20930910
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 20930910 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 20930910 gs 2 :=
  enlarge (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [23]]
theorem level6 : Covers 20930910 gs 6 :=
  enlarge (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [37], [43], [19]]
theorem level30 : Covers 20930910 gs 30 :=
  enlarge (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [331], [31], [151], [61], [181]]
theorem level210 : Covers 20930910 gs 210 :=
  enlarge (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[], [211], [421], [59, 89], [29, 29], [53, 107], [23, 557], [19, 199], [79, 109], [31, 61]]
theorem level2310 : Covers 20930910 gs 2310 :=
  enlarge (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[], [29, 239], [83, 167], [233, 347], [29, 67, 107], [37, 47, 89], [23, 53, 379], [139, 349], [419, 419], [461, 461], [173, 227], [103, 157]]
theorem level30030 : Covers 20930910 gs 30030 :=
  enlarge (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[], [19, 23, 199, 557], [107, 127, 179], [89, 227, 547], [23, 83, 409], [83, 113, 349], [29, 103, 563], [79, 137, 197], [59, 509], [67, 73, 83, 137], [191, 263, 547], [23, 23, 157, 367], [29, 73, 383], [37, 43, 151], [103, 151, 307], [31, 131, 281]]
theorem level510510 : Covers 20930910 gs 510510 :=
  enlarge (n:=17) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words510510 : List (List Nat) := [[], [19, 19, 29, 43, 157, 269], [43, 193, 347, 557], [23, 31, 233, 269, 281], [53, 53, 467, 467], [103, 317, 457, 503], [19, 19, 31, 37, 59, 137], [29, 101, 139, 283, 367], [73, 127, 181, 331], [19, 23, 61, 107, 109], [23, 59, 97, 97, 97], [29, 37, 271, 467], [53, 379, 389, 487], [31, 43, 79, 223], [29, 61, 83, 277, 379], [61, 139, 257, 257], [151, 157, 331, 523], [23, 43, 79, 257, 433], [19, 269, 349, 419], [19, 97, 277], [79, 211, 277, 337], [19, 107, 131, 191, 557], [43, 47, 79, 101, 109], [31, 61, 443, 557], [37, 79, 233, 449], [37, 43, 71, 113, 277], [23, 29, 89, 193, 269], [19, 59, 71, 71, 491], [43, 307, 389, 509], [67, 79, 97, 101, 191], [37, 37, 487, 487], [23, 29, 53, 491], [31, 157, 163, 179, 389], [101, 107, 149, 227], [19, 61, 139, 283, 487], [19, 31, 113, 193, 401], [19, 23, 83, 223, 397], [409, 463, 523], [61, 167, 229, 467], [113, 149, 179, 197]]
theorem level20930910 : Covers 20930910 gs 20930910 :=
  enlarge (n:=41) (ws:=words510510) level510510 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 20930910 568 = true := check_of_cover (by decide) level20930910
#print axioms fallback
end Q20930910
namespace Q21111090
def allowed : List Nat := [17, 23, 29, 31, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 167, 173, 179, 181, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 269, 271, 277, 281, 293, 307, 311, 313, 317, 331, 337, 347, 349, 373, 379, 383, 397, 401, 409, 419, 421, 431, 433, 439, 449, 457, 461, 467, 479, 491, 499, 503, 509, 521, 523, 547, 557, 563]
abbrev gs := gensFor 21111090 568 21111090
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 21111090 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 21111090 gs 2 :=
  enlarge (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [17]]
theorem level6 : Covers 21111090 gs 6 :=
  enlarge (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [67], [43], [79]]
theorem level30 : Covers 21111090 gs 30 :=
  enlarge (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [331], [31], [151], [61], [181]]
theorem level210 : Covers 21111090 gs 210 :=
  enlarge (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[], [211], [421], [17, 173], [29, 29], [53, 107], [23, 557], [31, 271], [41, 41], [31, 61]]
theorem level2310 : Covers 21111090 gs 2310 :=
  enlarge (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[], [29, 239], [83, 167], [233, 347], [29, 67, 107], [23, 103, 509], [41, 47, 193], [139, 349], [419, 419], [461, 461], [173, 227], [103, 157]]
theorem level30030 : Covers 21111090 gs 30030 :=
  enlarge (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[], [17, 23, 109, 229], [43, 241, 397], [17, 31, 107, 499], [29, 73, 383], [179, 199, 521], [47, 47, 73, 73], [79, 137, 197], [23, 61, 83, 499], [29, 103, 563], [59, 509], [107, 257, 439], [107, 127, 179], [23, 83, 409], [23, 47, 101, 431], [17, 313, 491], [17, 23, 127, 433], [17, 251, 373]]
theorem level570570 : Covers 21111090 gs 570570 :=
  enlarge (n:=19) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words570570 : List (List Nat) := [[], [17, 23, 103, 331, 457], [17, 31, 41, 41, 101, 223], [97, 181, 199, 397], [47, 241, 311, 523], [83, 113, 193, 313], [53, 61, 113, 139], [31, 83, 97, 197, 313], [17, 59, 277, 421], [29, 43, 149, 167, 311], [29, 79, 109, 277, 317], [17, 31, 109, 139, 503], [17, 47, 67, 173, 419], [73, 251, 401, 547], [179, 179, 227, 293], [67, 67, 397, 397], [107, 137, 449, 491], [61, 197, 467, 499], [107, 269, 307, 421], [17, 97, 157, 227], [113, 137, 349, 439], [29, 31, 101, 109, 211], [239, 251, 277, 397], [31, 131, 281], [17, 23, 43, 43, 89, 431], [29, 83, 83, 83, 97], [23, 59, 61, 193], [149, 337, 409, 503], [41, 89, 151, 379], [31, 113, 151, 271, 317], [59, 59, 73, 131, 137], [47, 59, 71, 83, 139], [79, 127, 241, 307], [29, 31, 151, 269], [17, 53, 71, 233, 397], [113, 229, 337, 479]]
theorem level21111090 : Covers 21111090 gs 21111090 :=
  enlarge (n:=37) (ws:=words570570) level570570 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 21111090 568 = true := check_of_cover (by decide) level21111090
#print axioms fallback
end Q21111090
namespace Q21411390
def allowed : List Nat := [17, 19, 29, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 347, 349, 353, 367, 373, 383, 389, 397, 401, 419, 421, 433, 439, 449, 461, 467, 479, 487, 491, 499, 509, 523, 547, 557, 563, 569]
abbrev gs := gensFor 21411390 569 21411390
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 21411390 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 21411390 gs 2 :=
  enlarge (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [17]]
theorem level6 : Covers 21411390 gs 6 :=
  enlarge (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [37], [43], [19]]
theorem level30 : Covers 21411390 gs 30 :=
  enlarge (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [331], [241], [151], [61], [181]]
theorem level210 : Covers 21411390 gs 210 :=
  enlarge (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[], [211], [421], [17, 173], [29, 29], [53, 107], [149, 179], [19, 199], [41, 41], [17, 383]]
theorem level2310 : Covers 21411390 gs 2310 :=
  enlarge (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[], [29, 239], [83, 167], [233, 347], [29, 67, 107], [37, 47, 89], [41, 47, 193], [139, 349], [419, 419], [461, 461], [173, 227], [103, 157]]
theorem level30030 : Covers 21411390 gs 30030 :=
  enlarge (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[], [73, 281, 467], [19, 97, 277], [173, 313, 569], [107, 257, 439], [37, 43, 151], [17, 17, 41, 479], [79, 137, 197], [43, 241, 397], [17, 41, 241, 283], [17, 19, 223, 419], [37, 101, 109, 257], [29, 103, 563], [17, 251, 373], [29, 73, 383], [59, 509], [103, 151, 307], [17, 313, 491], [17, 19, 163, 389], [107, 127, 179], [17, 71, 79, 97], [43, 43, 137, 317]]
theorem level690690 : Covers 21411390 gs 690690 :=
  enlarge (n:=23) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words690690 : List (List Nat) := [[], [101, 191, 269, 569], [19, 109, 173, 347], [19, 131, 181, 509], [79, 193, 271, 283], [89, 227, 547], [17, 17, 29, 307, 353], [29, 37, 41, 157], [17, 73, 89, 227, 557], [97, 113, 523, 557], [71, 79, 199, 461], [41, 79, 199, 227, 523], [107, 139, 179, 433], [19, 53, 179, 281, 467], [17, 53, 71, 179, 349], [17, 73, 149, 307, 397], [29, 41, 79, 131, 401], [29, 43, 53, 139, 439], [17, 67, 67, 199, 233], [151, 151, 499, 499], [227, 233, 311, 401], [41, 41, 103, 367], [131, 229, 307, 467], [17, 89, 97, 181, 211], [17, 223, 263, 487], [17, 17, 193, 251, 293], [73, 89, 193, 401], [47, 149, 241, 487], [59, 113, 449, 467], [41, 41, 67, 83, 131]]
theorem level21411390 : Covers 21411390 gs 21411390 :=
  enlarge (n:=31) (ws:=words690690) level690690 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 21411390 569 = true := check_of_cover (by decide) level21411390
#print axioms fallback
end Q21411390
namespace Q21637770
def allowed : List Nat := [13, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 241, 251, 257, 263, 271, 277, 281, 307, 313, 331, 337, 347, 349, 353, 367, 373, 379, 383, 397, 409, 419, 421, 431, 449, 457, 461, 463, 479, 487, 491, 509, 521, 523, 563, 569]
abbrev gs := gensFor 21637770 570 21637770
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 21637770 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 21637770 gs 2 :=
  enlarge (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [23]]
theorem level6 : Covers 21637770 gs 6 :=
  enlarge (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [37], [13], [79]]
theorem level30 : Covers 21637770 gs 30 :=
  enlarge (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [331], [31], [151], [61], [181]]
theorem level210 : Covers 21637770 gs 210 :=
  enlarge (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[], [211], [421], [59, 89], [23, 137], [53, 107], [13, 97], [31, 271], [41, 41], [31, 61]]
theorem level2310 : Covers 21637770 gs 2310 :=
  enlarge (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[], [419, 419], [37, 47, 89], [103, 157], [23, 83, 409], [83, 167], [67, 113, 191], [13, 109, 313], [59, 509], [139, 349], [13, 47, 431], [43, 59, 173], [13, 23, 479], [37, 43, 151], [23, 277, 281], [233, 347]]
theorem level39270 : Covers 21637770 gs 39270 :=
  enlarge (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words39270 : List (List Nat) := [[], [53, 313, 419], [113, 193, 569], [23, 31, 127, 461], [13, 73, 83, 173], [23, 67, 89, 199], [97, 181, 463], [13, 43, 127, 307], [41, 67, 211, 383], [13, 41, 79, 263], [83, 199, 233], [31, 43, 79, 223], [47, 83, 151], [13, 13, 271, 409], [23, 31, 37, 521], [409, 463, 523], [173, 227], [131, 139, 179]]
theorem level746130 : Covers 21637770 gs 746130 :=
  enlarge (n:=19) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words746130 : List (List Nat) := [[], [43, 43, 71, 449], [13, 53, 101, 163, 163], [13, 41, 67, 101, 241], [13, 13, 103, 367, 379], [23, 211, 257, 271], [13, 31, 157, 197, 353], [43, 179, 199, 227], [103, 229, 251, 383], [37, 463, 463, 487], [97, 173, 257, 523], [43, 151, 271, 307], [59, 137, 151, 181, 337], [47, 137, 181, 379], [31, 31, 61, 149, 419], [173, 331, 397, 491], [13, 97, 373, 487], [13, 13, 61, 113, 563], [23, 31, 31, 31, 59, 463], [13, 31, 79, 233, 431], [31, 41, 97, 113, 271], [37, 71, 71, 79, 457], [23, 163, 167, 167, 191], [59, 61, 89, 107, 383], [61, 79, 101, 149, 331], [97, 181, 199, 397], [37, 41, 41, 107, 149], [67, 149, 251, 307]]
theorem level21637770 : Covers 21637770 gs 21637770 :=
  enlarge (n:=29) (ws:=words746130) level746130 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 21637770 570 = true := check_of_cover (by decide) level21637770
#print axioms fallback
end Q21637770
namespace Q21951930
def allowed : List Nat := [19, 23, 29, 31, 37, 41, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 271, 277, 281, 283, 293, 307, 311, 331, 337, 347, 349, 353, 367, 379, 383, 389, 409, 419, 421, 439, 443, 449, 461, 463, 467, 487, 491, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571]
abbrev gs := gensFor 21951930 571 21951930
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 21951930 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 21951930 gs 2 :=
  enlarge (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [23]]
theorem level6 : Covers 21951930 gs 6 :=
  enlarge (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [37], [73], [19]]
theorem level30 : Covers 21951930 gs 30 :=
  enlarge (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [331], [31], [151], [61], [181]]
theorem level210 : Covers 21951930 gs 210 :=
  enlarge (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[], [211], [421], [59, 89], [29, 29], [53, 107], [23, 557], [19, 199], [41, 41], [31, 61]]
theorem level2310 : Covers 21951930 gs 2310 :=
  enlarge (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[], [29, 239], [83, 167], [233, 347], [29, 67, 107], [37, 47, 89], [41, 47, 193], [139, 349], [419, 419], [461, 461], [173, 227], [103, 157]]
theorem level30030 : Covers 21951930 gs 30030 :=
  enlarge (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[], [89, 271, 569], [107, 127, 179], [89, 227, 547], [23, 83, 409], [83, 113, 349], [29, 103, 563], [79, 137, 197], [59, 509], [67, 73, 83, 137], [191, 263, 547], [23, 23, 157, 367], [29, 73, 383], [53, 61, 113, 139], [103, 151, 307], [31, 131, 281]]
theorem level510510 : Covers 21951930 gs 510510 :=
  enlarge (n:=17) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words510510 : List (List Nat) := [[], [37, 79, 233, 449], [23, 47, 101, 241, 251], [23, 29, 53, 491], [23, 103, 107, 107, 521], [101, 107, 149, 227], [149, 337, 409, 503], [409, 463, 523], [47, 149, 241, 487], [37, 37, 109, 229, 439], [73, 127, 181, 331], [101, 311, 331, 541], [19, 23, 61, 107, 109], [37, 131, 163, 211, 251], [19, 97, 277], [151, 157, 331, 523], [79, 211, 277, 337], [19, 19, 223, 241, 277], [19, 83, 131, 263, 311], [31, 31, 97, 157, 379], [31, 59, 97, 179, 223], [29, 47, 107, 257, 463], [19, 19, 31, 37, 59, 137], [31, 41, 59, 109, 181], [107, 167, 439, 541], [31, 61, 443, 557], [29, 37, 271, 467], [23, 37, 37, 47, 113, 353], [113, 149, 179, 197], [73, 83, 283, 563], [53, 53, 467, 467], [41, 41, 61, 197, 353], [53, 137, 227, 503], [19, 251, 449, 571], [61, 167, 229, 467], [41, 71, 101, 191], [127, 293, 409, 569], [23, 59, 97, 97, 97], [53, 379, 389, 487], [101, 167, 173, 461], [19, 31, 41, 41, 47, 227], [163, 307, 491, 521]]
theorem level21951930 : Covers 21951930 gs 21951930 :=
  enlarge (n:=43) (ws:=words510510) level510510 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 21951930 571 = true := check_of_cover (by decide) level21951930
#print axioms fallback
end Q21951930
namespace Q23130030
def allowed : List Nat := [13, 23, 29, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 113, 127, 131, 137, 139, 151, 157, 163, 167, 173, 179, 181, 191, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 307, 311, 313, 331, 347, 349, 353, 359, 367, 373, 379, 397, 409, 419, 421, 431, 433, 443, 449, 467, 479, 487, 491, 509, 523, 541, 557, 563]
abbrev gs := gensFor 23130030 574 23130030
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 23130030 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 23130030 gs 2 :=
  enlarge (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [23]]
theorem level6 : Covers 23130030 gs 6 :=
  enlarge (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [37], [13], [79]]
theorem level30 : Covers 23130030 gs 30 :=
  enlarge (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [331], [241], [151], [61], [181]]
theorem level210 : Covers 23130030 gs 210 :=
  enlarge (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[], [211], [421], [59, 89], [29, 29], [53, 107], [13, 97], [29, 449], [41, 41], [67, 373]]
theorem level2310 : Covers 23130030 gs 2310 :=
  enlarge (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[], [419, 419], [37, 47, 89], [103, 157], [23, 83, 409], [83, 167], [67, 113, 191], [29, 67, 107], [59, 509], [139, 349], [13, 47, 431], [29, 239], [13, 23, 479], [37, 43, 151], [29, 43, 113], [233, 347]]
theorem level39270 : Covers 23130030 gs 39270 :=
  enlarge (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words39270 : List (List Nat) := [[], [53, 313, 419], [29, 43, 47, 199], [43, 61, 101, 197], [13, 73, 83, 173], [23, 67, 89, 199], [29, 29, 41, 41], [13, 43, 127, 307], [29, 67, 101, 367], [13, 41, 79, 263], [83, 199, 233], [13, 67, 311, 431], [47, 83, 151], [13, 13, 271, 409], [251, 379, 419], [29, 73, 157, 179], [173, 227], [131, 139, 179]]
theorem level746130 : Covers 23130030 gs 746130 :=
  enlarge (n:=19) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words746130 : List (List Nat) := [[], [41, 43, 43, 163, 563], [43, 43, 71, 449], [103, 199, 269, 467], [47, 137, 181, 379], [29, 37, 271, 467], [13, 13, 47, 47, 101, 101], [13, 13, 71, 71, 197, 197], [41, 61, 113, 353, 419], [97, 181, 199, 397], [197, 233, 271, 271], [97, 173, 257, 523], [41, 47, 53, 167, 433], [13, 59, 113, 307, 313], [23, 67, 181, 239, 349], [23, 211, 257, 271], [13, 167, 179, 181, 229], [89, 223, 233, 541], [13, 53, 101, 163, 163], [61, 61, 61, 239, 419], [23, 23, 23, 37, 179], [13, 29, 71, 223], [43, 179, 199, 227], [37, 379, 491, 557], [13, 41, 67, 101, 241], [43, 151, 271, 307], [41, 233, 443, 509], [13, 97, 373, 487], [13, 13, 103, 367, 379], [13, 101, 173, 311, 359]]
theorem level23130030 : Covers 23130030 gs 23130030 :=
  enlarge (n:=31) (ws:=words746130) level746130 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 23130030 574 = true := check_of_cover (by decide) level23130030
#print axioms fallback
end Q23130030
namespace Q23393370
def allowed : List Nat := [17, 23, 29, 31, 37, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 263, 269, 271, 277, 281, 293, 307, 313, 331, 337, 347, 349, 353, 367, 373, 379, 383, 389, 397, 409, 419, 421, 433, 439, 443, 449, 457, 461, 463, 467, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571]
abbrev gs := gensFor 23393370 575 23393370
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 23393370 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 23393370 gs 2 :=
  enlarge (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [17]]
theorem level6 : Covers 23393370 gs 6 :=
  enlarge (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [37], [43], [79]]
theorem level30 : Covers 23393370 gs 30 :=
  enlarge (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [331], [31], [151], [61], [181]]
theorem level210 : Covers 23393370 gs 210 :=
  enlarge (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[], [211], [421], [17, 173], [29, 29], [53, 107], [23, 557], [31, 271], [79, 109], [31, 61]]
theorem level2310 : Covers 23393370 gs 2310 :=
  enlarge (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[], [29, 239], [83, 167], [233, 347], [29, 67, 107], [37, 47, 89], [23, 53, 379], [139, 349], [419, 419], [461, 461], [173, 227], [103, 157]]
theorem level30030 : Covers 23393370 gs 30030 :=
  enlarge (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[], [17, 23, 109, 229], [43, 241, 397], [17, 31, 107, 499], [37, 43, 151], [179, 199, 521], [47, 47, 73, 73], [79, 137, 197], [23, 61, 83, 499], [29, 103, 563], [59, 509], [31, 31, 37, 163], [107, 127, 179], [23, 83, 409], [37, 47, 103, 113], [17, 313, 491], [17, 23, 127, 433], [17, 251, 373]]
theorem level570570 : Covers 23393370 gs 570570 :=
  enlarge (n:=19) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words570570 : List (List Nat) := [[], [23, 37, 37, 233, 571], [107, 137, 449, 491], [83, 113, 193, 313], [97, 181, 199, 397], [37, 53, 103, 107, 271], [29, 43, 139, 389, 523], [17, 97, 157, 227], [29, 83, 101, 131, 223], [17, 29, 109, 331, 523], [37, 139, 163, 439], [29, 37, 271, 467], [73, 277, 367, 463], [59, 59, 73, 131, 137], [107, 269, 307, 421], [179, 179, 227, 293], [53, 61, 113, 139], [67, 67, 397, 397], [173, 313, 569], [83, 131, 151, 547], [17, 107, 173, 179, 337], [67, 113, 173, 191, 227], [59, 71, 79, 103, 277], [23, 59, 61, 193], [17, 223, 263, 487], [227, 271, 313, 521], [17, 23, 29, 71, 101, 149], [23, 43, 59, 149, 269], [31, 131, 281], [17, 53, 83, 101, 307], [67, 107, 113, 241, 313], [23, 229, 503, 541], [37, 191, 421, 443], [17, 23, 103, 331, 457], [31, 47, 71, 181, 223], [29, 31, 151, 269], [71, 353, 503, 569], [73, 227, 383, 397], [43, 83, 131, 149, 191], [17, 137, 389, 461]]
theorem level23393370 : Covers 23393370 gs 23393370 :=
  enlarge (n:=41) (ws:=words570570) level570570 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 23393370 575 = true := check_of_cover (by decide) level23393370
#print axioms fallback
end Q23393370
namespace Q23483460
def allowed : List Nat := [19, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 199, 211, 223, 227, 233, 241, 257, 271, 281, 283, 317, 331, 367, 373, 379, 389, 397, 401, 409, 419, 421, 443, 457, 461, 463, 467, 487, 503, 521, 523, 541, 547, 557, 563, 571]
abbrev gs := gensFor 23483460 576 23483460
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 23483460 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[], [19]]
theorem level4 : Covers 23483460 gs 4 :=
  enlarge (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[], [29]]
theorem level12 : Covers 23483460 gs 12 :=
  enlarge (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[], [37], [73], [109]]
theorem level60 : Covers 23483460 gs 60 :=
  enlarge (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[], [541], [241], [19, 19], [61], [181]]
theorem level420 : Covers 23483460 gs 420 :=
  enlarge (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[], [37, 193], [421], [53, 317], [29, 29], [47, 563], [73, 397], [19, 199], [41, 41], [137, 233]]
theorem level4620 : Covers 23483460 gs 4620 :=
  enlarge (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[], [19, 193, 223], [83, 167], [31, 59, 389], [29, 67, 107], [67, 113, 191], [19, 73, 463], [19, 127, 157], [419, 419], [461, 461], [19, 103, 373], [43, 101, 467]]
theorem level60060 : Covers 23483460 gs 60060 :=
  enlarge (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60060 : List (List Nat) := [[], [29, 79, 163, 317], [19, 61, 127, 457], [89, 227, 547], [29, 37, 41, 157], [29, 41, 199, 331], [29, 103, 563], [37, 73, 79, 199], [47, 47, 73, 73], [67, 73, 83, 137], [43, 67, 127, 163], [47, 73, 173, 367], [257, 503, 571], [37, 43, 151], [179, 199, 521], [31, 131, 281]]
theorem level1021020 : Covers 23483460 gs 1021020 :=
  enlarge (n:=17) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1021020 : List (List Nat) := [[], [47, 181, 283, 461], [19, 19, 31, 37, 59, 137], [29, 37, 271, 467], [53, 379, 389, 487], [53, 137, 227, 503], [101, 107, 149, 227], [37, 37, 487, 487], [53, 53, 467, 467], [19, 31, 113, 193, 401], [103, 317, 457, 503], [31, 61, 443, 557], [127, 149, 389, 463], [41, 71, 101, 191], [73, 127, 181, 331], [29, 41, 61, 223, 283], [43, 47, 47, 47, 71, 139], [73, 83, 163, 173, 241], [29, 131, 149, 179, 409], [61, 97, 109, 127, 211], [409, 463, 523], [47, 47, 53, 149, 457]]
theorem level23483460 : Covers 23483460 gs 23483460 :=
  enlarge (n:=23) (ws:=words1021020) level1021020 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 23483460 576 = true := check_of_cover (by decide) level23483460
#print axioms fallback
end Q23483460
namespace Q23993970
def allowed : List Nat := [19, 23, 29, 31, 37, 41, 43, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 317, 331, 337, 347, 349, 367, 379, 383, 389, 397, 401, 409, 419, 421, 439, 443, 449, 461, 463, 467, 479, 487, 491, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571]
abbrev gs := gensFor 23993970 577 23993970
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 23993970 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 23993970 gs 2 :=
  enlarge (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [23]]
theorem level6 : Covers 23993970 gs 6 :=
  enlarge (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [37], [43], [19]]
theorem level30 : Covers 23993970 gs 30 :=
  enlarge (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [331], [31], [151], [61], [181]]
theorem level210 : Covers 23993970 gs 210 :=
  enlarge (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[], [211], [421], [59, 89], [29, 29], [53, 107], [23, 557], [19, 199], [41, 41], [31, 61]]
theorem level2310 : Covers 23993970 gs 2310 :=
  enlarge (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[], [29, 239], [83, 167], [233, 347], [29, 67, 107], [23, 103, 509], [23, 53, 379], [139, 349], [419, 419], [461, 461], [173, 227], [103, 157]]
theorem level30030 : Covers 23993970 gs 30030 :=
  enlarge (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[], [89, 271, 569], [107, 127, 179], [89, 227, 547], [23, 83, 409], [83, 113, 349], [29, 103, 563], [79, 137, 197], [59, 509], [67, 73, 83, 137], [191, 263, 547], [23, 23, 157, 367], [29, 73, 383], [37, 43, 151], [103, 151, 307], [31, 131, 281]]
theorem level510510 : Covers 23993970 gs 510510 :=
  enlarge (n:=17) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words510510 : List (List Nat) := [[], [37, 79, 233, 449], [67, 257, 317, 367], [101, 107, 149, 227], [31, 43, 79, 223], [23, 29, 53, 491], [23, 29, 233, 401, 421], [307, 307, 307, 307], [19, 23, 61, 107, 109], [59, 73, 79, 151, 557], [31, 61, 443, 557], [131, 131, 571, 571], [43, 307, 389, 509], [19, 31, 113, 193, 401], [101, 311, 331, 541], [31, 31, 97, 157, 379], [37, 37, 41, 179, 241], [29, 37, 271, 467], [61, 167, 229, 467], [73, 127, 181, 331], [43, 61, 61, 89, 293], [19, 59, 71, 71, 491], [19, 41, 151, 269, 271], [409, 463, 523], [107, 167, 439, 541], [23, 59, 97, 97, 97], [37, 43, 71, 113, 277], [73, 79, 107, 199, 281], [79, 211, 277, 337], [53, 379, 389, 487], [41, 71, 101, 191], [19, 31, 179, 191, 211], [43, 383, 401, 439], [131, 257, 521, 563], [23, 29, 31, 43, 61, 151], [101, 167, 173, 461], [97, 181, 199, 397], [53, 137, 227, 503], [61, 97, 109, 127, 211], [127, 149, 389, 463], [53, 443, 547, 547], [37, 37, 487, 487], [41, 43, 109, 479, 487], [19, 97, 277], [29, 41, 61, 223, 283], [163, 307, 491, 521]]
theorem level23993970 : Covers 23993970 gs 23993970 :=
  enlarge (n:=47) (ws:=words510510) level510510 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 23993970 577 = true := check_of_cover (by decide) level23993970
#print axioms fallback
end Q23993970
namespace Q24534510
def allowed : List Nat := [17, 23, 29, 31, 37, 41, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 251, 257, 263, 269, 271, 277, 281, 293, 307, 313, 317, 331, 337, 347, 349, 373, 379, 383, 389, 397, 401, 409, 419, 421, 433, 439, 443, 449, 457, 461, 463, 467, 487, 491, 499, 503, 509, 541, 547, 557, 563, 569, 571, 577]
abbrev gs := gensFor 24534510 578 24534510
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 24534510 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 24534510 gs 2 :=
  enlarge (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [17]]
theorem level6 : Covers 24534510 gs 6 :=
  enlarge (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [37], [73], [79]]
theorem level30 : Covers 24534510 gs 30 :=
  enlarge (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [331], [31], [151], [61], [181]]
theorem level210 : Covers 24534510 gs 210 :=
  enlarge (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[], [211], [421], [17, 173], [29, 29], [53, 107], [23, 557], [31, 271], [41, 41], [31, 61]]
theorem level2310 : Covers 24534510 gs 2310 :=
  enlarge (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[], [29, 239], [83, 167], [233, 347], [29, 67, 107], [37, 47, 89], [41, 47, 193], [139, 349], [419, 419], [461, 461], [173, 227], [103, 157]]
theorem level30030 : Covers 24534510 gs 30030 :=
  enlarge (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[], [29, 37, 41, 157], [17, 71, 79, 97], [17, 31, 107, 499], [29, 73, 383], [79, 307, 577], [47, 47, 73, 73], [79, 137, 197], [23, 61, 83, 499], [29, 103, 563], [59, 509], [31, 31, 37, 163], [107, 127, 179], [23, 83, 409], [37, 47, 103, 113], [17, 313, 491], [17, 23, 127, 433], [17, 251, 373]]
theorem level570570 : Covers 24534510 gs 570570 :=
  enlarge (n:=19) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words570570 : List (List Nat) := [[], [113, 137, 349, 439], [101, 191, 269, 569], [17, 137, 389, 461], [73, 227, 383, 397], [29, 29, 73, 173, 449], [31, 131, 281], [37, 191, 421, 443], [17, 97, 157, 227], [53, 61, 113, 139], [23, 37, 37, 233, 571], [23, 229, 503, 541], [83, 113, 193, 313], [17, 59, 277, 421], [31, 41, 109, 127, 557], [29, 31, 101, 109, 211], [17, 223, 263, 487], [29, 83, 101, 131, 223], [61, 197, 467, 499], [73, 251, 401, 547], [29, 31, 151, 269], [17, 47, 67, 173, 419], [67, 67, 397, 397], [41, 89, 151, 379], [31, 47, 71, 181, 223], [179, 179, 227, 293], [29, 37, 271, 467], [23, 157, 167, 211, 463], [59, 59, 73, 131, 137], [29, 83, 83, 83, 97], [31, 47, 131, 349, 487], [37, 37, 83, 89, 337], [17, 37, 101, 107, 197], [173, 313, 569], [17, 17, 41, 71, 107, 257], [83, 131, 151, 547], [17, 53, 79, 149, 461], [23, 29, 257, 307, 317], [107, 269, 307, 421], [17, 23, 103, 331, 457], [61, 107, 139, 199, 563], [23, 59, 61, 193]]
theorem level24534510 : Covers 24534510 gs 24534510 :=
  enlarge (n:=43) (ws:=words570570) level570570 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 24534510 578 = true := check_of_cover (by decide) level24534510
#print axioms fallback
end Q24534510
namespace Q25555530
def allowed : List Nat := [17, 19, 29, 31, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 233, 239, 241, 251, 257, 263, 271, 277, 281, 283, 293, 307, 313, 317, 331, 347, 349, 353, 367, 373, 383, 397, 401, 419, 421, 439, 443, 449, 461, 467, 479, 487, 491, 509, 521, 523, 547, 557, 563, 569, 571, 577]
abbrev gs := gensFor 25555530 581 25555530
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 25555530 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 25555530 gs 2 :=
  enlarge (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [17]]
theorem level6 : Covers 25555530 gs 6 :=
  enlarge (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [67], [43], [19]]
theorem level30 : Covers 25555530 gs 30 :=
  enlarge (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [331], [31], [151], [61], [181]]
theorem level210 : Covers 25555530 gs 210 :=
  enlarge (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[], [211], [421], [17, 173], [29, 29], [53, 107], [149, 179], [19, 199], [41, 41], [31, 61]]
theorem level2310 : Covers 25555530 gs 2310 :=
  enlarge (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[], [29, 239], [83, 167], [233, 347], [29, 67, 107], [17, 17, 19, 61], [41, 47, 193], [139, 349], [419, 419], [461, 461], [173, 227], [103, 157]]
theorem level30030 : Covers 25555530 gs 30030 :=
  enlarge (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[], [73, 281, 467], [19, 97, 277], [173, 313, 569], [107, 257, 439], [43, 67, 127, 163], [17, 17, 41, 479], [79, 137, 197], [43, 241, 397], [17, 31, 61, 383], [17, 19, 223, 419], [31, 67, 211, 283], [29, 103, 563], [17, 251, 373], [29, 73, 383], [59, 509], [103, 151, 307], [17, 313, 491], [31, 131, 281], [107, 127, 179], [17, 71, 79, 97], [79, 307, 577]]
theorem level690690 : Covers 25555530 gs 690690 :=
  enlarge (n:=23) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words690690 : List (List Nat) := [[], [19, 29, 89, 263, 263], [17, 67, 67, 199, 233], [31, 43, 67, 181, 571], [31, 43, 79, 223], [71, 73, 83, 103, 223], [17, 53, 71, 179, 349], [43, 191, 283, 419], [19, 67, 97, 263, 317], [17, 97, 103, 241, 443], [31, 47, 313, 521], [41, 103, 103, 149, 181], [79, 193, 271, 283], [41, 41, 103, 367], [31, 53, 107, 109, 199], [97, 113, 523, 557], [73, 89, 193, 401], [59, 151, 419, 571], [71, 79, 199, 461], [19, 109, 173, 347], [73, 227, 383, 397], [17, 89, 97, 181, 211], [59, 89, 167, 293], [17, 179, 197, 197, 283], [17, 107, 283, 373], [41, 47, 149, 199, 353], [19, 131, 181, 509], [59, 113, 449, 467], [89, 227, 547], [47, 149, 241, 487], [31, 41, 59, 109, 181], [17, 41, 43, 53, 557], [43, 59, 79, 167, 211], [29, 41, 79, 131, 401], [47, 251, 461, 563], [17, 17, 29, 307, 353]]
theorem level25555530 : Covers 25555530 gs 25555530 :=
  enlarge (n:=37) (ws:=words690690) level690690 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 25555530 581 = true := check_of_cover (by decide) level25555530
#print axioms fallback
end Q25555530
namespace Q26246220
def allowed : List Nat := [17, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 131, 137, 151, 157, 167, 173, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 257, 263, 269, 271, 281, 307, 311, 313, 317, 331, 353, 359, 367, 379, 383, 389, 397, 401, 419, 421, 439, 449, 461, 467, 491, 499, 503, 523, 541, 547, 563, 569, 571, 577]
abbrev gs := gensFor 26246220 583 26246220
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 26246220 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[], [31]]
theorem level4 : Covers 26246220 gs 4 :=
  enlarge (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[], [17]]
theorem level12 : Covers 26246220 gs 12 :=
  enlarge (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[], [37], [73], [109]]
theorem level60 : Covers 26246220 gs 60 :=
  enlarge (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[], [541], [241], [43, 67], [61], [181]]
theorem level420 : Covers 26246220 gs 420 :=
  enlarge (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[], [37, 193], [421], [17, 173], [29, 29], [47, 563], [73, 397], [31, 271], [41, 41], [137, 233]]
theorem level4620 : Covers 26246220 gs 4620 :=
  enlarge (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[], [17, 53, 241], [83, 167], [31, 59, 389], [29, 67, 107], [67, 113, 191], [89, 97, 137], [17, 31, 263], [419, 419], [461, 461], [53, 83, 439], [17, 197, 229]]
theorem level60060 : Covers 26246220 gs 60060 :=
  enlarge (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60060 : List (List Nat) := [[], [29, 37, 41, 157], [17, 71, 79, 97], [41, 61, 79, 359], [37, 43, 151], [79, 307, 577], [47, 47, 73, 73], [43, 43, 137, 317], [41, 97, 109, 317], [29, 103, 563], [17, 107, 173, 263], [107, 257, 439], [29, 41, 199, 331], [89, 227, 547], [37, 47, 103, 113], [17, 31, 61, 383], [211, 239, 449], [47, 73, 173, 367]]
theorem level1141140 : Covers 26246220 gs 1141140 :=
  enlarge (n:=19) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1141140 : List (List Nat) := [[], [29, 31, 151, 269], [199, 199, 439, 439], [173, 313, 569], [29, 31, 101, 109, 211], [41, 89, 151, 379], [17, 53, 83, 101, 307], [107, 269, 307, 421], [107, 137, 449, 491], [17, 53, 137, 383, 571], [17, 137, 389, 461], [71, 353, 503, 569], [61, 197, 467, 499], [31, 47, 71, 181, 223], [71, 103, 137, 191, 311], [29, 59, 131, 227, 523], [17, 53, 67, 401, 563], [17, 29, 37, 43, 97, 211], [31, 131, 281], [17, 29, 109, 331, 523], [73, 101, 137, 181, 181], [83, 131, 151, 547]]
theorem level26246220 : Covers 26246220 gs 26246220 :=
  enlarge (n:=23) (ws:=words1141140) level1141140 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 26246220 583 = true := check_of_cover (by decide) level26246220
#print axioms fallback
end Q26246220
namespace Q27057030
def allowed : List Nat := [19, 23, 29, 31, 37, 41, 43, 47, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 317, 331, 337, 347, 349, 367, 383, 389, 401, 409, 419, 421, 433, 439, 443, 449, 457, 461, 463, 467, 487, 491, 499, 503, 509, 523, 541, 547, 557, 563, 569, 571, 577]
abbrev gs := gensFor 27057030 585 27057030
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 27057030 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 27057030 gs 2 :=
  enlarge (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [23]]
theorem level6 : Covers 27057030 gs 6 :=
  enlarge (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [37], [43], [19]]
theorem level30 : Covers 27057030 gs 30 :=
  enlarge (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [331], [31], [151], [61], [181]]
theorem level210 : Covers 27057030 gs 210 :=
  enlarge (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[], [211], [421], [59, 89], [29, 29], [23, 347], [23, 557], [19, 199], [41, 41], [31, 61]]
theorem level2310 : Covers 27057030 gs 2310 :=
  enlarge (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[], [29, 239], [83, 167], [233, 347], [29, 67, 107], [37, 47, 89], [41, 47, 193], [139, 349], [419, 419], [461, 461], [173, 227], [103, 157]]
theorem level30030 : Covers 27057030 gs 30030 :=
  enlarge (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[], [89, 271, 569], [107, 127, 179], [89, 227, 547], [23, 83, 409], [83, 113, 349], [29, 103, 563], [79, 137, 197], [59, 509], [67, 73, 83, 137], [191, 263, 547], [23, 23, 157, 367], [29, 73, 383], [37, 43, 151], [103, 151, 307], [31, 131, 281]]
theorem level510510 : Covers 27057030 gs 510510 :=
  enlarge (n:=17) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words510510 : List (List Nat) := [[], [23, 23, 23, 37, 103, 383], [101, 167, 173, 461], [41, 71, 101, 191], [37, 37, 109, 229, 439], [131, 131, 571, 571], [43, 383, 401, 439], [101, 107, 149, 227], [31, 43, 79, 223], [23, 41, 113, 199, 281], [31, 61, 139, 193, 523], [113, 149, 179, 197], [37, 79, 233, 449], [409, 463, 523], [19, 97, 277], [47, 149, 241, 487], [31, 59, 97, 179, 223], [23, 47, 101, 241, 251], [37, 131, 163, 211, 251], [197, 283, 419, 499], [29, 41, 61, 223, 283], [73, 127, 181, 331], [101, 311, 331, 541], [31, 61, 443, 557], [43, 307, 389, 509], [43, 47, 79, 101, 109], [23, 29, 47, 157, 557], [73, 83, 283, 563], [67, 257, 317, 367], [103, 317, 457, 503], [61, 97, 109, 127, 211], [41, 41, 83, 151, 257], [23, 113, 173, 317, 349], [31, 37, 103, 157, 433], [19, 251, 449, 571], [19, 59, 71, 71, 491], [23, 29, 89, 193, 269], [61, 167, 229, 467], [19, 269, 349, 419], [131, 191, 193, 577], [23, 43, 79, 257, 433], [61, 139, 257, 257], [127, 293, 409, 569], [19, 31, 41, 41, 47, 227], [23, 59, 97, 97, 97], [31, 79, 131, 239, 571], [19, 23, 61, 107, 109], [107, 167, 439, 541], [43, 61, 61, 89, 293], [23, 107, 113, 191, 337], [19, 41, 151, 269, 271], [43, 193, 347, 557]]
theorem level27057030 : Covers 27057030 gs 27057030 :=
  enlarge (n:=53) (ws:=words510510) level510510 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 27057030 585 = true := check_of_cover (by decide) level27057030
#print axioms fallback
end Q27057030
namespace Q29099070
def allowed : List Nat := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 101, 103, 107, 109, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 227, 229, 239, 241, 251, 257, 263, 271, 277, 283, 307, 313, 317, 331, 337, 349, 359, 367, 383, 389, 397, 401, 419, 439, 443, 467, 487, 499, 509, 521, 541, 547, 577]
abbrev gs := gensFor 29099070 590 29099070
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 29099070 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 29099070 gs 2 :=
  enlarge (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [29], [31], [23], [43], [53]]
theorem level18 : Covers 29099070 gs 18 :=
  enlarge (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[], [37], [73], [109]]
theorem level90 : Covers 29099070 gs 90 :=
  enlarge (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[], [541], [23, 47], [43, 67], [271], [181]]
theorem level630 : Covers 29099070 gs 630 :=
  enlarge (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[], [149, 389], [71, 71], [43, 337], [23, 137], [53, 107], [73, 397], [29, 31, 89], [101, 131], [31, 61]]
theorem level6930 : Covers 29099070 gs 6930 :=
  enlarge (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[], [29, 239], [83, 167], [29, 139, 251], [29, 67, 107], [23, 103, 509], [67, 79, 127], [139, 349], [31, 181, 331], [29, 29, 41, 41], [43, 53, 149], [73, 167, 191]]
theorem level90090 : Covers 29099070 gs 90090 :=
  enlarge (n:=13) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90090 : List (List Nat) := [[], [29, 79, 163, 317], [107, 127, 179], [107, 257, 439], [73, 73, 103, 313], [29, 31, 31, 43, 53], [43, 61, 191, 467], [31, 71, 349, 359], [37, 101, 109, 257], [61, 137, 149, 157], [191, 263, 547], [47, 73, 173, 367], [29, 73, 383], [59, 59, 83, 227], [103, 151, 307], [61, 139, 181, 199]]
theorem level1531530 : Covers 29099070 gs 1531530 :=
  enlarge (n:=17) (ws:=words90090) level90090 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1531530 : List (List Nat) := [[], [43, 59, 71, 109, 577], [43, 383, 401, 439], [29, 37, 191, 227, 521], [307, 307, 307, 307], [197, 283, 419, 499], [31, 59, 131, 167, 317], [37, 37, 41, 179, 241], [37, 37, 109, 229, 439], [31, 41, 59, 109, 181], [37, 37, 487, 487], [79, 211, 277, 337], [23, 71, 71, 193, 239], [71, 71, 127, 137, 149], [53, 443, 547, 547], [29, 41, 53, 61, 79, 137], [53, 53, 467, 467], [41, 47, 83, 83, 277]]
theorem level29099070 : Covers 29099070 gs 29099070 :=
  enlarge (n:=19) (ws:=words1531530) level1531530 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 29099070 590 = true := check_of_cover (by decide) level29099070
#print axioms fallback
end Q29099070
namespace Q29609580
def allowed : List Nat := [19, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 109, 113, 127, 131, 137, 139, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 233, 239, 241, 257, 269, 271, 277, 281, 283, 307, 317, 337, 347, 349, 367, 373, 379, 383, 389, 397, 409, 419, 421, 443, 457, 461, 463, 467, 487, 509, 521, 523, 541, 547, 557, 563, 577, 587]
abbrev gs := gensFor 29609580 591 29609580
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 29609580 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[], [19]]
theorem level4 : Covers 29609580 gs 4 :=
  enlarge (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[], [41]]
theorem level12 : Covers 29609580 gs 12 :=
  enlarge (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[], [37], [73], [109]]
theorem level60 : Covers 29609580 gs 60 :=
  enlarge (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[], [541], [241], [19, 19], [61], [181]]
theorem level420 : Covers 29609580 gs 420 :=
  enlarge (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[], [37, 193], [421], [53, 317], [43, 127], [23, 347], [73, 397], [19, 199], [41, 41], [137, 233]]
theorem level4620 : Covers 29609580 gs 4620 :=
  enlarge (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[], [19, 193, 223], [83, 167], [31, 59, 389], [43, 157, 271], [23, 103, 509], [23, 53, 379], [19, 127, 157], [419, 419], [461, 461], [19, 103, 373], [43, 101, 467]]
theorem level60060 : Covers 29609580 gs 60060 :=
  enlarge (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60060 : List (List Nat) := [[], [43, 89, 197, 199], [19, 61, 127, 457], [89, 227, 547], [23, 83, 409], [79, 307, 577], [23, 59, 61, 193], [19, 23, 211, 383], [47, 47, 73, 73], [67, 73, 83, 137], [43, 67, 127, 163], [47, 73, 173, 367], [23, 23, 47, 587], [37, 43, 151], [179, 199, 521], [31, 131, 281]]
theorem level1021020 : Covers 29609580 gs 1021020 :=
  enlarge (n:=17) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1021020 : List (List Nat) := [[], [37, 43, 71, 113, 277], [23, 59, 97, 97, 97], [19, 269, 349, 419], [67, 257, 317, 367], [19, 139, 139, 179, 461], [47, 181, 283, 461], [41, 71, 101, 191], [19, 67, 181, 233, 389], [23, 31, 59, 71, 73, 101], [53, 103, 109, 137, 283], [79, 211, 277, 337], [37, 37, 487, 487], [31, 59, 131, 167, 317], [31, 43, 79, 223], [19, 47, 101, 151, 307], [23, 71, 71, 193, 239], [19, 19, 31, 37, 59, 137], [19, 23, 83, 223, 397], [41, 41, 83, 151, 257], [43, 307, 389, 509], [53, 53, 467, 467], [131, 191, 193, 577], [53, 379, 389, 487], [103, 307, 563, 587], [409, 463, 523], [31, 61, 443, 557], [43, 193, 347, 557]]
theorem level29609580 : Covers 29609580 gs 29609580 :=
  enlarge (n:=29) (ws:=words1021020) level1021020 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 29609580 591 = true := check_of_cover (by decide) level29609580
#print axioms fallback
end Q29609580
namespace Q31651620
def allowed : List Nat := [19, 23, 29, 37, 41, 43, 47, 53, 61, 67, 71, 73, 79, 83, 89, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 199, 211, 223, 227, 229, 233, 241, 251, 263, 269, 271, 277, 283, 293, 307, 317, 337, 347, 349, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 439, 449, 457, 461, 463, 467, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 577, 587]
abbrev gs := gensFor 31651620 596 31651620
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 31651620 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[], [19]]
theorem level4 : Covers 31651620 gs 4 :=
  enlarge (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[], [29]]
theorem level12 : Covers 31651620 gs 12 :=
  enlarge (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[], [37], [73], [109]]
theorem level60 : Covers 31651620 gs 60 :=
  enlarge (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[], [541], [241], [19, 19], [61], [181]]
theorem level420 : Covers 31651620 gs 420 :=
  enlarge (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[], [37, 193], [421], [53, 317], [29, 29], [23, 347], [73, 397], [19, 199], [41, 41], [137, 233]]
theorem level4620 : Covers 31651620 gs 4620 :=
  enlarge (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[], [19, 193, 223], [83, 167], [29, 139, 251], [29, 67, 107], [23, 103, 509], [23, 53, 379], [19, 127, 157], [419, 419], [461, 461], [19, 103, 373], [43, 101, 467]]
theorem level60060 : Covers 31651620 gs 60060 :=
  enlarge (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60060 : List (List Nat) := [[], [29, 79, 163, 317], [19, 61, 127, 457], [89, 227, 547], [23, 83, 409], [79, 307, 577], [29, 103, 563], [19, 23, 211, 383], [47, 47, 73, 73], [67, 73, 83, 137], [43, 67, 127, 163], [47, 73, 173, 367], [23, 23, 47, 587], [37, 43, 151], [179, 199, 521], [127, 137, 359]]
theorem level1021020 : Covers 31651620 gs 1021020 :=
  enlarge (n:=17) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1021020 : List (List Nat) := [[], [37, 37, 487, 487], [19, 19, 179, 401, 499], [41, 71, 101, 191], [131, 191, 193, 577], [29, 37, 271, 467], [23, 29, 53, 491], [19, 67, 181, 233, 389], [47, 181, 283, 461], [19, 53, 53, 71, 73, 137], [43, 307, 389, 509], [29, 73, 191, 293, 491], [19, 47, 101, 151, 307], [53, 53, 467, 467], [19, 269, 349, 419], [47, 47, 53, 149, 457], [409, 463, 523], [47, 53, 223, 283, 439], [307, 307, 307, 307], [379, 379, 449, 449], [79, 211, 277, 337], [61, 167, 229, 467], [43, 193, 347, 557], [73, 83, 163, 173, 241], [53, 137, 227, 503], [19, 23, 83, 223, 397], [37, 43, 71, 113, 277], [47, 149, 241, 487], [53, 379, 389, 487], [191, 263, 419, 503]]
theorem level31651620 : Covers 31651620 gs 31651620 :=
  enlarge (n:=31) (ws:=words1021020) level1021020 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 31651620 596 = true := check_of_cover (by decide) level31651620
#print axioms fallback
end Q31651620
end FM06.C10Pilot
