import UnitLift
import NextLifts
namespace FM06.Lower.C10
open FM06.Search Ankeny.Checker
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
namespace Q26816790
def allowed : List Nat := [17, 23, 29, 31, 37, 41, 43, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 211, 223, 227, 229, 233, 239, 241, 251, 263, 269, 271, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 359, 373, 379, 383, 389, 397, 401, 409, 419, 421, 433, 439, 449, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 541, 547, 557, 563, 569, 577]
abbrev gs := gensFor 26816790 585 26816790
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 26816790 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 26816790 gs 2 :=
  enlarge (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [17]]
theorem level6 : Covers 26816790 gs 6 :=
  enlarge (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [37], [43], [79]]
theorem level30 : Covers 26816790 gs 30 :=
  enlarge (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [331], [31], [151], [61], [181]]
theorem level210 : Covers 26816790 gs 210 :=
  enlarge (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[], [211], [421], [17, 173], [29, 29], [53, 107], [23, 557], [31, 271], [41, 41], [31, 61]]
theorem level2310 : Covers 26816790 gs 2310 :=
  enlarge (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[], [29, 239], [83, 167], [233, 347], [29, 67, 107], [23, 103, 509], [23, 53, 379], [139, 349], [419, 419], [461, 461], [173, 227], [103, 157]]
theorem level30030 : Covers 26816790 gs 30030 :=
  enlarge (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[], [29, 37, 41, 157], [43, 241, 397], [17, 31, 107, 499], [37, 43, 151], [79, 307, 577], [23, 41, 197, 521], [79, 137, 197], [23, 61, 83, 499], [29, 103, 563], [59, 509], [31, 31, 37, 163], [107, 127, 179], [23, 83, 409], [67, 73, 83, 137], [17, 313, 491], [17, 23, 127, 433], [17, 251, 373]]
theorem level570570 : Covers 26816790 gs 570570 :=
  enlarge (n:=19) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words570570 : List (List Nat) := [[], [29, 41, 107, 157, 281], [23, 59, 61, 193], [53, 61, 113, 139], [17, 97, 157, 227], [83, 131, 151, 547], [41, 89, 151, 379], [37, 37, 83, 89, 337], [67, 67, 397, 397], [79, 127, 241, 307], [29, 83, 83, 83, 97], [23, 31, 193, 227, 487], [17, 137, 389, 461], [29, 31, 101, 109, 211], [23, 43, 53, 97, 349], [179, 179, 227, 293], [17, 31, 109, 139, 503], [29, 37, 271, 467], [29, 31, 151, 269], [17, 53, 71, 233, 397], [73, 227, 383, 397], [31, 67, 139, 271, 397], [37, 61, 83, 409, 479], [29, 43, 149, 167, 311], [173, 313, 569], [23, 229, 503, 541], [17, 137, 191, 191, 349], [31, 131, 281], [113, 233, 359, 401], [17, 29, 37, 43, 97, 211], [17, 37, 101, 107, 197], [31, 127, 197, 239, 271], [67, 67, 107, 269, 283], [29, 29, 73, 173, 449], [83, 113, 193, 313], [61, 197, 467, 499], [37, 139, 163, 439], [53, 59, 127, 179, 461], [17, 53, 79, 149, 461], [41, 71, 139, 233, 263], [31, 43, 107, 127, 293], [23, 43, 59, 149, 269], [107, 137, 449, 491], [17, 17, 239, 347, 463], [17, 223, 263, 487], [17, 67, 67, 241, 317]]
theorem level26816790 : Covers 26816790 gs 26816790 :=
  enlarge (n:=47) (ws:=words570570) level570570 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 26816790 585 = true := check_of_cover (by decide) level26816790
#print axioms fallback
end Q26816790
namespace Q33093060
def allowed : List Nat := [17, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 151, 157, 167, 173, 181, 191, 193, 197, 199, 223, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 307, 313, 317, 347, 349, 353, 359, 367, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 487, 491, 499, 503, 509, 521, 541, 547, 569, 571, 577, 587]
abbrev gs := gensFor 33093060 599 33093060
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 33093060 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[], [23]]
theorem level4 : Covers 33093060 gs 4 :=
  enlarge (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[], [17]]
theorem level12 : Covers 33093060 gs 12 :=
  enlarge (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[], [37], [73], [109]]
theorem level60 : Covers 33093060 gs 60 :=
  enlarge (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[], [541], [241], [23, 107], [61], [181]]
theorem level420 : Covers 33093060 gs 420 :=
  enlarge (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[], [37, 193], [421], [17, 173], [43, 127], [23, 347], [73, 397], [31, 271], [41, 41], [137, 233]]
theorem level4620 : Covers 33093060 gs 4620 :=
  enlarge (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4620 : List (List Nat) := [[], [17, 53, 241], [83, 167], [31, 59, 389], [17, 193, 521], [23, 103, 509], [23, 53, 379], [17, 31, 263], [419, 419], [461, 461], [17, 23, 43, 97], [17, 197, 229]]
theorem level60060 : Covers 33093060 gs 60060 :=
  enlarge (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60060 : List (List Nat) := [[], [53, 59, 157, 379], [17, 71, 79, 97], [41, 61, 79, 359], [37, 43, 151], [79, 307, 577], [47, 47, 73, 73], [43, 43, 137, 317], [41, 97, 109, 317], [127, 137, 359], [17, 107, 173, 263], [107, 257, 439], [53, 73, 131, 499], [23, 83, 409], [37, 47, 103, 113], [17, 31, 61, 383], [17, 23, 127, 433], [47, 73, 173, 367]]
theorem level1141140 : Covers 33093060 gs 1141140 :=
  enlarge (n:=19) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1141140 : List (List Nat) := [[], [23, 89, 139, 487, 571], [43, 181, 281, 587], [31, 37, 103, 157, 433], [23, 37, 37, 233, 571], [23, 59, 61, 193], [67, 67, 397, 397], [31, 47, 131, 349, 487], [31, 47, 71, 181, 223], [17, 53, 83, 101, 307], [17, 113, 139, 281, 359], [239, 313, 431, 433], [71, 353, 503, 569], [107, 137, 449, 491], [17, 23, 23, 47, 139, 229], [73, 251, 401, 547], [239, 251, 277, 397], [17, 23, 47, 67, 73, 383], [83, 131, 151, 547], [31, 131, 281], [173, 313, 569], [37, 191, 421, 443], [17, 53, 137, 383, 571], [17, 137, 389, 461], [17, 101, 167, 199, 281], [107, 269, 307, 421], [41, 89, 151, 379], [131, 257, 379, 457]]
theorem level33093060 : Covers 33093060 gs 33093060 :=
  enlarge (n:=29) (ws:=words1141140) level1141140 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 33093060 599 = true := check_of_cover (by decide) level33093060
#print axioms fallback
end Q33093060
end FM06.Lower.C10
