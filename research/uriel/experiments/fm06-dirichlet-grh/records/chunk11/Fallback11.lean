import UnitLift
namespace FM06.C11
open FM06.Search Ankeny.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace Q35225190
def allowed : List Nat := [19, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 101, 103, 107, 109, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 197, 199, 211, 223, 227, 239, 241, 251, 257, 263, 269, 271, 277, 283, 307, 317, 331, 337, 347, 349, 359, 367, 373, 383, 389, 397, 401, 409, 419, 439, 443, 461, 467, 487, 499, 503, 521, 541, 547, 563, 577, 587]
abbrev gs := gensFor 35225190 603 35225190
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 35225190 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 35225190 gs 2 :=
  enlarge (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [29], [31], [41], [43], [53]]
theorem level18 : Covers 35225190 gs 18 :=
  enlarge (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[], [37], [73], [19]]
theorem level90 : Covers 35225190 gs 90 :=
  enlarge (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[], [541], [29, 59], [19, 19], [271], [181]]
theorem level630 : Covers 35225190 gs 630 :=
  enlarge (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630 : List (List Nat) := [[], [149, 389], [71, 71], [43, 337], [89, 269], [53, 107], [73, 397], [19, 199], [101, 131], [31, 61]]
theorem level6930 : Covers 35225190 gs 6930 :=
  enlarge (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6930 : List (List Nat) := [[], [29, 239], [83, 167], [29, 139, 251], [29, 67, 107], [83, 241, 317], [67, 79, 127], [139, 349], [31, 181, 331], [29, 29, 41, 41], [43, 53, 149], [73, 167, 191]]
theorem level90090 : Covers 35225190 gs 90090 :=
  enlarge (n:=13) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90090 : List (List Nat) := [[], [29, 79, 163, 317], [107, 127, 179], [107, 257, 439], [19, 109, 173, 347], [29, 31, 31, 43, 53], [19, 137, 251, 337], [31, 71, 349, 359], [37, 101, 109, 257], [61, 137, 149, 157], [191, 263, 547], [19, 59, 257, 283], [29, 73, 383], [59, 59, 83, 227], [103, 151, 307], [19, 37, 67, 241]]
theorem level1531530 : Covers 35225190 gs 1531530 :=
  enlarge (n:=17) (ws:=words90090) level90090 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1531530 : List (List Nat) := [[], [79, 211, 277, 337], [131, 257, 521, 563], [59, 59, 127, 251, 563], [19, 47, 101, 151, 307], [67, 257, 317, 367], [61, 373, 401, 587], [37, 37, 487, 487], [53, 53, 467, 467], [19, 19, 223, 241, 277], [37, 37, 41, 179, 241], [197, 283, 419, 499], [31, 59, 131, 167, 317], [149, 337, 409, 503], [53, 443, 547, 547], [43, 59, 71, 109, 577], [29, 83, 109, 239, 383], [73, 83, 163, 173, 241], [19, 19, 41, 47, 157, 439], [43, 383, 401, 439], [107, 167, 439, 541], [29, 41, 131, 199, 461]]
theorem level35225190 : Covers 35225190 gs 35225190 :=
  enlarge (n:=23) (ws:=words1531530) level1531530 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 35225190 603 = true := check_of_cover (by decide) level35225190
#print axioms fallback
end Q35225190
namespace Q38798760
def allowed : List Nat := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 149, 151, 157, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 233, 241, 251, 257, 269, 271, 277, 281, 293, 307, 313, 317, 331, 337, 347, 353, 359, 367, 373, 379, 389, 401, 409, 419, 439, 443, 449, 457, 461, 463, 487, 523, 541, 547, 563, 571, 587, 599, 601]
abbrev gs := gensFor 38798760 610 38798760
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 38798760 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[], [43], [29], [23]]
theorem level8 : Covers 38798760 gs 8 :=
  enlarge (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[], [41]]
theorem level24 : Covers 38798760 gs 24 :=
  enlarge (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[], [97], [73], [409]]
theorem level120 : Covers 38798760 gs 120 :=
  enlarge (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[], [31, 31], [241], [43, 67], [23, 167], [601]]
theorem level840 : Covers 38798760 gs 840 :=
  enlarge (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words840 : List (List Nat) := [[], [83, 587], [71, 71], [53, 317], [29, 29], [127, 463], [347, 443], [31, 271], [41, 41], [137, 233]]
theorem level9240 : Covers 38798760 gs 9240 :=
  enlarge (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words9240 : List (List Nat) := [[], [79, 107, 317], [41, 43, 587], [31, 59, 389], [43, 157, 271], [23, 197, 571], [23, 53, 379], [89, 281, 409], [419, 419], [461, 461], [53, 83, 439], [73, 167, 191]]
theorem level120120 : Covers 38798760 gs 120120 :=
  enlarge (n:=13) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120120 : List (List Nat) := [[], [43, 89, 197, 199], [307, 401, 563], [89, 227, 547], [29, 31, 151, 269], [29, 41, 199, 331], [29, 103, 563], [313, 353, 449], [47, 47, 73, 73], [157, 373, 601], [31, 43, 173, 449], [31, 157, 251, 353], [29, 131, 251, 389], [37, 43, 151], [61, 61, 101, 101], [127, 137, 359]]
theorem level2042040 : Covers 38798760 gs 2042040 :=
  enlarge (n:=17) (ws:=words120120) level120120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2042040 : List (List Nat) := [[], [31, 61, 227, 293, 541], [47, 47, 53, 149, 457], [131, 131, 571, 571], [307, 307, 307, 307], [43, 97, 109, 151, 409], [101, 107, 149, 227], [79, 79, 241, 313, 457], [23, 79, 83, 241, 571], [67, 257, 317, 367], [37, 37, 487, 487], [79, 211, 277, 337], [127, 149, 389, 463], [23, 41, 113, 199, 281], [73, 127, 181, 331], [53, 61, 73, 83, 523], [29, 67, 193, 599], [31, 59, 97, 179, 223]]
theorem level38798760 : Covers 38798760 gs 38798760 :=
  enlarge (n:=19) (ws:=words2042040) level2042040 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 38798760 610 = true := check_of_cover (by decide) level38798760
#print axioms fallback
end Q38798760
end FM06.C11
