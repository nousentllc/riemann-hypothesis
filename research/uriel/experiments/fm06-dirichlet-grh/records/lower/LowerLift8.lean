import FastLift
namespace FM06.Lower.C8
open FM06.Search Ankeny.Checker
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
namespace Q6366360
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 211, 223, 227, 229, 233, 241, 257, 263, 269, 271, 277, 281, 293, 311, 313, 317, 331, 347, 353, 359, 367, 373, 383, 389, 397, 401, 419, 421, 431, 433, 443, 449, 457, 461, 463, 479]
abbrev gs := gensFor 6366360 490 6366360
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 6366360 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[], [19], [29], [23]]
theorem level8 : Covers 6366360 gs 8 :=
  enlarge_residue (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[], [17]]
theorem level24 : Covers 6366360 gs 24 :=
  enlarge_residue (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[], [97], [73], [17, 17]]
theorem level120 : Covers 6366360 gs 120 :=
  enlarge_residue (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[], [31, 31], [241], [19, 19], [23, 167], [17, 233]]
theorem level840 : Covers 6366360 gs 840 :=
  enlarge_residue (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words840 : List (List Nat) := [[], [149, 389], [71, 71], [211, 211], [29, 29], [127, 463], [347, 443], [31, 271], [41, 41], [137, 233]]
theorem level9240 : Covers 6366360 gs 9240 :=
  enlarge_residue (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words9240 : List (List Nat) := [[], [17, 173, 421], [17, 23, 59, 149], [31, 59, 389], [43, 157, 271], [157, 173, 281], [89, 97, 137], [17, 31, 263], [419, 419], [461, 461], [19, 103, 373], [17, 197, 229]]
theorem level120120 : Covers 6366360 gs 120120 :=
  enlarge_residue (n:=13) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120120 : List (List Nat) := [[], [23, 31, 67, 109, 479], [19, 23, 211, 383], [19, 37, 37, 107, 353], [89, 127, 281, 367], [29, 71, 227, 257], [41, 233, 257, 401], [101, 107, 149, 227], [17, 103, 109, 113, 163], [61, 61, 101, 101], [29, 31, 151, 269], [23, 59, 61, 193], [71, 79, 263, 463], [29, 41, 79, 131, 401], [19, 43, 43, 79, 229], [17, 137, 389, 461], [17, 23, 127, 433], [23, 83, 419, 431], [41, 43, 59, 79, 127], [29, 59, 79, 107, 227], [173, 179, 233, 311], [73, 127, 181, 331], [61, 167, 173, 271], [313, 353, 449], [19, 61, 127, 457], [79, 157, 227, 401], [23, 23, 29, 191, 211], [29, 29, 73, 79, 223], [67, 139, 167, 191], [19, 83, 193, 281], [19, 23, 71, 83, 401], [127, 137, 359], [19, 293, 311, 433], [19, 109, 173, 347], [59, 59, 83, 227], [103, 103, 157, 157], [47, 47, 73, 73], [17, 29, 31, 103, 229], [37, 47, 433, 443], [19, 19, 19, 19, 61, 61], [23, 29, 37, 67, 277], [83, 97, 229, 479], [43, 163, 191, 359], [17, 19, 311, 397], [37, 43, 151], [151, 191, 271, 311], [41, 97, 109, 317], [59, 89, 167, 293], [67, 67, 397, 397], [37, 127, 173, 383], [31, 31, 47, 241, 263], [17, 71, 79, 97]]
theorem level6366360 : Covers 6366360 gs 6366360 :=
  enlarge_residue (n:=53) (ws:=words120120) level120120 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 6366360 490 = true := check_of_cover (by decide) level6366360
#print axioms fallback
end Q6366360
namespace Q6322470
def allowed : List Nat := [13, 19, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 233, 239, 241, 251, 263, 271, 277, 293, 307, 311, 313, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 419, 421, 431, 439, 443, 449, 457, 467, 487]
abbrev gs := gensFor 6322470 490 6322470
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 6322470 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 6322470 gs 2 :=
  enlarge_residue (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [29]]
theorem level6 : Covers 6322470 gs 6 :=
  enlarge_residue (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [37], [13], [19]]
theorem level30 : Covers 6322470 gs 30 :=
  enlarge_residue (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [59, 59], [83, 137], [151], [79, 139], [37, 73], [29, 29], [29, 149], [13, 487], [19, 439], [61], [19, 109], [211], [13, 397], [71, 101], [19, 19], [47, 113], [41, 71], [13, 307], [37, 43], [13, 277], [41, 101], [271], [89, 389], [421], [31, 31], [31], [13, 157], [29, 89], [181], [13, 97], [331], [13, 67], [43, 67], [13, 37], [47, 53], [71, 71], [19, 139], [241], [61, 61], [19, 379], [61, 151]]
theorem level1470 : Covers 6322470 gs 1470 :=
  enlarge_residue (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1470 : List (List Nat) := [[], [19, 103, 163], [193, 457], [31, 47, 113], [61, 241], [41, 251], [19, 101, 239], [151, 331], [101, 131], [67, 373]]
theorem level16170 : Covers 6322470 gs 16170 :=
  enlarge_residue (n:=11) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16170 : List (List Nat) := [[], [41, 47, 193], [79, 191, 359], [103, 157], [19, 29, 31, 71], [109, 131, 419], [13, 97, 113, 197], [73, 167, 191], [41, 277, 383], [139, 349], [97, 139, 337], [41, 61, 67, 113], [43, 53, 149], [31, 59, 389], [19, 19, 167, 173], [233, 347]]
theorem level274890 : Covers 6322470 gs 274890 :=
  enlarge_residue (n:=17) (ws:=words16170) level16170 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words274890 : List (List Nat) := [[], [13, 13, 61, 397, 457], [47, 71, 293, 431], [29, 37, 271, 467], [251, 379, 419], [29, 29, 37, 109, 127], [131, 293, 487], [67, 67, 373, 373], [83, 199, 233], [29, 263, 311, 353], [19, 47, 79, 113], [89, 179, 313, 487], [61, 61, 139, 439], [103, 277, 367, 373], [13, 241, 443, 449], [29, 67, 101, 367], [31, 43, 61, 67, 331], [59, 79, 211, 251], [47, 137, 139, 211], [29, 41, 47, 79, 233], [79, 109, 353, 467], [37, 37, 41, 53, 73]]
theorem level6322470 : Covers 6322470 gs 6322470 :=
  enlarge_residue (n:=23) (ws:=words274890) level274890 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 6322470 490 = true := check_of_cover (by decide) level6322470
#print axioms fallback
end Q6322470
namespace Q6364050
def allowed : List Nat := [13, 17, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 173, 181, 191, 197, 199, 229, 233, 241, 251, 263, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 359, 367, 373, 379, 383, 397, 419, 421, 431, 433, 439, 461, 463, 467]
abbrev gs := gensFor 6364050 490 6364050
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 6364050 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 6364050 gs 2 :=
  enlarge_residue (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [17]]
theorem level6 : Covers 6364050 gs 6 :=
  enlarge_residue (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [127], [103], [79], [31], [157], [283], [109], [61], [37], [13], [139], [241], [67], [43], [13, 13], [271], [97], [73], [199]]
theorem level150 : Covers 6364050 gs 150 :=
  enlarge_residue (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[], [47, 83], [13, 277], [151], [17, 53], [13, 127]]
theorem level1050 : Covers 6364050 gs 1050 :=
  enlarge_residue (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1050 : List (List Nat) := [[], [17, 59, 67], [41, 461], [59, 89], [23, 137], [127, 463], [163, 277], [31, 271], [13, 13, 379], [37, 37, 79]]
theorem level11550 : Covers 6364050 gs 11550 :=
  enlarge_residue (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words11550 : List (List Nat) := [[], [17, 23, 109, 229], [89, 89, 331], [13, 13, 127, 127], [31, 79, 349], [233, 347], [23, 37, 43, 107], [13, 13, 89, 311], [83, 109, 383], [31, 37, 433], [23, 127, 431], [13, 17, 37, 113], [47, 83, 151], [23, 277, 281], [17, 31, 263], [23, 53, 379], [103, 107, 131], [113, 113, 379]]
theorem level219450 : Covers 6364050 gs 219450 :=
  enlarge_residue (n:=19) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words219450 : List (List Nat) := [[], [41, 67, 293, 331], [43, 137, 163, 197], [101, 101, 149, 149], [83, 293, 379], [23, 41, 43, 89, 191], [37, 79, 313, 349], [67, 139, 281, 467], [17, 67, 109, 251], [13, 23, 31, 43, 47, 199], [31, 43, 67, 173, 317], [31, 41, 307, 383], [37, 41, 197, 199], [61, 61, 79, 89, 101], [43, 59, 173], [13, 41, 281, 337], [103, 149, 317, 349], [13, 13, 157, 397], [41, 181, 349, 419], [17, 59, 277, 421], [31, 37, 101, 233], [41, 41, 139, 139], [17, 17, 61, 421, 439], [37, 139, 163, 439], [53, 359, 367, 439], [13, 17, 197, 373], [13, 109, 127, 439], [17, 53, 89, 127, 317]]
theorem level6364050 : Covers 6364050 gs 6364050 :=
  enlarge_residue (n:=29) (ws:=words219450) level219450 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 6364050 490 = true := check_of_cover (by decide) level6364050
#print axioms fallback
end Q6364050
namespace Q6456450
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 41, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 283, 293, 313, 317, 337, 347, 349, 353, 367, 373, 379, 383, 397, 401, 409, 419, 421, 431, 433, 449, 457, 461, 463, 467, 491]
abbrev gs := gensFor 6456450 491 6456450
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 6456450 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 6456450 gs 2 :=
  enlarge_residue (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [17]]
theorem level6 : Covers 6456450 gs 6 :=
  enlarge_residue (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [127], [103], [79], [31], [157], [283], [109], [61], [37], [163], [139], [241], [67], [193], [19], [271], [97], [73], [199]]
theorem level150 : Covers 6456450 gs 150 :=
  enlarge_residue (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[], [47, 83], [19, 79], [151], [17, 53], [37, 73]]
theorem level1050 : Covers 6456450 gs 1050 :=
  enlarge_residue (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1050 : List (List Nat) := [[], [19, 29, 101], [41, 461], [59, 89], [23, 137], [127, 463], [163, 277], [31, 271], [19, 23, 173], [37, 37, 79]]
theorem level11550 : Covers 6456450 gs 11550 :=
  enlarge_residue (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words11550 : List (List Nat) := [[], [79, 107, 317], [31, 79, 349], [233, 347], [29, 67, 107], [17, 17, 19, 61], [23, 53, 379], [17, 31, 263], [131, 149, 229], [103, 107, 131], [41, 211, 251], [31, 37, 433]]
theorem level150150 : Covers 6456450 gs 150150 :=
  enlarge_residue (n:=13) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150150 : List (List Nat) := [[], [19, 139, 383, 467], [17, 31, 67, 223, 293], [79, 157, 173, 179], [17, 239, 313, 379], [127, 149, 223, 269], [113, 139, 167, 379], [19, 23, 61, 173, 241], [61, 139, 181, 199], [59, 113, 163, 181], [19, 59, 257, 283], [31, 157, 251, 353], [41, 53, 73, 181, 199], [17, 59, 277, 421], [61, 137, 149, 157], [97, 101, 163, 491], [29, 71, 227, 257], [17, 19, 61, 283, 449], [79, 89, 109, 269], [29, 107, 317, 401], [19, 109, 173, 347], [19, 61, 127, 457], [67, 67, 397, 397], [19, 59, 71, 71, 491], [17, 31, 61, 383], [29, 37, 41, 157], [149, 149, 337, 373], [23, 83, 419, 431], [29, 47, 109, 179, 257], [23, 23, 157, 367], [53, 53, 467, 467], [29, 37, 97, 149, 229], [31, 67, 211, 283], [41, 59, 89, 461], [67, 79, 271, 367], [41, 71, 101, 191], [67, 73, 241, 421], [19, 41, 41, 409], [23, 37, 41, 83, 317], [17, 47, 79, 113, 137], [17, 23, 109, 229], [17, 19, 223, 419]]
theorem level6456450 : Covers 6456450 gs 6456450 :=
  enlarge_residue (n:=43) (ws:=words150150) level150150 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 6456450 491 = true := check_of_cover (by decide) level6456450
#print axioms fallback
end Q6456450
namespace Q6440280
def allowed : List Nat := [13, 19, 23, 29, 31, 37, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 179, 181, 191, 193, 197, 223, 227, 229, 233, 241, 257, 263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 331, 347, 349, 367, 373, 379, 383, 389, 397, 409, 419, 421, 431, 439, 449, 461, 463, 467, 487]
abbrev gs := gensFor 6440280 491 6440280
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 6440280 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[], [19], [13], [23]]
theorem level8 : Covers 6440280 gs 8 :=
  enlarge_residue (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[], [89]]
theorem level24 : Covers 6440280 gs 24 :=
  enlarge_residue (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[], [97], [73], [13, 13]]
theorem level120 : Covers 6440280 gs 120 :=
  enlarge_residue (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words120 : List (List Nat) := [[], [31, 31], [241], [19, 19], [13, 37], [47, 263]]
theorem level840 : Covers 6440280 gs 840 :=
  enlarge_residue (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words840 : List (List Nat) := [[], [149, 389], [71, 71], [53, 317], [29, 29], [127, 463], [13, 53, 89], [31, 271], [67, 163], [137, 233]]
theorem level9240 : Covers 6440280 gs 9240 :=
  enlarge_residue (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words9240 : List (List Nat) := [[], [419, 419], [47, 347, 349], [461, 461], [31, 277, 283], [13, 191, 227], [19, 31, 89, 101], [13, 109, 313], [23, 53, 379], [79, 107, 317], [19, 23, 61, 113], [53, 83, 439], [19, 127, 157], [37, 43, 151], [19, 103, 373], [43, 43, 43, 43]]
theorem level157080 : Covers 6440280 gs 157080 :=
  enlarge_residue (n:=17) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words157080 : List (List Nat) := [[], [37, 137, 421, 449], [19, 139, 223, 367], [89, 89, 97, 313], [13, 13, 29, 47, 283], [131, 293, 487], [53, 61, 97, 281], [83, 137, 191, 461], [73, 127, 181, 331], [37, 37, 283, 283], [19, 19, 43, 83, 89], [47, 137, 181, 379], [23, 73, 191, 409], [13, 59, 101, 131, 233], [13, 29, 71, 223], [43, 109, 113, 191], [13, 43, 89, 103, 257], [13, 23, 37, 107, 181], [19, 269, 349, 419], [13, 13, 59, 193, 227], [13, 13, 19, 19, 53, 53], [37, 47, 71, 229], [13, 197, 383, 487], [47, 67, 281, 349], [13, 19, 97, 317, 467], [23, 23, 23, 37, 179], [19, 191, 227, 487], [43, 43, 47, 61, 107], [43, 83, 431, 439], [71, 103, 151, 167], [37, 37, 487, 487], [19, 19, 59, 59], [31, 59, 257, 397], [101, 107, 149, 227], [97, 107, 113, 283], [13, 151, 229, 463], [29, 59, 59, 61, 89], [43, 151, 271, 307], [109, 109, 131, 131], [97, 101, 131, 223]]
theorem level6440280 : Covers 6440280 gs 6440280 :=
  enlarge_residue (n:=41) (ws:=words157080) level157080 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 6440280 491 = true := check_of_cover (by decide) level6440280
#print axioms fallback
end Q6440280
namespace Q6404580
def allowed : List Nat := [11, 19, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 139, 149, 157, 163, 167, 173, 179, 181, 197, 199, 223, 227, 229, 239, 251, 257, 263, 269, 271, 283, 293, 311, 313, 317, 331, 353, 359, 373, 397, 401, 409, 421, 433, 439, 449, 461, 463, 467, 479, 487, 491]
abbrev gs := gensFor 6404580 491 6404580
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 6404580 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[], [11]]
theorem level4 : Covers 6404580 gs 4 :=
  enlarge_residue (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[], [29], [11, 11], [41], [61], [53]]
theorem level36 : Covers 6404580 gs 36 :=
  enlarge_residue (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36 : List (List Nat) := [[], [37], [73], [109]]
theorem level180 : Covers 6404580 gs 180 :=
  enlarge_residue (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180 : List (List Nat) := [[], [29, 149], [11, 11, 61], [19, 19], [11, 311], [181]]
theorem level1260 : Covers 6404580 gs 1260 :=
  enlarge_residue (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1260 : List (List Nat) := [[], [179, 359], [83, 167], [73, 397], [29, 67, 107], [31, 37, 223], [11, 29, 79], [89, 269], [11, 53, 67], [71, 71], [19, 199], [41, 461]]
theorem level16380 : Covers 6404580 gs 16380 :=
  enlarge_residue (n:=13) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16380 : List (List Nat) := [[], [181, 181], [67, 131, 293], [11, 19, 31, 359], [31, 43, 47, 491], [37, 37, 47, 167], [29, 43, 67, 149], [59, 229, 491], [11, 47, 71, 83], [29, 53, 373], [157, 313], [43, 139, 433], [11, 73, 79, 173], [31, 37, 73, 331], [19, 101, 239], [79, 283, 433]]
theorem level278460 : Covers 6404580 gs 278460 :=
  enlarge_residue (n:=17) (ws:=words16380) level16380 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words278460 : List (List Nat) := [[], [11, 11, 131, 223, 317], [31, 107, 263, 271], [19, 47, 127, 131, 181], [11, 83, 397, 421], [79, 113, 449, 487], [103, 251, 293, 409], [37, 37, 487, 487], [53, 53, 467, 467], [11, 19, 67, 79, 293], [19, 19, 97, 109, 157], [43, 53, 79, 79, 179], [19, 89, 163, 197], [53, 79, 199, 257], [59, 197, 263, 269], [311, 353, 487], [31, 43, 439, 463], [31, 43, 53, 61, 149], [29, 47, 173, 359], [11, 19, 331, 479], [89, 131, 167, 257], [107, 227, 269, 401]]
theorem level6404580 : Covers 6404580 gs 6404580 :=
  enlarge_residue (n:=23) (ws:=words278460) level278460 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 6404580 491 = true := check_of_cover (by decide) level6404580
#print axioms fallback
end Q6404580
namespace Q6516510
def allowed : List Nat := [17, 19, 23, 29, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 269, 271, 293, 307, 311, 313, 331, 337, 347, 349, 353, 367, 373, 379, 397, 401, 409, 419, 421, 439, 443, 449, 457, 467, 479, 491]
abbrev gs := gensFor 6516510 492 6516510
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 6516510 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 6516510 gs 2 :=
  enlarge_residue (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [17]]
theorem level6 : Covers 6516510 gs 6 :=
  enlarge_residue (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [37], [43], [19]]
theorem level30 : Covers 6516510 gs 30 :=
  enlarge_residue (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [59, 59], [23, 47], [151], [79, 139], [37, 73], [29, 29], [29, 149], [17, 113], [23, 107], [61], [19, 109], [211], [19, 349], [71, 101], [19, 19], [17, 53], [41, 71], [43, 127], [37, 43], [47, 233], [41, 101], [271], [23, 227], [421], [47, 83], [19, 79], [17, 293], [29, 89], [181], [53, 107], [331], [37, 103], [17, 83], [67, 73], [47, 53], [71, 71], [19, 139], [241], [61, 61], [19, 379], [17, 23]]
theorem level1470 : Covers 6516510 gs 1470 :=
  enlarge_residue (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1470 : List (List Nat) := [[], [17, 47, 379], [193, 457], [17, 173], [61, 241], [41, 251], [17, 71, 313], [151, 331], [101, 131], [67, 373]]
theorem level16170 : Covers 6516510 gs 16170 :=
  enlarge_residue (n:=11) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16170 : List (List Nat) := [[], [109, 131, 419], [19, 47, 79, 113], [233, 347], [83, 293, 379], [83, 199, 233], [41, 47, 193], [139, 349], [53, 107, 211], [17, 43, 61, 491], [43, 53, 149], [103, 157]]
theorem level210210 : Covers 6516510 gs 210210 :=
  enlarge_residue (n:=13) (ws:=words16170) level16170 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210210 : List (List Nat) := [[], [157, 179, 353, 379], [43, 109, 307, 439], [43, 61, 191, 467], [17, 17, 41, 479], [29, 37, 271, 467], [47, 47, 73, 73], [197, 409, 467], [19, 37, 67, 241], [19, 23, 61, 107, 109], [23, 23, 157, 367], [47, 157, 229, 311], [313, 353, 449], [29, 37, 67, 89, 409], [17, 23, 89, 137, 337], [37, 73, 79, 199], [53, 173, 331, 409], [23, 59, 61, 193], [17, 71, 79, 97], [23, 29, 53, 239, 379], [53, 179, 229, 397], [19, 61, 127, 457], [61, 167, 173, 271], [37, 191, 421, 443], [29, 29, 71, 107, 193], [127, 149, 223, 269], [73, 89, 193, 401], [103, 103, 157, 157], [79, 157, 181, 337], [59, 59, 83, 227]]
theorem level6516510 : Covers 6516510 gs 6516510 :=
  enlarge_residue (n:=31) (ws:=words210210) level210210 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 6516510 492 = true := check_of_cover (by decide) level6516510
#print axioms fallback
end Q6516510
namespace Q6636630
def allowed : List Nat := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 487, 491]
abbrev gs := gensFor 6636630 493 6636630
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 6636630 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 6636630 gs 2 :=
  enlarge_residue (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [23]]
theorem level6 : Covers 6636630 gs 6 :=
  enlarge_residue (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [37], [43], [19]]
theorem level30 : Covers 6636630 gs 30 :=
  enlarge_residue (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [331], [31], [151], [61], [181]]
theorem level210 : Covers 6636630 gs 210 :=
  enlarge_residue (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[], [211], [421], [59, 89], [29, 29], [53, 107], [149, 179], [19, 199], [41, 41], [31, 61]]
theorem level2310 : Covers 6636630 gs 2310 :=
  enlarge_residue (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[], [29, 239], [83, 167], [31, 61, 67, 373], [223, 269, 443], [107, 277, 449], [19, 29, 31, 71], [139, 349], [29, 311, 439], [31, 31, 61, 61], [131, 181, 431], [43, 101, 467], [107, 127, 179], [59, 263, 283], [19, 31, 229, 241], [73, 73, 107, 107], [67, 331, 463], [23, 61, 67, 101], [31, 31, 127, 193], [61, 103, 457], [23, 89, 103, 421], [109, 199, 241], [79, 173, 383], [149, 311, 349], [79, 137, 197], [211, 359, 389], [157, 337, 439], [41, 41, 43, 127], [29, 67, 107], [131, 131, 331], [23, 41, 41, 137], [23, 277, 281], [37, 71, 83, 241], [29, 29, 41, 41], [97, 139, 337], [29, 71, 73, 103], [29, 37, 41, 157], [97, 229, 487], [19, 389, 461], [109, 191, 239], [127, 167, 419], [127, 211, 463], [23, 73, 89, 151], [19, 59, 151, 191], [41, 191, 241], [19, 47, 59, 73], [43, 53, 149], [19, 23, 29, 397], [31, 131, 281], [101, 179, 409], [41, 197, 433], [29, 41, 107, 227], [23, 29, 37, 79], [211, 211, 421], [89, 97, 137], [97, 113, 251], [53, 107, 211], [23, 23, 67, 67], [173, 227], [53, 317, 421], [47, 47, 73, 73], [19, 19, 43, 457], [31, 79, 349], [233, 347], [23, 127, 431], [83, 241, 317], [89, 353, 463], [223, 223, 379], [271, 313, 457], [23, 211, 347], [83, 223, 239], [131, 139, 179], [83, 113, 349], [89, 103, 443], [19, 47, 79, 113], [23, 43, 67, 197], [89, 109, 461], [19, 31, 73, 313], [19, 29, 167, 193], [47, 83, 151], [97, 173, 431], [461, 461], [41, 211, 251], [47, 347, 349], [37, 43, 151], [31, 37, 37, 199], [29, 137, 457], [199, 311, 389], [43, 157, 271], [67, 113, 191], [67, 79, 127], [47, 229, 317], [31, 181, 331], [23, 59, 223], [257, 311, 463], [173, 251, 277], [31, 31, 37, 163], [79, 107, 317], [131, 293, 487], [47, 127, 157, 197], [97, 167, 239], [41, 389, 439], [41, 47, 193], [19, 127, 157], [19, 19, 23, 31, 47], [23, 41, 109, 433], [29, 31, 67, 227], [103, 157], [29, 73, 383], [19, 193, 223], [19, 47, 163, 239], [67, 307, 439], [37, 131, 173], [23, 23, 181, 229], [23, 53, 379], [89, 281, 409], [29, 61, 269], [73, 139, 163], [29, 43, 107, 109], [31, 37, 433], [19, 97, 277], [109, 131, 419], [19, 233, 383], [29, 43, 113], [83, 397, 431], [37, 47, 89], [43, 139, 223], [19, 107, 467], [419, 419], [73, 181, 457], [251, 293, 337], [41, 199, 359], [43, 241, 397], [19, 37, 47, 491], [47, 281, 283], [29, 139, 251], [83, 293, 379], [19, 19, 29, 359], [19, 73, 463], [59, 89, 421], [19, 41, 73, 293], [103, 107, 131], [89, 89, 331], [23, 23, 43, 373], [37, 73, 79, 199], [19, 71, 107, 397], [37, 101, 293], [31, 59, 389], [31, 137, 353], [83, 199, 233], [83, 109, 383], [83, 137, 271], [29, 281, 379], [79, 83, 353], [53, 83, 439], [59, 107, 307]]
theorem level390390 : Covers 6636630 gs 390390 :=
  enlarge_residue (n:=169) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words390390 : List (List Nat) := [[], [167, 241, 271, 293], [43, 43, 53, 101, 283], [73, 79, 191, 353], [23, 83, 409], [23, 53, 191, 389], [19, 137, 251, 337], [41, 97, 109, 317], [19, 19, 37, 181, 223], [73, 89, 193, 401], [79, 137, 167, 181], [47, 73, 173, 367], [23, 113, 317, 317], [59, 59, 83, 227], [211, 239, 449], [127, 137, 359]]
theorem level6636630 : Covers 6636630 gs 6636630 :=
  enlarge_residue (n:=17) (ws:=words390390) level390390 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 6636630 493 = true := check_of_cover (by decide) level6636630
#print axioms fallback
end Q6636630
namespace Q6666660
def allowed : List Nat := [17, 19, 23, 29, 31, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 241, 251, 257, 263, 269, 277, 283, 293, 311, 313, 317, 331, 337, 347, 349, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 439, 443, 457, 467]
abbrev gs := gensFor 6666660 493 6666660
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 6666660 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[], [19]]
theorem level4 : Covers 6666660 gs 4 :=
  enlarge_residue (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[], [29], [157], [41], [61], [17]]
theorem level36 : Covers 6666660 gs 36 :=
  enlarge_residue (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36 : List (List Nat) := [[], [397], [73], [109]]
theorem level180 : Covers 6666660 gs 180 :=
  enlarge_residue (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180 : List (List Nat) := [[], [29, 149], [23, 47], [19, 19], [17, 53], [181]]
theorem level1260 : Covers 6666660 gs 1260 :=
  enlarge_residue (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1260 : List (List Nat) := [[], [149, 389], [71, 71], [157, 313], [89, 269], [17, 43, 131], [73, 397], [19, 199], [19, 23, 173], [179, 359]]
theorem level13860 : Covers 6666660 gs 13860 :=
  enlarge_residue (n:=11) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words13860 : List (List Nat) := [[], [19, 193, 223], [83, 167], [29, 139, 251], [29, 67, 107], [23, 61, 67, 101], [83, 109, 383], [17, 31, 263], [31, 181, 331], [29, 29, 41, 41], [17, 17, 71, 179], [73, 167, 191]]
theorem level180180 : Covers 6666660 gs 180180 :=
  enlarge_residue (n:=13) (ws:=words13860) level13860 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180180 : List (List Nat) := [[], [19, 23, 211, 383], [53, 97, 113, 397], [53, 53, 467, 467], [101, 107, 223, 421], [157, 181, 181, 313], [53, 151, 191, 457], [43, 191, 283, 419], [29, 89, 313, 457], [47, 73, 173, 367], [53, 53, 167, 227], [127, 149, 223, 269], [47, 47, 331, 379], [23, 137, 409, 439], [17, 43, 79, 107, 367], [109, 113, 199, 227], [29, 79, 163, 317], [29, 139, 157, 443], [79, 157, 227, 401], [19, 109, 173, 347], [43, 67, 127, 163], [17, 17, 59, 61, 431], [59, 89, 167, 293], [59, 59, 83, 227], [29, 29, 83, 311, 457], [89, 163, 173, 211], [19, 29, 67, 137, 229], [19, 137, 251, 337], [61, 137, 149, 157], [23, 31, 41, 191, 347], [107, 139, 197, 241], [71, 181, 227, 373], [19, 29, 71, 79, 439], [107, 257, 439], [19, 269, 349, 419], [79, 211, 277, 337]]
theorem level6666660 : Covers 6666660 gs 6666660 :=
  enlarge_residue (n:=37) (ws:=words180180) level180180 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 6666660 493 = true := check_of_cover (by decide) level6666660
#print axioms fallback
end Q6666660
namespace Q6715170
def allowed : List Nat := [13, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 101, 103, 107, 109, 127, 131, 139, 149, 151, 157, 163, 167, 173, 179, 191, 197, 199, 211, 223, 227, 229, 233, 241, 251, 257, 263, 271, 281, 311, 313, 317, 331, 347, 349, 367, 383, 397, 409, 439, 457, 461, 463, 467, 479, 487]
abbrev gs := gensFor 6715170 494 6715170
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 6715170 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 6715170 gs 2 :=
  enlarge_residue (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [29], [31], [59], [61], [89], [37], [173], [13], [41], [43], [71], [73], [47], [103], [23], [79], [53]]
theorem level54 : Covers 6715170 gs 54 :=
  enlarge_residue (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words54 : List (List Nat) := [[], [487], [163], [109]]
theorem level270 : Covers 6715170 gs 270 :=
  enlarge_residue (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words270 : List (List Nat) := [[], [29, 149], [23, 47], [23, 317], [271], [37, 73]]
theorem level1890 : Covers 6715170 gs 1890 :=
  enlarge_residue (n:=7) (ws:=words270) level270 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1890 : List (List Nat) := [[], [31, 43, 397], [41, 461], [157, 313], [103, 367], [53, 107], [23, 31, 167], [227, 383], [101, 131], [31, 61]]
theorem level20790 : Covers 6715170 gs 20790 :=
  enlarge_residue (n:=11) (ws:=words1890) level1890 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words20790 : List (List Nat) := [[], [83, 241, 317], [107, 127, 179], [13, 43, 59, 191], [23, 211, 347], [13, 31, 47, 461], [131, 149, 229], [29, 67, 107], [37, 37, 89, 251], [13, 43, 211, 349], [67, 233, 281], [37, 41, 79, 467], [29, 73, 383], [13, 13, 89, 311], [43, 157, 271], [31, 31, 61, 61]]
theorem level353430 : Covers 6715170 gs 353430 :=
  enlarge_residue (n:=17) (ws:=words20790) level20790 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words353430 : List (List Nat) := [[], [23, 167, 173, 317], [29, 43, 47, 199], [37, 43, 43, 199, 223], [13, 31, 43, 109, 151], [47, 79, 127, 127, 173], [29, 29, 41, 41], [37, 37, 41, 179, 241], [29, 37, 191, 457], [47, 103, 223, 257], [29, 31, 101, 173, 173], [31, 67, 439, 457], [41, 101, 101, 103, 107], [13, 13, 271, 409], [47, 59, 67, 331], [37, 167, 197, 367], [109, 139, 173, 197], [31, 263, 463, 479]]
theorem level6715170 : Covers 6715170 gs 6715170 :=
  enlarge_residue (n:=19) (ws:=words353430) level353430 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 6715170 494 = true := check_of_cover (by decide) level6715170
#print axioms fallback
end Q6715170
namespace Q6846840
def allowed : List Nat := [17, 23, 29, 31, 37, 41, 43, 47, 53, 59, 67, 71, 73, 79, 83, 89, 97, 103, 107, 109, 113, 131, 137, 139, 149, 151, 157, 163, 167, 181, 191, 193, 199, 227, 229, 233, 239, 251, 257, 263, 271, 277, 281, 283, 293, 311, 331, 337, 347, 353, 359, 367, 373, 379, 383, 389, 397, 409, 439, 443, 463]
abbrev gs := gensFor 6846840 495 6846840
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 6846840 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[], [43], [29], [23]]
theorem level8 : Covers 6846840 gs 8 :=
  enlarge_residue (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[], [137], [193], [41], [97], [17]]
theorem level72 : Covers 6846840 gs 72 :=
  enlarge_residue (n:=9) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words72 : List (List Nat) := [[], [59, 83], [73], [17, 17]]
theorem level360 : Covers 6846840 gs 360 :=
  enlarge_residue (n:=5) (ws:=words72) level72 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words360 : List (List Nat) := [[], [29, 149], [23, 47], [43, 67], [31, 151], [17, 233]]
theorem level2520 : Covers 6846840 gs 2520 :=
  enlarge_residue (n:=7) (ws:=words360) level360 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2520 : List (List Nat) := [[], [149, 389], [71, 71], [251, 251], [103, 367], [17, 43, 131], [347, 443], [37, 73, 181], [277, 373], [31, 103, 337]]
theorem level27720 : Covers 6846840 gs 27720 :=
  enlarge_residue (n:=11) (ws:=words2520) level2520 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words27720 : List (List Nat) := [[], [227, 239, 397], [17, 23, 59, 149], [17, 17, 163, 163], [43, 157, 271], [23, 23, 181, 229], [83, 109, 383], [17, 31, 263], [31, 181, 331], [29, 29, 41, 41], [257, 311, 463], [73, 167, 191]]
theorem level360360 : Covers 6846840 gs 360360 :=
  enlarge_residue (n:=13) (ws:=words27720) level27720 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words360360 : List (List Nat) := [[], [79, 281, 283, 293], [53, 97, 113, 397], [59, 89, 167, 293], [37, 41, 71, 79, 397], [17, 43, 79, 107, 367], [131, 131, 239, 359], [23, 29, 37, 67, 277], [17, 17, 41, 41, 47, 47], [59, 59, 83, 227], [47, 103, 227, 283], [109, 113, 199, 227], [59, 67, 67, 71, 181], [29, 139, 157, 443], [73, 79, 191, 353], [23, 137, 409, 439], [47, 47, 331, 379], [23, 31, 113, 137, 257]]
theorem level6846840 : Covers 6846840 gs 6846840 :=
  enlarge_residue (n:=19) (ws:=words360360) level360360 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 6846840 495 = true := check_of_cover (by decide) level6846840
#print axioms fallback
end Q6846840
namespace Q6906900
def allowed : List Nat := [17, 19, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 97, 101, 107, 109, 113, 127, 137, 139, 149, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 337, 349, 353, 373, 383, 409, 421, 433, 443, 457, 461, 463, 467, 487, 491]
abbrev gs := gensFor 6906900 495 6906900
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 6906900 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[], [19]]
theorem level4 : Covers 6906900 gs 4 :=
  enlarge_residue (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[], [17]]
theorem level12 : Covers 6906900 gs 12 :=
  enlarge_residue (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[], [277], [61, 73], [229], [181], [157], [433], [109], [61], [37], [313], [17, 17], [241], [19, 43], [193], [37, 37], [421], [97], [73], [349]]
theorem level300 : Covers 6906900 gs 300 :=
  enlarge_residue (n:=25) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words300 : List (List Nat) := [[], [47, 83], [19, 79], [37, 373], [17, 53], [37, 73]]
theorem level2100 : Covers 6906900 gs 2100 :=
  enlarge_residue (n:=7) (ws:=words300) level300 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2100 : List (List Nat) := [[], [17, 59, 67], [41, 461], [53, 317], [61, 241], [127, 463], [41, 97, 113], [31, 271], [349, 349], [67, 67, 109]]
theorem level23100 : Covers 6906900 gs 23100 :=
  enlarge_residue (n:=11) (ws:=words2100) level2100 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words23100 : List (List Nat) := [[], [79, 107, 317], [31, 79, 349], [137, 179, 487], [29, 67, 107], [43, 43, 61, 409], [83, 109, 383], [17, 31, 263], [43, 43, 43, 43], [109, 167, 467], [41, 211, 251], [61, 137, 293]]
theorem level300300 : Covers 6906900 gs 300300 :=
  enlarge_residue (n:=13) (ws:=words23100) level23100 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words300300 : List (List Nat) := [[], [47, 157, 229, 311], [29, 37, 97, 149, 229], [29, 43, 61, 181, 263], [127, 149, 223, 269], [31, 157, 251, 353], [97, 101, 163, 491], [79, 157, 173, 179], [17, 17, 31, 79, 241], [17, 31, 61, 383], [19, 31, 197, 281, 337], [31, 67, 211, 283], [149, 149, 337, 373], [41, 71, 101, 191], [61, 139, 181, 199], [61, 137, 149, 157], [29, 71, 227, 257], [59, 113, 163, 181], [251, 269, 271, 349], [17, 59, 83, 109, 461], [19, 61, 127, 457], [37, 191, 421, 443]]
theorem level6906900 : Covers 6906900 gs 6906900 :=
  enlarge_residue (n:=23) (ws:=words300300) level300300 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 6906900 495 = true := check_of_cover (by decide) level6906900
#print axioms fallback
end Q6906900
namespace Q6832980
def allowed : List Nat := [13, 19, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 239, 257, 263, 269, 271, 277, 281, 293, 307, 311, 313, 317, 337, 349, 353, 359, 367, 373, 383, 389, 397, 409, 431, 443, 457, 467, 487]
abbrev gs := gensFor 6832980 495 6832980
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 6832980 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[], [19]]
theorem level4 : Covers 6832980 gs 4 :=
  enlarge_residue (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[], [101], [13], [41], [61], [53]]
theorem level36 : Covers 6832980 gs 36 :=
  enlarge_residue (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36 : List (List Nat) := [[], [37], [73], [109]]
theorem level180 : Covers 6832980 gs 180 :=
  enlarge_residue (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180 : List (List Nat) := [[], [13, 19, 43], [23, 47], [19, 19], [31, 151], [181]]
theorem level1260 : Covers 6832980 gs 1260 :=
  enlarge_residue (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1260 : List (List Nat) := [[], [149, 389], [71, 71], [157, 313], [89, 269], [19, 67, 97], [13, 97], [19, 199], [19, 23, 173], [179, 359]]
theorem level13860 : Covers 6832980 gs 13860 :=
  enlarge_residue (n:=11) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words13860 : List (List Nat) := [[], [89, 281, 409], [79, 83, 353], [89, 103, 443], [37, 101, 293], [83, 167], [19, 193, 223], [13, 109, 313], [23, 61, 67, 101], [83, 109, 383], [13, 47, 431], [13, 71, 113, 139], [13, 13, 83, 83], [13, 31, 37, 211], [43, 157, 271], [31, 31, 61, 61]]
theorem level235620 : Covers 6832980 gs 235620 :=
  enlarge_residue (n:=17) (ws:=words13860) level13860 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words235620 : List (List Nat) := [[], [19, 79, 109, 409], [13, 53, 101, 163, 163], [37, 167, 197, 367], [67, 257, 317, 367], [37, 137, 313, 353], [13, 13, 13, 13, 239, 239], [31, 43, 103, 107, 137], [71, 73, 277, 311], [37, 47, 71, 229], [13, 13, 59, 193, 227], [79, 211, 277, 337], [37, 37, 487, 487], [31, 59, 257, 397], [53, 71, 211, 457], [53, 61, 97, 281], [13, 31, 101, 191, 397], [13, 53, 79, 227, 373], [23, 23, 41, 67, 227], [13, 47, 73, 73, 359], [59, 229, 293, 307], [53, 53, 467, 467], [61, 83, 223, 269], [23, 31, 37, 173, 457], [19, 23, 83, 97, 103], [23, 167, 173, 317], [13, 41, 79, 263], [31, 37, 71, 197, 349]]
theorem level6832980 : Covers 6832980 gs 6832980 :=
  enlarge_residue (n:=29) (ws:=words235620) level235620 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 6832980 495 = true := check_of_cover (by decide) level6832980
#print axioms fallback
end Q6832980
namespace Q6966960
def allowed : List Nat := [17, 19, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 191, 193, 211, 223, 227, 229, 233, 241, 257, 271, 281, 307, 311, 313, 317, 347, 359, 379, 383, 389, 397, 401, 409, 421, 431, 439, 449, 457, 463, 467, 479, 487]
abbrev gs := gensFor 6966960 496 6966960
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 6966960 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[], [19], [37], [23], [41], [43], [61], [31]]
theorem level16 : Covers 6966960 gs 16 :=
  enlarge_residue (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[], [17]]
theorem level48 : Covers 6966960 gs 48 :=
  enlarge_residue (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words48 : List (List Nat) := [[], [97], [193], [17, 17]]
theorem level240 : Covers 6966960 gs 240 :=
  enlarge_residue (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words240 : List (List Nat) := [[], [31, 31], [241], [43, 67], [23, 167], [41, 281]]
theorem level1680 : Covers 6966960 gs 1680 :=
  enlarge_residue (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1680 : List (List Nat) := [[], [17, 59, 67], [71, 71], [53, 317], [19, 41, 179], [127, 463], [23, 43, 389], [31, 271], [41, 41], [137, 233]]
theorem level18480 : Covers 6966960 gs 18480 :=
  enlarge_residue (n:=11) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18480 : List (List Nat) := [[], [17, 173, 421], [17, 23, 59, 149], [37, 37, 157, 157], [43, 157, 271], [157, 173, 281], [23, 53, 379], [151, 193, 487], [19, 19, 59, 59], [79, 193, 463], [19, 23, 61, 113], [73, 167, 191]]
theorem level240240 : Covers 6966960 gs 240240 :=
  enlarge_residue (n:=13) (ws:=words18480) level18480 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words240240 : List (List Nat) := [[], [83, 97, 229, 479], [109, 131, 257, 487], [19, 83, 193, 281], [37, 43, 151], [41, 43, 59, 79, 127], [61, 167, 173, 271], [41, 233, 257, 401], [19, 23, 211, 383], [17, 53, 83, 101, 307], [17, 103, 109, 113, 163], [17, 17, 59, 61, 431], [53, 97, 113, 397], [31, 43, 173, 449], [151, 229, 257, 347], [37, 47, 137, 139, 193], [89, 167, 313, 439], [127, 137, 359], [19, 61, 127, 457], [59, 59, 83, 227], [73, 89, 193, 401], [53, 53, 467, 467], [47, 47, 73, 73], [61, 61, 101, 101], [23, 137, 409, 439], [23, 31, 31, 89, 223], [17, 19, 311, 397], [17, 17, 31, 79, 241]]
theorem level6966960 : Covers 6966960 gs 6966960 :=
  enlarge_residue (n:=29) (ws:=words240240) level240240 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 6966960 496 = true := check_of_cover (by decide) level6966960
#print axioms fallback
end Q6966960
namespace Q7057050
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 41, 43, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 173, 179, 181, 191, 193, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 283, 293, 307, 311, 313, 317, 347, 349, 353, 367, 379, 383, 389, 397, 401, 409, 419, 421, 433, 439, 443, 457, 461, 463, 467]
abbrev gs := gensFor 7057050 497 7057050
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 7057050 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 7057050 gs 2 :=
  enlarge_residue (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [17]]
theorem level6 : Covers 7057050 gs 6 :=
  enlarge_residue (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [127], [103], [79], [31], [157], [283], [109], [61], [37], [163], [139], [241], [67], [43], [19], [271], [97], [73], [199]]
theorem level150 : Covers 7057050 gs 150 :=
  enlarge_residue (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150 : List (List Nat) := [[], [17, 353], [19, 79], [151], [17, 53], [37, 73]]
theorem level1050 : Covers 7057050 gs 1050 :=
  enlarge_residue (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1050 : List (List Nat) := [[], [19, 29, 101], [41, 461], [59, 89], [23, 137], [127, 463], [163, 277], [31, 271], [19, 23, 173], [37, 37, 79]]
theorem level11550 : Covers 7057050 gs 11550 :=
  enlarge_residue (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words11550 : List (List Nat) := [[], [79, 107, 317], [31, 79, 349], [233, 347], [29, 67, 107], [17, 17, 19, 61], [23, 53, 379], [17, 31, 263], [43, 43, 43, 43], [103, 107, 131], [41, 211, 251], [31, 37, 433]]
theorem level150150 : Covers 7057050 gs 150150 :=
  enlarge_residue (n:=13) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words150150 : List (List Nat) := [[], [19, 61, 127, 457], [41, 59, 89, 461], [67, 79, 271, 367], [31, 31, 37, 109, 277], [59, 71, 151, 409], [89, 89, 241, 241], [23, 59, 73, 107, 113], [67, 67, 397, 397], [23, 269, 311, 443], [23, 23, 157, 367], [19, 41, 41, 409], [17, 23, 109, 229], [71, 79, 199, 461], [23, 43, 53, 97, 349], [29, 37, 41, 157], [43, 109, 307, 439], [17, 157, 211, 389], [17, 59, 277, 421], [31, 157, 251, 353], [41, 53, 73, 181, 199], [17, 17, 31, 79, 241], [61, 137, 149, 157], [29, 37, 97, 149, 229], [37, 191, 421, 443], [17, 239, 313, 379], [67, 131, 229, 347], [37, 61, 71, 137, 409], [29, 107, 317, 401], [79, 157, 173, 179], [41, 71, 101, 191], [19, 23, 61, 173, 241], [29, 71, 227, 257], [19, 59, 257, 283], [23, 37, 41, 83, 317], [19, 109, 173, 347], [37, 139, 163, 439], [53, 97, 113, 397], [79, 89, 109, 269], [17, 31, 61, 383], [17, 19, 223, 419], [17, 29, 37, 61, 151], [89, 151, 293, 463], [59, 113, 163, 181], [149, 193, 199, 257], [19, 139, 383, 467]]
theorem level7057050 : Covers 7057050 gs 7057050 :=
  enlarge_residue (n:=47) (ws:=words150150) level150150 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 7057050 497 = true := check_of_cover (by decide) level7057050
#print axioms fallback
end Q7057050
namespace Q7066290
def allowed : List Nat := [13, 17, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 167, 173, 181, 191, 193, 199, 211, 227, 233, 239, 241, 251, 263, 269, 271, 277, 281, 293, 307, 311, 313, 331, 347, 349, 359, 367, 373, 379, 389, 397, 409, 421, 433, 443, 457, 461, 467, 479]
abbrev gs := gensFor 7066290 497 7066290
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 7066290 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 7066290 gs 2 :=
  enlarge_residue (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [17]]
theorem level6 : Covers 7066290 gs 6 :=
  enlarge_residue (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [37], [13], [79]]
theorem level30 : Covers 7066290 gs 30 :=
  enlarge_residue (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [59, 59], [83, 137], [151], [79, 139], [37, 73], [29, 29], [29, 149], [17, 113], [29, 389], [61], [47, 263], [211], [13, 397], [71, 101], [13, 367], [17, 53], [41, 71], [13, 307], [37, 43], [13, 277], [41, 101], [271], [89, 389], [421], [31, 31], [31], [13, 157], [29, 89], [181], [13, 97], [331], [13, 67], [17, 83], [13, 37], [47, 53], [71, 71], [97, 103], [241], [61, 61], [103, 127], [61, 151]]
theorem level1470 : Covers 7066290 gs 1470 :=
  enlarge_residue (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1470 : List (List Nat) := [[], [17, 31, 53], [193, 457], [17, 173], [61, 241], [41, 251], [17, 71, 313], [151, 331], [101, 131], [67, 373]]
theorem level16170 : Covers 7066290 gs 16170 :=
  enlarge_residue (n:=11) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16170 : List (List Nat) := [[], [103, 157], [43, 53, 149], [139, 349], [41, 47, 193], [233, 347], [31, 59, 389], [13, 67, 71, 131], [13, 31, 47, 461], [17, 17, 41, 479], [83, 199, 233], [73, 167, 191], [79, 191, 359], [17, 97, 137, 277], [13, 13, 17, 47, 211], [13, 13, 83, 83], [157, 173, 281], [53, 107, 211]]
theorem level307230 : Covers 7066290 gs 307230 :=
  enlarge_residue (n:=19) (ws:=words16170) level16170 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words307230 : List (List Nat) := [[], [13, 17, 97, 173, 211], [17, 43, 103, 227, 271], [29, 37, 271, 467], [151, 151, 313, 397], [89, 89, 131, 461], [17, 17, 73, 103, 151], [17, 47, 263, 443], [37, 73, 269, 359], [43, 107, 181, 311], [103, 199, 269, 467], [31, 181, 239, 359], [43, 233, 397, 467], [17, 29, 53, 173, 373], [53, 61, 239, 433], [29, 41, 107, 227], [31, 41, 53, 107, 191], [29, 151, 277, 347], [83, 293, 379], [37, 103, 109, 409], [17, 89, 113, 239], [13, 89, 269, 307]]
theorem level7066290 : Covers 7066290 gs 7066290 :=
  enlarge_residue (n:=23) (ws:=words307230) level307230 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 7066290 497 = true := check_of_cover (by decide) level7066290
#print axioms fallback
end Q7066290
namespace Q7054320
def allowed : List Nat := [11, 23, 29, 31, 37, 41, 43, 47, 53, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 179, 181, 193, 199, 211, 229, 233, 239, 241, 251, 263, 271, 277, 281, 311, 317, 331, 347, 349, 353, 359, 367, 379, 383, 397, 401, 409, 421, 431, 433, 439, 461, 463, 467, 487]
abbrev gs := gensFor 7054320 497 7054320
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 7054320 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[], [67], [37], [23], [41], [11], [29], [31]]
theorem level16 : Covers 7054320 gs 16 :=
  enlarge_residue (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[], [113]]
theorem level48 : Covers 7054320 gs 48 :=
  enlarge_residue (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words48 : List (List Nat) := [[], [97], [193], [23, 23]]
theorem level240 : Covers 7054320 gs 240 :=
  enlarge_residue (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words240 : List (List Nat) := [[], [31, 31], [241], [43, 67], [23, 167], [11, 131]]
theorem level1680 : Covers 7054320 gs 1680 :=
  enlarge_residue (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1680 : List (List Nat) := [[], [127, 463], [31, 271], [41, 41], [53, 317], [137, 233], [11, 29, 79], [23, 41, 367], [31, 47, 113], [71, 71], [97, 433], [239, 239]]
theorem level21840 : Covers 7054320 gs 21840 :=
  enlarge_residue (n:=13) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words21840 : List (List Nat) := [[], [23, 43, 109, 281], [23, 31, 37, 101], [11, 53, 487], [181, 193, 397], [11, 41, 67, 73], [29, 43, 67, 149], [29, 41, 349], [61, 277, 433], [11, 31, 113, 157], [11, 11, 29, 43, 263], [29, 31, 89, 211], [109, 139, 271], [37, 43, 151], [199, 439], [43, 317, 431]]
theorem level371280 : Covers 7054320 gs 371280 :=
  enlarge_residue (n:=17) (ws:=words21840) level21840 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words371280 : List (List Nat) := [[], [43, 53, 277, 347], [31, 41, 41, 43, 397], [23, 89, 89, 131, 157], [11, 101, 433, 487], [37, 131, 383], [71, 101, 251, 401], [11, 29, 53, 263, 421], [103, 167, 179, 379], [53, 139, 163, 461], [29, 71, 367, 397], [311, 353, 487], [11, 83, 397, 421], [11, 53, 53, 131, 409], [73, 127, 181, 331], [23, 29, 43, 73, 97], [53, 53, 467, 467], [11, 229, 241, 359]]
theorem level7054320 : Covers 7054320 gs 7054320 :=
  enlarge_residue (n:=19) (ws:=words371280) level371280 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 7054320 497 = true := check_of_cover (by decide) level7054320
#print axioms fallback
end Q7054320
namespace Q7147140
def allowed : List Nat := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 101, 103, 107, 109, 113, 127, 131, 139, 149, 151, 157, 167, 173, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 283, 293, 311, 313, 317, 331, 379, 383, 389, 419, 421, 431, 443, 457, 463, 487]
abbrev gs := gensFor 7147140 498 7147140
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 7147140 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[], [19]]
theorem level4 : Covers 7147140 gs 4 :=
  enlarge_residue (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[], [29]]
theorem level12 : Covers 7147140 gs 12 :=
  enlarge_residue (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[], [37], [73], [109]]
theorem level60 : Covers 7147140 gs 60 :=
  enlarge_residue (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[], [59, 59], [23, 47], [53, 197], [79, 139], [37, 73], [29, 29], [29, 149], [29, 269], [23, 107], [61], [47, 263], [41, 41], [61, 181], [37, 313], [19, 19], [23, 167], [31, 331], [43, 127], [109, 109], [31, 211], [41, 101], [31, 151], [23, 227], [421], [31, 31], [19, 79], [89, 89], [29, 89], [181], [37, 193], [71, 191], [59, 239], [43, 67], [71, 131], [67, 103], [71, 71], [19, 139], [241], [61, 61], [19, 379], [53, 257]]
theorem level2940 : Covers 7147140 gs 2940 :=
  enlarge_residue (n:=49) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2940 : List (List Nat) := [[], [41, 83, 127], [193, 457], [31, 47, 113], [61, 241], [127, 463], [19, 101, 239], [151, 331], [41, 59, 79], [37, 59, 167]]
theorem level32340 : Covers 7147140 gs 32340 :=
  enlarge_residue (n:=11) (ws:=words2940) level2940 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words32340 : List (List Nat) := [[], [109, 131, 419], [131, 293, 487], [31, 59, 389], [83, 293, 379], [83, 199, 233], [29, 83, 113, 251], [53, 79, 83, 181], [53, 107, 211], [23, 53, 53, 443], [131, 181, 431], [73, 167, 191]]
theorem level420420 : Covers 7147140 gs 420420 :=
  enlarge_residue (n:=13) (ws:=words32340) level32340 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420420 : List (List Nat) := [[], [79, 113, 127, 389], [19, 61, 127, 457], [31, 37, 61, 223, 241], [61, 167, 173, 271], [47, 157, 229, 311], [23, 59, 61, 193], [19, 23, 211, 383], [47, 47, 73, 73], [31, 67, 211, 283], [19, 23, 23, 23, 43, 59], [19, 19, 19, 29, 41, 211], [19, 31, 41, 73, 233], [59, 59, 83, 227], [37, 131, 139, 317], [19, 37, 67, 241]]
theorem level7147140 : Covers 7147140 gs 7147140 :=
  enlarge_residue (n:=17) (ws:=words420420) level420420 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 7147140 498 = true := check_of_cover (by decide) level7147140
#print axioms fallback
end Q7147140
namespace Q7225680
def allowed : List Nat := [13, 19, 29, 31, 37, 41, 43, 47, 53, 59, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 149, 151, 157, 167, 173, 179, 181, 191, 193, 197, 211, 223, 229, 233, 239, 241, 251, 263, 269, 271, 277, 281, 313, 317, 331, 337, 347, 349, 353, 373, 379, 409, 419, 421, 449, 461, 463, 467]
abbrev gs := gensFor 7225680 498 7225680
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 7225680 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[], [19], [37], [71], [41], [43], [13], [31]]
theorem level16 : Covers 7225680 gs 16 :=
  enlarge_residue (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[], [113]]
theorem level48 : Covers 7225680 gs 48 :=
  enlarge_residue (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words48 : List (List Nat) := [[], [97], [193], [47, 47]]
theorem level240 : Covers 7225680 gs 240 :=
  enlarge_residue (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words240 : List (List Nat) := [[], [31, 31], [241], [43, 67], [13, 37], [41, 281]]
theorem level1680 : Covers 7225680 gs 1680 :=
  enlarge_residue (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1680 : List (List Nat) := [[], [19, 71, 269], [71, 71], [53, 317], [13, 13, 13, 13], [127, 463], [29, 73, 173], [31, 271], [41, 41], [137, 233]]
theorem level18480 : Covers 7225680 gs 18480 :=
  enlarge_residue (n:=11) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18480 : List (List Nat) := [[], [109, 167, 467], [47, 347, 349], [13, 149, 353], [89, 109, 461], [157, 173, 281], [13, 73, 79, 211], [13, 109, 313], [79, 193, 463], [79, 107, 317], [197, 263, 331], [13, 47, 241, 251], [13, 13, 83, 83], [37, 43, 151], [43, 157, 271], [43, 43, 43, 43]]
theorem level314160 : Covers 7225680 gs 314160 :=
  enlarge_residue (n:=17) (ws:=words18480) level18480 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words314160 : List (List Nat) := [[], [79, 211, 277, 337], [113, 113, 337, 337], [73, 239, 241, 263], [89, 197, 263, 419], [47, 67, 281, 349], [31, 59, 97, 179, 223], [67, 67, 373, 373], [53, 53, 467, 467], [47, 137, 181, 379], [157, 193, 241, 421], [13, 29, 71, 223], [19, 19, 59, 59], [71, 103, 151, 167], [19, 19, 43, 83, 89], [109, 109, 131, 131], [83, 137, 191, 461], [37, 47, 71, 229], [19, 79, 109, 409], [97, 101, 131, 223], [13, 29, 89, 157, 181], [13, 19, 53, 379, 449]]
theorem level7225680 : Covers 7225680 gs 7225680 :=
  enlarge_residue (n:=23) (ws:=words314160) level314160 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 7225680 498 = true := check_of_cover (by decide) level7225680
#print axioms fallback
end Q7225680
namespace Q7304220
def allowed : List Nat := [13, 19, 23, 29, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 137, 139, 149, 151, 157, 167, 173, 179, 181, 193, 197, 199, 211, 223, 227, 229, 233, 251, 257, 263, 269, 271, 277, 281, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 389, 397, 409, 431, 443, 449, 457, 463, 479, 487, 499]
abbrev gs := gensFor 7304220 499 7304220
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 7304220 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[], [19]]
theorem level4 : Covers 7304220 gs 4 :=
  enlarge_residue (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[], [29], [13], [41], [61], [53]]
theorem level36 : Covers 7304220 gs 36 :=
  enlarge_residue (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36 : List (List Nat) := [[], [37], [73], [109]]
theorem level180 : Covers 7304220 gs 180 :=
  enlarge_residue (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180 : List (List Nat) := [[], [29, 149], [23, 47], [19, 19], [13, 457], [181]]
theorem level1260 : Covers 7304220 gs 1260 :=
  enlarge_residue (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1260 : List (List Nat) := [[], [149, 389], [71, 71], [157, 313], [89, 269], [19, 67, 97], [13, 97], [19, 199], [19, 23, 173], [179, 359]]
theorem level13860 : Covers 7304220 gs 13860 :=
  enlarge_residue (n:=11) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words13860 : List (List Nat) := [[], [89, 281, 409], [79, 83, 353], [89, 103, 443], [37, 101, 293], [83, 167], [19, 193, 223], [29, 67, 107], [29, 139, 251], [29, 137, 457], [13, 47, 431], [13, 71, 113, 139], [13, 13, 83, 83], [19, 23, 29, 397], [43, 157, 271], [89, 211, 479]]
theorem level235620 : Covers 7304220 gs 235620 :=
  enlarge_residue (n:=17) (ws:=words13860) level13860 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words235620 : List (List Nat) := [[], [37, 37, 487, 487], [181, 181, 257, 353], [29, 223, 229, 347], [13, 13, 59, 193, 227], [67, 257, 317, 367], [13, 13, 23, 43, 53, 337], [19, 79, 109, 409], [19, 23, 83, 97, 103], [53, 61, 97, 281], [13, 41, 79, 263], [47, 173, 307, 313], [47, 59, 67, 331], [37, 47, 71, 229], [13, 59, 197, 499], [79, 293, 347, 349], [13, 61, 101, 269, 373], [53, 71, 211, 457], [71, 73, 277, 311], [61, 83, 223, 269], [23, 23, 23, 37, 179], [23, 23, 23, 23, 67, 463], [127, 173, 311], [59, 229, 293, 307], [23, 167, 173, 317], [47, 227, 281, 449], [151, 193, 233, 359], [29, 29, 41, 41], [37, 43, 43, 199, 223], [151, 173, 223, 449]]
theorem level7304220 : Covers 7304220 gs 7304220 :=
  enlarge_residue (n:=31) (ws:=words235620) level235620 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 7304220 499 = true := check_of_cover (by decide) level7304220
#print axioms fallback
end Q7304220
namespace Q7417410
def allowed : List Nat := [17, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 487, 491, 499]
abbrev gs := gensFor 7417410 500 7417410
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 7417410 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 7417410 gs 2 :=
  enlarge_residue (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [17]]
theorem level6 : Covers 7417410 gs 6 :=
  enlarge_residue (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [37], [43], [79]]
theorem level30 : Covers 7417410 gs 30 :=
  enlarge_residue (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [331], [31], [151], [61], [181]]
theorem level210 : Covers 7417410 gs 210 :=
  enlarge_residue (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[], [211], [421], [17, 173], [29, 29], [53, 107], [149, 179], [31, 271], [41, 41], [31, 61]]
theorem level2310 : Covers 7417410 gs 2310 :=
  enlarge_residue (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[], [29, 239], [83, 167], [31, 61, 67, 373], [223, 269, 443], [107, 277, 449], [199, 367, 487], [139, 349], [29, 311, 439], [31, 31, 61, 61], [17, 23, 43, 97], [43, 101, 467], [107, 127, 179], [59, 263, 283], [23, 79, 139, 257], [73, 73, 107, 107], [67, 331, 463], [23, 61, 67, 101], [31, 31, 127, 193], [17, 31, 263], [23, 89, 103, 421], [109, 199, 241], [17, 17, 71, 179], [149, 311, 349], [79, 137, 197], [211, 359, 389], [157, 337, 439], [41, 41, 43, 127], [29, 67, 107], [131, 131, 331], [23, 41, 41, 137], [23, 277, 281], [37, 71, 83, 241], [29, 29, 41, 41], [97, 139, 337], [29, 71, 73, 103], [17, 313, 491], [97, 229, 487], [23, 29, 41, 353], [109, 191, 239], [127, 167, 419], [127, 211, 463], [17, 17, 139, 241], [31, 89, 127, 197], [41, 191, 241], [17, 61, 199, 257], [43, 53, 149], [79, 233, 443], [31, 131, 281], [101, 179, 409], [41, 197, 433], [29, 431, 499], [23, 29, 37, 79], [211, 211, 421], [89, 97, 137], [97, 113, 251], [53, 107, 211], [23, 23, 67, 67], [173, 227], [53, 317, 421], [47, 47, 73, 73], [17, 173, 421], [31, 79, 349], [233, 347], [23, 127, 431], [83, 241, 317], [17, 103, 281], [223, 223, 379], [271, 313, 457], [23, 211, 347], [83, 223, 239], [131, 139, 179], [83, 113, 349], [89, 103, 443], [37, 67, 127, 127], [23, 43, 67, 197], [89, 109, 461], [17, 31, 31, 83], [233, 263, 379], [47, 83, 151], [97, 173, 431], [461, 461], [41, 211, 251], [47, 347, 349], [37, 43, 151], [31, 37, 37, 199], [29, 137, 457], [17, 17, 163, 163], [43, 157, 271], [67, 113, 191], [67, 79, 127], [47, 229, 317], [31, 181, 331], [23, 59, 223], [257, 311, 463], [173, 251, 277], [31, 31, 37, 163], [79, 107, 317], [131, 293, 487], [47, 127, 157, 197], [97, 167, 239], [41, 389, 439], [41, 47, 193], [53, 67, 137, 463], [17, 47, 173, 353], [23, 41, 109, 433], [23, 443, 499], [103, 157], [29, 73, 383], [79, 269, 461], [29, 47, 179, 293], [67, 307, 439], [37, 131, 173], [23, 23, 181, 229], [23, 53, 379], [89, 281, 409], [29, 61, 269], [73, 139, 163], [29, 43, 107, 109], [31, 37, 433], [43, 89, 197, 199], [109, 131, 419], [193, 239, 443], [29, 43, 113], [83, 397, 431], [37, 47, 89], [43, 139, 223], [17, 43, 73, 347], [419, 419], [73, 181, 457], [251, 293, 337], [41, 199, 359], [43, 241, 397], [17, 53, 241], [47, 281, 283], [29, 139, 251], [83, 293, 379], [43, 337, 421], [43, 349, 433], [59, 89, 421], [17, 71, 109, 367], [103, 107, 131], [89, 89, 331], [23, 23, 43, 373], [37, 73, 79, 199], [17, 79, 101, 457], [37, 101, 293], [31, 59, 389], [31, 137, 353], [83, 199, 233], [83, 109, 383], [83, 137, 271], [29, 281, 379], [79, 83, 353], [53, 83, 439], [17, 197, 229]]
theorem level390390 : Covers 7417410 gs 390390 :=
  enlarge_residue (n:=169) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words390390 : List (List Nat) := [[], [17, 23, 109, 229], [43, 43, 53, 101, 283], [31, 37, 61, 223, 241], [31, 47, 47, 113, 353], [17, 53, 67, 103, 151], [59, 239, 271, 421], [23, 53, 191, 389], [41, 97, 109, 317], [127, 137, 359], [17, 107, 173, 263], [17, 17, 67, 263, 359], [73, 89, 193, 401], [23, 83, 409], [73, 79, 191, 353], [31, 31, 37, 109, 277], [211, 239, 449], [47, 73, 173, 367]]
theorem level7417410 : Covers 7417410 gs 7417410 :=
  enlarge_residue (n:=19) (ws:=words390390) level390390 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 7417410 500 = true := check_of_cover (by decide) level7417410
#print axioms fallback
end Q7417410
namespace Q7447440
def allowed : List Nat := [17, 19, 23, 29, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 109, 113, 127, 131, 137, 139, 149, 151, 157, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 241, 257, 269, 271, 281, 293, 311, 317, 331, 347, 359, 379, 383, 389, 397, 419, 421, 431, 433, 443, 463, 467, 479, 487]
abbrev gs := gensFor 7447440 500 7447440
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 7447440 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[], [19], [37], [23], [41], [43], [29], [47]]
theorem level16 : Covers 7447440 gs 16 :=
  enlarge_residue (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16 : List (List Nat) := [[], [17]]
theorem level48 : Covers 7447440 gs 48 :=
  enlarge_residue (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words48 : List (List Nat) := [[], [97], [193], [17, 17]]
theorem level240 : Covers 7447440 gs 240 :=
  enlarge_residue (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words240 : List (List Nat) := [[], [19, 139], [241], [43, 67], [23, 167], [41, 281]]
theorem level1680 : Covers 7447440 gs 1680 :=
  enlarge_residue (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1680 : List (List Nat) := [[], [17, 59, 67], [71, 71], [53, 317], [19, 41, 179], [127, 463], [29, 73, 173], [191, 431], [41, 41], [137, 233]]
theorem level18480 : Covers 7447440 gs 18480 :=
  enlarge_residue (n:=11) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18480 : List (List Nat) := [[], [17, 173, 421], [17, 23, 59, 149], [37, 37, 157, 157], [43, 157, 271], [157, 173, 281], [23, 53, 379], [151, 193, 487], [19, 19, 59, 59], [79, 193, 463], [19, 23, 61, 113], [73, 167, 191]]
theorem level240240 : Covers 7447440 gs 240240 :=
  enlarge_residue (n:=13) (ws:=words18480) level18480 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words240240 : List (List Nat) := [[], [61, 61, 101, 101], [17, 17, 59, 61, 431], [23, 83, 419, 431], [151, 191, 271, 311], [19, 83, 193, 281], [47, 47, 73, 73], [37, 131, 139, 317], [89, 89, 241, 241], [59, 61, 73, 109, 227], [53, 97, 113, 397], [151, 229, 257, 347], [23, 53, 191, 389], [53, 53, 467, 467], [17, 19, 311, 397], [41, 97, 109, 317], [181, 197, 281, 433], [29, 139, 157, 443], [19, 23, 211, 383], [127, 137, 359], [53, 139, 293, 331], [37, 43, 151], [29, 71, 227, 257], [29, 29, 73, 79, 223], [59, 293, 347, 389], [127, 149, 223, 269], [29, 41, 199, 331], [17, 47, 53, 157, 479], [109, 113, 199, 227], [59, 59, 83, 227]]
theorem level7447440 : Covers 7447440 gs 7447440 :=
  enlarge_residue (n:=31) (ws:=words240240) level240240 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 7447440 500 = true := check_of_cover (by decide) level7447440
#print axioms fallback
end Q7447440
namespace Q7387380
def allowed : List Nat := [17, 19, 23, 29, 31, 37, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 277, 283, 313, 317, 331, 337, 347, 349, 353, 359, 367, 379, 383, 389, 397, 431, 433, 439, 443, 457, 467, 499]
abbrev gs := gensFor 7387380 500 7387380
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 7387380 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[], [19]]
theorem level4 : Covers 7387380 gs 4 :=
  enlarge_residue (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[], [29], [157], [113], [61], [17]]
theorem level36 : Covers 7387380 gs 36 :=
  enlarge_residue (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36 : List (List Nat) := [[], [37], [73], [109]]
theorem level180 : Covers 7387380 gs 180 :=
  enlarge_residue (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180 : List (List Nat) := [[], [29, 149], [23, 47], [19, 19], [17, 53], [181]]
theorem level1260 : Covers 7387380 gs 1260 :=
  enlarge_residue (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1260 : List (List Nat) := [[], [149, 389], [71, 71], [157, 313], [89, 269], [17, 43, 131], [73, 397], [19, 199], [19, 23, 173], [179, 359]]
theorem level13860 : Covers 7387380 gs 13860 :=
  enlarge_residue (n:=11) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words13860 : List (List Nat) := [[], [19, 193, 223], [83, 167], [29, 139, 251], [29, 67, 107], [23, 61, 67, 101], [83, 109, 383], [17, 31, 263], [31, 181, 331], [79, 83, 353], [17, 17, 71, 179], [73, 167, 191]]
theorem level180180 : Covers 7387380 gs 180180 :=
  enlarge_residue (n:=13) (ws:=words13860) level13860 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words180180 : List (List Nat) := [[], [59, 67, 67, 71, 181], [61, 137, 149, 157], [17, 29, 37, 199, 499], [53, 53, 467, 467], [127, 149, 223, 269], [19, 23, 23, 23, 43, 59], [59, 337, 349, 443], [19, 31, 71, 109, 191], [23, 23, 31, 101, 239], [109, 113, 199, 227], [17, 29, 31, 233, 359], [19, 23, 211, 383], [47, 47, 331, 379], [17, 239, 313, 379], [29, 89, 313, 457], [137, 139, 359, 433], [23, 29, 139, 191, 467], [37, 101, 109, 257], [37, 37, 53, 109, 197], [107, 257, 439], [19, 19, 73, 109, 433], [47, 103, 227, 283], [19, 109, 173, 347], [53, 151, 191, 457], [97, 151, 199, 277], [29, 79, 163, 317], [29, 29, 61, 131, 191], [47, 73, 173, 367], [53, 97, 113, 397], [29, 139, 157, 443], [17, 17, 59, 61, 431], [53, 53, 167, 227], [37, 127, 173, 383], [59, 59, 83, 227], [23, 23, 73, 181, 193], [61, 139, 181, 199], [43, 67, 127, 163], [17, 23, 31, 73, 157], [19, 37, 67, 241]]
theorem level7387380 : Covers 7387380 gs 7387380 :=
  enlarge_residue (n:=41) (ws:=words180180) level180180 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 7387380 500 = true := check_of_cover (by decide) level7387380
#print axioms fallback
end Q7387380
namespace Q7461300
def allowed : List Nat := [13, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 149, 151, 157, 163, 167, 173, 181, 191, 193, 197, 211, 223, 227, 229, 233, 239, 241, 263, 271, 277, 283, 293, 311, 317, 349, 373, 379, 383, 397, 409, 419, 421, 431, 433, 439, 443, 449, 461, 463, 467, 487, 499]
abbrev gs := gensFor 7461300 500 7461300
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 7461300 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[], [23]]
theorem level4 : Covers 7461300 gs 4 :=
  enlarge_residue (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[], [29]]
theorem level12 : Covers 7461300 gs 12 :=
  enlarge_residue (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[], [277], [13, 181], [229], [181], [157], [433], [109], [61], [37], [13], [29, 41], [241], [13, 109], [193], [13, 13], [421], [97], [73], [349]]
theorem level300 : Covers 7461300 gs 300 :=
  enlarge_residue (n:=25) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words300 : List (List Nat) := [[], [47, 83], [13, 277], [37, 373], [71, 131], [37, 73]]
theorem level2100 : Covers 7461300 gs 2100 :=
  enlarge_residue (n:=7) (ws:=words300) level300 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2100 : List (List Nat) := [[], [31, 43, 397], [41, 461], [53, 317], [61, 241], [127, 463], [41, 97, 113], [31, 271], [349, 349], [67, 67, 109]]
theorem level23100 : Covers 7461300 gs 23100 :=
  enlarge_residue (n:=11) (ws:=words2100) level2100 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words23100 : List (List Nat) := [[], [109, 167, 467], [157, 277, 409], [13, 13, 127, 127], [29, 37, 41, 157], [61, 137, 293], [29, 431, 499], [29, 67, 107], [23, 53, 379], [79, 107, 317], [13, 23, 163, 173], [43, 59, 173], [79, 233, 443], [107, 191, 373], [13, 53, 127, 467], [43, 43, 43, 43]]
theorem level392700 : Covers 7461300 gs 392700 :=
  enlarge_residue (n:=17) (ws:=words23100) level23100 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words392700 : List (List Nat) := [[], [13, 13, 43, 43, 421], [67, 271, 439, 487], [13, 151, 229, 463], [41, 71, 101, 191], [47, 149, 241, 487], [37, 47, 71, 229], [37, 137, 421, 449], [23, 23, 79, 239, 449], [31, 223, 383, 419], [23, 47, 97, 109, 277], [89, 197, 263, 419], [23, 73, 191, 409], [23, 23, 41, 67, 227], [71, 73, 277, 311], [103, 109, 211, 433], [13, 59, 197, 499], [13, 13, 29, 47, 283]]
theorem level7461300 : Covers 7461300 gs 7461300 :=
  enlarge_residue (n:=19) (ws:=words392700) level392700 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 7461300 500 = true := check_of_cover (by decide) level7461300
#print axioms fallback
end Q7461300
namespace Q7472010
def allowed : List Nat := [11, 19, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 229, 239, 241, 251, 257, 263, 271, 277, 281, 293, 311, 313, 331, 337, 347, 349, 353, 373, 379, 389, 397, 401, 421, 461, 463, 467, 479, 487, 491, 499]
abbrev gs := gensFor 7472010 500 7472010
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 7472010 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 7472010 gs 2 :=
  enlarge_residue (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [11]]
theorem level6 : Covers 7472010 gs 6 :=
  enlarge_residue (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [37], [43], [19]]
theorem level30 : Covers 7472010 gs 30 :=
  enlarge_residue (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [59, 59], [83, 137], [151], [79, 139], [37, 73], [29, 29], [29, 149], [11, 41], [11, 491], [61], [19, 109], [211], [19, 349], [11, 251], [19, 19], [47, 113], [11, 131], [43, 127], [11, 11], [11, 461], [41, 101], [271], [11, 11, 31], [421], [31, 31], [31], [89, 89], [11, 101], [181], [53, 107], [331], [37, 103], [43, 67], [11, 311], [47, 53], [11, 191], [19, 139], [241], [11, 71], [19, 379], [61, 151]]
theorem level1470 : Covers 7472010 gs 1470 :=
  enlarge_residue (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1470 : List (List Nat) := [[], [127, 463], [163, 487], [11, 401], [67, 373], [199, 229], [29, 59, 61], [41, 251], [151, 331], [101, 131], [61, 241], [103, 157]]
theorem level19110 : Covers 7472010 gs 19110 :=
  enlarge_residue (n:=13) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words19110 : List (List Nat) := [[], [79, 149, 401], [19, 31, 97, 97], [41, 59, 79], [19, 41, 43, 263], [83, 373, 479], [11, 67, 79, 107], [11, 11, 11, 43, 197], [47, 47, 73, 73], [29, 53, 373], [19, 47, 107], [79, 313, 313], [67, 101, 353], [11, 29, 43, 163], [19, 101, 239], [11, 19, 71, 349]]
theorem level324870 : Covers 7472010 gs 324870 :=
  enlarge_residue (n:=17) (ws:=words19110) level19110 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words324870 : List (List Nat) := [[], [19, 61, 61, 101, 149], [11, 11, 11, 11, 179, 179], [29, 37, 271, 467], [11, 11, 41, 241, 491], [53, 179, 263, 491], [29, 59, 61, 127, 463], [71, 107, 277, 379], [127, 487, 499], [151, 257, 293], [73, 83, 89, 107, 353], [79, 173, 199, 347], [37, 41, 109, 167], [19, 79, 157, 193], [167, 173, 239, 389], [97, 97, 197, 197], [59, 73, 193, 281], [97, 167, 223, 293], [41, 73, 107, 211], [11, 19, 331, 479], [11, 31, 47, 373, 421], [101, 239, 337, 397]]
theorem level7472010 : Covers 7472010 gs 7472010 :=
  enlarge_residue (n:=23) (ws:=words324870) level324870 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 7472010 500 = true := check_of_cover (by decide) level7472010
#print axioms fallback
end Q7472010
namespace Q7597590
def allowed : List Nat := [17, 19, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 263, 269, 271, 277, 281, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491]
abbrev gs := gensFor 7597590 501 7597590
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 7597590 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 7597590 gs 2 :=
  enlarge_residue (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [17]]
theorem level6 : Covers 7597590 gs 6 :=
  enlarge_residue (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [37], [43], [19]]
theorem level30 : Covers 7597590 gs 30 :=
  enlarge_residue (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [331], [31], [151], [61], [181]]
theorem level210 : Covers 7597590 gs 210 :=
  enlarge_residue (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[], [37, 193], [17, 89, 127], [41, 149, 199], [163, 487], [41, 251], [229, 409], [151, 331], [239, 239], [179, 359], [37, 47, 89], [71, 491], [47, 353], [157, 313], [43, 127], [211, 421], [163, 277], [17, 67, 269], [79, 109], [53, 79, 113], [233, 347], [31, 109, 199], [41, 461], [59, 103, 113], [19, 409], [47, 71, 73], [47, 47, 79], [19, 199], [67, 163], [31, 31, 151], [29, 239], [251, 461], [31, 83, 107], [17, 173], [19, 59, 281], [89, 479], [41, 41, 211], [17, 17, 109], [101, 131], [401, 431], [461, 461], [17, 59, 67], [167, 293], [59, 89], [103, 367], [17, 43, 131], [149, 179], [31, 271], [17, 61, 113], [17, 71, 103], [17, 31, 263], [41, 71, 181], [421], [17, 97, 359], [61, 241], [19, 67, 97], [73, 397], [227, 383], [19, 19, 331], [67, 373], [83, 167], [17, 79, 167], [107, 263], [137, 443], [17, 97, 149], [17, 107, 139], [307, 433], [29, 449], [199, 229], [31, 61], [103, 157], [17, 47, 379], [71, 71], [251, 251], [139, 139], [17, 101, 193], [19, 83, 263], [131, 311], [31, 59, 179], [19, 131, 359], [29, 61, 269], [211], [181, 181], [43, 337], [97, 223], [19, 59, 71], [29, 73, 173], [223, 307], [421, 421], [17, 383], [29, 139, 251], [17, 31, 53], [19, 67, 307], [53, 317], [89, 269], [53, 107], [17, 19, 197], [71, 281], [41, 41], [19, 43, 73], [139, 349], [19, 29, 101], [193, 457], [211, 211], [29, 29], [127, 463], [19, 131, 149], [113, 197], [37, 109, 127], [199, 439]]
theorem level25410 : Covers 7597590 gs 25410 :=
  enlarge_residue (n:=121) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words25410 : List (List Nat) := [[], [101, 179, 409], [19, 19, 127, 373], [31, 59, 389], [37, 131, 173], [29, 29, 79, 109], [17, 19, 41, 307], [59, 89, 421], [107, 191, 373], [17, 53, 59, 239], [53, 83, 439], [59, 227, 277]]
theorem level330330 : Covers 7597590 gs 330330 :=
  enlarge_residue (n:=13) (ws:=words25410) level25410 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words330330 : List (List Nat) := [[], [73, 281, 467], [53, 179, 229, 397], [17, 47, 53, 199, 227], [41, 53, 53, 73, 113], [31, 31, 37, 109, 277], [31, 229, 271, 409], [31, 103, 173, 479], [41, 97, 109, 317], [19, 47, 67, 107, 163], [109, 151, 233, 233], [31, 31, 41, 131, 331], [59, 293, 347, 389], [41, 71, 101, 191], [19, 43, 43, 79, 229], [43, 149, 193, 491], [19, 139, 383, 467], [41, 67, 103, 193, 317], [17, 19, 163, 389], [131, 179, 419, 491], [17, 71, 79, 97], [41, 241, 271, 461]]
theorem level7597590 : Covers 7597590 gs 7597590 :=
  enlarge_residue (n:=23) (ws:=words330330) level330330 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 7597590 501 = true := check_of_cover (by decide) level7597590
#print axioms fallback
end Q7597590
namespace Q7657650
def allowed : List Nat := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 83, 97, 101, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 199, 223, 229, 239, 241, 251, 257, 271, 283, 307, 311, 317, 337, 347, 379, 383, 397, 401, 409, 419, 431, 433, 439, 461, 467, 499]
abbrev gs := gensFor 7657650 502 7657650
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 7657650 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 7657650 gs 2 :=
  enlarge_residue (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [29], [31], [23], [43], [53]]
theorem level18 : Covers 7657650 gs 18 :=
  enlarge_residue (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[], [127], [19, 37], [379], [181], [307], [433], [109], [19, 19], [37], [163], [29, 41], [31, 61], [23, 29], [23, 191], [19], [271], [397], [73], [199]]
theorem level450 : Covers 7657650 gs 450 :=
  enlarge_residue (n:=25) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words450 : List (List Nat) := [[], [127, 163], [43, 157], [47, 383], [19, 379], [37, 73]]
theorem level3150 : Covers 7657650 gs 3150 :=
  enlarge_residue (n:=7) (ws:=words450) level450 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3150 : List (List Nat) := [[], [23, 41, 157], [41, 461], [251, 251], [23, 137], [41, 67, 383], [19, 179, 251], [23, 61, 467], [19, 23, 173], [23, 47, 271]]
theorem level34650 : Covers 7657650 gs 34650 :=
  enlarge_residue (n:=11) (ws:=words3150) level3150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words34650 : List (List Nat) := [[], [19, 131, 131, 139], [19, 23, 193, 311], [29, 431, 499], [29, 67, 107], [83, 241, 317], [19, 29, 31, 71], [47, 83, 151], [131, 149, 229], [19, 47, 59, 73], [19, 19, 167, 173], [37, 37, 61, 139]]
theorem level450450 : Covers 7657650 gs 450450 :=
  enlarge_residue (n:=13) (ws:=words34650) level34650 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words450450 : List (List Nat) := [[], [37, 139, 163, 439], [53, 97, 113, 397], [43, 191, 283, 419], [19, 109, 173, 347], [29, 31, 31, 43, 53], [97, 223, 239, 239], [23, 41, 53, 71, 139], [101, 223, 337, 401], [61, 137, 149, 157], [23, 61, 83, 499], [19, 59, 257, 283], [19, 41, 41, 409], [29, 37, 97, 149, 229], [113, 139, 167, 379], [61, 139, 181, 199]]
theorem level7657650 : Covers 7657650 gs 7657650 :=
  enlarge_residue (n:=17) (ws:=words450450) level450450 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 7657650 502 = true := check_of_cover (by decide) level7657650
#print axioms fallback
end Q7657650
namespace Q7837830
def allowed : List Nat := [17, 19, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 199, 211, 227, 229, 233, 239, 241, 257, 263, 269, 271, 277, 281, 283, 307, 311, 313, 317, 337, 347, 349, 353, 359, 367, 383, 389, 401, 409, 419, 431, 433, 443, 461, 463, 467, 479, 487, 491, 499]
abbrev gs := gensFor 7837830 503 7837830
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 7837830 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 7837830 gs 2 :=
  enlarge_residue (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [83], [31], [59], [61], [89], [37], [173], [67], [41], [43], [17], [19], [47], [103], [23], [79], [53]]
theorem level54 : Covers 7837830 gs 54 :=
  enlarge_residue (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words54 : List (List Nat) := [[], [487], [163], [109]]
theorem level270 : Covers 7837830 gs 270 :=
  enlarge_residue (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words270 : List (List Nat) := [[], [97, 103], [23, 47], [23, 317], [271], [37, 73]]
theorem level1890 : Covers 7837830 gs 1890 :=
  enlarge_residue (n:=7) (ws:=words270) level270 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1890 : List (List Nat) := [[], [19, 71, 269], [41, 461], [157, 313], [103, 367], [53, 107], [23, 31, 167], [19, 199], [101, 131], [31, 61]]
theorem level20790 : Covers 7837830 gs 20790 :=
  enlarge_residue (n:=11) (ws:=words1890) level1890 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words20790 : List (List Nat) := [[], [17, 61, 73, 131], [23, 23, 263, 263], [97, 181, 463], [43, 157, 271], [83, 241, 317], [173, 229, 233], [89, 281, 409], [131, 149, 229], [23, 211, 347], [23, 43, 79, 401], [73, 167, 191]]
theorem level270270 : Covers 7837830 gs 270270 :=
  enlarge_residue (n:=13) (ws:=words20790) level20790 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words270270 : List (List Nat) := [[], [283, 311, 347], [47, 73, 173, 367], [19, 19, 73, 109, 433], [53, 53, 167, 227], [97, 127, 311, 359], [47, 101, 167, 419], [19, 31, 149, 211, 431], [31, 167, 277, 389], [31, 41, 71, 103, 307], [61, 139, 181, 199], [19, 109, 173, 347], [31, 103, 173, 479], [17, 19, 37, 257, 313], [127, 163, 239, 389], [19, 37, 67, 241], [17, 23, 103, 131, 467], [47, 211, 211, 353], [19, 47, 67, 107, 163], [43, 53, 53, 53, 491], [23, 41, 53, 71, 139], [19, 23, 23, 23, 43, 59], [17, 17, 41, 479], [23, 23, 151, 179, 281], [17, 137, 233, 383], [23, 61, 83, 499], [107, 127, 179], [59, 337, 349, 443]]
theorem level7837830 : Covers 7837830 gs 7837830 :=
  enlarge_residue (n:=29) (ws:=words270270) level270270 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 7837830 503 = true := check_of_cover (by decide) level7837830
#print axioms fallback
end Q7837830
namespace Q7777770
def allowed : List Nat := [17, 19, 23, 29, 31, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 227, 229, 233, 241, 251, 257, 271, 277, 281, 283, 293, 307, 313, 317, 331, 337, 347, 349, 353, 367, 373, 379, 383, 389, 397, 409, 419, 421, 433, 439, 449, 457, 463, 467, 479, 487, 499, 503]
abbrev gs := gensFor 7777770 503 7777770
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 7777770 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 7777770 gs 2 :=
  enlarge_residue (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [17]]
theorem level6 : Covers 7777770 gs 6 :=
  enlarge_residue (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [67], [43], [19]]
theorem level30 : Covers 7777770 gs 30 :=
  enlarge_residue (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [59, 59], [23, 47], [151], [79, 139], [43, 97], [29, 29], [29, 149], [17, 113], [23, 107], [61], [19, 109], [211], [19, 349], [71, 101], [19, 19], [17, 53], [41, 71], [43, 127], [23, 197], [31, 211], [41, 101], [271], [23, 227], [421], [31, 31], [31], [17, 293], [29, 89], [181], [53, 107], [331], [43, 157], [17, 83], [67, 73], [47, 53], [71, 71], [19, 139], [241], [61, 61], [19, 379], [17, 23]]
theorem level1470 : Covers 7777770 gs 1470 :=
  enlarge_residue (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1470 : List (List Nat) := [[], [17, 31, 53], [193, 457], [17, 173], [61, 241], [41, 251], [109, 499], [151, 331], [101, 131], [67, 373]]
theorem level16170 : Covers 7777770 gs 16170 :=
  enlarge_residue (n:=11) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words16170 : List (List Nat) := [[], [109, 131, 419], [19, 47, 79, 113], [233, 347], [83, 293, 379], [83, 199, 233], [41, 47, 193], [139, 349], [53, 107, 211], [59, 251, 499], [43, 53, 149], [103, 157]]
theorem level210210 : Covers 7777770 gs 210210 :=
  enlarge_residue (n:=13) (ws:=words16170) level16170 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210210 : List (List Nat) := [[], [19, 23, 211, 383], [43, 61, 191, 467], [103, 103, 157, 157], [17, 31, 53, 127, 463], [79, 113, 127, 389], [163, 163, 193, 193], [23, 31, 73, 149, 421], [43, 43, 137, 317], [23, 43, 79, 257, 433], [61, 167, 173, 271], [31, 67, 211, 283], [19, 29, 71, 163, 397], [17, 281, 331, 433], [31, 181, 193, 277], [113, 139, 293, 421], [19, 61, 127, 457], [17, 71, 79, 97], [17, 17, 41, 479], [79, 157, 181, 337], [19, 31, 41, 73, 233], [17, 17, 19, 19, 23, 53], [53, 179, 229, 397], [59, 59, 83, 227], [19, 23, 61, 107, 109], [47, 47, 73, 73], [23, 59, 61, 193], [53, 137, 227, 503], [67, 89, 103, 179], [47, 149, 241, 487], [43, 109, 307, 439], [17, 19, 109, 277, 389], [17, 23, 71, 191, 241], [197, 409, 467], [313, 353, 449], [23, 23, 157, 367]]
theorem level7777770 : Covers 7777770 gs 7777770 :=
  enlarge_residue (n:=37) (ws:=words210210) level210210 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 7777770 503 = true := check_of_cover (by decide) level7777770
#print axioms fallback
end Q7777770
namespace Q7936110
def allowed : List Nat := [11, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 223, 229, 239, 241, 251, 257, 263, 271, 281, 283, 293, 311, 313, 347, 353, 359, 379, 383, 397, 433, 461, 463, 479, 487, 491]
abbrev gs := gensFor 7936110 504 7936110
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 7936110 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 7936110 gs 2 :=
  enlarge_residue (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [29], [31], [59], [61], [89], [37], [11], [67], [41], [43], [71], [73], [47], [103], [23], [79], [53]]
theorem level54 : Covers 7936110 gs 54 :=
  enlarge_residue (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words54 : List (List Nat) := [[], [487], [163], [109]]
theorem level270 : Covers 7936110 gs 270 :=
  enlarge_residue (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words270 : List (List Nat) := [[], [29, 149], [23, 47], [11, 491], [271], [37, 73]]
theorem level1890 : Covers 7936110 gs 1890 :=
  enlarge_residue (n:=7) (ws:=words270) level270 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1890 : List (List Nat) := [[], [179, 359], [53, 107], [11, 11, 11, 71], [29, 67, 107], [31, 61], [257, 353], [11, 23, 127], [23, 47, 271], [101, 131], [29, 37, 347], [41, 461]]
theorem level24570 : Covers 7936110 gs 24570 :=
  enlarge_residue (n:=13) (ws:=words1890) level1890 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24570 : List (List Nat) := [[], [53, 83, 229], [107, 127, 179], [11, 23, 79, 193], [167, 281, 433], [41, 47, 137, 239], [37, 61, 109, 157], [59, 229, 491], [11, 47, 71, 83], [11, 37, 149, 487], [157, 313], [31, 173, 197], [29, 73, 383], [11, 29, 43, 163], [79, 461, 479], [79, 283, 433]]
theorem level417690 : Covers 7936110 gs 417690 :=
  enlarge_residue (n:=17) (ws:=words24570) level24570 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words417690 : List (List Nat) := [[], [139, 181, 293, 293], [23, 29, 43, 149, 359], [11, 23, 113, 113, 463], [23, 37, 53, 61, 397], [31, 107, 263, 271], [11, 11, 41, 97, 263], [37, 67, 103, 283], [31, 53, 313, 359], [67, 127, 199, 241], [11, 11, 149, 229, 251], [311, 353, 487], [103, 157, 281, 281], [11, 23, 31, 31, 67], [11, 11, 43, 59, 83], [97, 167, 223, 293], [163, 179, 191, 193], [47, 109, 293, 379]]
theorem level7936110 : Covers 7936110 gs 7936110 :=
  enlarge_residue (n:=19) (ws:=words417690) level417690 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 7936110 504 = true := check_of_cover (by decide) level7936110
#print axioms fallback
end Q7936110
namespace Q7987980
def allowed : List Nat := [17, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 233, 239, 241, 251, 257, 263, 271, 283, 293, 313, 317, 331, 337, 353, 359, 379, 389, 401, 419, 421, 431, 433, 449, 457, 463, 487, 491]
abbrev gs := gensFor 7987980 505 7987980
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 7987980 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[], [23]]
theorem level4 : Covers 7987980 gs 4 :=
  enlarge_residue (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[], [17]]
theorem level12 : Covers 7987980 gs 12 :=
  enlarge_residue (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[], [37], [73], [109]]
theorem level60 : Covers 7987980 gs 60 :=
  enlarge_residue (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[], [59, 59], [23, 47], [53, 197], [79, 139], [37, 73], [29, 29], [29, 149], [17, 113], [23, 107], [61], [47, 263], [41, 41], [61, 181], [37, 313], [79, 79], [17, 53], [31, 331], [43, 127], [17, 353], [31, 211], [41, 101], [31, 151], [23, 227], [421], [31, 31], [89, 149], [17, 293], [29, 89], [181], [37, 193], [71, 191], [59, 239], [43, 67], [71, 131], [17, 233], [71, 71], [73, 157], [241], [61, 61], [103, 127], [53, 257]]
theorem level2940 : Covers 7987980 gs 2940 :=
  enlarge_residue (n:=49) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2940 : List (List Nat) := [[], [17, 47, 379], [193, 457], [17, 173], [61, 241], [127, 463], [61, 67, 223], [151, 331], [41, 59, 79], [37, 59, 167]]
theorem level32340 : Covers 7987980 gs 32340 :=
  enlarge_residue (n:=11) (ws:=words2940) level2940 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words32340 : List (List Nat) := [[], [109, 131, 419], [131, 293, 487], [31, 59, 389], [83, 293, 379], [83, 199, 233], [29, 83, 113, 251], [17, 31, 179, 337], [53, 107, 211], [17, 43, 61, 491], [131, 181, 431], [73, 167, 191]]
theorem level420420 : Covers 7987980 gs 420420 :=
  enlarge_residue (n:=13) (ws:=words32340) level32340 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420420 : List (List Nat) := [[], [137, 139, 359, 433], [17, 71, 79, 97], [37, 131, 139, 317], [37, 73, 79, 199], [47, 149, 241, 487], [47, 47, 73, 73], [43, 43, 137, 317], [41, 53, 73, 257, 257], [313, 353, 449], [61, 167, 173, 271], [29, 29, 71, 107, 193], [73, 89, 193, 401], [31, 67, 211, 283], [37, 101, 109, 257], [157, 179, 353, 379], [29, 67, 79, 127, 239], [17, 31, 101, 173, 431]]
theorem level7987980 : Covers 7987980 gs 7987980 :=
  enlarge_residue (n:=19) (ws:=words420420) level420420 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 7987980 505 = true := check_of_cover (by decide) level7987980
#print axioms fallback
end Q7987980
namespace Q8168160
def allowed : List Nat := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 151, 157, 167, 173, 181, 191, 193, 199, 227, 233, 239, 251, 257, 269, 277, 281, 283, 293, 311, 317, 331, 353, 359, 373, 383, 389, 401, 439, 457, 461, 463, 467, 487, 503]
abbrev gs := gensFor 8168160 506 8168160
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 8168160 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[], [67], [37], [71], [41], [43], [109], [47], [113], [19], [53], [23], [89], [59], [29], [31]]
theorem level32 : Covers 8168160 gs 32 :=
  enlarge_residue (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words32 : List (List Nat) := [[], [257]]
theorem level96 : Covers 8168160 gs 96 :=
  enlarge_residue (n:=3) (ws:=words32) level32 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words96 : List (List Nat) := [[], [97], [193], [47, 47]]
theorem level480 : Covers 8168160 gs 480 :=
  enlarge_residue (n:=5) (ws:=words96) level96 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words480 : List (List Nat) := [[], [31, 31], [97, 193], [43, 67], [23, 167], [41, 281]]
theorem level3360 : Covers 8168160 gs 3360 :=
  enlarge_residue (n:=7) (ws:=words480) level480 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3360 : List (List Nat) := [[], [19, 71, 269], [19, 29, 311], [53, 317], [167, 503], [31, 53, 227], [29, 73, 173], [23, 61, 467], [239, 239], [199, 439]]
theorem level36960 : Covers 8168160 gs 36960 :=
  enlarge_residue (n:=11) (ws:=words3360) level3360 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36960 : List (List Nat) := [[], [19, 19, 41, 73, 137], [181, 317, 353], [37, 37, 157, 157], [89, 109, 461], [29, 103, 137, 139], [89, 97, 137], [151, 193, 487], [19, 19, 59, 59], [79, 193, 463], [23, 101, 131, 137], [73, 167, 191]]
theorem level480480 : Covers 8168160 gs 480480 :=
  enlarge_residue (n:=13) (ws:=words36960) level36960 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words480480 : List (List Nat) := [[], [37, 127, 173, 383], [19, 61, 127, 457], [79, 281, 283, 293], [29, 31, 151, 269], [29, 41, 199, 331], [29, 71, 227, 257], [41, 97, 109, 317], [29, 59, 79, 107, 227], [23, 29, 53, 151, 401], [113, 331, 359, 373], [31, 167, 277, 389], [29, 131, 251, 389], [41, 233, 257, 401], [61, 61, 101, 101], [127, 137, 359]]
theorem level8168160 : Covers 8168160 gs 8168160 :=
  enlarge_residue (n:=17) (ws:=words480480) level480480 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 8168160 506 = true := check_of_cover (by decide) level8168160
#print axioms fallback
end Q8168160
namespace Q8207430
def allowed : List Nat := [13, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 383, 389, 397, 401, 409, 421, 431, 439, 443, 449, 457, 461, 479, 487, 491, 503]
abbrev gs := gensFor 8207430 506 8207430
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 8207430 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 8207430 gs 2 :=
  enlarge_residue (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [23]]
theorem level6 : Covers 8207430 gs 6 :=
  enlarge_residue (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [37], [13], [79]]
theorem level30 : Covers 8207430 gs 30 :=
  enlarge_residue (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [331], [31], [151], [61], [181]]
theorem level210 : Covers 8207430 gs 210 :=
  enlarge_residue (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[], [37, 193], [13, 37, 241], [13, 173, 179], [23, 137], [41, 251], [229, 409], [151, 331], [239, 239], [179, 359], [13, 61, 67], [71, 491], [47, 353], [157, 313], [43, 127], [211, 421], [163, 277], [13, 43, 139], [79, 109], [23, 41, 367], [233, 347], [13, 29, 503], [41, 461], [13, 107, 311], [167, 503], [13, 31, 37], [47, 47, 79], [29, 31, 89], [67, 163], [31, 31, 151], [29, 239], [251, 461], [31, 83, 107], [47, 97, 179], [23, 37, 191], [89, 479], [41, 41, 211], [191, 431], [101, 131], [401, 431], [461, 461], [23, 23, 79], [167, 293], [59, 89], [103, 367], [41, 103, 137], [13, 97], [31, 271], [13, 193, 229], [13, 97, 421], [37, 43, 151], [41, 71, 181], [421], [23, 89, 103], [61, 241], [29, 53, 163], [73, 397], [227, 383], [31, 61, 211], [67, 373], [83, 167], [23, 41, 157], [107, 263], [137, 443], [43, 71, 197], [13, 73, 79], [13, 29, 83], [29, 449], [199, 229], [31, 61], [103, 157], [41, 131, 151], [71, 71], [251, 251], [139, 139], [23, 67, 281], [47, 107, 229], [131, 311], [31, 59, 179], [13, 23, 269], [29, 61, 269], [211], [181, 181], [43, 337], [97, 223], [13, 41, 197], [13, 53, 89], [13, 23, 59], [421, 421], [137, 233], [29, 139, 251], [59, 97, 107], [13, 101, 317], [53, 317], [89, 269], [53, 107], [29, 41, 139], [71, 281], [41, 41], [13, 29, 293], [139, 349], [23, 61, 257], [193, 457], [211, 211], [29, 29], [23, 347], [23, 47, 61], [113, 197], [13, 307], [199, 439]]
theorem level25410 : Covers 8207430 gs 25410 :=
  enlarge_residue (n:=121) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words25410 : List (List Nat) := [[], [59, 227, 277], [47, 347, 349], [29, 29, 79, 109], [89, 109, 461], [37, 131, 173], [31, 31, 127, 193], [59, 89, 421], [13, 23, 199, 281], [13, 23, 167, 487], [13, 37, 271, 331], [31, 137, 353], [29, 37, 181, 227], [31, 59, 389], [43, 157, 271], [89, 211, 479]]
theorem level431970 : Covers 8207430 gs 431970 :=
  enlarge_residue (n:=17) (ws:=words25410) level25410 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words431970 : List (List Nat) := [[], [53, 71, 211, 457], [29, 43, 47, 199], [29, 163, 277, 449], [41, 71, 101, 191], [79, 239, 257, 313], [43, 97, 97, 137, 149], [109, 167, 241, 347], [163, 173, 199, 431], [101, 313, 353, 439], [13, 23, 37, 107, 181], [83, 89, 157, 349], [61, 83, 103, 103, 113], [53, 61, 97, 281], [13, 13, 47, 197, 241], [23, 23, 61, 103, 193], [47, 67, 83, 97, 139], [53, 227, 251, 431]]
theorem level8207430 : Covers 8207430 gs 8207430 :=
  enlarge_residue (n:=19) (ws:=words431970) level431970 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 8207430 506 = true := check_of_cover (by decide) level8207430
#print axioms fallback
end Q8207430
namespace Q8128890
def allowed : List Nat := [13, 19, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 139, 149, 151, 157, 163, 173, 179, 191, 193, 197, 199, 211, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 281, 293, 307, 311, 313, 317, 331, 347, 349, 359, 367, 383, 397, 409, 431, 439, 443, 457, 461, 467, 487]
abbrev gs := gensFor 8128890 506 8128890
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 8128890 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 8128890 gs 2 :=
  enlarge_residue (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [29], [31], [59], [61], [89], [37], [173], [13], [41], [43], [71], [19], [47], [103], [131], [79], [53]]
theorem level54 : Covers 8128890 gs 54 :=
  enlarge_residue (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words54 : List (List Nat) := [[], [487], [163], [109]]
theorem level270 : Covers 8128890 gs 270 :=
  enlarge_residue (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words270 : List (List Nat) := [[], [29, 149], [43, 157], [73, 307], [271], [37, 73]]
theorem level1890 : Covers 8128890 gs 1890 :=
  enlarge_residue (n:=7) (ws:=words270) level270 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1890 : List (List Nat) := [[], [19, 71, 269], [41, 461], [157, 313], [103, 367], [53, 107], [53, 53, 109], [19, 199], [101, 131], [31, 61]]
theorem level20790 : Covers 8128890 gs 20790 :=
  enlarge_residue (n:=11) (ws:=words1890) level1890 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words20790 : List (List Nat) := [[], [83, 241, 317], [107, 127, 179], [13, 43, 59, 191], [41, 73, 109, 263], [13, 31, 47, 461], [131, 149, 229], [29, 67, 107], [37, 37, 89, 251], [13, 43, 211, 349], [67, 233, 281], [37, 41, 79, 467], [29, 73, 383], [13, 13, 89, 311], [43, 157, 271], [31, 31, 61, 61]]
theorem level353430 : Covers 8128890 gs 353430 :=
  enlarge_residue (n:=17) (ws:=words20790) level20790 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words353430 : List (List Nat) := [[], [13, 31, 43, 109, 151], [29, 29, 41, 41], [31, 67, 439, 457], [19, 139, 281, 431], [29, 43, 47, 199], [29, 37, 191, 457], [73, 239, 347, 409], [13, 13, 13, 13, 239, 239], [97, 113, 157, 443], [19, 97, 269, 293], [31, 59, 257, 397], [41, 101, 101, 103, 107], [29, 83, 227, 359], [19, 31, 41, 53, 103], [13, 13, 271, 409], [13, 13, 47, 197, 241], [37, 47, 71, 229], [47, 59, 67, 331], [19, 61, 67, 487], [13, 13, 59, 193, 227], [43, 127, 349, 349]]
theorem level8128890 : Covers 8128890 gs 8128890 :=
  enlarge_residue (n:=23) (ws:=words353430) level353430 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 8128890 506 = true := check_of_cover (by decide) level8128890
#print axioms fallback
end Q8128890
namespace Q8288280
def allowed : List Nat := [17, 19, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 181, 191, 193, 197, 199, 223, 227, 229, 233, 239, 251, 257, 263, 269, 271, 277, 283, 331, 337, 347, 349, 353, 367, 373, 379, 383, 389, 397, 401, 431, 443, 461, 487, 499]
abbrev gs := gensFor 8288280 507 8288280
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 8288280 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[], [19], [29], [31]]
theorem level8 : Covers 8288280 gs 8 :=
  enlarge_residue (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[], [137], [193], [41], [97], [17]]
theorem level72 : Covers 8288280 gs 72 :=
  enlarge_residue (n:=9) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words72 : List (List Nat) := [[], [19, 163], [73], [17, 17]]
theorem level360 : Covers 8288280 gs 360 :=
  enlarge_residue (n:=5) (ws:=words72) level72 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words360 : List (List Nat) := [[], [29, 149], [97, 193], [19, 19], [31, 151], [17, 233]]
theorem level2520 : Covers 8288280 gs 2520 :=
  enlarge_residue (n:=7) (ws:=words360) level360 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2520 : List (List Nat) := [[], [149, 389], [71, 71], [251, 251], [103, 367], [17, 43, 131], [347, 443], [37, 73, 181], [277, 373], [31, 103, 337]]
theorem level27720 : Covers 8288280 gs 27720 :=
  enlarge_residue (n:=11) (ws:=words2520) level2520 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words27720 : List (List Nat) := [[], [227, 239, 397], [17, 17, 233, 233], [29, 431, 499], [43, 157, 271], [29, 103, 137, 139], [83, 109, 383], [17, 31, 263], [31, 181, 331], [29, 29, 41, 41], [19, 31, 89, 101], [73, 167, 191]]
theorem level360360 : Covers 8288280 gs 360360 :=
  enlarge_residue (n:=13) (ws:=words27720) level27720 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words360360 : List (List Nat) := [[], [19, 29, 67, 137, 229], [17, 17, 41, 41, 47, 47], [79, 157, 227, 401], [127, 149, 223, 269], [37, 251, 347, 349], [47, 47, 331, 379], [37, 37, 487, 487], [59, 59, 83, 227], [83, 139, 269, 397], [17, 137, 389, 461], [109, 113, 199, 227], [29, 29, 61, 131, 191], [17, 43, 79, 107, 367], [41, 41, 61, 197, 353], [17, 17, 59, 61, 431], [53, 97, 113, 397], [19, 137, 251, 337], [31, 167, 277, 389], [19, 31, 71, 109, 191], [41, 233, 257, 401], [47, 103, 227, 283]]
theorem level8288280 : Covers 8288280 gs 8288280 :=
  enlarge_residue (n:=23) (ws:=words360360) level360360 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 8288280 507 = true := check_of_cover (by decide) level8288280
#print axioms fallback
end Q8288280
namespace Q8378370
def allowed : List Nat := [17, 19, 23, 29, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 101, 103, 107, 109, 127, 131, 137, 139, 149, 157, 163, 167, 173, 179, 181, 191, 193, 199, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 311, 313, 317, 347, 359, 367, 383, 397, 401, 409, 419, 431, 439, 457, 461, 463, 479, 487, 499, 503]
abbrev gs := gensFor 8378370 508 8378370
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 8378370 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 8378370 gs 2 :=
  enlarge_residue (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [29], [139], [59], [61], [89], [37], [173], [67], [41], [43], [17], [19], [47], [103], [23], [79], [53]]
theorem level54 : Covers 8378370 gs 54 :=
  enlarge_residue (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words54 : List (List Nat) := [[], [487], [163], [109]]
theorem level270 : Covers 8378370 gs 270 :=
  enlarge_residue (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words270 : List (List Nat) := [[], [29, 149], [23, 47], [23, 317], [271], [37, 73]]
theorem level1890 : Covers 8378370 gs 1890 :=
  enlarge_residue (n:=7) (ws:=words270) level270 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words1890 : List (List Nat) := [[], [19, 71, 269], [41, 461], [157, 313], [103, 367], [53, 107], [53, 53, 109], [19, 199], [101, 131], [179, 359]]
theorem level20790 : Covers 8378370 gs 20790 :=
  enlarge_residue (n:=11) (ws:=words1890) level1890 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words20790 : List (List Nat) := [[], [17, 61, 73, 131], [17, 19, 19, 29, 157], [29, 431, 499], [29, 67, 107], [83, 241, 317], [173, 229, 233], [89, 281, 409], [131, 149, 229], [29, 29, 41, 41], [23, 43, 79, 401], [73, 167, 191]]
theorem level270270 : Covers 8378370 gs 270270 :=
  enlarge_residue (n:=13) (ws:=words20790) level20790 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words270270 : List (List Nat) := [[], [17, 29, 61, 241, 397], [19, 109, 173, 347], [37, 59, 83, 199, 271], [17, 17, 41, 479], [29, 73, 383], [19, 239, 277, 503], [23, 61, 83, 499], [19, 37, 67, 241], [53, 127, 419, 439], [61, 137, 283, 401], [41, 41, 59, 137, 157], [43, 383, 401, 439], [61, 139, 181, 199], [23, 41, 53, 71, 139], [107, 127, 179], [53, 53, 167, 227], [29, 79, 163, 317], [19, 47, 67, 107, 163], [17, 43, 61, 139, 419], [19, 47, 103, 103, 263], [17, 137, 233, 383], [193, 251, 251, 457], [283, 311, 347], [29, 89, 313, 457], [127, 149, 223, 269], [61, 89, 233, 463], [47, 53, 53, 79, 83], [17, 19, 37, 257, 313], [37, 127, 173, 383]]
theorem level8378370 : Covers 8378370 gs 8378370 :=
  enlarge_residue (n:=31) (ws:=words270270) level270270 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 8378370 508 = true := check_of_cover (by decide) level8378370
#print axioms fallback
end Q8378370
end FM06.Lower.C8
