import FastLift
namespace FM06.Lower.C9
open FM06.Search Ankeny.Checker
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
namespace Q8558550
def allowed : List Nat := [17, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 179, 181, 193, 197, 199, 211, 223, 229, 233, 239, 241, 251, 257, 263, 271, 277, 307, 313, 317, 373, 379, 383, 397, 409, 431, 433, 439, 443, 457, 461, 467, 491, 499, 503]
abbrev gs := gensFor 8558550 509 8558550
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 8558550 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 8558550 gs 2 :=
  enlarge_residue (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [29], [31], [23], [43], [17]]
theorem level18 : Covers 8558550 gs 18 :=
  enlarge_residue (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[], [127], [41, 83], [379], [181], [307], [433], [109], [29, 59], [37], [163], [17, 17], [31, 61], [23, 29], [17, 179], [37, 37], [271], [397], [73], [199]]
theorem level450 : Covers 8558550 gs 450 :=
  enlarge_residue (n:=25) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words450 : List (List Nat) := [[], [127, 163], [43, 157], [17, 503], [17, 53], [37, 73]]
theorem level3150 : Covers 8558550 gs 3150 :=
  enlarge_residue (n:=7) (ws:=words450) level450 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3150 : List (List Nat) := [[], [23, 41, 157], [41, 461], [251, 251], [23, 137], [41, 67, 383], [29, 193, 233], [17, 17, 109], [409, 439], [23, 47, 271]]
theorem level34650 : Covers 8558550 gs 34650 :=
  enlarge_residue (n:=11) (ws:=words3150) level3150 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words34650 : List (List Nat) := [[], [17, 79, 101, 457], [23, 23, 263, 263], [29, 431, 499], [29, 67, 107], [83, 241, 317], [83, 109, 383], [17, 31, 263], [131, 149, 229], [23, 53, 53, 443], [17, 17, 71, 179], [37, 37, 61, 139]]
theorem level450450 : Covers 8558550 gs 450450 :=
  enlarge_residue (n:=13) (ws:=words34650) level34650 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words450450 : List (List Nat) := [[], [151, 223, 257, 491], [53, 97, 113, 397], [29, 31, 31, 43, 53], [17, 89, 97, 181, 211], [97, 223, 239, 239], [61, 137, 149, 157], [17, 239, 313, 379], [23, 61, 83, 499], [23, 37, 41, 83, 317], [17, 31, 127, 197, 277], [29, 71, 109, 127, 373], [61, 139, 181, 199], [113, 139, 167, 379], [17, 29, 37, 61, 151], [23, 137, 409, 439], [53, 53, 467, 467], [29, 103, 127, 179, 181]]
theorem level8558550 : Covers 8558550 gs 8558550 :=
  enlarge_residue (n:=19) (ws:=words450450) level450450 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 8558550 509 = true := check_of_cover (by decide) level8558550
#print axioms fallback
end Q8558550
namespace Q8678670
def allowed : List Nat := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509]
abbrev gs := gensFor 8678670 510 8678670
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 8678670 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 8678670 gs 2 :=
  enlarge_residue (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [23]]
theorem level6 : Covers 8678670 gs 6 :=
  enlarge_residue (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [37], [43], [19]]
theorem level30 : Covers 8678670 gs 30 :=
  enlarge_residue (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [331], [31], [151], [61], [181]]
theorem level210 : Covers 8678670 gs 210 :=
  enlarge_residue (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[], [211], [421], [59, 89], [29, 29], [53, 107], [149, 179], [19, 199], [41, 41], [31, 61]]
theorem level2310 : Covers 8678670 gs 2310 :=
  enlarge_residue (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[], [29, 239], [83, 167], [233, 347], [29, 67, 107], [37, 47, 89], [41, 47, 193], [139, 349], [419, 419], [461, 461], [173, 227], [103, 157]]
theorem level30030 : Covers 8678670 gs 30030 :=
  enlarge_residue (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[], [79, 109, 167, 503], [47, 233, 433, 457], [31, 73, 79, 103, 181], [19, 19, 23, 137, 331], [109, 113, 157, 479], [23, 179, 293, 461], [23, 47, 101, 431], [31, 61, 61, 167, 263], [47, 97, 401, 499], [29, 43, 131, 163, 271], [67, 317, 317, 487], [19, 19, 29, 59, 241], [151, 151, 367, 433], [79, 139, 347, 503], [61, 139, 181, 199], [47, 181, 283, 461], [67, 139, 167, 191], [53, 97, 113, 397], [29, 29, 37, 41, 71, 73], [43, 47, 109, 281, 349], [23, 23, 31, 101, 239], [43, 61, 191, 467], [29, 139, 157, 443], [47, 61, 131, 223], [131, 239, 263, 293], [23, 37, 97, 109, 227], [31, 157, 251, 353], [163, 163, 193, 193], [19, 293, 311, 433], [37, 37, 173, 503], [97, 257, 257, 397], [43, 61, 61, 89, 293], [109, 113, 199, 227], [31, 67, 101, 101, 103], [73, 79, 191, 353], [29, 53, 127, 137, 137], [43, 107, 151, 281], [23, 59, 61, 193], [29, 31, 53, 79, 397], [79, 127, 241, 307], [137, 241, 269, 337], [157, 179, 353, 379], [41, 59, 61, 191, 269], [47, 193, 197, 223], [79, 113, 431, 463], [211, 239, 449], [31, 37, 47, 101, 349], [29, 37, 271, 467], [19, 337, 367, 421], [37, 47, 89, 173, 227], [179, 179, 191, 191], [61, 167, 173, 271], [83, 113, 349], [23, 83, 419, 431], [19, 23, 211, 383], [19, 31, 79, 331, 331], [73, 101, 359, 373], [43, 71, 251, 307], [41, 83, 353, 509], [19, 23, 23, 127, 223], [19, 19, 19, 23, 131, 163], [53, 151, 191, 457], [23, 43, 53, 193, 331], [61, 139, 257, 257], [37, 127, 173, 383], [47, 163, 271, 281], [19, 23, 37, 47, 79, 163], [19, 199, 307, 433], [53, 151, 433, 479], [19, 23, 31, 37, 149], [19, 23, 127, 251, 499], [113, 137, 349, 439], [19, 83, 89, 89, 113], [19, 23, 71, 83, 401], [197, 409, 467], [149, 197, 293, 479], [37, 43, 151], [61, 61, 101, 101], [127, 137, 359], [37, 37, 487, 487], [83, 97, 229, 479], [73, 281, 467], [29, 107, 317, 401], [29, 37, 41, 157], [53, 73, 131, 499], [31, 103, 173, 479], [41, 97, 109, 317], [67, 73, 241, 421], [61, 137, 149, 157], [43, 67, 127, 163], [23, 269, 311, 443], [31, 181, 193, 277], [37, 149, 349, 383], [79, 157, 173, 179], [151, 151, 359, 359], [79, 211, 277, 337], [29, 79, 163, 317], [149, 179, 191, 431], [37, 47, 103, 113], [23, 37, 101, 151, 181], [29, 41, 199, 331], [19, 137, 251, 337], [313, 353, 449], [37, 101, 109, 257], [67, 73, 83, 137], [79, 89, 109, 269], [47, 73, 173, 367], [71, 103, 131, 457], [41, 47, 59, 151, 467], [19, 19, 31, 83, 347], [61, 89, 233, 463], [43, 307, 389, 509], [67, 67, 397, 397], [37, 191, 421, 443], [83, 181, 241, 257], [173, 179, 233, 311], [101, 107, 223, 421], [43, 43, 137, 317], [29, 43, 43, 97, 293], [83, 317, 379, 409], [31, 67, 211, 283], [83, 191, 233, 509], [37, 83, 103, 137, 151], [19, 31, 41, 73, 233], [29, 37, 103, 223, 233], [53, 113, 241, 409], [29, 47, 47, 53, 277], [19, 97, 277], [37, 139, 163, 439], [19, 61, 127, 457], [79, 97, 197, 311], [19, 97, 101, 103, 179], [61, 193, 331, 367], [23, 29, 79, 271, 307], [97, 127, 311, 359], [31, 37, 89, 89, 103], [41, 61, 79, 359], [283, 311, 347], [23, 31, 113, 137, 257], [19, 19, 19, 37, 37, 271], [59, 59, 83, 227], [19, 239, 277, 503], [23, 131, 167, 401], [23, 31, 233, 269, 281], [43, 89, 197, 199], [73, 353, 373, 443], [19, 41, 47, 71, 257], [19, 109, 173, 347], [37, 223, 283, 337], [89, 163, 173, 211], [67, 131, 229, 347], [53, 53, 313, 313], [23, 73, 463, 503], [19, 37, 101, 157, 251], [47, 53, 53, 79, 83], [29, 73, 383], [53, 59, 157, 379], [43, 109, 307, 439], [31, 131, 281], [19, 23, 61, 107, 109], [67, 137, 151, 239], [109, 131, 251, 379], [97, 137, 167, 457], [29, 31, 151, 269], [47, 157, 229, 311], [73, 107, 139, 239], [79, 137, 197], [19, 29, 29, 53, 293], [73, 89, 193, 401], [83, 113, 193, 313], [29, 31, 61, 61, 479], [97, 251, 277, 359], [41, 41, 103, 367], [31, 31, 37, 163], [19, 19, 71, 197, 373], [31, 43, 79, 223], [29, 29, 41, 67, 173], [23, 31, 41, 193, 499], [31, 47, 47, 113, 353], [23, 83, 409], [23, 53, 191, 389], [73, 109, 293, 431], [149, 233, 307, 439], [43, 241, 397], [163, 197, 359, 499], [29, 269, 401, 461], [23, 23, 157, 367], [31, 31, 41, 131, 331], [19, 37, 37, 107, 353], [103, 151, 307], [71, 97, 137, 229], [53, 53, 467, 467], [23, 29, 47, 61, 449], [107, 127, 179], [37, 59, 313, 389], [23, 71, 73, 151, 229], [29, 31, 31, 43, 53], [59, 113, 163, 181], [89, 89, 241, 241], [47, 47, 73, 73], [43, 47, 337, 353], [73, 79, 97, 113, 113], [251, 383, 487], [29, 131, 251, 389], [23, 29, 31, 71, 503], [113, 137, 419, 509], [23, 37, 41, 83, 317], [41, 71, 101, 191], [79, 113, 127, 389], [37, 71, 71, 83, 101], [29, 47, 109, 179, 257], [19, 83, 193, 281], [29, 103, 269, 337], [19, 41, 59, 67, 103], [37, 73, 79, 199], [47, 97, 199, 251], [23, 127, 139, 269], [31, 43, 173, 449], [31, 167, 277, 389], [29, 29, 73, 79, 223], [31, 193, 263, 419], [19, 19, 73, 109, 433], [67, 167, 257, 337], [19, 67, 181, 233, 389], [71, 79, 263, 463], [157, 227, 263, 463], [107, 257, 439], [79, 193, 271, 283], [29, 29, 71, 107, 193], [19, 139, 383, 467], [31, 71, 349, 359], [19, 19, 37, 181, 223], [59, 101, 127, 487], [37, 181, 439, 457], [67, 179, 313, 509], [19, 41, 41, 409], [53, 61, 113, 139], [37, 67, 359, 431], [31, 37, 41, 43, 71], [37, 79, 233, 449], [37, 53, 71, 181, 181], [31, 43, 61, 109, 373], [47, 101, 167, 419], [73, 137, 211, 311], [83, 139, 269, 397], [37, 107, 137, 277], [67, 79, 271, 367], [59, 509], [197, 419, 431, 467], [23, 61, 83, 499], [19, 109, 167, 191, 193], [31, 53, 107, 109, 199], [67, 131, 223, 491], [59, 113, 449, 467], [19, 31, 229, 373, 397], [101, 107, 149, 227], [149, 193, 199, 257], [59, 71, 151, 409], [19, 29, 31, 61, 103, 107], [59, 83, 173, 251], [29, 31, 41, 227, 227], [61, 199, 229, 241], [29, 89, 313, 457], [19, 227, 431, 457], [19, 43, 43, 79, 229], [19, 23, 23, 23, 43, 59], [67, 67, 251, 269], [53, 53, 167, 227], [191, 233, 263, 389], [29, 53, 61, 83, 281], [19, 37, 67, 241]]
theorem level8678670 : Covers 8678670 gs 8678670 :=
  enlarge_residue (n:=289) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 8678670 510 = true := check_of_cover (by decide) level8678670
#print axioms fallback
end Q8678670
namespace Q8708700
def allowed : List Nat := [17, 19, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 107, 109, 113, 127, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 229, 239, 241, 251, 263, 269, 271, 277, 283, 293, 307, 313, 317, 331, 337, 347, 349, 353, 373, 379, 383, 389, 397, 409, 421, 433, 439, 457, 461, 463, 467, 487, 491, 509]
abbrev gs := gensFor 8708700 510 8708700
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 8708700 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[], [19]]
theorem level4 : Covers 8708700 gs 4 :=
  enlarge_residue (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[], [17]]
theorem level12 : Covers 8708700 gs 12 :=
  enlarge_residue (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[], [277], [61, 73], [229], [181], [157], [433], [109], [61], [37], [313], [17, 17], [241], [19, 43], [193], [37, 37], [421], [97], [73], [349]]
theorem level300 : Covers 8708700 gs 300 :=
  enlarge_residue (n:=25) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words300 : List (List Nat) := [[], [47, 83], [19, 79], [37, 373], [17, 53], [37, 73]]
theorem level2100 : Covers 8708700 gs 2100 :=
  enlarge_residue (n:=7) (ws:=words300) level300 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2100 : List (List Nat) := [[], [17, 59, 67], [41, 461], [53, 317], [61, 241], [127, 463], [41, 97, 113], [31, 271], [19, 23, 173], [67, 67, 109]]
theorem level23100 : Covers 8708700 gs 23100 :=
  enlarge_residue (n:=11) (ws:=words2100) level2100 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words23100 : List (List Nat) := [[], [79, 107, 317], [31, 79, 349], [137, 179, 487], [19, 31, 31, 439], [23, 61, 67, 101], [23, 53, 379], [17, 31, 263], [43, 43, 43, 43], [109, 167, 467], [41, 211, 251], [61, 137, 293]]
theorem level300300 : Covers 8708700 gs 300300 :=
  enlarge_residue (n:=13) (ws:=words23100) level23100 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words300300 : List (List Nat) := [[], [17, 47, 79, 113, 137], [17, 31, 61, 383], [19, 23, 61, 173, 241], [89, 89, 241, 241], [97, 101, 163, 491], [31, 67, 211, 283], [41, 71, 101, 191], [19, 53, 269, 331, 337], [157, 181, 181, 313], [61, 139, 181, 199], [19, 109, 173, 347], [53, 97, 113, 397], [137, 241, 269, 337], [53, 181, 379, 383], [79, 157, 173, 179], [43, 47, 67, 83, 421], [31, 157, 251, 353], [19, 61, 127, 457], [101, 157, 239, 487], [43, 307, 389, 509], [17, 239, 313, 379], [23, 41, 79, 151, 283], [47, 193, 197, 223], [23, 137, 409, 439], [173, 199, 271, 353], [47, 149, 241, 487], [17, 17, 31, 79, 241]]
theorem level8708700 : Covers 8708700 gs 8708700 :=
  enlarge_residue (n:=29) (ws:=words300300) level300300 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 8708700 510 = true := check_of_cover (by decide) level8708700
#print axioms fallback
end Q8708700
namespace Q8978970
def allowed : List Nat := [17, 19, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 487, 491, 499, 509]
abbrev gs := gensFor 8978970 512 8978970
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 8978970 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 8978970 gs 2 :=
  enlarge_residue (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [17]]
theorem level6 : Covers 8978970 gs 6 :=
  enlarge_residue (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [37], [43], [19]]
theorem level30 : Covers 8978970 gs 30 :=
  enlarge_residue (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [331], [31], [151], [61], [181]]
theorem level210 : Covers 8978970 gs 210 :=
  enlarge_residue (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[], [211], [421], [17, 173], [29, 29], [53, 107], [149, 179], [19, 199], [41, 41], [31, 61]]
theorem level2310 : Covers 8978970 gs 2310 :=
  enlarge_residue (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[], [29, 239], [83, 167], [31, 61, 67, 373], [223, 269, 443], [107, 277, 449], [19, 29, 31, 71], [139, 349], [29, 311, 439], [31, 31, 61, 61], [131, 181, 431], [43, 101, 467], [107, 127, 179], [59, 263, 283], [19, 31, 229, 241], [73, 73, 107, 107], [67, 331, 463], [277, 337, 499], [31, 31, 127, 193], [17, 31, 263], [43, 83, 113, 223], [109, 199, 241], [17, 17, 71, 179], [149, 311, 349], [79, 137, 197], [211, 359, 389], [157, 337, 439], [41, 41, 43, 127], [29, 67, 107], [131, 131, 331], [233, 257, 271], [101, 109, 269], [37, 71, 83, 241], [29, 29, 41, 41], [97, 139, 337], [29, 71, 73, 103], [17, 313, 491], [97, 229, 487], [19, 389, 461], [109, 191, 239], [127, 167, 419], [127, 211, 463], [17, 17, 139, 241], [19, 59, 151, 191], [41, 191, 241], [19, 47, 59, 73], [43, 53, 149], [79, 233, 443], [31, 131, 281], [101, 179, 409], [41, 197, 433], [29, 431, 499], [151, 227, 353], [211, 211, 421], [89, 97, 137], [97, 113, 251], [53, 107, 211], [79, 193, 463], [173, 227], [53, 317, 421], [47, 47, 73, 73], [17, 173, 421], [31, 79, 349], [233, 347], [31, 277, 283], [83, 241, 317], [17, 103, 281], [223, 223, 379], [271, 313, 457], [167, 277, 509], [83, 223, 239], [131, 139, 179], [83, 113, 349], [89, 103, 443], [19, 47, 79, 113], [37, 37, 157, 157], [89, 109, 461], [17, 31, 31, 83], [19, 29, 167, 193], [47, 83, 151], [97, 173, 431], [461, 461], [41, 211, 251], [47, 347, 349], [37, 43, 151], [31, 37, 37, 199], [29, 137, 457], [17, 17, 163, 163], [43, 157, 271], [67, 113, 191], [67, 79, 127], [47, 229, 317], [31, 181, 331], [109, 167, 467], [17, 19, 149, 193], [173, 251, 277], [31, 31, 37, 163], [79, 107, 317], [17, 19, 53, 499], [47, 127, 157, 197], [97, 167, 239], [41, 389, 439], [41, 47, 193], [19, 127, 157], [17, 47, 173, 353], [17, 41, 311, 353], [29, 31, 67, 227], [103, 157], [59, 509], [19, 193, 223], [29, 241, 509], [67, 307, 439], [37, 131, 173], [43, 43, 61, 409], [383, 397, 401], [89, 281, 409], [29, 61, 269], [73, 139, 163], [29, 43, 107, 109], [31, 37, 433], [19, 97, 277], [109, 131, 419], [19, 233, 383], [29, 43, 113], [83, 397, 431], [37, 47, 89], [43, 139, 223], [19, 107, 467], [419, 419], [73, 181, 457], [251, 293, 337], [41, 199, 359], [43, 241, 397], [17, 53, 241], [47, 281, 283], [29, 139, 251], [83, 293, 379], [19, 19, 29, 359], [19, 73, 463], [59, 89, 421], [19, 41, 73, 293], [103, 107, 131], [89, 89, 331], [37, 37, 61, 139], [37, 73, 79, 199], [19, 71, 107, 397], [37, 101, 293], [31, 59, 389], [31, 137, 353], [17, 17, 19, 61], [83, 109, 383], [83, 137, 271], [29, 281, 379], [79, 83, 353], [53, 83, 439], [17, 197, 229]]
theorem level390390 : Covers 8978970 gs 390390 :=
  enlarge_residue (n:=169) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words390390 : List (List Nat) := [[], [17, 31, 53, 127, 463], [31, 271, 347, 443], [79, 157, 227, 401], [31, 43, 59, 59, 307], [43, 199, 281, 383], [97, 181, 199, 397], [83, 191, 233, 509], [59, 59, 83, 227], [17, 107, 173, 263], [113, 233, 359, 401], [19, 19, 37, 181, 223], [73, 101, 359, 373], [179, 191, 307, 307], [19, 43, 43, 79, 229], [127, 137, 359], [19, 139, 383, 467], [211, 239, 449], [79, 137, 167, 181], [31, 47, 59, 271, 337], [47, 73, 173, 367], [59, 239, 271, 421]]
theorem level8978970 : Covers 8978970 gs 8978970 :=
  enlarge_residue (n:=23) (ws:=words390390) level390390 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 8978970 512 = true := check_of_cover (by decide) level8978970
#print axioms fallback
end Q8978970
namespace Q8953560
def allowed : List Nat := [13, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 103, 107, 109, 113, 137, 139, 149, 151, 157, 163, 167, 173, 179, 191, 193, 197, 227, 239, 251, 257, 263, 269, 271, 277, 281, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 383, 389, 409, 431, 443, 461, 487, 499, 503, 509]
abbrev gs := gensFor 8953560 512 8953560
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 8953560 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[], [43], [13], [23]]
theorem level8 : Covers 8953560 gs 8 :=
  enlarge_residue (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[], [137], [193], [41], [97], [89]]
theorem level72 : Covers 8953560 gs 72 :=
  enlarge_residue (n:=9) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words72 : List (List Nat) := [[], [13, 349], [73], [37, 37]]
theorem level360 : Covers 8953560 gs 360 :=
  enlarge_residue (n:=5) (ws:=words72) level72 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words360 : List (List Nat) := [[], [29, 149], [23, 47], [43, 67], [31, 151], [41, 281]]
theorem level2520 : Covers 8953560 gs 2520 :=
  enlarge_residue (n:=7) (ws:=words360) level360 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2520 : List (List Nat) := [[], [149, 389], [71, 71], [251, 251], [103, 367], [31, 53, 227], [347, 443], [13, 23, 59], [277, 373], [31, 103, 337]]
theorem level27720 : Covers 8953560 gs 27720 :=
  enlarge_residue (n:=11) (ws:=words2520) level2520 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words27720 : List (List Nat) := [[], [89, 281, 409], [13, 37, 149, 509], [151, 193, 487], [73, 83, 113, 163], [13, 31, 47, 461], [29, 431, 499], [13, 109, 313], [23, 23, 263, 263], [83, 109, 383], [23, 31, 191, 367], [13, 71, 113, 139], [13, 13, 83, 83], [107, 191, 373], [43, 157, 271], [31, 31, 61, 61]]
theorem level471240 : Covers 8953560 gs 471240 :=
  enlarge_residue (n:=17) (ws:=words27720) level27720 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words471240 : List (List Nat) := [[], [23, 167, 173, 317], [43, 89, 97, 157, 167], [23, 53, 73, 109, 367], [13, 43, 83, 263, 331], [79, 239, 257, 313], [29, 29, 41, 41], [41, 43, 353, 499], [29, 59, 59, 61, 89], [41, 157, 313, 461], [37, 37, 487, 487], [13, 13, 59, 193, 227], [23, 71, 71, 193, 239], [53, 61, 97, 281], [13, 13, 139, 269, 359], [37, 167, 197, 367], [13, 59, 197, 499], [29, 179, 257, 503]]
theorem level8953560 : Covers 8953560 gs 8953560 :=
  enlarge_residue (n:=19) (ws:=words471240) level471240 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 8953560 512 = true := check_of_cover (by decide) level8953560
#print axioms fallback
end Q8953560
namespace Q9129120
def allowed : List Nat := [17, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 109, 113, 127, 131, 137, 139, 149, 151, 157, 167, 173, 181, 191, 193, 199, 223, 227, 229, 239, 251, 257, 271, 277, 281, 317, 331, 347, 359, 383, 389, 397, 409, 439, 457, 461, 463, 467, 479, 487, 503, 509]
abbrev gs := gensFor 9129120 513 9129120
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 9129120 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[], [67], [37], [71], [41], [43], [109], [47], [17], [83], [53], [23], [89], [59], [29], [31]]
theorem level32 : Covers 9129120 gs 32 :=
  enlarge_residue (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words32 : List (List Nat) := [[], [257]]
theorem level96 : Covers 9129120 gs 96 :=
  enlarge_residue (n:=3) (ws:=words32) level32 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words96 : List (List Nat) := [[], [97], [193], [17, 17]]
theorem level480 : Covers 9129120 gs 480 :=
  enlarge_residue (n:=5) (ws:=words96) level96 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words480 : List (List Nat) := [[], [31, 31], [17, 113], [43, 67], [23, 167], [41, 281]]
theorem level3360 : Covers 9129120 gs 3360 :=
  enlarge_residue (n:=7) (ws:=words480) level480 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3360 : List (List Nat) := [[], [17, 59, 67], [17, 83, 331], [53, 317], [167, 503], [31, 53, 227], [29, 73, 173], [23, 61, 467], [239, 239], [199, 439]]
theorem level36960 : Covers 9129120 gs 36960 :=
  enlarge_residue (n:=11) (ws:=words3360) level3360 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words36960 : List (List Nat) := [[], [17, 61, 227, 439], [17, 23, 59, 149], [37, 37, 157, 157], [89, 109, 461], [29, 103, 137, 139], [89, 97, 137], [151, 193, 487], [23, 37, 193, 347], [79, 193, 463], [23, 101, 131, 137], [73, 167, 191]]
theorem level480480 : Covers 9129120 gs 480480 :=
  enlarge_residue (n:=13) (ws:=words36960) level36960 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words480480 : List (List Nat) := [[], [29, 131, 251, 389], [53, 97, 113, 397], [151, 151, 359, 359], [17, 17, 23, 239, 457], [61, 61, 101, 101], [59, 59, 509, 509], [167, 181, 409, 467], [41, 97, 109, 317], [127, 137, 359], [61, 167, 173, 271], [109, 113, 199, 227], [29, 41, 199, 331], [97, 251, 277, 359], [73, 127, 181, 331], [29, 29, 73, 79, 223], [37, 127, 173, 383], [83, 97, 229, 479]]
theorem level9129120 : Covers 9129120 gs 9129120 :=
  enlarge_residue (n:=19) (ws:=words480480) level480480 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 9129120 513 = true := check_of_cover (by decide) level9129120
#print axioms fallback
end Q9129120
namespace Q9189180
def allowed : List Nat := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 89, 97, 101, 103, 107, 109, 113, 127, 137, 149, 151, 157, 163, 167, 173, 179, 191, 193, 199, 211, 223, 227, 229, 233, 239, 241, 257, 263, 269, 281, 293, 311, 313, 317, 331, 347, 359, 367, 373, 397, 401, 409, 421, 431, 433, 439, 457, 461, 463, 491, 499, 509]
abbrev gs := gensFor 9189180 514 9189180
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 9189180 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[], [19]]
theorem level4 : Covers 9189180 gs 4 :=
  enlarge_residue (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[], [29], [193], [113], [61], [89], [37], [173], [229], [41], [97], [233], [73], [101], [157], [293], [241], [53]]
theorem level108 : Covers 9189180 gs 108 :=
  enlarge_residue (n:=27) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words108 : List (List Nat) := [[], [41, 137], [433], [109]]
theorem level540 : Covers 9189180 gs 540 :=
  enlarge_residue (n:=5) (ws:=words108) level108 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words540 : List (List Nat) := [[], [29, 149], [23, 47], [151, 211], [97, 373], [37, 73]]
theorem level3780 : Covers 9189180 gs 3780 :=
  enlarge_residue (n:=7) (ws:=words540) level540 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3780 : List (List Nat) := [[], [19, 71, 269], [41, 461], [157, 313], [103, 367], [31, 127, 313], [53, 53, 109], [19, 199], [19, 23, 173], [179, 359]]
theorem level41580 : Covers 9189180 gs 41580 :=
  enlarge_residue (n:=11) (ws:=words3780) level3780 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words41580 : List (List Nat) := [[], [227, 239, 397], [23, 23, 263, 263], [29, 431, 499], [29, 67, 107], [23, 103, 509], [173, 229, 233], [89, 281, 409], [47, 59, 67, 331], [29, 29, 41, 41], [257, 311, 463], [73, 167, 191]]
theorem level540540 : Covers 9189180 gs 540540 :=
  enlarge_residue (n:=13) (ws:=words41580) level41580 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words540540 : List (List Nat) := [[], [29, 79, 163, 317], [31, 43, 61, 109, 373], [19, 29, 71, 79, 439], [19, 109, 173, 347], [101, 107, 223, 421], [73, 281, 457, 461], [29, 89, 313, 457], [43, 53, 53, 53, 491], [23, 29, 53, 151, 401], [19, 23, 23, 23, 43, 59], [47, 73, 173, 367], [53, 53, 167, 227], [29, 37, 97, 149, 229], [19, 19, 73, 109, 433], [19, 37, 67, 241]]
theorem level9189180 : Covers 9189180 gs 9189180 :=
  enlarge_residue (n:=17) (ws:=words540540) level540540 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 9189180 514 = true := check_of_cover (by decide) level9189180
#print axioms fallback
end Q9189180
namespace Q9699690
def allowed : List Nat := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 193, 197, 211, 223, 227, 229, 233, 239, 241, 257, 271, 277, 281, 283, 307, 311, 317, 331, 347, 349, 367, 379, 383, 389, 401, 409, 419, 421, 439, 449, 461, 463, 467, 487, 491, 509]
abbrev gs := gensFor 9699690 517 9699690
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 9699690 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 9699690 gs 2 :=
  enlarge_residue (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [23]]
theorem level6 : Covers 9699690 gs 6 :=
  enlarge_residue (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [37], [43], [79]]
theorem level30 : Covers 9699690 gs 30 :=
  enlarge_residue (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [331], [31], [151], [61], [181]]
theorem level210 : Covers 9699690 gs 210 :=
  enlarge_residue (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[], [211], [421], [59, 89], [29, 29], [53, 107], [149, 179], [31, 271], [41, 41], [31, 61]]
theorem level2310 : Covers 9699690 gs 2310 :=
  enlarge_residue (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[], [29, 239], [83, 167], [233, 347], [29, 67, 107], [37, 47, 89], [41, 47, 193], [139, 349], [419, 419], [461, 461], [173, 227], [103, 157]]
theorem level30030 : Covers 9699690 gs 30030 :=
  enlarge_residue (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[], [29, 79, 163, 317], [107, 127, 179], [107, 257, 439], [23, 83, 409], [83, 113, 349], [23, 59, 61, 193], [79, 137, 197], [59, 509], [67, 73, 83, 137], [283, 311, 347], [23, 23, 157, 367], [29, 73, 383], [37, 43, 151], [103, 151, 307], [31, 131, 281]]
theorem level510510 : Covers 9699690 gs 510510 :=
  enlarge_residue (n:=17) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words510510 : List (List Nat) := [[], [29, 83, 109, 239, 383], [43, 383, 401, 439], [31, 31, 97, 157, 379], [23, 29, 53, 491], [61, 139, 257, 257], [101, 107, 149, 227], [37, 37, 41, 179, 241], [37, 37, 109, 229, 439], [37, 79, 233, 449], [37, 37, 487, 487], [31, 43, 79, 223], [127, 149, 389, 463], [61, 167, 229, 467], [73, 127, 181, 331], [113, 149, 179, 197], [53, 53, 467, 467], [41, 47, 83, 83, 277]]
theorem level9699690 : Covers 9699690 gs 9699690 :=
  enlarge_residue (n:=19) (ws:=words510510) level510510 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 9699690 517 = true := check_of_cover (by decide) level9699690
#print axioms fallback
end Q9699690
namespace Q9669660
def allowed : List Nat := [17, 19, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 167, 173, 179, 181, 191, 193, 197, 199, 211, 227, 229, 233, 239, 241, 251, 257, 263, 271, 277, 283, 293, 311, 313, 317, 331, 337, 353, 367, 379, 389, 419, 421, 431, 439, 449, 457, 463, 467, 491, 503, 509]
abbrev gs := gensFor 9669660 517 9669660
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 9669660 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[], [19]]
theorem level4 : Covers 9669660 gs 4 :=
  enlarge_residue (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[], [17]]
theorem level12 : Covers 9669660 gs 12 :=
  enlarge_residue (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[], [37], [73], [109]]
theorem level60 : Covers 9669660 gs 60 :=
  enlarge_residue (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[], [59, 59], [43, 367], [53, 197], [79, 139], [37, 73], [29, 29], [29, 149], [17, 113], [19, 439], [61], [47, 263], [41, 41], [61, 181], [37, 313], [19, 19], [17, 53], [31, 331], [43, 127], [17, 353], [31, 211], [41, 101], [31, 151], [89, 389], [421], [31, 31], [19, 79], [17, 293], [29, 89], [181], [37, 193], [71, 191], [59, 239], [43, 67], [71, 131], [17, 233], [71, 71], [19, 139], [241], [61, 61], [19, 379], [53, 257]]
theorem level2940 : Covers 9669660 gs 2940 :=
  enlarge_residue (n:=49) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2940 : List (List Nat) := [[], [17, 47, 379], [193, 457], [17, 173], [61, 241], [127, 463], [19, 101, 239], [151, 331], [41, 59, 79], [37, 59, 167]]
theorem level32340 : Covers 9669660 gs 32340 :=
  enlarge_residue (n:=11) (ws:=words2940) level2940 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words32340 : List (List Nat) := [[], [109, 131, 419], [29, 241, 509], [31, 59, 389], [83, 293, 379], [83, 199, 233], [29, 83, 113, 251], [17, 31, 179, 337], [53, 107, 211], [17, 43, 61, 491], [131, 181, 431], [73, 167, 191]]
theorem level420420 : Covers 9669660 gs 420420 :=
  enlarge_residue (n:=13) (ws:=words32340) level32340 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420420 : List (List Nat) := [[], [47, 157, 229, 311], [31, 89, 97, 107, 241], [29, 37, 271, 467], [37, 73, 79, 199], [53, 137, 227, 503], [37, 131, 139, 317], [83, 191, 233, 509], [59, 59, 83, 227], [313, 353, 449], [19, 31, 41, 73, 233], [37, 101, 109, 257], [19, 37, 67, 241], [29, 29, 71, 107, 193], [73, 137, 211, 311], [47, 47, 73, 73], [17, 29, 83, 151, 389], [17, 19, 61, 283, 449], [29, 47, 47, 53, 277], [79, 113, 127, 389], [17, 71, 79, 97], [43, 43, 137, 317]]
theorem level9669660 : Covers 9669660 gs 9669660 :=
  enlarge_residue (n:=23) (ws:=words420420) level420420 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 9669660 517 = true := check_of_cover (by decide) level9669660
#print axioms fallback
end Q9669660
namespace Q10210200
def allowed : List Nat := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 89, 97, 101, 103, 107, 109, 113, 127, 137, 139, 149, 151, 157, 163, 167, 173, 193, 211, 223, 227, 229, 241, 251, 257, 269, 271, 283, 293, 307, 311, 313, 317, 337, 347, 349, 353, 367, 373, 379, 397, 401, 409, 431, 433, 439, 457, 461, 463, 467, 499, 509]
abbrev gs := gensFor 10210200 520 10210200
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 10210200 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[], [19], [29], [23]]
theorem level8 : Covers 10210200 gs 8 :=
  enlarge_residue (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words8 : List (List Nat) := [[], [41]]
theorem level24 : Covers 10210200 gs 24 :=
  enlarge_residue (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words24 : List (List Nat) := [[], [19, 283], [53, 101], [23, 23], [23, 47], [457], [433], [409], [19, 19], [337], [313], [67, 67], [241], [19, 43], [193], [37, 37], [61, 61], [97], [73], [43, 43]]
theorem level600 : Covers 10210200 gs 600 :=
  enlarge_residue (n:=25) (ws:=words24) level24 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words600 : List (List Nat) := [[], [101, 101], [29, 269], [37, 373], [19, 379], [43, 307]]
theorem level4200 : Covers 10210200 gs 4200 :=
  enlarge_residue (n:=7) (ws:=words600) level600 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4200 : List (List Nat) := [[], [31, 43, 397], [97, 433], [53, 317], [103, 367], [127, 463], [41, 97, 113], [31, 271], [19, 23, 173], [23, 149, 163]]
theorem level46200 : Covers 10210200 gs 46200 :=
  enlarge_residue (n:=11) (ws:=words4200) level4200 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words46200 : List (List Nat) := [[], [79, 107, 317], [29, 241, 509], [29, 431, 499], [31, 41, 43, 317], [19, 59, 271, 311], [23, 53, 379], [23, 23, 103, 223], [43, 43, 43, 43], [109, 167, 467], [41, 211, 251], [61, 137, 293]]
theorem level600600 : Covers 10210200 gs 600600 :=
  enlarge_residue (n:=13) (ws:=words46200) level46200 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words600600 : List (List Nat) := [[], [67, 67, 397, 397], [19, 61, 127, 457], [19, 29, 71, 79, 439], [19, 109, 173, 347], [47, 157, 229, 311], [29, 71, 227, 257], [89, 89, 241, 241], [113, 139, 461, 463], [23, 29, 53, 151, 401], [103, 349, 349, 367], [31, 157, 251, 353], [29, 31, 101, 109, 211], [29, 37, 97, 149, 229], [29, 47, 101, 139, 293], [23, 137, 409, 439]]
theorem level10210200 : Covers 10210200 gs 10210200 :=
  enlarge_residue (n:=17) (ws:=words600600) level600600 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 10210200 520 = true := check_of_cover (by decide) level10210200
#print axioms fallback
end Q10210200
namespace Q10270260
def allowed : List Nat := [17, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 199, 211, 223, 227, 229, 233, 239, 241, 257, 263, 281, 293, 307, 311, 313, 317, 359, 367, 373, 383, 397, 401, 409, 421, 431, 433, 439, 457, 461, 463, 467, 487, 499, 509]
abbrev gs := gensFor 10270260 521 10270260
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 10270260 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[], [23]]
theorem level4 : Covers 10270260 gs 4 :=
  enlarge_residue (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[], [29], [193], [113], [61], [89], [37], [173], [229], [41], [97], [17], [73], [101], [157], [293], [241], [53]]
theorem level108 : Covers 10270260 gs 108 :=
  enlarge_residue (n:=27) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words108 : List (List Nat) := [[], [41, 137], [433], [109]]
theorem level540 : Covers 10270260 gs 540 :=
  enlarge_residue (n:=5) (ws:=words108) level108 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words540 : List (List Nat) := [[], [29, 149], [23, 47], [151, 211], [97, 373], [37, 73]]
theorem level3780 : Covers 10270260 gs 3780 :=
  enlarge_residue (n:=7) (ws:=words540) level540 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words3780 : List (List Nat) := [[], [31, 43, 397], [41, 461], [157, 313], [103, 367], [31, 127, 313], [53, 53, 109], [227, 383], [17, 61, 113], [179, 359]]
theorem level41580 : Covers 10270260 gs 41580 :=
  enlarge_residue (n:=11) (ws:=words3780) level3780 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words41580 : List (List Nat) := [[], [227, 239, 397], [23, 23, 263, 263], [29, 431, 499], [29, 67, 107], [23, 103, 509], [173, 229, 233], [89, 281, 409], [17, 29, 31, 487], [29, 29, 41, 41], [257, 311, 463], [73, 167, 191]]
theorem level540540 : Covers 10270260 gs 540540 :=
  enlarge_residue (n:=13) (ws:=words41580) level41580 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words540540 : List (List Nat) := [[], [17, 23, 103, 131, 467], [101, 107, 223, 421], [223, 223, 293, 293], [149, 233, 307, 439], [17, 29, 31, 233, 359], [53, 53, 167, 227], [43, 47, 109, 191, 199], [17, 29, 61, 241, 397], [31, 41, 59, 109, 181], [29, 89, 313, 457], [31, 41, 71, 103, 307], [61, 139, 181, 199], [41, 47, 59, 151, 467], [29, 79, 163, 317], [23, 29, 53, 151, 401], [37, 127, 173, 383], [47, 73, 173, 367]]
theorem level10270260 : Covers 10270260 gs 10270260 :=
  enlarge_residue (n:=19) (ws:=words540540) level540540 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 10270260 521 = true := check_of_cover (by decide) level10270260
#print axioms fallback
end Q10270260
namespace Q10720710
def allowed : List Nat := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 157, 163, 167, 173, 181, 191, 193, 199, 211, 227, 229, 239, 241, 257, 263, 271, 283, 293, 307, 331, 337, 349, 353, 379, 383, 419, 421, 433, 443, 449, 457, 467, 479, 487, 503, 509, 523]
abbrev gs := gensFor 10720710 524 10720710
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 10720710 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 10720710 gs 2 :=
  enlarge_residue (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [29], [31], [23], [43], [53]]
theorem level18 : Covers 10720710 gs 18 :=
  enlarge_residue (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words18 : List (List Nat) := [[], [37], [73], [19]]
theorem level90 : Covers 10720710 gs 90 :=
  enlarge_residue (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words90 : List (List Nat) := [[], [47, 293], [23, 47], [37, 163], [79, 139], [37, 73], [19, 199], [29, 149], [73, 127], [97, 283], [29, 509], [19, 109], [23, 137], [83, 257], [31, 421], [19, 19], [47, 113], [31, 331], [29, 239], [31, 241], [113, 227], [41, 101], [271], [23, 227], [31, 61], [167, 173], [131, 191], [89, 89], [61, 211], [181], [53, 107], [59, 479], [43, 157], [43, 67], [41, 191], [19, 37, 37], [71, 71], [97, 103], [29, 59], [113, 137], [19, 379], [29, 419]]
theorem level4410 : Covers 10720710 gs 4410 :=
  enlarge_residue (n:=49) (ws:=words90) level90 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4410 : List (List Nat) := [[], [41, 83, 127], [193, 457], [19, 109, 181], [163, 487], [19, 67, 97], [23, 31, 167], [31, 157, 193], [101, 131], [31, 103, 337]]
theorem level48510 : Covers 10720710 gs 48510 :=
  enlarge_residue (n:=11) (ws:=words4410) level4410 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words48510 : List (List Nat) := [[], [97, 229, 487], [23, 29, 41, 353], [47, 137, 139, 211], [83, 293, 379], [23, 23, 181, 229], [19, 29, 31, 71], [139, 349], [89, 89, 109, 109], [23, 53, 53, 443], [43, 53, 149], [73, 167, 191]]
theorem level630630 : Covers 10720710 gs 630630 :=
  enlarge_residue (n:=13) (ws:=words48510) level48510 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words630630 : List (List Nat) := [[], [79, 109, 167, 503], [37, 191, 421, 443], [19, 47, 103, 103, 263], [19, 199, 307, 433], [97, 167, 241, 509], [43, 61, 191, 467], [19, 23, 211, 383], [37, 101, 109, 257], [61, 137, 149, 157], [19, 23, 23, 23, 43, 59], [23, 23, 53, 131, 523], [31, 89, 421, 449], [59, 59, 83, 227], [29, 67, 79, 127, 239], [19, 37, 67, 241]]
theorem level10720710 : Covers 10720710 gs 10720710 :=
  enlarge_residue (n:=17) (ws:=words630630) level630630 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 10720710 524 = true := check_of_cover (by decide) level10720710
#print axioms fallback
end Q10720710
namespace Q10840830
def allowed : List Nat := [17, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523]
abbrev gs := gensFor 10840830 524 10840830
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 10840830 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 10840830 gs 2 :=
  enlarge_residue (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [17]]
theorem level6 : Covers 10840830 gs 6 :=
  enlarge_residue (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [37], [43], [79]]
theorem level30 : Covers 10840830 gs 30 :=
  enlarge_residue (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [331], [31], [151], [61], [181]]
theorem level210 : Covers 10840830 gs 210 :=
  enlarge_residue (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[], [211], [421], [17, 173], [29, 29], [53, 107], [149, 179], [31, 271], [41, 41], [31, 61]]
theorem level2310 : Covers 10840830 gs 2310 :=
  enlarge_residue (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[], [29, 239], [83, 167], [233, 347], [29, 67, 107], [37, 47, 89], [41, 47, 193], [139, 349], [419, 419], [461, 461], [173, 227], [103, 157]]
theorem level30030 : Covers 10840830 gs 30030 :=
  enlarge_residue (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[], [43, 109, 307, 439], [73, 137, 211, 311], [29, 31, 61, 61, 479], [29, 73, 383], [17, 61, 61, 127, 269], [23, 131, 167, 401], [83, 179, 443, 461], [37, 211, 241, 433], [31, 37, 71, 211, 293], [47, 103, 227, 283], [31, 41, 73, 269, 463], [107, 127, 179], [61, 167, 229, 467], [101, 223, 337, 401], [23, 23, 29, 191, 211], [17, 37, 41, 223, 223], [151, 157, 331, 523], [31, 131, 281], [17, 83, 397, 433], [73, 281, 457, 461], [29, 29, 313, 367], [41, 71, 101, 191], [53, 181, 379, 383], [101, 107, 149, 227], [31, 37, 233, 271, 401], [17, 17, 131, 157, 347], [17, 17, 41, 479], [47, 61, 61, 163, 311], [23, 37, 59, 229, 331], [53, 73, 131, 499], [269, 311, 311, 419], [37, 47, 103, 113], [17, 31, 61, 383], [29, 29, 61, 131, 191], [23, 31, 113, 137, 257], [31, 73, 149, 151, 263], [31, 43, 43, 107, 167], [37, 41, 41, 109, 337], [79, 89, 109, 269], [31, 37, 47, 101, 349], [97, 137, 167, 457], [53, 53, 167, 227], [23, 113, 317, 317], [23, 61, 83, 499], [23, 269, 311, 443], [23, 29, 103, 103, 127], [31, 43, 79, 223], [17, 59, 89, 103, 491], [113, 139, 167, 379], [23, 31, 53, 233, 293], [17, 313, 491], [53, 53, 467, 467], [31, 157, 251, 353], [61, 197, 467, 499], [41, 263, 353, 389], [17, 71, 79, 97], [103, 103, 157, 157], [71, 79, 79, 401], [61, 139, 257, 257], [23, 41, 197, 521], [79, 137, 197], [23, 31, 31, 89, 223], [17, 17, 31, 79, 241], [59, 509], [31, 47, 71, 233, 431], [67, 107, 193, 443], [29, 137, 373, 379], [71, 79, 349, 521], [53, 53, 53, 199, 257], [59, 83, 173, 251], [73, 281, 467], [17, 97, 157, 227], [73, 109, 293, 431], [67, 67, 251, 269], [29, 29, 47, 233, 271], [17, 17, 17, 59, 127, 499], [17, 37, 97, 191, 277], [61, 137, 149, 157], [83, 113, 349], [43, 67, 67, 139, 157], [43, 89, 197, 199], [31, 89, 421, 449], [47, 181, 283, 461], [37, 41, 113, 131, 191], [17, 29, 103, 107, 347], [67, 257, 419, 421], [37, 151, 173, 521], [37, 127, 173, 383], [37, 37, 173, 503], [29, 37, 271, 467], [79, 281, 283, 293], [23, 47, 47, 71, 463], [43, 163, 191, 359], [23, 29, 53, 491], [41, 241, 271, 461], [17, 47, 79, 113, 137], [43, 43, 137, 317], [41, 97, 109, 317], [17, 263, 431, 461], [59, 109, 211, 521], [43, 67, 97, 523], [37, 113, 113, 127, 151], [41, 193, 463, 509], [139, 199, 359, 449], [67, 137, 151, 239], [37, 43, 61, 79, 349], [47, 73, 173, 367], [29, 31, 101, 109, 211], [17, 23, 109, 229], [23, 23, 23, 37, 103, 383], [31, 71, 349, 359], [53, 109, 373, 401], [37, 149, 349, 383], [31, 37, 41, 43, 71], [29, 47, 101, 173, 409], [17, 17, 29, 307, 353], [59, 59, 83, 227], [251, 383, 487], [37, 223, 283, 337], [17, 29, 101, 349, 353], [31, 271, 347, 443], [29, 37, 67, 89, 409], [17, 37, 79, 103, 317], [71, 97, 137, 229], [29, 31, 41, 227, 227], [23, 43, 59, 149, 269], [47, 97, 199, 251], [53, 97, 113, 397], [41, 61, 79, 359], [23, 23, 157, 367], [29, 71, 227, 257], [43, 47, 47, 59, 227], [43, 241, 359, 503], [151, 157, 197, 269], [41, 59, 89, 461], [109, 151, 233, 233], [17, 29, 41, 97, 131], [41, 41, 67, 83, 131], [37, 71, 71, 83, 101], [17, 29, 37, 61, 151], [113, 149, 179, 197], [17, 29, 137, 263, 307], [31, 67, 101, 101, 103], [17, 53, 71, 233, 397], [79, 199, 263, 467], [43, 241, 397], [67, 131, 223, 491], [37, 73, 79, 199], [17, 43, 79, 107, 367], [53, 113, 241, 409], [79, 109, 167, 503], [17, 17, 41, 41, 47, 47], [23, 229, 283, 431], [149, 179, 191, 431], [61, 199, 229, 241], [17, 41, 83, 229, 239], [67, 131, 229, 347], [37, 83, 103, 137, 151], [97, 127, 311, 359], [67, 89, 103, 179], [97, 149, 227, 421], [37, 139, 163, 439], [29, 131, 251, 389], [23, 59, 73, 107, 113], [29, 47, 47, 53, 277], [37, 43, 151], [59, 61, 353, 523], [67, 79, 271, 367], [17, 23, 103, 223, 409], [167, 307, 317, 487], [17, 17, 17, 43, 47, 67], [17, 107, 173, 263], [23, 37, 43, 127, 401], [17, 137, 233, 383], [103, 151, 307], [127, 149, 223, 269], [29, 103, 269, 337], [59, 89, 281, 281], [23, 23, 31, 101, 239], [23, 43, 113, 181, 283], [31, 37, 89, 89, 103], [101, 107, 223, 421], [29, 31, 31, 43, 53], [103, 173, 173, 433], [47, 193, 421, 461], [149, 193, 199, 257], [37, 61, 103, 149, 179], [23, 29, 47, 61, 449], [197, 409, 467], [29, 47, 89, 89, 307], [43, 107, 151, 281], [17, 103, 109, 113, 163], [41, 47, 59, 151, 467], [17, 23, 31, 73, 157], [41, 103, 103, 149, 181], [17, 17, 59, 61, 431], [97, 257, 257, 397], [107, 269, 307, 421], [29, 29, 29, 29, 43, 337], [23, 43, 127, 317, 331], [23, 61, 89, 167, 419], [17, 29, 79, 211, 433], [61, 61, 101, 101], [37, 47, 433, 443], [107, 383, 433, 457], [79, 97, 197, 311], [127, 137, 359], [29, 31, 53, 79, 397], [107, 257, 439], [37, 67, 359, 431], [83, 139, 269, 397], [29, 79, 163, 317], [23, 137, 409, 439], [31, 167, 277, 389], [47, 61, 131, 223], [41, 89, 151, 379], [127, 163, 239, 389], [23, 83, 419, 431], [23, 73, 463, 503], [31, 61, 61, 167, 263], [17, 53, 67, 103, 151], [17, 23, 71, 191, 241], [59, 113, 163, 181], [17, 29, 61, 241, 397], [79, 113, 127, 389], [37, 37, 487, 487], [31, 41, 71, 103, 307], [29, 233, 263, 491], [53, 97, 239, 439], [61, 89, 233, 463], [29, 79, 139, 211, 269], [47, 47, 331, 379], [83, 181, 241, 257], [29, 31, 151, 269], [29, 37, 41, 157], [53, 139, 293, 331], [23, 31, 73, 149, 421], [109, 113, 157, 479], [179, 199, 521], [101, 193, 223, 389], [23, 29, 37, 67, 277], [37, 59, 313, 389], [17, 223, 251, 271], [29, 89, 313, 457], [109, 113, 199, 227], [31, 89, 97, 107, 241], [41, 41, 103, 367], [67, 73, 83, 137], [23, 31, 59, 199, 367], [47, 67, 71, 269, 401], [73, 107, 139, 239], [23, 59, 61, 193], [131, 199, 433, 503], [17, 43, 73, 173, 229], [17, 41, 67, 523, 523], [29, 31, 151, 349, 431], [283, 311, 347], [47, 47, 73, 73], [23, 53, 191, 389], [163, 197, 359, 499], [17, 23, 37, 167, 179], [29, 43, 139, 223, 239], [79, 157, 173, 179], [23, 31, 41, 193, 499], [79, 79, 223, 397], [73, 127, 181, 331], [157, 181, 181, 313], [29, 67, 79, 127, 239], [29, 107, 113, 227, 307], [37, 191, 421, 443], [73, 73, 103, 313], [23, 29, 31, 71, 503], [17, 41, 241, 283], [97, 223, 421, 421], [17, 277, 281, 409], [59, 59, 509, 509], [17, 239, 313, 379], [71, 89, 101, 131, 199], [59, 101, 127, 487], [41, 43, 59, 79, 127], [31, 31, 37, 163], [139, 269, 281, 331], [23, 83, 409], [23, 47, 101, 431], [17, 23, 29, 31, 41, 439], [43, 61, 61, 89, 293], [17, 251, 373], [53, 61, 113, 139], [17, 31, 37, 47, 307], [47, 233, 283, 487], [41, 43, 113, 127, 307], [47, 193, 197, 223], [41, 73, 73, 223, 263], [23, 179, 293, 461], [83, 101, 211, 457], [29, 37, 37, 131, 181], [37, 401, 401, 463], [17, 17, 97, 139, 193], [47, 101, 167, 419], [61, 97, 349, 367], [43, 47, 337, 353], [23, 103, 113, 149, 167], [29, 31, 61, 179, 331], [17, 23, 127, 433], [17, 29, 31, 103, 229], [17, 59, 277, 421], [137, 139, 359, 433], [97, 101, 163, 491], [17, 31, 107, 499], [59, 71, 151, 409], [17, 17, 29, 101, 181], [67, 139, 167, 191], [31, 181, 193, 277], [31, 271, 479, 509], [17, 157, 211, 389], [31, 83, 197, 331], [37, 251, 347, 349], [17, 23, 73, 269, 353], [131, 157, 163, 431], [31, 43, 173, 449], [157, 179, 353, 379], [211, 239, 449], [43, 43, 47, 71, 157], [17, 53, 83, 101, 307], [53, 59, 157, 379], [43, 383, 401, 439], [37, 131, 139, 317], [17, 17, 23, 239, 457], [17, 43, 109, 257, 457], [83, 193, 439, 491], [67, 73, 241, 421], [29, 31, 83, 157, 199], [157, 227, 263, 463], [43, 61, 191, 467], [37, 233, 241, 521], [17, 41, 67, 277, 337], [89, 167, 313, 439], [37, 101, 109, 257], [131, 173, 271, 307], [29, 31, 37, 113, 139], [83, 97, 229, 479]]
theorem level10840830 : Covers 10840830 gs 10840830 :=
  enlarge_residue (n:=361) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 10840830 524 = true := check_of_cover (by decide) level10840830
#print axioms fallback
end Q10840830
namespace Q11231220
def allowed : List Nat := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 383, 389, 397, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 467, 487, 491, 499, 503, 509, 523]
abbrev gs := gensFor 11231220 527 11231220
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 11231220 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[], [19]]
theorem level4 : Covers 11231220 gs 4 :=
  enlarge_residue (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words4 : List (List Nat) := [[], [29]]
theorem level12 : Covers 11231220 gs 12 :=
  enlarge_residue (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words12 : List (List Nat) := [[], [37], [73], [109]]
theorem level60 : Covers 11231220 gs 60 :=
  enlarge_residue (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words60 : List (List Nat) := [[], [31, 31], [241], [19, 19], [61], [181]]
theorem level420 : Covers 11231220 gs 420 :=
  enlarge_residue (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words420 : List (List Nat) := [[], [37, 193], [19, 107, 257], [67, 151, 193], [163, 487], [19, 151, 349], [229, 409], [151, 331], [239, 239], [179, 359], [37, 101, 293], [71, 491], [97, 433], [157, 313], [43, 127], [71, 83, 97], [47, 59, 337], [61, 73, 337], [41, 73, 317], [23, 41, 367], [29, 67, 107], [31, 109, 199], [41, 461], [59, 103, 113], [167, 503], [47, 71, 73], [61, 67, 223], [19, 199], [67, 163], [19, 89, 191], [43, 59, 173], [367, 523], [29, 29, 29, 29], [47, 97, 179], [23, 37, 191], [31, 53, 227], [53, 73, 269], [191, 431], [41, 59, 79], [23, 71, 277], [461, 461], [37, 103, 271], [23, 151, 197], [67, 131, 293], [103, 367], [37, 97, 409], [347, 443], [31, 271], [73, 79, 223], [73, 89, 113], [37, 43, 151], [109, 157, 157], [421], [23, 89, 103], [61, 241], [19, 67, 97], [73, 397], [227, 383], [31, 61, 211], [23, 149, 163], [83, 167], [31, 43, 397], [107, 263], [269, 509], [43, 71, 197], [31, 89, 239], [43, 73, 439], [29, 449], [349, 349], [37, 41, 353], [31, 79, 349], [41, 131, 151], [71, 71], [251, 251], [139, 139], [23, 67, 281], [19, 97, 487], [131, 311], [43, 61, 367], [23, 137, 211], [29, 61, 269], [41, 83, 127], [181, 181], [257, 353], [41, 41, 421], [23, 89, 523], [29, 73, 173], [223, 307], [19, 23, 173], [137, 233], [29, 139, 251], [59, 97, 107], [31, 113, 467], [53, 317], [89, 269], [47, 137, 139], [41, 59, 499], [29, 37, 137], [41, 41], [19, 43, 73], [419, 419], [37, 71, 263], [193, 457], [211, 211], [29, 29], [23, 347], [23, 47, 61], [113, 197], [67, 103, 181], [199, 439]]
theorem level50820 : Covers 11231220 gs 50820 :=
  enlarge_residue (n:=121) (ws:=words420) level420 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words50820 : List (List Nat) := [[], [23, 23, 59, 311], [29, 241, 509], [31, 59, 389], [43, 157, 271], [29, 37, 61, 257], [23, 73, 89, 151], [67, 83, 107, 223], [107, 191, 373], [31, 71, 173, 337], [53, 83, 439], [59, 227, 277]]
theorem level660660 : Covers 11231220 gs 660660 :=
  enlarge_residue (n:=13) (ws:=words50820) level50820 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words660660 : List (List Nat) := [[], [19, 19, 19, 19, 61, 61], [37, 191, 421, 443], [61, 281, 359, 439], [59, 337, 349, 443], [71, 181, 227, 373], [23, 31, 31, 89, 223], [41, 97, 109, 317], [73, 359, 487, 509], [19, 43, 43, 79, 229], [59, 293, 347, 389], [67, 317, 317, 487], [163, 163, 193, 193], [97, 179, 263, 409], [59, 113, 449, 467], [151, 151, 359, 359]]
theorem level11231220 : Covers 11231220 gs 11231220 :=
  enlarge_residue (n:=17) (ws:=words660660) level660660 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 11231220 527 = true := check_of_cover (by decide) level11231220
#print axioms fallback
end Q11231220
namespace Q11741730
def allowed : List Nat := [19, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 233, 239, 241, 257, 271, 277, 281, 283, 293, 307, 311, 317, 331, 347, 349, 379, 383, 389, 401, 409, 419, 421, 439, 457, 461, 463, 467, 487, 499, 503, 509, 523]
abbrev gs := gensFor 11741730 529 11741730
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 11741730 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 11741730 gs 2 :=
  enlarge_residue (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [29]]
theorem level6 : Covers 11741730 gs 6 :=
  enlarge_residue (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [37], [43], [19]]
theorem level30 : Covers 11741730 gs 30 :=
  enlarge_residue (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [331], [31], [151], [61], [181]]
theorem level210 : Covers 11741730 gs 210 :=
  enlarge_residue (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[], [211], [421], [59, 89], [29, 29], [53, 107], [149, 179], [19, 199], [41, 41], [31, 61]]
theorem level2310 : Covers 11741730 gs 2310 :=
  enlarge_residue (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[], [29, 239], [83, 167], [233, 347], [29, 67, 107], [37, 47, 89], [41, 47, 193], [139, 349], [419, 419], [461, 461], [173, 227], [103, 157]]
theorem level30030 : Covers 11741730 gs 30030 :=
  enlarge_residue (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[], [29, 79, 163, 317], [107, 127, 179], [107, 257, 439], [29, 37, 41, 157], [83, 113, 349], [43, 43, 137, 317], [79, 137, 197], [59, 509], [67, 73, 83, 137], [283, 311, 347], [197, 409, 467], [29, 73, 383], [37, 43, 151], [103, 151, 307], [31, 131, 281]]
theorem level510510 : Covers 11741730 gs 510510 :=
  enlarge_residue (n:=17) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words510510 : List (List Nat) := [[], [47, 181, 283, 461], [19, 97, 277], [29, 37, 271, 467], [53, 379, 389, 487], [53, 137, 227, 503], [101, 107, 149, 227], [37, 37, 487, 487], [53, 53, 467, 467], [61, 139, 257, 257], [37, 37, 41, 179, 241], [197, 283, 419, 499], [127, 149, 389, 463], [41, 71, 101, 191], [73, 127, 181, 331], [29, 41, 61, 223, 283], [43, 61, 61, 89, 293], [19, 31, 179, 191, 211], [31, 31, 97, 157, 379], [43, 383, 401, 439], [409, 463, 523], [47, 47, 53, 149, 457]]
theorem level11741730 : Covers 11741730 gs 11741730 :=
  enlarge_residue (n:=23) (ws:=words510510) level510510 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 11741730 529 = true := check_of_cover (by decide) level11741730
#print axioms fallback
end Q11741730
namespace Q13123110
def allowed : List Nat := [17, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 227, 229, 233, 239, 241, 251, 269, 271, 277, 281, 293, 307, 311, 313, 317, 331, 337, 347, 349, 373, 389, 397, 401, 419, 421, 439, 443, 449, 461, 467, 479, 491, 499, 509, 521, 523]
abbrev gs := gensFor 13123110 537 13123110
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 13123110 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 13123110 gs 2 :=
  enlarge_residue (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [17]]
theorem level6 : Covers 13123110 gs 6 :=
  enlarge_residue (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [37], [43], [79]]
theorem level30 : Covers 13123110 gs 30 :=
  enlarge_residue (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [331], [31], [151], [61], [181]]
theorem level210 : Covers 13123110 gs 210 :=
  enlarge_residue (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[], [211], [421], [17, 173], [29, 29], [53, 107], [149, 179], [31, 271], [41, 41], [31, 61]]
theorem level2310 : Covers 13123110 gs 2310 :=
  enlarge_residue (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[], [29, 239], [83, 167], [233, 347], [29, 67, 107], [37, 47, 89], [41, 47, 193], [139, 349], [419, 419], [461, 461], [173, 227], [103, 157]]
theorem level30030 : Covers 13123110 gs 30030 :=
  enlarge_residue (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[], [29, 37, 41, 157], [43, 241, 397], [17, 31, 107, 499], [37, 43, 151], [179, 199, 521], [47, 47, 73, 73], [79, 137, 197], [41, 97, 109, 317], [17, 17, 41, 479], [59, 509], [31, 31, 37, 163], [107, 127, 179], [103, 151, 307], [37, 47, 103, 113], [17, 313, 491], [211, 239, 449], [17, 251, 373]]
theorem level570570 : Covers 13123110 gs 570570 :=
  enlarge_residue (n:=19) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words570570 : List (List Nat) := [[], [29, 31, 151, 269], [79, 127, 241, 307], [29, 37, 271, 467], [29, 31, 101, 109, 211], [17, 59, 277, 421], [97, 181, 199, 397], [17, 97, 157, 227], [107, 137, 449, 491], [37, 139, 163, 439], [17, 137, 389, 461], [31, 37, 47, 397, 467], [47, 241, 311, 523], [83, 113, 193, 313], [17, 17, 17, 73, 293, 523], [113, 137, 349, 439], [59, 59, 73, 131, 137], [113, 229, 337, 479], [31, 131, 281], [53, 61, 113, 139], [43, 97, 103, 107, 401], [37, 191, 421, 443]]
theorem level13123110 : Covers 13123110 gs 13123110 :=
  enlarge_residue (n:=23) (ws:=words570570) level570570 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 13123110 537 = true := check_of_cover (by decide) level13123110
#print axioms fallback
end Q13123110
namespace Q14804790
def allowed : List Nat := [19, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 233, 239, 241, 257, 269, 277, 281, 283, 307, 311, 317, 331, 337, 347, 349, 367, 389, 397, 409, 419, 421, 439, 449, 461, 463, 467, 487, 491, 503, 509, 521, 523, 541]
abbrev gs := gensFor 14804790 545 14804790
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 14804790 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 14804790 gs 2 :=
  enlarge_residue (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [23]]
theorem level6 : Covers 14804790 gs 6 :=
  enlarge_residue (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [37], [43], [19]]
theorem level30 : Covers 14804790 gs 30 :=
  enlarge_residue (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [331], [31], [151], [61], [181]]
theorem level210 : Covers 14804790 gs 210 :=
  enlarge_residue (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[], [211], [421], [59, 89], [23, 137], [53, 107], [149, 179], [19, 199], [41, 41], [31, 61]]
theorem level2310 : Covers 14804790 gs 2310 :=
  enlarge_residue (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[], [19, 193, 223], [83, 167], [233, 347], [37, 131, 173], [37, 47, 89], [41, 47, 193], [139, 349], [419, 419], [461, 461], [173, 227], [103, 157]]
theorem level30030 : Covers 14804790 gs 30030 :=
  enlarge_residue (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[], [43, 89, 197, 199], [107, 127, 179], [107, 257, 439], [23, 83, 409], [83, 113, 349], [23, 59, 61, 193], [79, 137, 197], [59, 509], [67, 73, 83, 137], [283, 311, 347], [23, 23, 157, 367], [19, 41, 41, 409], [37, 43, 151], [103, 151, 307], [31, 131, 281]]
theorem level510510 : Covers 14804790 gs 510510 :=
  enlarge_residue (n:=17) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words510510 : List (List Nat) := [[], [61, 139, 257, 257], [37, 79, 233, 449], [19, 269, 349, 419], [67, 257, 317, 367], [47, 53, 79, 239, 521], [47, 181, 283, 461], [41, 71, 101, 191], [19, 67, 181, 233, 389], [23, 31, 59, 71, 73, 101], [97, 227, 449, 541], [113, 149, 179, 197], [37, 37, 487, 487], [149, 337, 409, 503], [31, 43, 79, 223], [19, 59, 71, 71, 491], [23, 71, 71, 193, 239], [19, 19, 31, 37, 59, 137], [19, 23, 83, 223, 397], [43, 47, 79, 101, 109], [37, 37, 41, 179, 241], [53, 53, 467, 467], [127, 149, 389, 463], [19, 97, 277], [101, 167, 173, 461], [409, 463, 523], [73, 127, 181, 331], [31, 59, 97, 179, 223]]
theorem level14804790 : Covers 14804790 gs 14804790 :=
  enlarge_residue (n:=29) (ws:=words510510) level510510 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 14804790 545 = true := check_of_cover (by decide) level14804790
#print axioms fallback
end Q14804790
namespace Q15825810
def allowed : List Nat := [19, 23, 29, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 257, 263, 269, 271, 277, 283, 293, 307, 317, 331, 347, 349, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 439, 449, 461, 463, 467, 487, 491, 509, 521, 523, 541, 547]
abbrev gs := gensFor 15825810 549 15825810
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 15825810 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 15825810 gs 2 :=
  enlarge_residue (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [23]]
theorem level6 : Covers 15825810 gs 6 :=
  enlarge_residue (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [37], [43], [19]]
theorem level30 : Covers 15825810 gs 30 :=
  enlarge_residue (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [331], [241], [151], [61], [181]]
theorem level210 : Covers 15825810 gs 210 :=
  enlarge_residue (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[], [211], [421], [59, 89], [29, 29], [53, 107], [149, 179], [19, 199], [41, 41], [67, 373]]
theorem level2310 : Covers 15825810 gs 2310 :=
  enlarge_residue (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[], [29, 239], [83, 167], [233, 347], [29, 67, 107], [37, 47, 89], [41, 47, 193], [139, 349], [419, 419], [461, 461], [173, 227], [103, 157]]
theorem level30030 : Covers 15825810 gs 30030 :=
  enlarge_residue (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[], [29, 79, 163, 317], [107, 127, 179], [89, 227, 547], [23, 83, 409], [83, 113, 349], [23, 59, 61, 193], [79, 137, 197], [59, 509], [67, 73, 83, 137], [191, 263, 547], [23, 23, 157, 367], [29, 73, 383], [37, 43, 151], [103, 151, 307], [127, 137, 359]]
theorem level510510 : Covers 15825810 gs 510510 :=
  enlarge_residue (n:=17) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words510510 : List (List Nat) := [[], [37, 37, 487, 487], [19, 97, 277], [41, 71, 101, 191], [43, 47, 79, 101, 109], [29, 37, 271, 467], [23, 29, 53, 491], [29, 103, 127, 179, 181], [47, 181, 283, 461], [19, 23, 61, 107, 109], [43, 307, 389, 509], [29, 73, 191, 293, 491], [43, 383, 401, 439], [53, 53, 467, 467], [19, 269, 349, 419], [23, 29, 89, 193, 269], [409, 463, 523], [71, 71, 127, 137, 149], [307, 307, 307, 307], [379, 379, 449, 449], [37, 79, 233, 449], [61, 167, 229, 467], [127, 149, 389, 463], [163, 307, 491, 521], [61, 139, 257, 257], [19, 23, 83, 223, 397], [37, 43, 71, 113, 277], [47, 149, 241, 487], [53, 379, 389, 487], [97, 227, 449, 541]]
theorem level15825810 : Covers 15825810 gs 15825810 :=
  enlarge_residue (n:=31) (ws:=words510510) level510510 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 15825810 549 = true := check_of_cover (by decide) level15825810
#print axioms fallback
end Q15825810
namespace Q16546530
def allowed : List Nat := [17, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 271, 281, 293, 307, 313, 331, 337, 347, 349, 373, 379, 397, 401, 409, 419, 421, 433, 439, 443, 449, 457, 461, 467, 479, 487, 491, 499, 503, 509, 521, 547]
abbrev gs := gensFor 16546530 552 16546530
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) (by decide +kernel)
theorem level1 : Covers 16546530 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[]]
theorem level2 : Covers 16546530 gs 2 :=
  enlarge_residue (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2 : List (List Nat) := [[], [17]]
theorem level6 : Covers 16546530 gs 6 :=
  enlarge_residue (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words6 : List (List Nat) := [[], [37], [43], [79]]
theorem level30 : Covers 16546530 gs 30 :=
  enlarge_residue (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30 : List (List Nat) := [[], [331], [31], [151], [61], [181]]
theorem level210 : Covers 16546530 gs 210 :=
  enlarge_residue (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words210 : List (List Nat) := [[], [211], [421], [17, 173], [23, 137], [53, 107], [149, 179], [31, 271], [41, 41], [31, 61]]
theorem level2310 : Covers 16546530 gs 2310 :=
  enlarge_residue (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words2310 : List (List Nat) := [[], [17, 53, 241], [83, 167], [233, 347], [37, 131, 173], [37, 47, 89], [41, 47, 193], [139, 349], [419, 419], [461, 461], [173, 227], [103, 157]]
theorem level30030 : Covers 16546530 gs 30030 :=
  enlarge_residue (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words30030 : List (List Nat) := [[], [17, 23, 109, 229], [43, 241, 397], [17, 31, 107, 499], [37, 43, 151], [179, 199, 521], [47, 47, 73, 73], [79, 137, 197], [23, 61, 83, 499], [17, 17, 41, 479], [59, 509], [31, 31, 37, 163], [107, 127, 179], [23, 83, 409], [37, 47, 103, 113], [17, 313, 491], [17, 23, 127, 433], [17, 251, 373]]
theorem level570570 : Covers 16546530 gs 570570 :=
  enlarge_residue (n:=19) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) (by decide +kernel)
def words570570 : List (List Nat) := [[], [179, 179, 227, 293], [53, 67, 101, 239, 419], [31, 37, 103, 157, 433], [17, 23, 103, 331, 457], [23, 59, 61, 193], [67, 67, 397, 397], [17, 97, 157, 227], [17, 223, 263, 487], [17, 53, 83, 101, 307], [17, 37, 101, 107, 197], [17, 31, 109, 139, 503], [17, 47, 67, 173, 419], [107, 137, 449, 491], [17, 23, 23, 47, 139, 229], [73, 251, 401, 547], [23, 83, 127, 149, 173], [17, 53, 79, 149, 461], [83, 131, 151, 547], [31, 131, 281], [79, 127, 241, 307], [37, 191, 421, 443], [113, 229, 337, 479], [37, 139, 163, 439], [31, 37, 47, 397, 467], [97, 181, 199, 397], [41, 89, 151, 379], [131, 257, 379, 457]]
theorem level16546530 : Covers 16546530 gs 16546530 :=
  enlarge_residue (n:=29) (ws:=words570570) level570570 ok (by decide) (by decide) (by decide) (by decide +kernel)
theorem fallback : checkGen 16546530 552 = true := check_of_cover (by decide) level16546530
#print axioms fallback
end Q16546530
end FM06.Lower.C9
