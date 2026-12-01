import FamilyRows
import Chunk0After4098Lift01
namespace FM06.Chunk0After4098Sum_141
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_17 : terms 141 entries 0 17 = (225268954283780921/109491200000000000 : Rat) := by
  decide +kernel
theorem s_17_18 : terms 141 entries 17 18 = (81473434543220725456933/120536654208000000000000 : Rat) := by
  decide +kernel
theorem s_0_35 : terms 141 entries 0 35 = (468461578532254486376887/171388055202000000000000 : Rat) := by
  rw [terms_split 141 entries 0 17 18, s_0_17, s_17_18]
  decide +kernel
theorem s_35_18 : terms 141 entries 35 18 = (42690066850362431729/153832440832000000000 : Rat) := by
  decide +kernel
theorem s_53_18 : terms 141 entries 53 18 = (252211749742113996023/1537695495680000000000 : Rat) := by
  decide +kernel
theorem s_35_36 : terms 141 entries 35 36 = (4340204146252465857587352279/9829930658112803840000000000 : Rat) := by
  rw [terms_split 141 entries 35 18 18, s_35_18, s_53_18]
  decide +kernel
theorem s_0_71 : terms 141 entries 0 71 = (203222035743464824554479716441962729719/64009600997890175291524224000000000000 : Rat) := by
  rw [terms_split 141 entries 0 35 36, s_0_35, s_35_36]
  decide +kernel
theorem s_71_17 : terms 141 entries 71 17 = (4053278209399303464871/36801602081280000000000 : Rat) := by
  decide +kernel
theorem s_88_18 : terms 141 entries 88 18 = (31555209638443439143/540291539584000000000 : Rat) := by
  decide +kernel
theorem s_71_35 : terms 141 entries 71 35 = (557053555988031116209602405169/3305118724676281566720000000000 : Rat) := by
  rw [terms_split 141 entries 71 17 18, s_71_17, s_88_18]
  decide +kernel
theorem s_106_18 : terms 141 entries 106 18 = (109592496221480593063/3488584309760000000000 : Rat) := by
  decide +kernel
theorem s_124_18 : terms 141 entries 124 18 = (94426908426010115437731/9529897201280000000000000 : Rat) := by
  decide +kernel
theorem s_106_36 : terms 141 entries 106 36 = (1427257993451317430024136680951/34538989621437774880000000000000 : Rat) := by
  rw [terms_split 141 entries 106 18 18, s_106_18, s_124_18]
  decide +kernel
theorem s_71_71 : terms 141 entries 71 71 = (398226797007238365508310676592001061290766845317/1897530939647834833292829308757264960000000000000 : Rat) := by
  rw [terms_split 141 entries 71 35 36, s_71_35, s_106_36]
  decide +kernel
theorem s_0_142 : terms 141 entries 0 142 = (45557451110875866406228410525922660010436964460566704441731644139529677/13459685098405311450732409328937519437100353773901382072960000000000000 : Rat) := by
  rw [terms_split 141 entries 0 71 71, s_0_71, s_71_71]
  decide +kernel
theorem cesaro : cesLo 141 = (45557451110875866406228410525922660010436964460566704441731644139529677/13459685098405311450732409328937519437100353773901382072960000000000000 : Rat) := by
  rw [ces_terms_cap 141 700 (by decide), primes_eq, entries_eq]
  exact s_0_142
end FM06.Chunk0After4098Sum_141
namespace FM06.Lower.C0.Chunk0After4098.N141
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨141, (6225575/524288 : Rat), (12451151/1048576 : Rat), (5066905887993/1024000000000 : Rat), (791812349817/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (45557451110875866406228410525922660010436964460566704441731644139529677/13459685098405311450732409328937519437100353773901382072960000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (26967757503/3200000000 : Rat)
theorem core_eq : coreData 141 = base := by
  unfold coreData; simp only [show 141<NP by decide,ite_true,FM06.Chunk0After4098Sum_141.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((443197595931+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,247658589851), (3,158534868945), (5,100147586702), (7,84941086717), (11,67902279142), (13,62477425641), (17,54636890796), (19,51677533550), (23,46959992305), (29,41805505141), (31,40428657631), (37,36991042909), (41,35129524214), (43,34298337773), (47,32796987117), (53,30868302765), (59,29241785885), (61,28751136237), (67,27418562656), (71,26622909399), (73,26250041447), (79,25215499504), (83,24588577171), (89,23727881424), (97,22705016875), (101,22237923155), (103,22017540778), (107,21587939686), (109,21383834794), (113,20990410479), (127,19756400077), (131,19439624678), (137,18991278107), (139,18849170513)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 4434 4570 443197595931 weights = [4440, 4446, 4452, 4464, 4470, 4488, 4494, 4500, 4510, 4524, 4530, 4536, 4550, 4554, 4560] := by decide +kernel
theorem family (q : Nat) (lo : 4434≤q) (hi : q<4570) :
    sumDiv q (wList anchor) 0 ≤ 443197595931 ∨ Ankeny.Checker.checkGen q 141=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=443197595931) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q4440.fallback
    · exact Q4446.fallback
    · exact Q4452.fallback
    · exact Q4464.fallback
    · exact Q4470.fallback
    · exact Q4488.fallback
    · exact Q4494.fallback
    · exact Q4500.fallback
    · exact Q4510.fallback
    · exact Q4524.fallback
    · exact Q4530.fallback
    · exact Q4536.fallback
    · exact Q4550.fallback
    · exact Q4554.fallback
    · exact Q4560.fallback
def rowData : List FM06.LowerRows.Row := [⟨4434,4438,12405,12406⟩, ⟨4438,4442,12406,12407⟩, ⟨4442,4446,12407,12409⟩, ⟨4446,4450,12409,12410⟩, ⟨4450,4454,12410,12411⟩, ⟨4454,4458,12411,12413⟩, ⟨4458,4462,12413,12414⟩, ⟨4462,4466,12414,12415⟩, ⟨4466,4470,12415,12417⟩, ⟨4470,4474,12417,12418⟩, ⟨4474,4478,12418,12419⟩, ⟨4478,4482,12419,12421⟩, ⟨4482,4486,12421,12422⟩, ⟨4486,4490,12422,12423⟩, ⟨4490,4494,12423,12424⟩, ⟨4494,4498,12424,12426⟩, ⟨4498,4502,12426,12427⟩, ⟨4502,4506,12427,12428⟩, ⟨4506,4510,12428,12430⟩, ⟨4510,4514,12430,12431⟩, ⟨4514,4518,12431,12432⟩, ⟨4518,4522,12432,12434⟩, ⟨4522,4526,12434,12435⟩, ⟨4526,4530,12435,12436⟩, ⟨4530,4534,12436,12438⟩, ⟨4534,4538,12438,12439⟩, ⟨4538,4542,12439,12440⟩, ⟨4542,4546,12440,12441⟩, ⟨4546,4550,12441,12443⟩, ⟨4550,4554,12443,12444⟩, ⟨4554,4558,12444,12445⟩, ⟨4558,4562,12445,12447⟩, ⟨4562,4566,12447,12448⟩, ⟨4566,4570,12448,12449⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 4434 4570) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After4098.N141
namespace FM06.Chunk0After4098Sum_142
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_17 : terms 142 entries 0 17 = (170205661128451859/82700800000000000 : Rat) := by
  decide +kernel
theorem s_17_18 : terms 142 entries 17 18 = (493002868302534572993851/728349144576000000000000 : Rat) := by
  decide +kernel
theorem s_0_35 : terms 142 entries 0 35 = (181272974577260890814367121/66279772156416000000000000 : Rat) := by
  rw [terms_split 142 entries 0 17 18, s_0_17, s_17_18]
  decide +kernel
theorem s_35_18 : terms 142 entries 35 18 = (1293703325395779495189/4647703531520000000000 : Rat) := by
  decide +kernel
theorem s_53_18 : terms 142 entries 53 18 = (765958861461584152011/4645803412480000000000 : Rat) := by
  decide +kernel
theorem s_35_36 : terms 142 entries 35 36 = (26326587338453123122397274297/59397878870298644480000000000 : Rat) := by
  rw [terms_split 142 entries 35 18 18, s_35_18, s_53_18]
  decide +kernel
theorem s_0_71 : terms 142 entries 0 71 = (614632639432666670952603135785894029009/193390709397880955136094464000000000000 : Rat) := by
  rw [terms_split 142 entries 0 35 36, s_0_35, s_35_36]
  decide +kernel
theorem s_71_18 : terms 142 entries 71 18 = (695688687362388110491/6264102481920000000000 : Rat) := by
  decide +kernel
theorem s_89_18 : terms 142 entries 89 18 = (7746399197707511668041/130589614673920000000000 : Rat) := by
  decide +kernel
theorem s_71_36 : terms 142 entries 71 36 = (47925133436936819937167357759/281286699972449495040000000000 : Rat) := by
  rw [terms_split 142 entries 71 18 18, s_71_18, s_89_18]
  decide +kernel
theorem s_107_18 : terms 142 entries 107 18 = (339788837344377429831/10539978127360000000000 : Rat) := by
  decide +kernel
theorem s_125_18 : terms 142 entries 125 18 = (79186648630671563155479/7198113843520000000000000 : Rat) := by
  decide +kernel
theorem s_107_36 : terms 142 entries 107 36 = (18048328997074981854033054780969/417407363935673534720000000000000 : Rat) := by
  rw [terms_split 142 entries 107 18 18, s_107_18, s_125_18]
  decide +kernel
theorem s_71_72 : terms 142 entries 71 72 = (2156093416265052003085490702796946746062743259/10093249678977844857940581429559920000000000000 : Rat) := by
  rw [terms_split 142 entries 71 36 36, s_71_36, s_107_36]
  decide +kernel
theorem s_0_143 : terms 142 entries 0 143 = (1942666997048904751141470404557069501896938213840175887735556325641707/572752557378949423435421673571809337748951224421335407360000000000000 : Rat) := by
  rw [terms_split 142 entries 0 71 72, s_0_71, s_71_72]
  decide +kernel
theorem cesaro : cesLo 142 = (1942666997048904751141470404557069501896938213840175887735556325641707/572752557378949423435421673571809337748951224421335407360000000000000 : Rat) := by
  rw [ces_terms_cap 142 700 (by decide), primes_eq, entries_eq]
  exact s_0_143
end FM06.Chunk0After4098Sum_142
namespace FM06.Lower.C0.Chunk0After4098.N142
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨142, (12495225/1048576 : Rat), (6247613/524288 : Rat), (50745305069763/10240000000000 : Rat), (396501848267/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1942666997048904751141470404557069501896938213840175887735556325641707/572752557378949423435421673571809337748951224421335407360000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (676576631009/80000000000 : Rat)
theorem core_eq : coreData 142 = base := by
  unfold coreData; simp only [show 142<NP by decide,ite_true,FM06.Chunk0After4098Sum_142.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((445750713569+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,248321738299), (3,158997556487), (5,100427691810), (7,85187206992), (11,68110199241), (13,62673131628), (17,54814865629), (19,51848783152), (23,47120471269), (29,41954119355), (31,40574080876), (37,37128447827), (41,35262550847), (43,34429399995), (47,32924484207), (53,30991183550), (59,29360737800), (61,28868894980), (67,27533063756), (71,26735450418), (73,26361660068), (79,25324544066), (83,24696051005), (89,23833184256), (97,22807715552), (101,22339422729), (103,22118473752), (107,21687760810), (109,21483126532), (113,21088677461), (127,19851416655), (131,19533797648), (137,19084250796), (139,18941761525)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 4570 4706 445750713569 weights = [4578, 4590, 4602, 4620, 4650, 4662, 4674, 4680, 4686, 4690, 4692, 4698, 4704] := by decide +kernel
theorem family (q : Nat) (lo : 4570≤q) (hi : q<4706) :
    sumDiv q (wList anchor) 0 ≤ 445750713569 ∨ Ankeny.Checker.checkGen q 142=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=445750713569) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q4578.fallback
    · exact Q4590.fallback
    · exact Q4602.fallback
    · exact Q4620.fallback
    · exact Q4650.fallback
    · exact Q4662.fallback
    · exact Q4674.fallback
    · exact Q4680.fallback
    · exact Q4686.fallback
    · exact Q4690.fallback
    · exact Q4692.fallback
    · exact Q4698.fallback
    · exact Q4704.fallback
def rowData : List FM06.LowerRows.Row := [⟨4570,4574,12449,12451⟩, ⟨4574,4578,12451,12452⟩, ⟨4578,4582,12452,12453⟩, ⟨4582,4586,12453,12454⟩, ⟨4586,4590,12454,12456⟩, ⟨4590,4594,12456,12457⟩, ⟨4594,4598,12457,12458⟩, ⟨4598,4602,12458,12460⟩, ⟨4602,4606,12460,12461⟩, ⟨4606,4610,12461,12462⟩, ⟨4610,4614,12462,12463⟩, ⟨4614,4618,12463,12465⟩, ⟨4618,4622,12465,12466⟩, ⟨4622,4626,12466,12467⟩, ⟨4626,4630,12467,12469⟩, ⟨4630,4634,12469,12470⟩, ⟨4634,4638,12470,12471⟩, ⟨4638,4642,12471,12472⟩, ⟨4642,4646,12472,12474⟩, ⟨4646,4650,12474,12475⟩, ⟨4650,4654,12475,12476⟩, ⟨4654,4658,12476,12477⟩, ⟨4658,4662,12477,12479⟩, ⟨4662,4666,12479,12480⟩, ⟨4666,4670,12480,12481⟩, ⟨4670,4674,12481,12483⟩, ⟨4674,4678,12483,12484⟩, ⟨4678,4682,12484,12485⟩, ⟨4682,4686,12485,12486⟩, ⟨4686,4690,12486,12488⟩, ⟨4690,4694,12488,12489⟩, ⟨4694,4698,12489,12490⟩, ⟨4698,4702,12490,12491⟩, ⟨4702,4706,12491,12493⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 4570 4706) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After4098.N142
namespace FM06.Chunk0After4098Sum_143
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_18 : terms 143 entries 0 18 = (120103592021026057/54454400000000000 : Rat) := by
  decide +kernel
theorem s_18_18 : terms 143 entries 18 18 = (11455016058502978728731/21572893056000000000000 : Rat) := by
  decide +kernel
theorem s_0_36 : terms 143 entries 0 36 = (7025257807620617648461909/2567174273664000000000000 : Rat) := by
  rw [terms_split 143 entries 0 18 18, s_0_18, s_18_18]
  decide +kernel
theorem s_36_18 : terms 143 entries 36 18 = (40474982946091331481687/124031496709120000000000 : Rat) := by
  decide +kernel
theorem s_54_18 : terms 143 entries 54 18 = (14920992456356471949/100279228375040000000 : Rat) := by
  decide +kernel
theorem s_36_36 : terms 143 entries 36 36 = (1433111940172762676984921229/3016298536382353040000000000 : Rat) := by
  rw [terms_split 143 entries 36 18 18, s_36_18, s_54_18]
  decide +kernel
theorem s_0_72 : terms 143 entries 0 72 = (3416115789413047415379658035517941681787/1063648901688345253248519552000000000000 : Rat) := by
  rw [terms_split 143 entries 0 36 36, s_0_36, s_36_36]
  decide +kernel
theorem s_72_18 : terms 143 entries 72 18 = (7072990101711944962547/70178901661440000000000 : Rat) := by
  decide +kernel
theorem s_90_18 : terms 143 entries 90 18 = (2062089928250671768941/39526659560960000000000 : Rat) := by
  decide +kernel
theorem s_72_36 : terms 143 entries 72 36 = (2318000863855756400873171631079/15154816184079048322560000000000 : Rat) := by
  rw [terms_split 143 entries 72 18 18, s_72_18, s_90_18]
  decide +kernel
theorem s_108_18 : terms 143 entries 108 18 = (13344724960665955959/563625920000000000000 : Rat) := by
  decide +kernel
theorem s_126_18 : terms 143 entries 126 18 = (18660495764451639213/1784321178112000000000 : Rat) := by
  decide +kernel
theorem s_108_36 : terms 143 entries 108 36 = (3047657533406538515961362547/89283528550147360000000000000 : Rat) := by
  rw [terms_split 143 entries 108 18 18, s_108_18, s_126_18]
  decide +kernel
theorem s_72_72 : terms 143 entries 72 72 = (125728100175883817285524565914015055089855253/672021745591354587212433078536640000000000000 : Rat) := by
  rw [terms_split 143 entries 72 36 36, s_72_36, s_108_36]
  decide +kernel
theorem s_0_144 : terms 143 entries 0 144 = (74871630042128496742013752484849859729991572341906865375607351168657/22028944514574977824439295137377282221113508631589823360000000000000 : Rat) := by
  rw [terms_split 143 entries 0 72 72, s_0_72, s_72_72]
  decide +kernel
theorem cesaro : cesLo 143 = (74871630042128496742013752484849859729991572341906865375607351168657/22028944514574977824439295137377282221113508631589823360000000000000 : Rat) := by
  rw [ces_terms_cap 143 700 (by decide), primes_eq, entries_eq]
  exact s_0_144
end FM06.Chunk0After4098Sum_143
namespace FM06.Lower.C0.Chunk0After4098.N143
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨143, (12539145/1048576 : Rat), (6269573/524288 : Rat), (50814619787793/10240000000000 : Rat), (198521684751/40000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (74871630042128496742013752484849859729991572341906865375607351168657/22028944514574977824439295137377282221113508631589823360000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1357810344639/160000000000 : Rat)
theorem core_eq : coreData 143 = base := by
  unfold coreData; simp only [show 143<NP by decide,ite_true,FM06.Chunk0After4098Sum_143.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((448360943743+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,248954953811), (3,159434251767), (5,100694170968), (7,85420534326), (11,68306356100), (13,62857432139), (17,54981986313), (19,52009399500), (23,47270688124), (29,42092906137), (31,40709799589), (37,37256467478), (41,35386374641), (43,34551342765), (47,33043016566), (53,31105307093), (59,29471114622), (61,28978135667), (67,27639203800), (71,26839727378), (73,26465060729), (79,25425501517), (83,24795518944), (89,23930595242), (97,22902662132), (101,22433235854), (103,22211750996), (107,21779988243), (109,21574853996), (113,21179437744), (127,19939113329), (131,19620700135), (137,19170023788), (139,19027175358)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 4706 4846 448360943743 weights = [4710, 4730, 4740, 4746, 4752, 4758, 4760, 4770, 4788, 4794, 4800, 4810, 4818, 4830, 4836] := by decide +kernel
theorem family (q : Nat) (lo : 4706≤q) (hi : q<4846) :
    sumDiv q (wList anchor) 0 ≤ 448360943743 ∨ Ankeny.Checker.checkGen q 143=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=448360943743) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q4710.fallback
    · exact Q4730.fallback
    · exact Q4740.fallback
    · exact Q4746.fallback
    · exact Q4752.fallback
    · exact Q4758.fallback
    · exact Q4760.fallback
    · exact Q4770.fallback
    · exact Q4788.fallback
    · exact Q4794.fallback
    · exact Q4800.fallback
    · exact Q4810.fallback
    · exact Q4818.fallback
    · exact Q4830.fallback
    · exact Q4836.fallback
def rowData : List FM06.LowerRows.Row := [⟨4706,4710,12493,12494⟩, ⟨4710,4714,12494,12495⟩, ⟨4714,4718,12495,12496⟩, ⟨4718,4722,12496,12498⟩, ⟨4722,4726,12498,12499⟩, ⟨4726,4730,12499,12500⟩, ⟨4730,4734,12500,12501⟩, ⟨4734,4738,12501,12503⟩, ⟨4738,4742,12503,12504⟩, ⟨4742,4746,12504,12505⟩, ⟨4746,4750,12505,12506⟩, ⟨4750,4754,12506,12508⟩, ⟨4754,4758,12508,12509⟩, ⟨4758,4762,12509,12510⟩, ⟨4762,4766,12510,12511⟩, ⟨4766,4770,12511,12513⟩, ⟨4770,4774,12513,12514⟩, ⟨4774,4778,12514,12515⟩, ⟨4778,4782,12515,12516⟩, ⟨4782,4786,12516,12517⟩, ⟨4786,4790,12517,12519⟩, ⟨4790,4794,12519,12520⟩, ⟨4794,4798,12520,12521⟩, ⟨4798,4802,12521,12522⟩, ⟨4802,4806,12522,12524⟩, ⟨4806,4810,12524,12525⟩, ⟨4810,4814,12525,12526⟩, ⟨4814,4818,12526,12527⟩, ⟨4818,4822,12527,12529⟩, ⟨4822,4826,12529,12530⟩, ⟨4826,4830,12530,12531⟩, ⟨4830,4834,12531,12532⟩, ⟨4834,4838,12532,12533⟩, ⟨4838,4842,12533,12535⟩, ⟨4842,4846,12535,12536⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 4706 4846) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After4098.N143
