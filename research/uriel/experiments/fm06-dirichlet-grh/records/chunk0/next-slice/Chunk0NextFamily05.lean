import FamilyRows
import Chunk0NextLift05
namespace FM06.Chunk0NextSum_131
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_16 : terms 131 entries 0 16 = (614042989839752833/305177600000000000 : Rat) := by
  decide +kernel
theorem s_16_17 : terms 131 entries 16 17 = (118192935927891443748767/167981932992000000000000 : Rat) := by
  decide +kernel
theorem s_0_33 : terms 131 entries 0 33 = (83025980973817021156149739/30572711804544000000000000 : Rat) := by
  rw [terms_split 131 entries 0 16 17, s_0_16, s_16_17]
  decide +kernel
theorem s_33_16 : terms 131 entries 33 16 = (5327205437943466461/21875868160000000000 : Rat) := by
  decide +kernel
theorem s_49_17 : terms 131 entries 49 17 = (14593072704493269489/97952399440000000000 : Rat) := by
  decide +kernel
theorem s_33_33 : terms 131 entries 33 33 = (80252737546676332239964671/204465054971860480000000000 : Rat) := by
  rw [terms_split 131 entries 33 16 17, s_33_16, s_49_17]
  decide +kernel
theorem s_0_66 : terms 131 entries 0 66 = (8276587880164762187909607591019443311/2662831924650242287453056000000000000 : Rat) := by
  rw [terms_split 131 entries 0 33 33, s_0_33, s_33_33]
  decide +kernel
theorem s_66_16 : terms 131 entries 66 16 = (3686469455063532827561/33120498484224000000000 : Rat) := by
  decide +kernel
theorem s_82_17 : terms 131 entries 82 17 = (23028581672443402377/480597038080000000000 : Rat) := by
  decide +kernel
theorem s_66_33 : terms 131 entries 66 33 = (9446655852859299821253734081/59330322158468451840000000000 : Rat) := by
  rw [terms_split 131 entries 66 16 17, s_66_16, s_82_17]
  decide +kernel
theorem s_99_16 : terms 131 entries 99 16 = (75508992847644173000001/1839156006673408000000000 : Rat) := by
  decide +kernel
theorem s_115_17 : terms 131 entries 115 17 = (397140458341138371/117124480000000000000 : Rat) := by
  decide +kernel
theorem s_99_33 : terms 131 entries 99 33 = (17843427179104503334713913143/401453272081679840000000000000 : Rat) := by
  rw [terms_split 131 entries 99 16 17, s_99_16, s_115_17]
  decide +kernel
theorem s_66_66 : terms 131 entries 66 66 = (28930386362758587443696667024247673080976059/142046469252011890034557360873920000000000000 : Rat) := by
  rw [terms_split 131 entries 66 33 33, s_66_33, s_99_33]
  decide +kernel
theorem s_0_132 : terms 131 entries 0 132 = (49805058930924687249139169537687625730585994686361760655745566187/15038401443547482629717525431177055551881300856517760000000000000 : Rat) := by
  rw [terms_split 131 entries 0 66 66, s_0_66, s_66_66]
  decide +kernel
theorem cesaro : cesLo 131 = (49805058930924687249139169537687625730585994686361760655745566187/15038401443547482629717525431177055551881300856517760000000000000 : Rat) := by
  rw [ces_terms_cap 131 700 (by decide), primes_eq, entries_eq]
  exact s_0_132
end FM06.Chunk0NextSum_131
namespace FM06.Lower.C0.Chunk0Next.N131
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨131, (3000375/262144 : Rat), (12001501/1048576 : Rat), (24960229962603/5120000000000 : Rat), (780115491141/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (49805058930924687249139169537687625730585994686361760655745566187/15038401443547482629717525431177055551881300856517760000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (325021045247/40000000000 : Rat)
theorem core_eq : coreData 131 = base := by
  unfold coreData; simp only [show 131<NP by decide,ite_true,FM06.Chunk0NextSum_131.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((417267769275+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,241056908097), (3,153957939560), (5,97364573176), (7,82500576589), (11,65846389632), (13,60544402919), (17,52882107927), (19,49990308966), (23,45380896096), (29,40345420170), (31,39000556705), (37,35643271219), (41,33825583376), (43,33014056568), (47,31548372144), (53,29665842163), (59,28078584835), (61,27599851327), (67,26299806638), (71,25523715672), (73,25160051799), (79,24151186289), (83,23539926722), (89,22700872434), (97,21703955679), (101,21248804726), (103,21034066719), (107,20615534808), (109,20416700770), (113,20033477006), (127,18831805197), (131,18523419260)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 3276 3378 417267769275 weights = [3276, 3290, 3294, 3300, 3306, 3312, 3318, 3330, 3348, 3354, 3360, 3366] := by decide +kernel
theorem family (q : Nat) (lo : 3276≤q) (hi : q<3378) :
    sumDiv q (wList anchor) 0 ≤ 417267769275 ∨ Ankeny.Checker.checkGen q 131=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=417267769275) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q3276.fallback
    · exact Q3290.fallback
    · exact Q3294.fallback
    · exact Q3300.fallback
    · exact Q3306.fallback
    · exact Q3312.fallback
    · exact Q3318.fallback
    · exact Q3330.fallback
    · exact Q3348.fallback
    · exact Q3354.fallback
    · exact Q3360.fallback
    · exact Q3366.fallback
def rowData : List FM06.LowerRows.Row := [⟨3276,3279,11957,11959⟩, ⟨3279,3282,11959,11960⟩, ⟨3282,3285,11960,11962⟩, ⟨3285,3288,11962,11963⟩, ⟨3288,3291,11963,11964⟩, ⟨3291,3294,11964,11966⟩, ⟨3294,3297,11966,11967⟩, ⟨3297,3300,11967,11968⟩, ⟨3300,3303,11968,11970⟩, ⟨3303,3306,11970,11971⟩, ⟨3306,3309,11971,11972⟩, ⟨3309,3312,11972,11974⟩, ⟨3312,3315,11974,11975⟩, ⟨3315,3318,11975,11976⟩, ⟨3318,3321,11976,11978⟩, ⟨3321,3324,11978,11979⟩, ⟨3324,3327,11979,11980⟩, ⟨3327,3330,11980,11982⟩, ⟨3330,3333,11982,11983⟩, ⟨3333,3336,11983,11984⟩, ⟨3336,3339,11984,11986⟩, ⟨3339,3342,11986,11987⟩, ⟨3342,3345,11987,11988⟩, ⟨3345,3348,11988,11990⟩, ⟨3348,3351,11990,11991⟩, ⟨3351,3354,11991,11992⟩, ⟨3354,3357,11992,11994⟩, ⟨3357,3360,11994,11995⟩, ⟨3360,3363,11995,11996⟩, ⟨3363,3366,11996,11998⟩, ⟨3366,3369,11998,11999⟩, ⟨3369,3372,11999,12000⟩, ⟨3372,3375,12000,12001⟩, ⟨3375,3378,12001,12003⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 3276 3378) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Next.N131
namespace FM06.Chunk0NextSum_132
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_16 : terms 132 entries 0 16 = (103159641545460971/51251200000000000 : Rat) := by
  decide +kernel
theorem s_16_17 : terms 132 entries 16 17 = (159052070416474153849907/225685650432000000000000 : Rat) := by
  decide +kernel
theorem s_0_33 : terms 132 entries 0 33 = (55811896789503070119313997/20537394189312000000000000 : Rat) := by
  rw [terms_split 132 entries 0 16 17, s_0_16, s_16_17]
  decide +kernel
theorem s_33_16 : terms 132 entries 33 16 = (7182545004841948019/29390479360000000000 : Rat) := by
  decide +kernel
theorem s_49_17 : terms 132 entries 49 17 = (25239766652676411259/168448217907200000000 : Rat) := by
  decide +kernel
theorem s_33_33 : terms 132 entries 33 33 = (54146388576454570225562591/137350571278807040000000000 : Rat) := by
  rw [terms_split 132 entries 33 16 17, s_33_16, s_49_17]
  decide +kernel
theorem s_0_66 : terms 132 entries 0 66 = (5566293142701381755920559220709611253/1788772590604742910655488000000000000 : Rat) := by
  rw [terms_split 132 entries 0 33 33, s_0_33, s_33_33]
  decide +kernel
theorem s_66_16 : terms 132 entries 66 16 = (3124820207418764824181/27811105597440000000000 : Rat) := by
  decide +kernel
theorem s_82_17 : terms 132 entries 82 17 = (15721289377634839269/322843811840000000000 : Rat) := by
  decide +kernel
theorem s_66_33 : terms 132 entries 66 33 = (2567569790637513805620635767/15942193434947248128000000000 : Rat) := by
  rw [terms_split 132 entries 66 16 17, s_66_16, s_82_17]
  decide +kernel
theorem s_99_17 : terms 132 entries 99 17 = (1309778573386982801359/30886589425049600000000 : Rat) := by
  decide +kernel
theorem s_116_17 : terms 132 entries 116 17 = (3958423861363035343/936995840000000000000 : Rat) := by
  decide +kernel
theorem s_99_34 : terms 132 entries 99 34 = (599040876758246238618367365451/12846504706613754880000000000000 : Rat) := by
  rw [terms_split 132 entries 99 17 17, s_99_17, s_116_17]
  decide +kernel
theorem s_66_67 : terms 132 entries 66 67 = (21455281373434509313940369128585213438817827/103306523092372283661496262453760000000000000 : Rat) := by
  rw [terms_split 132 entries 66 33 34, s_66_33, s_99_34]
  decide +kernel
theorem s_0_133 : terms 132 entries 0 133 = (399357428600199166242200954101906120185224069841104281489759035121/120307211548379861037740203449416444415050406852142080000000000000 : Rat) := by
  rw [terms_split 132 entries 0 66 67, s_0_66, s_66_67]
  decide +kernel
theorem cesaro : cesLo 132 = (399357428600199166242200954101906120185224069841104281489759035121/120307211548379861037740203449416444415050406852142080000000000000 : Rat) := by
  rw [ces_terms_cap 132 700 (by decide), primes_eq, entries_eq]
  exact s_0_133
end FM06.Chunk0NextSum_132
namespace FM06.Lower.C0.Chunk0Next.N132
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨132, (12047221/1048576 : Rat), (6023611/524288 : Rat), (49996706115039/10240000000000 : Rat), (390653418929/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (399357428600199166242200954101906120185224069841104281489759035121/120307211548379861037740203449416444415050406852142080000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1304957872103/160000000000 : Rat)
theorem core_eq : coreData 132 = base := by
  unfold coreData; simp only [show 132<NP by decide,ite_true,FM06.Chunk0NextSum_132.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((419916953673+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,241725367679), (3,154420950652), (5,97646301916), (7,82747551954), (11,66054332754), (13,60739875601), (17,53059488230), (19,50160831042), (23,45540440456), (29,40492880464), (31,39144769088), (37,35779325746), (41,33957186187), (43,33143662545), (47,31674355301), (53,29787136751), (59,28195890943), (61,27715946746), (67,26412597021), (71,25634518322), (73,25269919192), (79,24258444489), (83,23645593221), (89,22804339556), (97,21804785611), (101,21348420786), (103,21133109099), (107,20713452042), (109,20514082245), (113,20129821606), (127,18924862373), (131,18615623539)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 3378 3483 419916953673 weights = [3384, 3390, 3402, 3408, 3410, 3420, 3430, 3432, 3444, 3450, 3458, 3468, 3480] := by decide +kernel
theorem family (q : Nat) (lo : 3378≤q) (hi : q<3483) :
    sumDiv q (wList anchor) 0 ≤ 419916953673 ∨ Ankeny.Checker.checkGen q 132=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=419916953673) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q3384.fallback
    · exact Q3390.fallback
    · exact Q3402.fallback
    · exact Q3408.fallback
    · exact Q3410.fallback
    · exact Q3420.fallback
    · exact Q3430.fallback
    · exact Q3432.fallback
    · exact Q3444.fallback
    · exact Q3450.fallback
    · exact Q3458.fallback
    · exact Q3468.fallback
    · exact Q3480.fallback
def rowData : List FM06.LowerRows.Row := [⟨3378,3381,12003,12004⟩, ⟨3381,3384,12004,12005⟩, ⟨3384,3387,12005,12007⟩, ⟨3387,3390,12007,12008⟩, ⟨3390,3393,12008,12009⟩, ⟨3393,3396,12009,12011⟩, ⟨3396,3399,12011,12012⟩, ⟨3399,3402,12012,12013⟩, ⟨3402,3405,12013,12015⟩, ⟨3405,3408,12015,12016⟩, ⟨3408,3411,12016,12017⟩, ⟨3411,3414,12017,12018⟩, ⟨3414,3417,12018,12020⟩, ⟨3417,3420,12020,12021⟩, ⟨3420,3423,12021,12022⟩, ⟨3423,3426,12022,12024⟩, ⟨3426,3429,12024,12025⟩, ⟨3429,3432,12025,12026⟩, ⟨3432,3435,12026,12028⟩, ⟨3435,3438,12028,12029⟩, ⟨3438,3441,12029,12030⟩, ⟨3441,3444,12030,12031⟩, ⟨3444,3447,12031,12033⟩, ⟨3447,3450,12033,12034⟩, ⟨3450,3453,12034,12035⟩, ⟨3453,3456,12035,12037⟩, ⟨3456,3459,12037,12038⟩, ⟨3459,3462,12038,12039⟩, ⟨3462,3465,12039,12040⟩, ⟨3465,3468,12040,12042⟩, ⟨3468,3471,12042,12043⟩, ⟨3471,3474,12043,12044⟩, ⟨3474,3477,12044,12045⟩, ⟨3477,3480,12045,12047⟩, ⟨3480,3483,12047,12048⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 3378 3483) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Next.N132
namespace FM06.Chunk0NextSum_133
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_16 : terms 133 entries 0 16 = (89124672672254117/44262400000000000 : Rat) := by
  decide +kernel
theorem s_16_17 : terms 133 entries 16 17 = (12672123125981030213273/17952267648000000000000 : Rat) := by
  decide +kernel
theorem s_0_33 : terms 133 entries 0 33 = (158664867283255994740211/58344869856000000000000 : Rat) := by
  rw [terms_split 133 entries 0 16 17, s_0_16, s_16_17]
  decide +kernel
theorem s_33_17 : terms 133 entries 33 17 = (84049389030830043237/310937912320000000000 : Rat) := by
  decide +kernel
theorem s_50_17 : terms 133 entries 50 17 = (16314915594822853749/129891077120000000000 : Rat) := by
  decide +kernel
theorem s_33_34 : terms 133 entries 33 34 = (5870459155906241316908793/14827618490325760000000000 : Rat) := by
  rw [terms_split 133 entries 33 17 17, s_33_17, s_50_17]
  decide +kernel
theorem s_0_67 : terms 133 entries 0 67 = (3957843772527905582637250973265691/1270435078554504908136000000000000 : Rat) := by
  rw [terms_split 133 entries 0 33 34, s_0_33, s_33_34]
  decide +kernel
theorem s_67_16 : terms 133 entries 67 16 = (19065495213707513752367/168130774748160000000000 : Rat) := by
  decide +kernel
theorem s_83_17 : terms 133 entries 83 17 = (2413528646046111543/48793439744000000000 : Rat) := by
  decide +kernel
theorem s_67_33 : terms 133 entries 67 33 = (19620235153844107441802068343/120472257207271818240000000000 : Rat) := by
  rw [terms_split 133 entries 67 16 17, s_67_16, s_83_17]
  decide +kernel
theorem s_100_17 : terms 133 entries 100 17 = (81664435958793763163079/1867234724332544000000000 : Rat) := by
  decide +kernel
theorem s_117_17 : terms 133 entries 117 17 = (5614470527306502837/1112682560000000000000 : Rat) := by
  decide +kernel
theorem s_100_34 : terms 133 entries 100 34 = (10418393091171366127016032572951/213573140747453674880000000000000 : Rat) := by
  rw [terms_split 133 entries 100 17 17, s_100_17, s_117_17]
  decide +kernel
theorem s_67_67 : terms 133 entries 67 67 = (249899157814709495364755663343749206542687967/1180761275657348835912258062264460000000000000 : Rat) := by
  rw [terms_split 133 entries 67 33 34, s_67_33, s_100_34]
  decide +kernel
theorem s_0_134 : terms 133 entries 0 134 = (3127035913465901530242199377784691257239487312426245603035422457/939900090221717664357345339448565971992581303532360000000000000 : Rat) := by
  rw [terms_split 133 entries 0 67 67, s_0_67, s_67_67]
  decide +kernel
theorem cesaro : cesLo 133 = (3127035913465901530242199377784691257239487312426245603035422457/939900090221717664357345339448565971992581303532360000000000000 : Rat) := by
  rw [ces_terms_cap 133 700 (by decide), primes_eq, entries_eq]
  exact s_0_134
end FM06.Chunk0NextSum_133
namespace FM06.Lower.C0.Chunk0Next.N133
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨133, (377899/32768 : Rat), (12092769/1048576 : Rat), (6259119038109/1280000000000 : Rat), (31299927383/6400000000 : Rat), (0/1 : Rat), (0/1 : Rat), (3127035913465901530242199377784691257239487312426245603035422457/939900090221717664357345339448565971992581303532360000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (654915781609/80000000000 : Rat)
theorem core_eq : coreData 133 = base := by
  unfold coreData; simp only [show 133<NP by decide,ite_true,FM06.Chunk0NextSum_133.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((422541376934+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,242393262997), (3,154883918673), (5,97927855468), (7,82994432315), (11,66262267680), (13,60935366829), (17,53236924766), (19,50331423227), (23,45700076530), (29,40640455353), (31,39289102006), (37,35915515365), (41,34088931753), (43,33273414660), (47,31800490613), (53,29908591033), (59,28313362965), (61,27832209906), (67,26525560090), (71,25745496542), (73,25379963497), (79,24365883266), (83,23751442486), (89,22907992404), (97,21905804715), (101,21448227560), (103,21232342931), (107,20811562115), (109,20611657225), (113,20226360974), (127,19018118180), (131,18708027419)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 3483 3591 422541376934 weights = [3486, 3498, 3500, 3504, 3510, 3528, 3534, 3540, 3542, 3552, 3564, 3570, 3588] := by decide +kernel
theorem family (q : Nat) (lo : 3483≤q) (hi : q<3591) :
    sumDiv q (wList anchor) 0 ≤ 422541376934 ∨ Ankeny.Checker.checkGen q 133=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=422541376934) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q3486.fallback
    · exact Q3498.fallback
    · exact Q3500.fallback
    · exact Q3504.fallback
    · exact Q3510.fallback
    · exact Q3528.fallback
    · exact Q3534.fallback
    · exact Q3540.fallback
    · exact Q3542.fallback
    · exact Q3552.fallback
    · exact Q3564.fallback
    · exact Q3570.fallback
    · exact Q3588.fallback
def rowData : List FM06.LowerRows.Row := [⟨3483,3486,12048,12049⟩, ⟨3486,3489,12049,12051⟩, ⟨3489,3492,12051,12052⟩, ⟨3492,3495,12052,12053⟩, ⟨3495,3498,12053,12054⟩, ⟨3498,3501,12054,12056⟩, ⟨3501,3504,12056,12057⟩, ⟨3504,3507,12057,12058⟩, ⟨3507,3510,12058,12059⟩, ⟨3510,3513,12059,12061⟩, ⟨3513,3516,12061,12062⟩, ⟨3516,3519,12062,12063⟩, ⟨3519,3522,12063,12064⟩, ⟨3522,3525,12064,12066⟩, ⟨3525,3528,12066,12067⟩, ⟨3528,3531,12067,12068⟩, ⟨3531,3534,12068,12069⟩, ⟨3534,3537,12069,12071⟩, ⟨3537,3540,12071,12072⟩, ⟨3540,3543,12072,12073⟩, ⟨3543,3546,12073,12074⟩, ⟨3546,3549,12074,12076⟩, ⟨3549,3552,12076,12077⟩, ⟨3552,3555,12077,12078⟩, ⟨3555,3558,12078,12079⟩, ⟨3558,3561,12079,12081⟩, ⟨3561,3564,12081,12082⟩, ⟨3564,3567,12082,12083⟩, ⟨3567,3570,12083,12084⟩, ⟨3570,3573,12084,12086⟩, ⟨3573,3576,12086,12087⟩, ⟨3576,3579,12087,12088⟩, ⟨3579,3582,12088,12089⟩, ⟨3582,3585,12089,12091⟩, ⟨3585,3588,12091,12092⟩, ⟨3588,3591,12092,12093⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 3483 3591) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Next.N133
