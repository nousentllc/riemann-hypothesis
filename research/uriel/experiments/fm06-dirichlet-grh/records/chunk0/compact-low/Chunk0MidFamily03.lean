import FamilyRows
import Chunk0MidLift03
namespace FM06.Chunk0MidSum_73
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_18 : terms 73 entries 0 18 = (6060037655637035683/2891033600000000000 : Rat) := by
  decide +kernel
theorem s_18_19 : terms 73 entries 18 19 = (4645370501512059851041/11012735616000000000000 : Rat) := by
  decide +kernel
theorem s_0_37 : terms 73 entries 0 37 = (21448928384218573916258431/8518350998976000000000000 : Rat) := by
  rw [terms_split 73 entries 0 18 19, s_0_18, s_18_19]
  decide +kernel
theorem s_37_18 : terms 73 entries 37 18 = (11809626901470575821767/63316778040320000000000 : Rat) := by
  decide +kernel
theorem s_55_19 : terms 73 entries 55 19 = (41551829436233907687/1279787355136000000000 : Rat) := by
  decide +kernel
theorem s_37_37 : terms 73 entries 37 37 = (118690731612259473671777091663/542005644691475130880000000000 : Rat) := by
  rw [terms_split 73 entries 37 18 19, s_37_18, s_55_19]
  decide +kernel
theorem s_0_74 : terms 73 entries 0 74 = (301866972719032623699438539851801019819/110293138953478982226053874000000000000 : Rat) := by
  rw [terms_split 73 entries 0 37 37, s_0_37, s_37_37]
  decide +kernel
theorem cesaro : cesLo 73 = (301866972719032623699438539851801019819/110293138953478982226053874000000000000 : Rat) := by
  rw [ces_terms_cap 73 700 (by decide), primes_eq, entries_eq]
  exact s_0_74
end FM06.Chunk0MidSum_73
namespace FM06.Lower.C0.Chunk0Mid.N73
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨73, (8959037/1048576 : Rat), (4479519/524288 : Rat), (21965834143707/5120000000000 : Rat), (686540621733/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (301866972719032623699438539851801019819/110293138953478982226053874000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (973546876283/160000000000 : Rat)
theorem core_eq : coreData 73 = base := by
  unfold coreData; simp only [show 73<NP by decide,ite_true,FM06.Chunk0MidSum_73.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((256251544263+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,195132198924), (3,121811979506), (5,77932225899), (7,65419204482), (11,51420771828), (13,46971960460), (17,40552724228), (19,38134066431), (23,34284853227), (29,30090444573), (31,28972627950), (37,26187343553), (41,24683130813), (43,24012468437), (47,22802910182), (53,21253033658), (59,19949676627), (61,19557404769), (67,18493600015), (71,17860008985), (73,17563468114)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 421 439 256251544263 weights = [426, 430, 432, 434, 438] := by decide +kernel
theorem family (q : Nat) (lo : 421≤q) (hi : q<439) :
    sumDiv q (wList anchor) 0 ≤ 256251544263 ∨ Ankeny.Checker.checkGen q 73=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=256251544263) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q426.fallback
    · exact Q430.fallback
    · exact Q432.fallback
    · exact Q434.fallback
    · exact Q438.fallback
def rowData : List FM06.LowerRows.Row := [⟨421,422,8926,8930⟩, ⟨422,423,8930,8933⟩, ⟨423,424,8933,8937⟩, ⟨424,425,8937,8940⟩, ⟨425,426,8940,8944⟩, ⟨426,427,8944,8947⟩, ⟨427,428,8947,8951⟩, ⟨428,429,8951,8954⟩, ⟨429,430,8954,8958⟩, ⟨430,431,8958,8961⟩, ⟨431,432,8961,8965⟩, ⟨432,433,8965,8968⟩, ⟨433,434,8968,8971⟩, ⟨434,435,8971,8975⟩, ⟨435,436,8975,8978⟩, ⟨436,437,8978,8982⟩, ⟨437,438,8982,8985⟩, ⟨438,439,8985,8988⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 421 439) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Mid.N73
namespace FM06.Chunk0MidSum_74
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_18 : terms 74 entries 0 18 = (12303810623118347773/5861273600000000000 : Rat) := by
  decide +kernel
theorem s_18_19 : terms 74 entries 18 19 = (37051962127548561211/87215586000000000000 : Rat) := by
  decide +kernel
theorem s_0_37 : terms 74 entries 0 37 = (87179441957749463710676237/34540162954752000000000000 : Rat) := by
  rw [terms_split 74 entries 0 18 19, s_0_18, s_18_19]
  decide +kernel
theorem s_37_19 : terms 74 entries 37 19 = (330246810481683808179/1734706247680000000000 : Rat) := by
  decide +kernel
theorem s_56_19 : terms 74 entries 56 19 = (17270877390201986239797/473521321400320000000000 : Rat) := by
  decide +kernel
theorem s_37_38 : terms 74 entries 37 38 = (122953708957471102375804735737/542005644691475130880000000000 : Rat) := by
  rw [terms_split 74 entries 37 19 19, s_37_19, s_56_19]
  decide +kernel
theorem s_0_75 : terms 74 entries 0 75 = (77670413226102855676704584562769639661639/28235043572090619449869791744000000000000 : Rat) := by
  rw [terms_split 74 entries 0 37 38, s_0_37, s_37_38]
  decide +kernel
theorem cesaro : cesLo 74 = (77670413226102855676704584562769639661639/28235043572090619449869791744000000000000 : Rat) := by
  rw [ces_terms_cap 74 700 (by decide), primes_eq, entries_eq]
  exact s_0_75
end FM06.Chunk0MidSum_74
namespace FM06.Lower.C0.Chunk0Mid.N74
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨74, (9020191/1048576 : Rat), (281881/32768 : Rat), (22035148861737/5120000000000 : Rat), (688706706673/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (77670413226102855676704584562769639661639/28235043572090619449869791744000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (980045131103/160000000000 : Rat)
theorem core_eq : coreData 74 = base := by
  unfold coreData; simp only [show 74<NP by decide,ite_true,FM06.Chunk0MidSum_74.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((259353665068+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,196070137157), (3,122473013490), (5,78330389509), (7,65769747065), (11,51717200366), (13,47250907444), (17,40806092658), (19,38377659200), (23,34512680912), (29,30300743517), (31,29178174980), (37,26380884309), (41,24870064873), (43,24196428599), (47,22981451909), (53,21424514430), (59,20115113038), (61,19720994736), (67,18652140773), (71,18015495792), (73,17717514921)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 439 457 259353665068 weights = [440, 442, 444, 448, 450, 456] := by decide +kernel
theorem family (q : Nat) (lo : 439≤q) (hi : q<457) :
    sumDiv q (wList anchor) 0 ≤ 259353665068 ∨ Ankeny.Checker.checkGen q 74=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=259353665068) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q440.fallback
    · exact Q442.fallback
    · exact Q444.fallback
    · exact Q448.fallback
    · exact Q450.fallback
    · exact Q456.fallback
def rowData : List FM06.LowerRows.Row := [⟨439,440,8988,8992⟩, ⟨440,441,8992,8995⟩, ⟨441,442,8995,8998⟩, ⟨442,443,8998,9002⟩, ⟨443,444,9002,9005⟩, ⟨444,445,9005,9008⟩, ⟨445,446,9008,9012⟩, ⟨446,447,9012,9015⟩, ⟨447,448,9015,9018⟩, ⟨448,449,9018,9022⟩, ⟨449,450,9022,9025⟩, ⟨450,451,9025,9028⟩, ⟨451,452,9028,9031⟩, ⟨452,453,9031,9035⟩, ⟨453,454,9035,9038⟩, ⟨454,455,9038,9041⟩, ⟨455,456,9041,9044⟩, ⟨456,457,9044,9048⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 439 457) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Mid.N74
namespace FM06.Chunk0MidSum_75
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_19 : terms 75 entries 0 19 = (208125765582710403/99008000000000000 : Rat) := by
  decide +kernel
theorem s_19_19 : terms 75 entries 19 19 = (532735377631518582911/1116359500800000000000 : Rat) := by
  decide +kernel
theorem s_0_38 : terms 75 entries 0 38 = (22272518752974515504757743/8635040738688000000000000 : Rat) := by
  rw [terms_split 75 entries 0 19 19, s_0_19, s_19_19]
  decide +kernel
theorem s_38_19 : terms 75 entries 38 19 = (84795843882623183651/586049408000000000000 : Rat) := by
  decide +kernel
theorem s_57_19 : terms 75 entries 57 19 = (6458445678726198724613/159973419392000000000000 : Rat) := by
  decide +kernel
theorem s_38_38 : terms 75 entries 38 38 = (33886815161623209249909110233/183110015098471328000000000000 : Rat) := by
  rw [terms_split 75 entries 38 19 19, s_38_19, s_57_19]
  decide +kernel
theorem s_0_76 : terms 75 entries 0 76 = (19513103904299803228190570275131497371817/7058760893022654862467447936000000000000 : Rat) := by
  rw [terms_split 75 entries 0 38 38, s_0_38, s_38_38]
  decide +kernel
theorem cesaro : cesLo 75 = (19513103904299803228190570275131497371817/7058760893022654862467447936000000000000 : Rat) := by
  rw [ces_terms_cap 75 700 (by decide), primes_eq, entries_eq]
  exact s_0_76
end FM06.Chunk0MidSum_75
namespace FM06.Lower.C0.Chunk0Mid.N75
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨75, (4540467/524288 : Rat), (9080935/1048576 : Rat), (22104463579767/5120000000000 : Rat), (690872791613/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (19513103904299803228190570275131497371817/7058760893022654862467447936000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (986543385923/160000000000 : Rat)
theorem core_eq : coreData 75 = base := by
  unfold coreData; simp only [show 75<NP by decide,ite_true,FM06.Chunk0MidSum_75.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((262396482053+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,197008156816), (3,123134994338), (5,78728704249), (7,66120564170), (11,52014037020), (13,47530303697), (17,41059968354), (19,38621780588), (23,34741070463), (29,30511639539), (31,29384328232), (37,26575053689), (41,25057639346), (43,24381034380), (47,23160648516), (53,21596661685), (59,20281225504), (61,19885263569), (67,18811368006), (71,18171673514), (73,17872254707)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 457 476 262396482053 weights = [460, 462, 468, 470, 474] := by decide +kernel
theorem family (q : Nat) (lo : 457≤q) (hi : q<476) :
    sumDiv q (wList anchor) 0 ≤ 262396482053 ∨ Ankeny.Checker.checkGen q 75=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=262396482053) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q460.fallback
    · exact Q462.fallback
    · exact Q468.fallback
    · exact Q470.fallback
    · exact Q474.fallback
def rowData : List FM06.LowerRows.Row := [⟨457,458,9048,9051⟩, ⟨458,459,9051,9054⟩, ⟨459,460,9054,9057⟩, ⟨460,461,9057,9060⟩, ⟨461,462,9060,9064⟩, ⟨462,463,9064,9067⟩, ⟨463,464,9067,9070⟩, ⟨464,465,9070,9073⟩, ⟨465,466,9073,9076⟩, ⟨466,467,9076,9080⟩, ⟨467,468,9080,9083⟩, ⟨468,469,9083,9086⟩, ⟨469,470,9086,9089⟩, ⟨470,471,9089,9092⟩, ⟨471,472,9092,9095⟩, ⟨472,473,9095,9098⟩, ⟨473,474,9098,9102⟩, ⟨474,475,9102,9105⟩, ⟨475,476,9105,9108⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 457 476) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Mid.N75
