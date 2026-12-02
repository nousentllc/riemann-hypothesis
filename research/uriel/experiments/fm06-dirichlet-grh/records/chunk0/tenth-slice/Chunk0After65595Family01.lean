import FamilyRows
import Chunk0After65595Lift01
namespace FM06.Chunk0After65595Sum_249
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_31 : terms 249 entries 0 31 = (1698207315359669390907067/624854735232000000000000 : Rat) := by
  decide +kernel
theorem s_31_31 : terms 249 entries 31 31 = (4882297681112333020380805337/8031886815917511680000000000 : Rat) := by
  decide +kernel
theorem s_0_62 : terms 249 entries 0 62 = (2805396099765230849826093106810622899/843568892160191259002304000000000000 : Rat) := by
  rw [terms_split 249 entries 0 31 31, s_0_31, s_31_31]
  decide +kernel
theorem s_62_31 : terms 249 entries 62 31 = (2364245098066684843482401/9338210774922240000000000 : Rat) := by
  decide +kernel
theorem s_93_32 : terms 249 entries 93 32 = (1022410411322796780130243183/6216698286526858240000000000 : Rat) := by
  decide +kernel
theorem s_62_63 : terms 249 entries 62 63 = (14263273231297006690769921677554633599/34151943079163765110189904640000000000 : Rat) := by
  rw [terms_split 249 entries 62 31 32, s_62_31, s_93_32]
  decide +kernel
theorem s_0_125 : terms 249 entries 0 125 = (338359003237931484065714760028060534693746776820818285004463/90391305184513329504823738842201451895662083648000000000000 : Rat) := by
  rw [terms_split 249 entries 0 62 63, s_0_62, s_62_63]
  decide +kernel
theorem s_125_31 : terms 249 entries 125 31 = (39288843597973608654896337241/378644511530270080000000000000 : Rat) := by
  decide +kernel
theorem s_156_31 : terms 249 entries 156 31 = (311945511800924940919137221/4972102764000719360000000000 : Rat) := by
  decide +kernel
theorem s_125_62 : terms 249 entries 125 62 = (1475266489965163179193067841242490206437337/8860407672973259206279722962560000000000000 : Rat) := by
  rw [terms_split 249 entries 125 31 31, s_125_31, s_156_31]
  decide +kernel
theorem s_187_31 : terms 249 entries 187 31 = (885953504824220004232831/32395187366344960000000000 : Rat) := by
  decide +kernel
theorem s_218_32 : terms 249 entries 218 32 = (17515542344111608985948347873/1785043831590754421760000000000 : Rat) := by
  decide +kernel
theorem s_187_63 : terms 249 entries 187 63 = (20226704771492170461161869864824238934611/544303740413411220315829575767040000000000 : Rat) := by
  rw [terms_split 249 entries 187 31 32, s_187_31, s_218_32]
  decide +kernel
theorem s_125_125 : terms 249 entries 125 125 = (288912461981979647709841170334924387255346478946450508323106522916461/1418590290258799020656973481918236554197899478529704093680000000000000 : Rat) := by
  rw [terms_split 249 entries 125 62 63, s_125_62, s_187_63]
  decide +kernel
theorem s_0_250 : terms 249 entries 0 250 = (3257311110709487750907622442840506856101361144013120995679834271733181968587844302040509286713789758451136142443/825276927315482757110307405506847651799172970003098723667929014728922815608267933417666420079704640000000000000 : Rat) := by
  rw [terms_split 249 entries 0 125 125, s_0_125, s_125_125]
  decide +kernel
theorem cesaro : cesLo 249 = (3257311110709487750907622442840506856101361144013120995679834271733181968587844302040509286713789758451136142443/825276927315482757110307405506847651799172970003098723667929014728922815608267933417666420079704640000000000000 : Rat) := by
  rw [ces_terms_cap 249 700 (by decide), primes_eq, entries_eq]
  exact s_0_250
end FM06.Chunk0After65595Sum_249
namespace FM06.Lower.C0.Chunk0After65595.N249
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨249, (8273125/524288 : Rat), (16546251/1048576 : Rat), (56498426666253/10240000000000 : Rat), (110362027693/20000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (3257311110709487750907622442840506856101361144013120995679834271733181968587844302040509286713789758451136142443/825276927315482757110307405506847651799172970003098723667929014728922815608267933417666420079704640000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (894484775973/80000000000 : Rat)
theorem core_eq : coreData 249 = base := by
  unfold coreData; simp only [show 249<NP by decide,ite_true,FM06.Chunk0After65595Sum_249.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((703321106621+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,306097490101), (3,198666042620), (5,124702318543), (7,106421720894), (11,85947204190), (13,79429833692), (17,70010037445), (19,66454168431), (23,60784961260), (29,54587581619), (31,52931517052), (37,48794482306), (41,46552763559), (43,45551316578), (47,43741679881), (53,41415319588), (59,39451518039), (61,38858800167), (67,37247824244), (71,36285194124), (73,35833843539), (79,34580751856), (83,33820756242), (89,32776510068), (97,31534094490), (101,30966180865), (103,30698095830), (107,30175256946), (109,29926733469), (113,29447458604), (127,27942020834), (131,27554997341), (137,27006801404), (139,26832944973), (149,26006614315), (151,25850035030), (157,25402638623), (163,24975088786), (167,24706554827), (173,24313383956), (179,23943345548), (181,23824945773), (191,23250765491), (193,23142782734), (197,22929903066), (199,22824950526), (211,22225014671), (223,21672132964), (227,21498338953), (229,21412455948), (233,21246142681), (239,20999576165), (241,20920904942)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 70131 70387 703321106621 weights = [70140, 70200, 70224, 70290, 70350, 70356, 70380] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 70131≤q) (hi : q<70387) : sumDiv q (wList anchor) 0 ≤ 703321106621 ∨ Ankeny.Checker.checkGen q 249=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=703321106621) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q70140.fallback
    · exact Q70200.fallback
    · exact Q70224.fallback
    · exact Q70290.fallback
    · exact Q70350.fallback
    · exact Q70356.fallback
    · exact Q70380.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 70387 70643 703321106621 weights = [70434, 70518, 70560, 70590, 70620] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 70387≤q) (hi : q<70643) : sumDiv q (wList anchor) 0 ≤ 703321106621 ∨ Ankeny.Checker.checkGen q 249=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=703321106621) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q70434.fallback
    · exact Q70518.fallback
    · exact Q70560.fallback
    · exact Q70590.fallback
    · exact Q70620.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 70643 70899 703321106621 weights = [70680, 70686, 70770, 70890] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 70643≤q) (hi : q<70899) : sumDiv q (wList anchor) 0 ≤ 703321106621 ∨ Ankeny.Checker.checkGen q 249=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=703321106621) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q70680.fallback
    · exact Q70686.fallback
    · exact Q70770.fallback
    · exact Q70890.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 70899 71155 703321106621 weights = [70950, 70980, 71022, 71070] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 70899≤q) (hi : q<71155) : sumDiv q (wList anchor) 0 ≤ 703321106621 ∨ Ankeny.Checker.checkGen q 249=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=703321106621) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q70950.fallback
    · exact Q70980.fallback
    · exact Q71022.fallback
    · exact Q71070.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 71155 71411 703321106621 weights = [71190, 71214, 71280, 71340, 71370, 71400] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 71155≤q) (hi : q<71411) : sumDiv q (wList anchor) 0 ≤ 703321106621 ∨ Ankeny.Checker.checkGen q 249=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=703321106621) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q71190.fallback
    · exact Q71214.fallback
    · exact Q71280.fallback
    · exact Q71340.fallback
    · exact Q71370.fallback
    · exact Q71400.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 71411 71667 703321106621 weights = [71484, 71526, 71610] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 71411≤q) (hi : q<71667) : sumDiv q (wList anchor) 0 ≤ 703321106621 ∨ Ankeny.Checker.checkGen q 249=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=703321106621) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q71484.fallback
    · exact Q71526.fallback
    · exact Q71610.fallback
theorem candidates_eq6 : FM06.Chunk0.CRT.budgetMisses 71667 71710 703321106621 weights = [] := by decide +kernel
theorem familyPart6 (q : Nat) (lo : 71667≤q) (hi : q<71710) : sumDiv q (wList anchor) 0 ≤ 703321106621 ∨ Ankeny.Checker.checkGen q 249=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=703321106621) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq6] at bad
    simp at bad
theorem family (q : Nat) (lo : 70131≤q) (hi : q<71710) : sumDiv q (wList anchor) 0 ≤ 703321106621 ∨ Ankeny.Checker.checkGen q 249=true := by
  by_cases bound0 : q < 70387
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 70643
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 70899
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 71155
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 71411
          · exact familyPart4 q (by omega) bound4
          · by_cases bound5 : q < 71667
            · exact familyPart5 q (by omega) bound5
            · exact familyPart6 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨70131,70199,16484,16485⟩, ⟨70199,70267,16485,16486⟩, ⟨70267,70335,16486,16488⟩, ⟨70335,70403,16488,16489⟩, ⟨70403,70471,16489,16491⟩, ⟨70471,70539,16491,16492⟩, ⟨70539,70607,16492,16494⟩, ⟨70607,70675,16494,16495⟩, ⟨70675,70744,16495,16496⟩, ⟨70744,70813,16496,16498⟩, ⟨70813,70882,16498,16499⟩, ⟨70882,70951,16499,16501⟩, ⟨70951,71020,16501,16502⟩, ⟨71020,71089,16502,16504⟩, ⟨71089,71158,16504,16505⟩, ⟨71158,71227,16505,16507⟩, ⟨71227,71296,16507,16508⟩, ⟨71296,71365,16508,16509⟩, ⟨71365,71434,16509,16511⟩, ⟨71434,71503,16511,16512⟩, ⟨71503,71572,16512,16514⟩, ⟨71572,71641,16514,16515⟩, ⟨71641,71710,16515,16517⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 70131 71710) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After65595.N249
namespace FM06.Chunk0After65595Sum_250
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_31 : terms 250 entries 0 31 = (102318862908560445867481/37641851520000000000000 : Rat) := by
  decide +kernel
theorem s_31_31 : terms 250 entries 31 31 = (5887441941215052563262330099/9676972067370496000000000000 : Rat) := by
  decide +kernel
theorem s_0_62 : terms 250 entries 0 62 = (1352400662628446558312684450894118461/406539225137441570603520000000000000 : Rat) := by
  rw [terms_split 250 entries 0 31 31, s_0_31, s_31_31]
  decide +kernel
theorem s_62_31 : terms 250 entries 62 31 = (1184209612269906677253712933/4669105387461120000000000000 : Rat) := by
  decide +kernel
theorem s_93_32 : terms 250 entries 93 32 = (4826042611284324140944743/29257804435838000000000000 : Rat) := by
  decide +kernel
theorem s_62_63 : terms 250 entries 62 63 = (28590337401648521628963326012692925092507/68303886158327530220379809280000000000000 : Rat) := by
  rw [terms_split 250 entries 62 31 32, s_62_31, s_93_32]
  decide +kernel
theorem s_0_125 : terms 250 entries 0 125 = (6770658497025021838571004195496390165165524902686241756297327/1807826103690266590096474776844029037913241672960000000000000 : Rat) := by
  rw [terms_split 250 entries 0 62 63, s_0_62, s_62_63]
  decide +kernel
theorem s_125_31 : terms 250 entries 125 31 = (475697025814656243190631967/4561982066629760000000000000 : Rat) := by
  decide +kernel
theorem s_156_32 : terms 250 entries 156 32 = (1895246203439876209485648921/29952426289160960000000000000 : Rat) := by
  decide +kernel
theorem s_125_63 : terms 250 entries 125 63 = (35772436396292878936450117405403871304527/213503799348753233886258384640000000000000 : Rat) := by
  rw [terms_split 250 entries 125 31 32, s_125_31, s_156_32]
  decide +kernel
theorem s_188_31 : terms 250 entries 188 31 = (10839922770354752655054303/390303462245120000000000000 : Rat) := by
  decide +kernel
theorem s_219_32 : terms 250 entries 219 32 = (27837416994544210294747875493/2688319023480051840000000000000 : Rat) := by
  decide +kernel
theorem s_188_63 : terms 250 entries 188 63 = (62509704421142210837824608386283013221737/1639469097630756687698281854720000000000000 : Rat) := by
  rw [terms_split 250 entries 188 31 32, s_188_31, s_219_32]
  decide +kernel
theorem s_125_126 : terms 250 entries 125 126 = (1757662680878060140844174048723351258641001330340265944451457403497/8545724640113247112391406517579738278300599268251229480000000000000 : Rat) := by
  rw [terms_split 250 entries 125 63 63, s_125_63, s_188_63]
  decide +kernel
theorem s_0_251 : terms 250 entries 0 251 = (13042250346964193430359452631814463270770731648943911289339326908225545369188301195452387885935916396840657739731/3301107709261931028441229622027390607196691880012394894671716058915691262433071733670665680318818560000000000000 : Rat) := by
  rw [terms_split 250 entries 0 125 126, s_0_125, s_125_126]
  decide +kernel
theorem cesaro : cesLo 250 = (13042250346964193430359452631814463270770731648943911289339326908225545369188301195452387885935916396840657739731/3301107709261931028441229622027390607196691880012394894671716058915691262433071733670665680318818560000000000000 : Rat) := by
  rw [ces_terms_cap 250 700 (by decide), primes_eq, entries_eq]
  exact s_0_251
end FM06.Chunk0After65595Sum_250
namespace FM06.Lower.C0.Chunk0After65595.N250
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨250, (8289721/524288 : Rat), (16579443/1048576 : Rat), (14133271006317/2560000000000 : Rat), (883437742779/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (13042250346964193430359452631814463270770731648943911289339326908225545369188301195452387885935916396840657739731/3301107709261931028441229622027390607196691880012394894671716058915691262433071733670665680318818560000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (224081487043/20000000000 : Rat)
theorem core_eq : coreData 250 = base := by
  unfold coreData; simp only [show 250<NP by decide,ite_true,FM06.Chunk0After65595Sum_250.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((705556110938+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,306528057042), (3,198952508962), (5,124881369984), (7,106576888514), (11,86075874598), (13,79550138549), (17,70118317565), (19,66557931755), (23,60881555773), (29,54676375658), (31,53018235601), (37,48876024566), (41,46631509661), (43,45628813875), (47,43816923414), (53,41487671570), (59,39521429835), (61,38927977330), (67,37315000437), (71,36351175831), (73,35899264821), (79,34644617453), (83,33883677661), (89,32838133189), (97,31594171291), (101,31025550510), (103,30757130208), (107,30233639983), (109,29984805938), (113,29504932238), (127,27997610646), (131,27610101736), (137,27061216912), (139,26887141462), (149,26059769944), (151,25902993241), (157,25455030999), (163,25026940240), (167,24758065193), (173,24364395500), (179,23993885945), (181,23875335048), (191,23300422022), (193,23192300906), (197,22979148476), (199,22874061451), (211,22273355066), (223,21719760268), (227,21545741331), (229,21459747139), (233,21293218061), (239,21046331607), (241,20967557980)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 71710 71966 705556110938 weights = [71760, 71820, 71862, 71910, 71940] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 71710≤q) (hi : q<71966) : sumDiv q (wList anchor) 0 ≤ 705556110938 ∨ Ankeny.Checker.checkGen q 250=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=705556110938) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q71760.fallback
    · exact Q71820.fallback
    · exact Q71862.fallback
    · exact Q71910.fallback
    · exact Q71940.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 71966 72222 705556110938 weights = [72030, 72072, 72114, 72150, 72210] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 71966≤q) (hi : q<72222) : sumDiv q (wList anchor) 0 ≤ 705556110938 ∨ Ankeny.Checker.checkGen q 250=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=705556110938) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q72030.fallback
    · exact Q72072.fallback
    · exact Q72114.fallback
    · exact Q72150.fallback
    · exact Q72210.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 72222 72478 705556110938 weights = [72240, 72270, 72390, 72420, 72450] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 72222≤q) (hi : q<72478) : sumDiv q (wList anchor) 0 ≤ 705556110938 ∨ Ankeny.Checker.checkGen q 250=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=705556110938) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q72240.fallback
    · exact Q72270.fallback
    · exact Q72390.fallback
    · exact Q72420.fallback
    · exact Q72450.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 72478 72734 705556110938 weights = [72534, 72540, 72570, 72600, 72618, 72660, 72732] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 72478≤q) (hi : q<72734) : sumDiv q (wList anchor) 0 ≤ 705556110938 ∨ Ankeny.Checker.checkGen q 250=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=705556110938) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q72534.fallback
    · exact Q72540.fallback
    · exact Q72570.fallback
    · exact Q72600.fallback
    · exact Q72618.fallback
    · exact Q72660.fallback
    · exact Q72732.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 72734 72990 705556110938 weights = [72870, 72930] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 72734≤q) (hi : q<72990) : sumDiv q (wList anchor) 0 ≤ 705556110938 ∨ Ankeny.Checker.checkGen q 250=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=705556110938) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q72870.fallback
    · exact Q72930.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 72990 73246 705556110938 weights = [72996, 73080, 73140, 73164] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 72990≤q) (hi : q<73246) : sumDiv q (wList anchor) 0 ≤ 705556110938 ∨ Ankeny.Checker.checkGen q 250=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=705556110938) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q72996.fallback
    · exact Q73080.fallback
    · exact Q73140.fallback
    · exact Q73164.fallback
theorem candidates_eq6 : FM06.Chunk0.CRT.budgetMisses 73246 73399 705556110938 weights = [73260, 73290, 73320] := by decide +kernel
theorem familyPart6 (q : Nat) (lo : 73246≤q) (hi : q<73399) : sumDiv q (wList anchor) 0 ≤ 705556110938 ∨ Ankeny.Checker.checkGen q 250=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=705556110938) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq6] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q73260.fallback
    · exact Q73290.fallback
    · exact Q73320.fallback
theorem family (q : Nat) (lo : 71710≤q) (hi : q<73399) : sumDiv q (wList anchor) 0 ≤ 705556110938 ∨ Ankeny.Checker.checkGen q 250=true := by
  by_cases bound0 : q < 71966
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 72222
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 72478
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 72734
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 72990
          · exact familyPart4 q (by omega) bound4
          · by_cases bound5 : q < 73246
            · exact familyPart5 q (by omega) bound5
            · exact familyPart6 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨71710,71780,16517,16518⟩, ⟨71780,71850,16518,16519⟩, ⟨71850,71920,16519,16521⟩, ⟨71920,71990,16521,16522⟩, ⟨71990,72060,16522,16524⟩, ⟨72060,72130,16524,16525⟩, ⟨72130,72200,16525,16527⟩, ⟨72200,72270,16527,16528⟩, ⟨72270,72340,16528,16529⟩, ⟨72340,72410,16529,16531⟩, ⟨72410,72480,16531,16532⟩, ⟨72480,72550,16532,16534⟩, ⟨72550,72620,16534,16535⟩, ⟨72620,72690,16535,16537⟩, ⟨72690,72760,16537,16538⟩, ⟨72760,72831,16538,16539⟩, ⟨72831,72902,16539,16541⟩, ⟨72902,72973,16541,16542⟩, ⟨72973,73044,16542,16544⟩, ⟨73044,73115,16544,16545⟩, ⟨73115,73186,16545,16547⟩, ⟨73186,73257,16547,16548⟩, ⟨73257,73328,16548,16549⟩, ⟨73328,73399,16549,16551⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 71710 73399) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After65595.N250
namespace FM06.Chunk0After65595Sum_251
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_31 : terms 251 entries 0 31 = (5137264344777036414026899/1889620946304000000000000 : Rat) := by
  decide +kernel
theorem s_31_32 : terms 251 entries 31 32 = (3697579165684565938792308621/6072299972274986240000000000 : Rat) := by
  decide +kernel
theorem s_0_63 : terms 251 entries 0 63 = (16977639967119778858860552631489224131/5102067275474891711074176000000000000 : Rat) := by
  rw [terms_split 251 entries 0 31 32, s_0_31, s_31_32]
  decide +kernel
theorem s_63_31 : terms 251 entries 63 31 = (148878145712825537806648771/585972726126370560000000000 : Rat) := by
  decide +kernel
theorem s_94_32 : terms 251 entries 94 32 = (201973819244155335700130792541/1174993426143254080000000000000 : Rat) := by
  decide +kernel
theorem s_63_63 : terms 251 entries 63 63 = (912854805707233562234801348344683424630807/2143034428217526260664416516160000000000000 : Rat) := by
  rw [terms_split 251 entries 63 31 32, s_63_31, s_94_32]
  decide +kernel
theorem s_0_126 : terms 251 entries 0 126 = (851616732878453340814730213773751717958431931769102224164728901/226882176013128457057107584493925644258111829956480000000000000 : Rat) := by
  rw [terms_split 251 entries 0 63 63, s_0_63, s_63_63]
  decide +kernel
theorem s_126_31 : terms 251 entries 126 31 = (2814576356826187118274381/28626437468101744000000000 : Rat) := by
  decide +kernel
theorem s_157_32 : terms 251 entries 157 32 = (479704834018550693364118629/7518058998579400960000000000 : Rat) := by
  decide +kernel
theorem s_126_63 : terms 251 entries 126 63 = (8688344507172338320199492925584182806921/53589453636537061705450854544640000000000 : Rat) := by
  rw [terms_split 251 entries 126 31 32, s_126_31, s_157_32]
  decide +kernel
theorem s_189_31 : terms 251 entries 189 31 = (5524201741409432629657317/195932338047050240000000000 : Rat) := by
  decide +kernel
theorem s_220_32 : terms 251 entries 220 32 = (58803040945842014221146458353/5398144599147944094720000000000 : Rat) := by
  decide +kernel
theorem s_189_63 : terms 251 entries 189 63 = (64339294527807910292163607178093309639641/1646026974021279714449074982138880000000000 : Rat) := by
  rw [terms_split 251 entries 189 31 32, s_189_31, s_220_32]
  decide +kernel
theorem s_126_126 : terms 251 entries 126 126 = (55245135269860419336443566576573137305700822052937125053382733827799/274557041237558403226911108596801831405241653290375500733440000000000 : Rat) := by
  rw [terms_split 251 entries 126 63 63, s_126_63, s_189_63]
  decide +kernel
theorem s_0_252 : terms 251 entries 0 252 = (204802706700965432204733397677380425419275632814680445810784282466657715242541104555865418337563974937687329499517/51786127189046543008671789695554690150398103867694444910162545674239906679418812821958567860001466160000000000000 : Rat) := by
  rw [terms_split 251 entries 0 126 126, s_0_126, s_126_126]
  decide +kernel
theorem cesaro : cesLo 251 = (204802706700965432204733397677380425419275632814680445810784282466657715242541104555865418337563974937687329499517/51786127189046543008671789695554690150398103867694444910162545674239906679418812821958567860001466160000000000000 : Rat) := by
  rw [ces_terms_cap 251 700 (by decide), primes_eq, entries_eq]
  exact s_0_252
end FM06.Chunk0After65595Sum_251
namespace FM06.Lower.C0.Chunk0After65595.N251
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨251, (2076571/131072 : Rat), (16612569/1048576 : Rat), (28287336428043/5120000000000 : Rat), (884087568261/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (204802706700965432204733397677380425419275632814680445810784282466657715242541104555865418337563974937687329499517/51786127189046543008671789695554690150398103867694444910162545674239906679418812821958567860001466160000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (359245187299/32000000000 : Rat)
theorem core_eq : coreData 251 = base := by
  unfold coreData; simp only [show 251<NP by decide,ite_true,FM06.Chunk0After65595Sum_251.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((707827890840+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,306990803460), (3,199267992082), (5,125075342218), (7,106746265334), (11,86217855960), (13,79683437090), (17,70239097111), (19,66673994622), (23,60990111398), (29,54776730782), (31,53116401332), (37,48968716786), (41,46721234896), (43,45717212039), (47,43902922206), (53,41570582739), (59,39601728089), (61,39007486680), (67,37392359306), (71,36427247584), (73,35974732081), (79,34718403731), (83,33956441857), (89,32909489522), (97,31663846774), (101,31094455521), (103,30825670351), (107,30301468850), (109,30052295823), (113,29571767629), (127,28062381266), (131,27674338989), (137,27124696555), (139,26950380222), (149,26121860949), (151,25964866122), (157,25516278996), (163,25087589458), (167,24818337130), (173,24424113992), (179,24053081755), (181,23934363241), (191,23358635232), (193,23250360329), (197,23036904318), (199,22931667418), (211,22330101341), (223,21775709553), (227,21601439099), (229,21515320439), (233,21348549987), (239,21101304825), (241,21022416535), (251,20636309764)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 73399 73655 707827890840 weights = [73416, 73458, 73470, 73500, 73530, 73542, 73590] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 73399≤q) (hi : q<73655) : sumDiv q (wList anchor) 0 ≤ 707827890840 ∨ Ankeny.Checker.checkGen q 251=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=707827890840) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q73416.fallback
    · exact Q73458.fallback
    · exact Q73470.fallback
    · exact Q73500.fallback
    · exact Q73530.fallback
    · exact Q73542.fallback
    · exact Q73590.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 73655 73911 707827890840 weights = [73710, 73788, 73830] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 73655≤q) (hi : q<73911) : sumDiv q (wList anchor) 0 ≤ 707827890840 ∨ Ankeny.Checker.checkGen q 251=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=707827890840) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q73710.fallback
    · exact Q73788.fallback
    · exact Q73830.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 73911 74167 707827890840 weights = [73920, 73950, 74100, 74130] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 73911≤q) (hi : q<74167) : sumDiv q (wList anchor) 0 ≤ 707827890840 ∨ Ankeny.Checker.checkGen q 251=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=707827890840) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q73920.fallback
    · exact Q73950.fallback
    · exact Q74100.fallback
    · exact Q74130.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 74167 74423 707827890840 weights = [74214, 74250, 74256, 74340, 74370, 74382] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 74167≤q) (hi : q<74423) : sumDiv q (wList anchor) 0 ≤ 707827890840 ∨ Ankeny.Checker.checkGen q 251=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=707827890840) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q74214.fallback
    · exact Q74250.fallback
    · exact Q74256.fallback
    · exact Q74340.fallback
    · exact Q74370.fallback
    · exact Q74382.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 74423 74679 707827890840 weights = [74460, 74490, 74550, 74580, 74646, 74670] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 74423≤q) (hi : q<74679) : sumDiv q (wList anchor) 0 ≤ 707827890840 ∨ Ankeny.Checker.checkGen q 251=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=707827890840) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q74460.fallback
    · exact Q74490.fallback
    · exact Q74550.fallback
    · exact Q74580.fallback
    · exact Q74646.fallback
    · exact Q74670.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 74679 74935 707827890840 weights = [74730, 74760, 74802, 74820, 74880, 74910] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 74679≤q) (hi : q<74935) : sumDiv q (wList anchor) 0 ≤ 707827890840 ∨ Ankeny.Checker.checkGen q 251=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=707827890840) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q74730.fallback
    · exact Q74760.fallback
    · exact Q74802.fallback
    · exact Q74820.fallback
    · exact Q74880.fallback
    · exact Q74910.fallback
theorem candidates_eq6 : FM06.Chunk0.CRT.budgetMisses 74935 75054 707827890840 weights = [74970, 75012, 75030] := by decide +kernel
theorem familyPart6 (q : Nat) (lo : 74935≤q) (hi : q<75054) : sumDiv q (wList anchor) 0 ≤ 707827890840 ∨ Ankeny.Checker.checkGen q 251=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=707827890840) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq6] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q74970.fallback
    · exact Q75012.fallback
    · exact Q75030.fallback
theorem family (q : Nat) (lo : 73399≤q) (hi : q<75054) : sumDiv q (wList anchor) 0 ≤ 707827890840 ∨ Ankeny.Checker.checkGen q 251=true := by
  by_cases bound0 : q < 73655
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 73911
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 74167
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 74423
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 74679
          · exact familyPart4 q (by omega) bound4
          · by_cases bound5 : q < 74935
            · exact familyPart5 q (by omega) bound5
            · exact familyPart6 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨73399,73470,16551,16552⟩, ⟨73470,73541,16552,16554⟩, ⟨73541,73612,16554,16555⟩, ⟨73612,73683,16555,16557⟩, ⟨73683,73754,16557,16558⟩, ⟨73754,73826,16558,16559⟩, ⟨73826,73898,16559,16561⟩, ⟨73898,73970,16561,16562⟩, ⟨73970,74042,16562,16564⟩, ⟨74042,74114,16564,16565⟩, ⟨74114,74186,16565,16567⟩, ⟨74186,74258,16567,16568⟩, ⟨74258,74330,16568,16570⟩, ⟨74330,74402,16570,16571⟩, ⟨74402,74474,16571,16572⟩, ⟨74474,74546,16572,16574⟩, ⟨74546,74618,16574,16575⟩, ⟨74618,74690,16575,16577⟩, ⟨74690,74762,16577,16578⟩, ⟨74762,74835,16578,16580⟩, ⟨74835,74908,16580,16581⟩, ⟨74908,74981,16581,16582⟩, ⟨74981,75054,16582,16584⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 73399 75054) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After65595.N251
