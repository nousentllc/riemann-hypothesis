import FamilyRows
import Chunk0NextLift06
namespace FM06.Chunk0NextSum_134
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_16 : terms 134 entries 0 16 = (157196892034697953/78041600000000000 : Rat) := by
  decide +kernel
theorem s_16_17 : terms 134 entries 16 17 = (485925146325135834659027/687315389952000000000000 : Rat) := by
  decide +kernel
theorem s_0_33 : terms 134 entries 0 33 = (170203147210259546449227017/62545700485632000000000000 : Rat) := by
  rw [terms_split 134 entries 0 16 17, s_0_16, s_16_17]
  decide +kernel
theorem s_33_17 : terms 134 entries 33 17 = (1189692766316527148637/4385861079040000000000 : Rat) := by
  decide +kernel
theorem s_50_17 : terms 134 entries 50 17 = (33063898786758456249/261735403520000000000 : Rat) := by
  decide +kernel
theorem s_33_34 : terms 134 entries 33 34 = (33261309400277160614040927/83658984324364288000000000 : Rat) := by
  rw [terms_split 134 entries 33 17 17, s_33_17, s_50_17]
  decide +kernel
theorem s_0_67 : terms 134 entries 0 67 = (16990286763653387051646602622308728033/5447625616841717046087168000000000000 : Rat) := by
  rw [terms_split 134 entries 0 33 34, s_0_33, s_33_34]
  decide +kernel
theorem s_67_17 : terms 134 entries 67 17 = (883207991436412210339/6557732285760000000000 : Rat) := by
  decide +kernel
theorem s_84_17 : terms 134 entries 84 17 = (354880328341961427/11845857280000000000 : Rat) := by
  decide +kernel
theorem s_67_34 : terms 134 entries 67 34 = (596528265012145114670130401/3623225780669829120000000000 : Rat) := by
  rw [terms_split 134 entries 67 17 17, s_67_17, s_84_17]
  decide +kernel
theorem s_101_17 : terms 134 entries 101 17 = (42371078757184279122309/940637041581056000000000 : Rat) := by
  decide +kernel
theorem s_118_17 : terms 134 entries 118 17 = (183782362104183992553/31389360640000000000000 : Rat) := by
  decide +kernel
theorem s_101_34 : terms 134 entries 101 34 = (21905223431663338633658007231921/430357907671560788480000000000000 : Rat) := by
  rw [terms_split 134 entries 101 17 17, s_101_17, s_118_17]
  decide +kernel
theorem s_67_68 : terms 134 entries 67 68 = (122466850172905683916179230751097264782703861/568185877008047560138229443495680000000000000 : Rat) := by
  rw [terms_split 134 entries 67 34 34, s_67_34, s_101_34]
  decide +kernel
theorem s_0_135 : terms 134 entries 0 135 = (200575142561420617006402531617020746500151070128593451998141310373/60153605774189930518870101724708222207525203426071040000000000000 : Rat) := by
  rw [terms_split 134 entries 0 67 68, s_0_67, s_67_68]
  decide +kernel
theorem cesaro : cesLo 134 = (200575142561420617006402531617020746500151070128593451998141310373/60153605774189930518870101724708222207525203426071040000000000000 : Rat) := by
  rw [ces_terms_cap 134 700 (by decide), primes_eq, entries_eq]
  exact s_0_135
end FM06.Chunk0NextSum_134
namespace FM06.Lower.C0.Chunk0Next.N134
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨134, (379317/32768 : Rat), (12138145/1048576 : Rat), (10029839698941/2048000000000 : Rat), (195922382823/40000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (200575142561420617006402531617020746500151070128593451998141310373/60153605774189930518870101724708222207525203426071040000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1314705254333/160000000000 : Rat)
theorem core_eq : coreData 134 = base := by
  unfold coreData; simp only [show 134<NP by decide,ite_true,FM06.Chunk0NextSum_134.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((425141338302+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,243060609503), (3,155346851148), (5,98209240040), (7,83241222672), (11,66470198110), (13,61130879901), (17,53414420268), (19,50502088043), (23,45859806515), (29,40788146692), (31,39433557226), (37,36051841624), (41,34220821504), (43,33403314291), (47,31926779370), (53,30030206187), (59,28431001985), (61,27948641863), (67,26638696827), (71,25856651271), (73,25490185633), (79,24473503485), (83,23857475348), (89,23011831764), (97,22007013727), (101,21548225759), (103,21331768916), (107,20909865707), (109,20709426378), (113,20323095762), (127,19111573210), (131,18800631476)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 3591 3702 425141338302 weights = [3600, 3612, 3630, 3640, 3648, 3654, 3660, 3666, 3672, 3690, 3696] := by decide +kernel
theorem family (q : Nat) (lo : 3591≤q) (hi : q<3702) :
    sumDiv q (wList anchor) 0 ≤ 425141338302 ∨ Ankeny.Checker.checkGen q 134=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=425141338302) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q3600.fallback
    · exact Q3612.fallback
    · exact Q3630.fallback
    · exact Q3640.fallback
    · exact Q3648.fallback
    · exact Q3654.fallback
    · exact Q3660.fallback
    · exact Q3666.fallback
    · exact Q3672.fallback
    · exact Q3690.fallback
    · exact Q3696.fallback
def rowData : List FM06.LowerRows.Row := [⟨3591,3594,12093,12094⟩, ⟨3594,3597,12094,12096⟩, ⟨3597,3600,12096,12097⟩, ⟨3600,3603,12097,12098⟩, ⟨3603,3606,12098,12099⟩, ⟨3606,3609,12099,12101⟩, ⟨3609,3612,12101,12102⟩, ⟨3612,3615,12102,12103⟩, ⟨3615,3618,12103,12104⟩, ⟨3618,3621,12104,12105⟩, ⟨3621,3624,12105,12107⟩, ⟨3624,3627,12107,12108⟩, ⟨3627,3630,12108,12109⟩, ⟨3630,3633,12109,12110⟩, ⟨3633,3636,12110,12112⟩, ⟨3636,3639,12112,12113⟩, ⟨3639,3642,12113,12114⟩, ⟨3642,3645,12114,12115⟩, ⟨3645,3648,12115,12116⟩, ⟨3648,3651,12116,12118⟩, ⟨3651,3654,12118,12119⟩, ⟨3654,3657,12119,12120⟩, ⟨3657,3660,12120,12121⟩, ⟨3660,3663,12121,12122⟩, ⟨3663,3666,12122,12124⟩, ⟨3666,3669,12124,12125⟩, ⟨3669,3672,12125,12126⟩, ⟨3672,3675,12126,12127⟩, ⟨3675,3678,12127,12128⟩, ⟨3678,3681,12128,12130⟩, ⟨3681,3684,12130,12131⟩, ⟨3684,3687,12131,12132⟩, ⟨3687,3690,12132,12133⟩, ⟨3690,3693,12133,12134⟩, ⟨3693,3696,12134,12136⟩, ⟨3696,3699,12136,12137⟩, ⟨3699,3702,12137,12138⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 3591 3702) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Next.N134
namespace FM06.Chunk0NextSum_135
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_17 : terms 135 entries 0 17 = (8609495638354063/4193280000000000 : Rat) := by
  decide +kernel
theorem s_17_17 : terms 135 entries 17 17 = (644259779166754210039/961728624000000000000 : Rat) := by
  decide +kernel
theorem s_0_34 : terms 135 entries 0 34 = (1906520840345941272165217/700138438272000000000000 : Rat) := by
  rw [terms_split 135 entries 0 17 17, s_0_17, s_17_17]
  decide +kernel
theorem s_34_17 : terms 135 entries 34 17 = (100224507183452807663/368215948800000000000 : Rat) := by
  decide +kernel
theorem s_51_17 : terms 135 entries 51 17 = (233564525271629668139/1472261644800000000000 : Rat) := by
  decide +kernel
theorem s_34_34 : terms 135 entries 34 34 = (168951736888089078363091319/392151489020457600000000000 : Rat) := by
  rw [terms_split 135 entries 34 17 17, s_34_17, s_51_17]
  decide +kernel
theorem s_0_68 : terms 135 entries 0 68 = (12885931422594695331743449568130070001/4085719212631287784565376000000000000 : Rat) := by
  rw [terms_split 135 entries 0 34 34, s_0_34, s_34_34]
  decide +kernel
theorem s_68_17 : terms 135 entries 68 17 = (816888680984521407037/7830128102400000000000 : Rat) := by
  decide +kernel
theorem s_85_17 : terms 135 entries 85 17 = (8430961573563284137/200893363200000000000 : Rat) := by
  decide +kernel
theorem s_68_34 : terms 135 entries 68 34 = (249699461404519084882833017/1706836771677484800000000000 : Rat) := by
  rw [terms_split 135 entries 68 17 17, s_68_17, s_85_17]
  decide +kernel
theorem s_102_17 : terms 135 entries 102 17 = (1089245699922167412853/31275799372800000000000 : Rat) := by
  decide +kernel
theorem s_119_17 : terms 135 entries 119 17 = (7011984981459530189/1054120320000000000000 : Rat) := by
  decide +kernel
theorem s_102_34 : terms 135 entries 102 34 = (247305675138489959896535977/5962177308143760000000000000 : Rat) := by
  rw [terms_split 135 entries 102 17 17, s_102_17, s_119_17]
  decide +kernel
theorem s_68_68 : terms 135 entries 68 68 = (199048216959650344576943158354568466103601/1060048278000088731601174334880000000000000 : Rat) := by
  rw [terms_split 135 entries 68 34 34, s_68_34, s_102_34]
  decide +kernel
theorem s_0_136 : terms 135 entries 0 136 = (16751116364838871316231035413369301284208623945117804050903922979/5012800481182494209905841810392351850627100285505920000000000000 : Rat) := by
  rw [terms_split 135 entries 0 68 68, s_0_68, s_68_68]
  decide +kernel
theorem cesaro : cesLo 135 = (16751116364838871316231035413369301284208623945117804050903922979/5012800481182494209905841810392351850627100285505920000000000000 : Rat) := by
  rw [ces_terms_cap 135 700 (by decide), primes_eq, entries_eq]
  exact s_0_136
end FM06.Chunk0NextSum_135
namespace FM06.Lower.C0.Chunk0Next.N135
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨135, (1522919/131072 : Rat), (12183353/1048576 : Rat), (25112722342269/5120000000000 : Rat), (784880878009/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (16751116364838871316231035413369301284208623945117804050903922979/5012800481182494209905841810392351850627100285505920000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (164947368181/20000000000 : Rat)
theorem core_eq : coreData 135 = base := by
  unfold coreData; simp only [show 135<NP by decide,ite_true,FM06.Chunk0NextSum_135.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((427717129050+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,243727422896), (3,155809755753), (5,98490461925), (7,83487928100), (11,66678127794), (13,61326418162), (17,53591977504), (19,50672828051), (23,46019632642), (29,40935956361), (31,39578136538), (37,36188306092), (41,34352856893), (43,33533362841), (47,32053222883), (53,30151983407), (59,28548809102), (61,28065243690), (67,26752008228), (71,25967983463), (73,25600586532), (79,24581306022), (83,23963692649), (89,23115858436), (97,22108413391), (101,21648416105), (103,21431387764), (107,21008363508), (109,20807390385), (113,20420026630), (127,19205228065), (131,18893436299)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 3702 3816 427717129050 weights = [3710, 3720, 3726, 3738, 3740, 3744, 3750, 3762, 3770, 3774, 3780, 3810] := by decide +kernel
theorem family (q : Nat) (lo : 3702≤q) (hi : q<3816) :
    sumDiv q (wList anchor) 0 ≤ 427717129050 ∨ Ankeny.Checker.checkGen q 135=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=427717129050) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q3710.fallback
    · exact Q3720.fallback
    · exact Q3726.fallback
    · exact Q3738.fallback
    · exact Q3740.fallback
    · exact Q3744.fallback
    · exact Q3750.fallback
    · exact Q3762.fallback
    · exact Q3770.fallback
    · exact Q3774.fallback
    · exact Q3780.fallback
    · exact Q3810.fallback
def rowData : List FM06.LowerRows.Row := [⟨3702,3705,12138,12139⟩, ⟨3705,3708,12139,12140⟩, ⟨3708,3711,12140,12142⟩, ⟨3711,3714,12142,12143⟩, ⟨3714,3717,12143,12144⟩, ⟨3717,3720,12144,12145⟩, ⟨3720,3723,12145,12146⟩, ⟨3723,3726,12146,12148⟩, ⟨3726,3729,12148,12149⟩, ⟨3729,3732,12149,12150⟩, ⟨3732,3735,12150,12151⟩, ⟨3735,3738,12151,12152⟩, ⟨3738,3741,12152,12154⟩, ⟨3741,3744,12154,12155⟩, ⟨3744,3747,12155,12156⟩, ⟨3747,3750,12156,12157⟩, ⟨3750,3753,12157,12158⟩, ⟨3753,3756,12158,12159⟩, ⟨3756,3759,12159,12161⟩, ⟨3759,3762,12161,12162⟩, ⟨3762,3765,12162,12163⟩, ⟨3765,3768,12163,12164⟩, ⟨3768,3771,12164,12165⟩, ⟨3771,3774,12165,12167⟩, ⟨3774,3777,12167,12168⟩, ⟨3777,3780,12168,12169⟩, ⟨3780,3783,12169,12170⟩, ⟨3783,3786,12170,12171⟩, ⟨3786,3789,12171,12172⟩, ⟨3789,3792,12172,12174⟩, ⟨3792,3795,12174,12175⟩, ⟨3795,3798,12175,12176⟩, ⟨3798,3801,12176,12177⟩, ⟨3801,3804,12177,12178⟩, ⟨3804,3807,12178,12179⟩, ⟨3807,3810,12179,12181⟩, ⟨3810,3813,12181,12182⟩, ⟨3813,3816,12182,12183⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 3702 3816) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Next.N135
namespace FM06.Chunk0NextSum_136
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_17 : terms 136 entries 0 17 = (19139057486441747/9318400000000000 : Rat) := by
  decide +kernel
theorem s_17_17 : terms 136 entries 17 17 = (27531135414310191263549/41033754624000000000000 : Rat) := by
  decide +kernel
theorem s_0_34 : terms 136 entries 0 34 = (10174741414824110737677179/3734071670784000000000000 : Rat) := by
  rw [terms_split 136 entries 0 17 17, s_0_17, s_17_17]
  decide +kernel
theorem s_34_17 : terms 136 entries 34 17 = (48627816243453609411/178052867686400000000 : Rat) := by
  decide +kernel
theorem s_51_17 : terms 136 entries 51 17 = (710017188050131168359/4449501859840000000000 : Rat) := by
  decide +kernel
theorem s_34_34 : terms 136 entries 34 34 = (1447906621930773838891665327/3346359372974571520000000000 : Rat) := by
  rw [terms_split 136 entries 34 17 17, s_34_17, s_51_17]
  decide +kernel
theorem s_0_68 : terms 136 entries 0 68 = (34401967424649028659859953942697587641/10895251233683434092174336000000000000 : Rat) := by
  rw [terms_split 136 entries 0 34 34, s_0_34, s_34_34]
  decide +kernel
theorem s_68_17 : terms 136 entries 68 17 = (44866547063102070246407/425958968770560000000000 : Rat) := by
  decide +kernel
theorem s_85_17 : terms 136 entries 85 17 = (51865120639655482311/1214288773120000000000 : Rat) := by
  decide +kernel
theorem s_68_34 : terms 136 entries 68 34 = (274921579482900421435799473/1857038407585103462400000000 : Rat) := by
  rw [terms_split 136 entries 68 17 17, s_68_17, s_85_17]
  decide +kernel
theorem s_102_17 : terms 136 entries 102 17 = (677668253743307152623/18904483176448000000000 : Rat) := by
  decide +kernel
theorem s_119_18 : terms 136 entries 119 18 = (13937455104905165811/1873991680000000000000 : Rat) := by
  decide +kernel
theorem s_102_35 : terms 136 entries 102 35 = (187185675643098811247134959309/4324565940840273920000000000000 : Rat) := by
  rw [terms_split 136 entries 102 17 18, s_102_17, s_119_18]
  decide +kernel
theorem s_68_69 : terms 136 entries 68 69 = (220663988978165974286251473025401938626841563/1153332526464096539982077676349440000000000000 : Rat) := by
  rw [terms_split 136 entries 68 34 35, s_68_34, s_102_35]
  decide +kernel
theorem s_0_137 : terms 136 entries 0 137 = (805780821142575893697959279489286944994579358380887134034640437117/240614423096759722075480406898832888830100813704284160000000000000 : Rat) := by
  rw [terms_split 136 entries 0 68 69, s_0_68, s_68_69]
  decide +kernel
theorem cesaro : cesLo 136 = (805780821142575893697959279489286944994579358380887134034640437117/240614423096759722075480406898832888830100813704284160000000000000 : Rat) := by
  rw [ces_terms_cap 136 700 (by decide), primes_eq, entries_eq]
  exact s_0_137
end FM06.Chunk0NextSum_136
namespace FM06.Lower.C0.Chunk0Next.N136
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨136, (1528549/131072 : Rat), (12228393/1048576 : Rat), (50301690874371/10240000000000 : Rat), (393036112363/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (805780821142575893697959279489286944994579358380887134034640437117/240614423096759722075480406898832888830100813704284160000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1324452636563/160000000000 : Rat)
theorem core_eq : coreData 136 = base := by
  unfold coreData; simp only [show 136<NP by decide,ite_true,FM06.Chunk0NextSum_136.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((430269033717+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,244393696597), (3,156272628354), (5,98771518822), (7,83734546742), (11,66886055360), (13,61521980388), (17,53769595462), (19,50843642314), (23,46179554096), (29,41083883673), (31,39722839287), (37,36324908195), (41,34485037389), (43,33663559797), (47,32179820671), (53,30273922257), (59,28666783914), (61,28182014995), (67,26865493929), (71,26079492769), (73,25711165854), (79,24689290556), (83,24070094082), (89,23220072126), (97,22210003436), (101,21748798334), (103,21531199216), (107,21107055265), (109,20905548997), (113,20517153335), (127,19299082525), (131,18986441671)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 3816 3933 430269033717 weights = [3816, 3822, 3828, 3840, 3850, 3864, 3870, 3876, 3894, 3900, 3906, 3910, 3930] := by decide +kernel
theorem family (q : Nat) (lo : 3816≤q) (hi : q<3933) :
    sumDiv q (wList anchor) 0 ≤ 430269033717 ∨ Ankeny.Checker.checkGen q 136=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=430269033717) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q3816.fallback
    · exact Q3822.fallback
    · exact Q3828.fallback
    · exact Q3840.fallback
    · exact Q3850.fallback
    · exact Q3864.fallback
    · exact Q3870.fallback
    · exact Q3876.fallback
    · exact Q3894.fallback
    · exact Q3900.fallback
    · exact Q3906.fallback
    · exact Q3910.fallback
    · exact Q3930.fallback
def rowData : List FM06.LowerRows.Row := [⟨3816,3819,12183,12184⟩, ⟨3819,3822,12184,12185⟩, ⟨3822,3825,12185,12186⟩, ⟨3825,3828,12186,12188⟩, ⟨3828,3831,12188,12189⟩, ⟨3831,3834,12189,12190⟩, ⟨3834,3837,12190,12191⟩, ⟨3837,3840,12191,12192⟩, ⟨3840,3843,12192,12193⟩, ⟨3843,3846,12193,12194⟩, ⟨3846,3849,12194,12196⟩, ⟨3849,3852,12196,12197⟩, ⟨3852,3855,12197,12198⟩, ⟨3855,3858,12198,12199⟩, ⟨3858,3861,12199,12200⟩, ⟨3861,3864,12200,12201⟩, ⟨3864,3867,12201,12203⟩, ⟨3867,3870,12203,12204⟩, ⟨3870,3873,12204,12205⟩, ⟨3873,3876,12205,12206⟩, ⟨3876,3879,12206,12207⟩, ⟨3879,3882,12207,12208⟩, ⟨3882,3885,12208,12209⟩, ⟨3885,3888,12209,12211⟩, ⟨3888,3891,12211,12212⟩, ⟨3891,3894,12212,12213⟩, ⟨3894,3897,12213,12214⟩, ⟨3897,3900,12214,12215⟩, ⟨3900,3903,12215,12216⟩, ⟨3903,3906,12216,12217⟩, ⟨3906,3909,12217,12218⟩, ⟨3909,3912,12218,12220⟩, ⟨3912,3915,12220,12221⟩, ⟨3915,3918,12221,12222⟩, ⟨3918,3921,12222,12223⟩, ⟨3921,3924,12223,12224⟩, ⟨3924,3927,12224,12225⟩, ⟨3927,3930,12225,12226⟩, ⟨3930,3933,12226,12228⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 3816 3933) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Next.N136
