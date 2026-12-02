import FamilyRows
import Chunk0After32803Lift03
namespace FM06.Chunk0After32803Sum_225
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_28 : terms 225 entries 0 28 = (225369101267389775667/86532992000000000000 : Rat) := by
  decide +kernel
theorem s_28_28 : terms 225 entries 28 28 = (17389170861284091263921509/29240642187456000000000000 : Rat) := by
  decide +kernel
theorem s_0_56 : terms 225 entries 0 56 = (3613693854149290326333511530517/1129589400215175244800000000000 : Rat) := by
  rw [terms_split 225 entries 0 28 28, s_0_28, s_28_28]
  decide +kernel
theorem s_56_28 : terms 225 entries 56 28 = (733710718322010999914671229/2360127849645024000000000000 : Rat) := by
  decide +kernel
theorem s_84_29 : terms 225 entries 84 29 = (61129162071665765668084409/402218312308608000000000000 : Rat) := by
  decide +kernel
theorem s_56_57 : terms 225 entries 56 57 = (4576922132052275189586443952321969015313/9888402505382975915653537152000000000000 : Rat) := by
  rw [terms_split 225 entries 56 28 29, s_56_28, s_84_29]
  decide +kernel
theorem s_0_113 : terms 225 entries 0 113 = (266300143795790335024789523407114411304487720829142128849/72720277702746041435900031248754184952262336000000000000 : Rat) := by
  rw [terms_split 225 entries 0 56 57, s_0_56, s_56_57]
  decide +kernel
theorem s_113_28 : terms 225 entries 113 28 = (73953509578825980011603797/756106099224960000000000000 : Rat) := by
  decide +kernel
theorem s_141_28 : terms 225 entries 141 28 = (1791260829515199420252613/36923100980352000000000000 : Rat) := by
  decide +kernel
theorem s_113_56 : terms 225 entries 113 56 = (886496558274658006998623998462070403/6058546409189072735110240000000000000 : Rat) := by
  rw [terms_split 225 entries 113 28 28, s_113_28, s_141_28]
  decide +kernel
theorem s_169_28 : terms 225 entries 169 28 = (585850593911321070195443/19376718043488000000000000 : Rat) := by
  decide +kernel
theorem s_197_29 : terms 225 entries 197 29 = (5811171779514349519961/708333603456000000000000 : Rat) := by
  decide +kernel
theorem s_169_57 : terms 225 entries 169 57 = (1831871872729054697618597785771927/47656876787828990121856000000000000 : Rat) := by
  rw [terms_split 225 entries 169 28 29, s_169_28, s_197_29]
  decide +kernel
theorem s_113_113 : terms 225 entries 113 113 = (1667066812723341100860486788346360593029571637655964476889/9022856241752106220311052412088173908349793920000000000000 : Rat) := by
  rw [terms_split 225 entries 113 56 57, s_113_56, s_169_57]
  decide +kernel
theorem s_0_226 : terms 225 entries 0 226 = (3033674851199042477397830605920644198163732565832595296329778955811310734642615352801528242849247537/788635350447318072128530799322591192650472397977562034919105651137950020525463874252160000000000000 : Rat) := by
  rw [terms_split 225 entries 0 113 113, s_0_113, s_113_113]
  decide +kernel
theorem cesaro : cesLo 225 = (3033674851199042477397830605920644198163732565832595296329778955811310734642615352801528242849247537/788635350447318072128530799322591192650472397977562034919105651137950020525463874252160000000000000 : Rat) := by
  rw [ces_terms_cap 225 700 (by decide), primes_eq, entries_eq]
  exact s_0_226
end FM06.Chunk0After32803Sum_225
namespace FM06.Lower.C0.Chunk0After32803.N225
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨225, (15/1 : Rat), (15728641/1048576 : Rat), (55458705895803/10240000000000 : Rat), (433325292247/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (3033674851199042477397830605920644198163732565832595296329778955811310734642615352801528242849247537/788635350447318072128530799322591192650472397977562034919105651137950020525463874252160000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (850513251691/80000000000 : Rat)
theorem core_eq : coreData 225 = base := by
  unfold coreData; simp only [show 225<NP by decide,ite_true,FM06.Chunk0After32803Sum_225.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((647820961503+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,294682890755), (3,190884520988), (5,119917737900), (7,102244222027), (11,82446143189), (13,76143240528), (17,67032751359), (19,63593448943), (23,58109820194), (29,52115226214), (31,50513318287), (37,46511704578), (41,44343414875), (43,43374815474), (47,41624577280), (53,39374673831), (59,37475589895), (61,36902416757), (67,35344721663), (71,34413988641), (73,33977619799), (79,32766195953), (83,32031539421), (89,31022201713), (97,29821471971), (101,29272670175), (103,29013634953), (107,28508442973), (109,28268329330), (113,27805293774), (127,26351099360), (131,25977315759), (137,25447927503), (139,25280051041), (149,24482219819), (151,24331057621), (157,23899179423), (163,23486502448), (167,23227339027), (173,22847917620), (179,22490864316), (181,22376628610), (191,21822699447), (193,21718537877), (197,21513202180), (199,21411974411), (211,20833406173), (223,20300336514)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 40425 40681 647820961503 weights = [40470, 40530, 40560, 40590, 40656] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 40425≤q) (hi : q<40681) : sumDiv q (wList anchor) 0 ≤ 647820961503 ∨ Ankeny.Checker.checkGen q 225=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=647820961503) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q40470.fallback
    · exact Q40530.fallback
    · exact Q40560.fallback
    · exact Q40590.fallback
    · exact Q40656.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 40681 40937 647820961503 weights = [40698, 40710, 40740, 40800, 40890, 40920] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 40681≤q) (hi : q<40937) : sumDiv q (wList anchor) 0 ≤ 647820961503 ∨ Ankeny.Checker.checkGen q 225=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=647820961503) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q40698.fallback
    · exact Q40710.fallback
    · exact Q40740.fallback
    · exact Q40800.fallback
    · exact Q40890.fallback
    · exact Q40920.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 40937 41193 647820961503 weights = [40950, 41040, 41070, 41106, 41118, 41160] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 40937≤q) (hi : q<41193) : sumDiv q (wList anchor) 0 ≤ 647820961503 ∨ Ankeny.Checker.checkGen q 225=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=647820961503) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q40950.fallback
    · exact Q41040.fallback
    · exact Q41070.fallback
    · exact Q41106.fallback
    · exact Q41118.fallback
    · exact Q41160.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 41193 41411 647820961503 weights = [41250, 41280, 41310, 41340, 41370, 41400] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 41193≤q) (hi : q<41411) : sumDiv q (wList anchor) 0 ≤ 647820961503 ∨ Ankeny.Checker.checkGen q 225=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=647820961503) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q41250.fallback
    · exact Q41280.fallback
    · exact Q41310.fallback
    · exact Q41340.fallback
    · exact Q41370.fallback
    · exact Q41400.fallback
theorem family (q : Nat) (lo : 40425≤q) (hi : q<41411) : sumDiv q (wList anchor) 0 ≤ 647820961503 ∨ Ankeny.Checker.checkGen q 225=true := by
  by_cases bound0 : q < 40681
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 40937
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 41193
      · exact familyPart2 q (by omega) bound2
      · exact familyPart3 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨40425,40464,15670,15671⟩, ⟨40464,40503,15671,15673⟩, ⟨40503,40542,15673,15674⟩, ⟨40542,40581,15674,15675⟩, ⟨40581,40620,15675,15677⟩, ⟨40620,40659,15677,15678⟩, ⟨40659,40698,15678,15680⟩, ⟨40698,40737,15680,15681⟩, ⟨40737,40776,15681,15683⟩, ⟨40776,40815,15683,15684⟩, ⟨40815,40854,15684,15685⟩, ⟨40854,40893,15685,15687⟩, ⟨40893,40932,15687,15688⟩, ⟨40932,40971,15688,15690⟩, ⟨40971,41011,15690,15691⟩, ⟨41011,41051,15691,15692⟩, ⟨41051,41091,15692,15694⟩, ⟨41091,41131,15694,15695⟩, ⟨41131,41171,15695,15697⟩, ⟨41171,41211,15697,15698⟩, ⟨41211,41251,15698,15700⟩, ⟨41251,41291,15700,15701⟩, ⟨41291,41331,15701,15702⟩, ⟨41331,41371,15702,15704⟩, ⟨41371,41411,15704,15705⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 40425 41411) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After32803.N225
namespace FM06.Chunk0After32803Sum_226
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_28 : terms 226 entries 0 28 = (152829217610944335948481/58669368576000000000000 : Rat) := by
  decide +kernel
theorem s_28_28 : terms 226 entries 28 28 = (41958785521080792969003111/70489441433227264000000000 : Rat) := by
  decide +kernel
theorem s_0_56 : terms 226 entries 0 56 = (8169631521616616370537846717298063/2552872044486296053248000000000000 : Rat) := by
  rw [terms_split 226 entries 0 28 28, s_0_28, s_28_28]
  decide +kernel
theorem s_56_28 : terms 226 entries 56 28 = (13291943911665227452740013051/42671111521582033920000000000 : Rat) := by
  decide +kernel
theorem s_84_29 : terms 226 entries 84 29 = (184862198726124162028648083/1212017847756605440000000000 : Rat) := by
  decide +kernel
theorem s_56_57 : terms 226 entries 56 57 = (8295889363345308544654845277030375904351/17878231729732420455501595170816000000000 : Rat) := by
  rw [terms_split 226 entries 56 28 29, s_56_28, s_84_29]
  decide +kernel
theorem s_0_113 : terms 226 entries 0 113 = (240880965284245656122519345894857217428813713793116158830189/65739131043282421458053628248873783196845151744000000000000 : Rat) := by
  rw [terms_split 226 entries 0 56 57, s_0_56, s_56_57]
  decide +kernel
theorem s_113_28 : terms 226 entries 113 28 = (99179610303893039413724631/1008141465633280000000000000 : Rat) := by
  decide +kernel
theorem s_141_29 : terms 226 entries 141 29 = (1987056194890343741641354671/37606424502495047680000000000 : Rat) := by
  decide +kernel
theorem s_113_57 : terms 226 entries 113 57 = (619320410987265052515279930966795989373/4095577372611813168934522240000000000000 : Rat) := by
  rw [terms_split 226 entries 113 28 29, s_113_28, s_141_29]
  decide +kernel
theorem s_170_28 : terms 226 entries 170 28 = (4139657136340047200765787/136124692817699840000000000 : Rat) := by
  decide +kernel
theorem s_198_29 : terms 226 entries 198 29 = (22461285787660459089/4333899001856000000000 : Rat) := by
  decide +kernel
theorem s_170_57 : terms 226 entries 170 57 = (181471165992689133860202296024061/5098439836236379534929920000000000 : Rat) := by
  rw [terms_split 226 entries 170 28 29, s_170_28, s_198_29]
  decide +kernel
theorem s_113_114 : terms 226 entries 113 114 = (6742251548660292599489534720114497181102342095621021498611/36091424967008424881244209648352695633399175680000000000000 : Rat) := by
  rw [terms_split 226 entries 113 57 57, s_113_57, s_170_57]
  decide +kernel
theorem s_0_227 : terms 226 entries 0 227 = (6074077180095054393314438565526122085686928337556275533105021439808395505087171128012302640712773809/1577270700894636144257061598645182385300944795955124069838211302275900041050927748504320000000000000 : Rat) := by
  rw [terms_split 226 entries 0 113 114, s_0_113, s_113_114]
  decide +kernel
theorem cesaro : cesLo 226 = (6074077180095054393314438565526122085686928337556275533105021439808395505087171128012302640712773809/1577270700894636144257061598645182385300944795955124069838211302275900041050927748504320000000000000 : Rat) := by
  rw [ces_terms_cap 226 700 (by decide), primes_eq, entries_eq]
  exact s_0_227
end FM06.Chunk0After32803Sum_226
namespace FM06.Lower.C0.Chunk0After32803.N226
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨226, (15763553/1048576 : Rat), (7881777/524288 : Rat), (55500294726621/10240000000000 : Rat), (108412551247/20000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (6074077180095054393314438565526122085686928337556275533105021439808395505087171128012302640712773809/1577270700894636144257061598645182385300944795955124069838211302275900041050927748504320000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1704817152027/160000000000 : Rat)
theorem core_eq : coreData 226 = base := by
  unfold coreData; simp only [show 226<NP by decide,ite_true,FM06.Chunk0After32803Sum_226.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((650123711852+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,295154771455), (3,191202957344), (5,120114878869), (7,102415797791), (11,82589273539), (13,76277364606), (17,67153900627), (19,63709713709), (23,58218316415), (29,52215245187), (31,50611076013), (37,46603812726), (41,44432463380), (43,43462495995), (47,41709785635), (53,39456703375), (59,37554931304), (61,36980947158), (67,35421041779), (71,34488986748), (73,34051997187), (79,32838848024), (83,32103142947), (89,31092361569), (97,29889909292), (101,29340318390), (103,29080909364), (107,28574989330), (109,28334528666), (113,27870823322), (127,26414517423), (131,26040188733), (137,25510026394), (139,25341903814), (149,24542900677), (151,24391515874), (157,23958999882), (163,23545712123), (167,23286163781), (173,22906178159), (179,22548591988), (181,22434185390), (191,21879425902), (193,21775107624), (197,21569462685), (199,21468082296), (211,20888638873), (223,20354758215)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 41411 41667 650123711852 weights = [41412, 41496, 41514, 41538, 41580, 41610] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 41411≤q) (hi : q<41667) : sumDiv q (wList anchor) 0 ≤ 650123711852 ∨ Ankeny.Checker.checkGen q 226=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=650123711852) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q41412.fallback
    · exact Q41496.fallback
    · exact Q41514.fallback
    · exact Q41538.fallback
    · exact Q41580.fallback
    · exact Q41610.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 41667 41923 650123711852 weights = [41730, 41760, 41790, 41820, 41850, 41860, 41910] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 41667≤q) (hi : q<41923) : sumDiv q (wList anchor) 0 ≤ 650123711852 ∨ Ankeny.Checker.checkGen q 226=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=650123711852) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q41730.fallback
    · exact Q41760.fallback
    · exact Q41790.fallback
    · exact Q41820.fallback
    · exact Q41850.fallback
    · exact Q41860.fallback
    · exact Q41910.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 41923 42179 650123711852 weights = [42000, 42042, 42090, 42120, 42126] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 41923≤q) (hi : q<42179) : sumDiv q (wList anchor) 0 ≤ 650123711852 ∨ Ankeny.Checker.checkGen q 226=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=650123711852) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q42000.fallback
    · exact Q42042.fallback
    · exact Q42090.fallback
    · exact Q42120.fallback
    · exact Q42126.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 42179 42380 650123711852 weights = [42180, 42210, 42240, 42294, 42330] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 42179≤q) (hi : q<42380) : sumDiv q (wList anchor) 0 ≤ 650123711852 ∨ Ankeny.Checker.checkGen q 226=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=650123711852) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q42180.fallback
    · exact Q42210.fallback
    · exact Q42240.fallback
    · exact Q42294.fallback
    · exact Q42330.fallback
theorem family (q : Nat) (lo : 41411≤q) (hi : q<42380) : sumDiv q (wList anchor) 0 ≤ 650123711852 ∨ Ankeny.Checker.checkGen q 226=true := by
  by_cases bound0 : q < 41667
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 41923
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 42179
      · exact familyPart2 q (by omega) bound2
      · exact familyPart3 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨41411,41451,15705,15707⟩, ⟨41451,41491,15707,15708⟩, ⟨41491,41531,15708,15710⟩, ⟨41531,41571,15710,15711⟩, ⟨41571,41611,15711,15712⟩, ⟨41611,41651,15712,15714⟩, ⟨41651,41691,15714,15715⟩, ⟨41691,41731,15715,15717⟩, ⟨41731,41771,15717,15718⟩, ⟨41771,41811,15718,15720⟩, ⟨41811,41851,15720,15721⟩, ⟨41851,41891,15721,15722⟩, ⟨41891,41931,15722,15724⟩, ⟨41931,41971,15724,15725⟩, ⟨41971,42011,15725,15727⟩, ⟨42011,42052,15727,15728⟩, ⟨42052,42093,15728,15729⟩, ⟨42093,42134,15729,15731⟩, ⟨42134,42175,15731,15732⟩, ⟨42175,42216,15732,15734⟩, ⟨42216,42257,15734,15735⟩, ⟨42257,42298,15735,15737⟩, ⟨42298,42339,15737,15738⟩, ⟨42339,42380,15738,15740⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 41411 42380) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After32803.N226
namespace FM06.Chunk0After32803Sum_227
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_28 : terms 227 entries 0 28 = (153534291866400573321737/58928967552000000000000 : Rat) := by
  decide +kernel
theorem s_28_29 : terms 227 entries 28 29 = (105458902437699417261486501/177003354041400320000000000 : Rat) := by
  decide +kernel
theorem s_0_57 : terms 227 entries 0 57 = (2052112967849332376706323122733219/641041984622111951424000000000000 : Rat) := by
  rw [terms_split 227 entries 0 28 29, s_0_28, s_28_29]
  decide +kernel
theorem s_57_28 : terms 227 entries 57 28 = (668854744676712845350797199/2142996087477681792000000000 : Rat) := by
  decide +kernel
theorem s_85_29 : terms 227 entries 85 29 = (5986476370901373991064544237/34391006430093679360000000000 : Rat) := by
  decide +kernel
theorem s_57_57 : terms 227 entries 57 57 = (1233190503358849583787508817123297608923649/2536474126655787152124288814859520000000000 : Rat) := by
  rw [terms_split 227 entries 57 28 29, s_57_28, s_85_29]
  decide +kernel
theorem s_0_114 : terms 227 entries 0 114 = (6878279111158852916877463360657303299584823692679900369374941/1865347843353138708872271701561793598210481180736000000000000 : Rat) := by
  rw [terms_split 227 entries 0 57 57, s_0_57, s_57_57]
  decide +kernel
theorem s_114_28 : terms 227 entries 114 28 = (39459455135652598959149331/506301134289280000000000000 : Rat) := by
  decide +kernel
theorem s_142_29 : terms 227 entries 142 29 = (252044474503229194131799863/4721603076364145920000000000 : Rat) := by
  decide +kernel
theorem s_114_57 : terms 227 entries 114 57 = (1080404350538548875760997306641328255517/8227398792768863622549880960000000000000 : Rat) := by
  rw [terms_split 227 entries 114 28 29, s_114_28, s_142_29]
  decide +kernel
theorem s_171_28 : terms 227 entries 171 28 = (424148670300008522379969/13672701446733568000000000 : Rat) := by
  decide +kernel
theorem s_199_29 : terms 227 entries 199 29 = (29903327488557856887/5441344432640000000000 : Rat) := by
  decide +kernel
theorem s_171_57 : terms 227 entries 171 57 = (46751071633458889287057226207473/1280249826134577604456960000000000 : Rat) := by
  rw [terms_split 227 entries 171 28 29, s_171_28, s_199_29]
  decide +kernel
theorem s_114_114 : terms 227 entries 114 114 = (3042103510892395313570440795469689896024881471398174926561/18125560768829452318677954845522260860136311680000000000000 : Rat) := by
  rw [terms_split 227 entries 114 57 57, s_114_57, s_171_57]
  decide +kernel
theorem s_0_228 : terms 227 entries 0 228 = (690164601181697735474551229476758646778405976975384328807534580339152468855112220550436542160006185009/179020224551541202373176491446228200731657234340906581926636982808314654659280299455240320000000000000 : Rat) := by
  rw [terms_split 227 entries 0 114 114, s_0_114, s_114_114]
  decide +kernel
theorem cesaro : cesLo 227 = (690164601181697735474551229476758646778405976975384328807534580339152468855112220550436542160006185009/179020224551541202373176491446228200731657234340906581926636982808314654659280299455240320000000000000 : Rat) := by
  rw [ces_terms_cap 227 700 (by decide), primes_eq, entries_eq]
  exact s_0_228
end FM06.Chunk0After32803Sum_227
namespace FM06.Lower.C0.Chunk0After32803.N227
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨227, (7899195/524288 : Rat), (15798391/1048576 : Rat), (27774407514621/5120000000000 : Rat), (173611707941/32000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (690164601181697735474551229476758646778405976975384328807534580339152468855112220550436542160006185009/179020224551541202373176491446228200731657234340906581926636982808314654659280299455240320000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (68339979857/6400000000 : Rat)
theorem core_eq : coreData 227 = base := by
  unfold coreData; simp only [show 227<NP by decide,ite_true,FM06.Chunk0After32803Sum_227.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((652460786009+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,295658255783), (3,191549854095), (5,120326656063), (7,102601301089), (11,82745436321), (13,76424204814), (17,67287273131), (19,63838002329), (23,58338498842), (29,52326551165), (31,50720007057), (37,46706797498), (41,44532217958), (43,43560804446), (47,41805476531), (53,39549019661), (59,37644386950), (61,37069537590), (67,35507272594), (71,34573803030), (73,34136148732), (79,32921149086), (83,32184317640), (89,31171983133), (97,29967673915), (101,29417230647), (103,29157418244), (107,28650710268), (109,28409874195), (113,27945443449), (127,26486845259), (131,26111923563), (137,25580918466), (139,25412527921), (149,24612246047), (151,24460617947), (157,24027405150), (163,23613448784), (167,23353479352), (173,22972874927), (179,22614704383), (181,22500110407), (191,21944438402), (193,21839947995), (197,21633963011), (199,21532414621), (211,20952006899), (223,20417231385), (227,20249151582)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 42380 42636 652460786009 weights = [42420, 42504, 42510, 42570, 42588, 42630] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 42380≤q) (hi : q<42636) : sumDiv q (wList anchor) 0 ≤ 652460786009 ∨ Ankeny.Checker.checkGen q 227=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=652460786009) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q42420.fallback
    · exact Q42504.fallback
    · exact Q42510.fallback
    · exact Q42570.fallback
    · exact Q42588.fallback
    · exact Q42630.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 42636 42892 652460786009 weights = [42636, 42750, 42780, 42840] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 42636≤q) (hi : q<42892) : sumDiv q (wList anchor) 0 ≤ 652460786009 ∨ Ankeny.Checker.checkGen q 227=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=652460786009) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q42636.fallback
    · exact Q42750.fallback
    · exact Q42780.fallback
    · exact Q42840.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 42892 43148 652460786009 weights = [42900, 42966, 42978, 43050, 43092, 43134] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 42892≤q) (hi : q<43148) : sumDiv q (wList anchor) 0 ≤ 652460786009 ∨ Ankeny.Checker.checkGen q 227=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=652460786009) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q42900.fallback
    · exact Q42966.fallback
    · exact Q42978.fallback
    · exact Q43050.fallback
    · exact Q43092.fallback
    · exact Q43134.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 43148 43372 652460786009 weights = [43230, 43260, 43290, 43320, 43350] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 43148≤q) (hi : q<43372) : sumDiv q (wList anchor) 0 ≤ 652460786009 ∨ Ankeny.Checker.checkGen q 227=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=652460786009) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q43230.fallback
    · exact Q43260.fallback
    · exact Q43290.fallback
    · exact Q43320.fallback
    · exact Q43350.fallback
theorem family (q : Nat) (lo : 42380≤q) (hi : q<43372) : sumDiv q (wList anchor) 0 ≤ 652460786009 ∨ Ankeny.Checker.checkGen q 227=true := by
  by_cases bound0 : q < 42636
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 42892
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 43148
      · exact familyPart2 q (by omega) bound2
      · exact familyPart3 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨42380,42421,15740,15741⟩, ⟨42421,42462,15741,15742⟩, ⟨42462,42503,15742,15744⟩, ⟨42503,42544,15744,15745⟩, ⟨42544,42585,15745,15747⟩, ⟨42585,42626,15747,15748⟩, ⟨42626,42667,15748,15749⟩, ⟨42667,42708,15749,15751⟩, ⟨42708,42749,15751,15752⟩, ⟨42749,42790,15752,15754⟩, ⟨42790,42831,15754,15755⟩, ⟨42831,42872,15755,15757⟩, ⟨42872,42913,15757,15758⟩, ⟨42913,42954,15758,15759⟩, ⟨42954,42995,15759,15761⟩, ⟨42995,43036,15761,15762⟩, ⟨43036,43078,15762,15764⟩, ⟨43078,43120,15764,15765⟩, ⟨43120,43162,15765,15767⟩, ⟨43162,43204,15767,15768⟩, ⟨43204,43246,15768,15769⟩, ⟨43246,43288,15769,15771⟩, ⟨43288,43330,15771,15772⟩, ⟨43330,43372,15772,15774⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 42380 43372) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After32803.N227
