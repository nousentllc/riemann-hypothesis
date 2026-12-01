import FamilyRows
import Chunk0After16389Lift03
namespace FM06.Chunk0After16389Sum_197
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_24 : terms 197 entries 0 24 = (1064272000145934173003/426174985600000000000 : Rat) := by
  decide +kernel
theorem s_24_25 : terms 197 entries 24 25 = (2588572120366443440953187/4436200624512000000000000 : Rat) := by
  decide +kernel
theorem s_0_49 : terms 197 entries 0 49 = (9239385783343526385762991387133/2999044633994467968000000000000 : Rat) := by
  rw [terms_split 197 entries 0 24 25, s_0_24, s_24_25]
  decide +kernel
theorem s_49_25 : terms 197 entries 49 25 = (993979149148767038499328827/3273753644868869120000000000 : Rat) := by
  decide +kernel
theorem s_74_25 : terms 197 entries 74 25 = (63467614910635787740289/513860956738560000000000 : Rat) := by
  decide +kernel
theorem s_49_50 : terms 197 entries 49 50 = (71238936806451553795938286727888107/166784400785083386797710848000000000 : Rat) := by
  rw [terms_split 197 entries 49 25 25, s_49_25, s_74_25]
  decide +kernel
theorem s_0_99 : terms 197 entries 0 99 = (828382854356468614865758516445427080866620704014561/236147241268056875158618703808407888256000000000000 : Rat) := by
  rw [terms_split 197 entries 0 49 50, s_0_49, s_49_50]
  decide +kernel
theorem s_99_24 : terms 197 entries 99 24 = (16487943194566899156372981/152116452918369280000000000 : Rat) := by
  decide +kernel
theorem s_123_25 : terms 197 entries 123 25 = (2157369402978761099601681/39944462737280000000000000 : Rat) := by
  decide +kernel
theorem s_99_49 : terms 197 entries 99 49 = (489160361360602406921457120816599331/3012080616139063102089280000000000000 : Rat) := by
  rw [terms_split 197 entries 99 24 25, s_99_24, s_123_25]
  decide +kernel
theorem s_148_25 : terms 197 entries 148 25 = (568683880980569605331535957/16390410679184788480000000000 : Rat) := by
  decide +kernel
theorem s_173_25 : terms 197 entries 173 25 = (30116743736013820629/3011608248179200000000 : Rat) := by
  decide +kernel
theorem s_148_50 : terms 197 entries 148 50 = (874951960945698926258310655198766709/19575466367575092201861237760000000000 : Rat) := by
  rw [terms_split 197 entries 148 25 25, s_148_25, s_173_25]
  decide +kernel
theorem s_99_99 : terms 197 entries 99 99 = (24212738030977858072357268870373169262855594413650206455083/116915614684436649792906003242955263103282247040000000000000 : Rat) := by
  rw [terms_split 197 entries 99 49 50, s_99_49, s_148_50]
  decide +kernel
theorem s_0_198 : terms 197 entries 0 198 = (78223122910893170065923323502130716347600696118525199172498687558879723167666200630334431059/21055999143468764350959385351581809560267930464213028324605666291255600589324320000000000000 : Rat) := by
  rw [terms_split 197 entries 0 99 99, s_0_99, s_99_99]
  decide +kernel
theorem cesaro : cesLo 197 = (78223122910893170065923323502130716347600696118525199172498687558879723167666200630334431059/21055999143468764350959385351581809560267930464213028324605666291255600589324320000000000000 : Rat) := by
  rw [ces_terms_cap 197 700 (by decide), primes_eq, entries_eq]
  exact s_0_198
end FM06.Chunk0After16389Sum_197
namespace FM06.Lower.C0.Chunk0After16389.N197
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨197, (14717465/1048576 : Rat), (7358733/524288 : Rat), (13523301487653/2560000000000 : Rat), (169062929567/32000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (78223122910893170065923323502130716347600696118525199172498687558879723167666200630334431059/21055999143468764350959385351581809560267930464213028324605666291255600589324320000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1592180735147/160000000000 : Rat)
theorem core_eq : coreData 197 = base := by
  unfold coreData; simp only [show 197<NP by decide,ite_true,FM06.Chunk0After16389Sum_197.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((581628500413+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,280385954108), (3,181097180053), (5,113916806010), (7,96998773215), (11,78043808514), (13,72008626336), (17,63284705561), (19,59991257434), (23,54740087539), (29,48999885346), (31,47466004798), (37,43634652011), (41,41558803680), (43,40631579972), (47,38956212824), (53,36802790697), (59,34985459048), (61,34437001530), (67,32946703206), (71,32056357075), (73,31638964561), (79,30480352788), (83,29777833776), (89,28812798536), (97,27665018738), (101,27140513576), (103,26892978514), (107,26410239318), (109,26180823908), (113,25738456522), (127,24349547378), (131,23992646769), (137,23487248911), (139,23327000457), (149,22565556659), (151,22421315754), (157,22009261436), (163,21615599786), (167,21368413566), (173,21006585410), (179,20666146696), (181,20557238570), (191,20029244326), (193,19929975319), (197,19734303223)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 20447 20703 581628500413 weights = [20460, 20496, 20520, 20550, 20580, 20592, 20640, 20664, 20670, 20700] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 20447≤q) (hi : q<20703) : sumDiv q (wList anchor) 0 ≤ 581628500413 ∨ Ankeny.Checker.checkGen q 197=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=581628500413) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q20460.fallback
    · exact Q20496.fallback
    · exact Q20520.fallback
    · exact Q20550.fallback
    · exact Q20580.fallback
    · exact Q20592.fallback
    · exact Q20640.fallback
    · exact Q20664.fallback
    · exact Q20670.fallback
    · exact Q20700.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 20703 20959 581628500413 weights = [20706, 20748, 20760, 20790, 20832, 20850, 20874, 20880, 20910, 20916, 20930] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 20703≤q) (hi : q<20959) : sumDiv q (wList anchor) 0 ≤ 581628500413 ∨ Ankeny.Checker.checkGen q 197=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=581628500413) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q20706.fallback
    · exact Q20748.fallback
    · exact Q20760.fallback
    · exact Q20790.fallback
    · exact Q20832.fallback
    · exact Q20850.fallback
    · exact Q20874.fallback
    · exact Q20880.fallback
    · exact Q20910.fallback
    · exact Q20916.fallback
    · exact Q20930.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 20959 20965 581628500413 weights = [] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 20959≤q) (hi : q<20965) : sumDiv q (wList anchor) 0 ≤ 581628500413 ∨ Ankeny.Checker.checkGen q 197=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=581628500413) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp at bad
theorem family (q : Nat) (lo : 20447≤q) (hi : q<20965) : sumDiv q (wList anchor) 0 ≤ 581628500413 ∨ Ankeny.Checker.checkGen q 197=true := by
  by_cases bound0 : q < 20703
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 20959
    · exact familyPart1 q (by omega) bound1
    · exact familyPart2 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨20447,20466,14663,14664⟩, ⟨20466,20485,14664,14666⟩, ⟨20485,20505,14666,14667⟩, ⟨20505,20525,14667,14668⟩, ⟨20525,20545,14668,14670⟩, ⟨20545,20565,14670,14671⟩, ⟨20565,20585,14671,14673⟩, ⟨20585,20605,14673,14674⟩, ⟨20605,20625,14674,14676⟩, ⟨20625,20645,14676,14677⟩, ⟨20645,20665,14677,14678⟩, ⟨20665,20685,14678,14680⟩, ⟨20685,20705,14680,14681⟩, ⟨20705,20725,14681,14683⟩, ⟨20725,20745,14683,14684⟩, ⟨20745,20765,14684,14686⟩, ⟨20765,20785,14686,14687⟩, ⟨20785,20805,14687,14688⟩, ⟨20805,20825,14688,14690⟩, ⟨20825,20845,14690,14691⟩, ⟨20845,20865,14691,14693⟩, ⟨20865,20885,14693,14694⟩, ⟨20885,20905,14694,14695⟩, ⟨20905,20925,14695,14697⟩, ⟨20925,20945,14697,14698⟩, ⟨20945,20965,14698,14700⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 20447 20965) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After16389.N197
namespace FM06.Chunk0After16389Sum_198
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_24 : terms 198 entries 0 24 = (951040323211115886949/380745164800000000000 : Rat) := by
  decide +kernel
theorem s_24_25 : terms 198 entries 24 25 = (289398371914147150499737/495413267712000000000000 : Rat) := by
  decide +kernel
theorem s_0_49 : terms 198 entries 0 49 = (46918987688468428030071186589/15223576822306944000000000000 : Rat) := by
  rw [terms_split 198 entries 0 24 25, s_0_24, s_24_25]
  decide +kernel
theorem s_49_25 : terms 198 entries 49 25 = (667565999875393599694602407/2193581122450206720000000000 : Rat) := by
  decide +kernel
theorem s_74_25 : terms 198 entries 74 25 = (1293751438853352527503/10433725009920000000000 : Rat) := by
  decide +kernel
theorem s_49_50 : terms 198 entries 49 50 = (7977822918362347678434639492776177/18625669123207281774363648000000000 : Rat) := by
  rw [terms_split 198 entries 49 25 25, s_49_25, s_74_25]
  decide +kernel
theorem s_0_99 : terms 198 entries 0 99 = (23143334736646651165649028230856406386280981227209/6592943284133567580570572948965702464000000000000 : Rat) := by
  rw [terms_split 198 entries 0 49 50, s_0_49, s_49_50]
  decide +kernel
theorem s_99_25 : terms 198 entries 99 25 = (168409274087001188572643/1544329471252480000000000 : Rat) := by
  decide +kernel
theorem s_124_25 : terms 198 entries 124 25 = (60856535339539361275289/1115200736320000000000000 : Rat) := by
  decide +kernel
theorem s_99_50 : terms 198 entries 99 50 = (10006842596168647246498525855305317/61158997282011433544960000000000000 : Rat) := by
  rw [terms_split 198 entries 99 25 25, s_99_25, s_124_25]
  decide +kernel
theorem s_149_25 : terms 198 entries 149 25 = (107548648270994567744198431/2745601788898974720000000000 : Rat) := by
  decide +kernel
theorem s_174_25 : terms 198 entries 174 25 = (373282956567993733093093/53004305167953920000000000 : Rat) := by
  decide +kernel
theorem s_149_50 : terms 198 entries 149 50 = (10855868618729528777740978187965748899/234905596410901106422334853120000000000 : Rat) := by
  rw [terms_split 198 entries 149 25 25, s_149_25, s_174_25]
  decide +kernel
theorem s_99_100 : terms 198 entries 99 100 = (294394274178687359217312051521780048839053911388327364741121/1402987376213239797514872038915463157239386964480000000000000 : Rat) := by
  rw [terms_split 198 entries 99 50 50, s_99_50, s_149_50]
  decide +kernel
theorem s_0_199 : terms 198 entries 0 199 = (1253304604888780927409894300223960841320310110433889062357295073408050099003376817960164006569/336895986295500229615350165625308952964286887427408453193690660660089609429189120000000000000 : Rat) := by
  rw [terms_split 198 entries 0 99 100, s_0_99, s_99_100]
  decide +kernel
theorem cesaro : cesLo 198 = (1253304604888780927409894300223960841320310110433889062357295073408050099003376817960164006569/336895986295500229615350165625308952964286887427408453193690660660089609429189120000000000000 : Rat) := by
  rw [ces_terms_cap 198 700 (by decide), primes_eq, entries_eq]
  exact s_0_199
end FM06.Chunk0After16389Sum_198
namespace FM06.Lower.C0.Chunk0After16389.N198
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨198, (3688693/262144 : Rat), (14754773/1048576 : Rat), (13537164431259/2560000000000 : Rat), (846181081811/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1253304604888780927409894300223960841320310110433889062357295073408050099003376817960164006569/336895986295500229615350165625308952964286887427408453193690660660089609429189120000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (798093996143/80000000000 : Rat)
theorem core_eq : coreData 198 = base := by
  unfold coreData; simp only [show 198<NP by decide,ite_true,FM06.Chunk0After16389Sum_198.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((584039388365+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,280932339318), (3,181475185678), (5,114146933066), (7,97200563864), (11,78213897815), (13,72168625227), (17,63430107539), (19,60131141868), (23,54871163354), (29,49121299176), (31,47584829700), (37,43746988158), (41,41667609734), (43,40738804642), (47,39060572927), (53,36903453093), (59,35082983293), (61,34533575501), (67,33040684742), (71,32148782841), (73,31730658920), (79,30570009609), (83,29866249460), (89,28899501647), (97,27749672312), (101,27224225509), (103,26976245023), (107,26492634576), (109,26262804146), (113,25819634394), (127,24428186937), (131,24070629043), (137,23564296759), (139,23403751183), (149,22640888099), (151,22496376948), (157,22083548793), (163,21689143954), (167,21441489809), (173,21078973226), (179,20737884416), (181,20628767855), (191,20099757484), (193,20000296850), (197,19804246004)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 20965 21221 584039388365 weights = [21000, 21054, 21060, 21090, 21120, 21150, 21210, 21216] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 20965≤q) (hi : q<21221) : sumDiv q (wList anchor) 0 ≤ 584039388365 ∨ Ankeny.Checker.checkGen q 198=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=584039388365) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q21000.fallback
    · exact Q21054.fallback
    · exact Q21060.fallback
    · exact Q21090.fallback
    · exact Q21120.fallback
    · exact Q21150.fallback
    · exact Q21210.fallback
    · exact Q21216.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 21221 21477 584039388365 weights = [21240, 21252, 21294, 21300, 21318, 21330, 21360, 21390, 21420, 21450, 21462] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 21221≤q) (hi : q<21477) : sumDiv q (wList anchor) 0 ≤ 584039388365 ∨ Ankeny.Checker.checkGen q 198=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=584039388365) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q21240.fallback
    · exact Q21252.fallback
    · exact Q21294.fallback
    · exact Q21300.fallback
    · exact Q21318.fallback
    · exact Q21330.fallback
    · exact Q21360.fallback
    · exact Q21390.fallback
    · exact Q21420.fallback
    · exact Q21450.fallback
    · exact Q21462.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 21477 21505 584039388365 weights = [21480] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 21477≤q) (hi : q<21505) : sumDiv q (wList anchor) 0 ≤ 584039388365 ∨ Ankeny.Checker.checkGen q 198=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=584039388365) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q21480.fallback
theorem family (q : Nat) (lo : 20965≤q) (hi : q<21505) : sumDiv q (wList anchor) 0 ≤ 584039388365 ∨ Ankeny.Checker.checkGen q 198=true := by
  by_cases bound0 : q < 21221
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 21477
    · exact familyPart1 q (by omega) bound1
    · exact familyPart2 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨20965,20985,14700,14701⟩, ⟨20985,21005,14701,14703⟩, ⟨21005,21025,14703,14704⟩, ⟨21025,21045,14704,14705⟩, ⟨21045,21065,14705,14707⟩, ⟨21065,21085,14707,14708⟩, ⟨21085,21105,14708,14710⟩, ⟨21105,21125,14710,14711⟩, ⟨21125,21145,14711,14712⟩, ⟨21145,21165,14712,14714⟩, ⟨21165,21185,14714,14715⟩, ⟨21185,21205,14715,14717⟩, ⟨21205,21225,14717,14718⟩, ⟨21225,21245,14718,14719⟩, ⟨21245,21265,14719,14721⟩, ⟨21265,21285,14721,14722⟩, ⟨21285,21305,14722,14723⟩, ⟨21305,21325,14723,14725⟩, ⟨21325,21345,14725,14726⟩, ⟨21345,21365,14726,14728⟩, ⟨21365,21385,14728,14729⟩, ⟨21385,21405,14729,14730⟩, ⟨21405,21425,14730,14732⟩, ⟨21425,21445,14732,14733⟩, ⟨21445,21465,14733,14735⟩, ⟨21465,21485,14735,14736⟩, ⟨21485,21505,14736,14737⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 20965 21505) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After16389.N198
namespace FM06.Chunk0After16389Sum_199
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_25 : terms 199 entries 0 25 = (4302274908316306290529/1722006540800000000000 : Rat) := by
  decide +kernel
theorem s_25_25 : terms 199 entries 25 25 = (134980587537442252912975621/219580671520896000000000000 : Rat) := by
  decide +kernel
theorem s_0_50 : terms 199 entries 0 50 = (66018365715637244850179542748527/21206442513473572992000000000000 : Rat) := by
  rw [terms_split 199 entries 0 25 25, s_0_25, s_25_25]
  decide +kernel
theorem s_50_25 : terms 199 entries 50 25 = (4641594782446970830152489/16872396543274240000000000 : Rat) := by
  decide +kernel
theorem s_75_25 : terms 199 entries 75 25 = (16153444383961528120627/129769454810880000000000 : Rat) := by
  decide +kernel
theorem s_50_50 : terms 199 entries 50 50 = (343469120429135418525728969962829/859579813431875944596096000000000 : Rat) := by
  rw [terms_split 199 entries 50 25 25, s_50_25, s_75_25]
  decide +kernel
theorem s_0_100 : terms 199 entries 0 100 = (837937246682090269060971516176234178945609944344487/238544675189559990642462548517122689152000000000000 : Rat) := by
  rw [terms_split 199 entries 0 50 50, s_0_50, s_50_50]
  decide +kernel
theorem s_100_25 : terms 199 entries 100 25 = (16857093074659336181010333/153660782389621760000000000 : Rat) := by
  decide +kernel
theorem s_125_25 : terms 199 entries 125 25 = (382148879962563263196949923/6012148551386240000000000000 : Rat) := by
  decide +kernel
theorem s_100_50 : terms 199 entries 100 50 = (19637818437127196947726590370025120187/113339089275557563502600560000000000000 : Rat) := by
  rw [terms_split 199 entries 100 25 25, s_100_25, s_125_25]
  decide +kernel
theorem s_150_25 : terms 199 entries 150 25 = (3508191494636368020578247/111119535487267840000000000 : Rat) := by
  decide +kernel
theorem s_175_25 : terms 199 entries 175 25 = (1847549028469568112478161/239724016555064320000000000 : Rat) := by
  decide +kernel
theorem s_150_50 : terms 199 entries 150 50 = (513454256522866246590851318883091353/13072207406535044792518074880000000000 : Rat) := by
  rw [terms_split 199 entries 150 25 25, s_150_25, s_175_25]
  decide +kernel
theorem s_100_100 : terms 199 entries 100 100 = (2472550827897022406958457866377613633453113488162856182402821/11633103661101446654394147322674048678776583580480000000000000 : Rat) := by
  rw [terms_split 199 entries 100 50 50, s_100_50, s_150_50]
  decide +kernel
theorem s_0_200 : terms 199 entries 0 200 = (62437335030205493801631956802493118808801352391557160225443246470999737945213338881352704975839/16760575318201136423363670739859120409973272649513570546386110367839458069102158720000000000000 : Rat) := by
  rw [terms_split 199 entries 0 100 100, s_0_100, s_100_100]
  decide +kernel
theorem cesaro : cesLo 199 = (62437335030205493801631956802493118808801352391557160225443246470999737945213338881352704975839/16760575318201136423363670739859120409973272649513570546386110367839458069102158720000000000000 : Rat) := by
  rw [ces_terms_cap 199 700 (by decide), primes_eq, entries_eq]
  exact s_0_200
end FM06.Chunk0After16389Sum_199
namespace FM06.Lower.C0.Chunk0After16389.N199
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨199, (924499/65536 : Rat), (14791985/1048576 : Rat), (54197178027657/10240000000000 : Rat), (42346960577/8000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (62437335030205493801631956802493118808801352391557160225443246470999737945213338881352704975839/16760575318201136423363670739859120409973272649513570546386110367839458069102158720000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (64007809977/6400000000 : Rat)
theorem core_eq : coreData 199 = base := by
  unfold coreData; simp only [show 199<NP by decide,ite_true,FM06.Chunk0After16389Sum_199.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((586458973389+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,281447050996), (3,181825255358), (5,114362522482), (7,97388618682), (11,78371247203), (13,72316231564), (17,63563653623), (19,60259385905), (23,54990961510), (29,49231861120), (31,47692923302), (37,43848906605), (41,41766177535), (43,40835873131), (47,39154929228), (53,36994316243), (59,35170888019), (61,34620586279), (67,33125258161), (71,32231896365), (73,31813086612), (79,30650529186), (83,29945608265), (89,28977260775), (97,27825520311), (101,27299196917), (103,27050801438), (107,26566381239), (109,26336164948), (113,25892249912), (127,24498449436), (131,24140283300), (137,23633086843), (139,23472266498), (149,22708093268), (151,22563332996), (157,22149791253), (163,21754702201), (167,21506617033), (173,21143467647), (179,20801781224), (181,20692473028), (191,20162530195), (193,20062893636), (197,19866495385), (199,19769682323)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 21505 21761 586458973389 weights = [21528, 21546, 21630, 21660, 21672, 21714, 21720, 21750, 21756] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 21505≤q) (hi : q<21761) : sumDiv q (wList anchor) 0 ≤ 586458973389 ∨ Ankeny.Checker.checkGen q 199=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=586458973389) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q21528.fallback
    · exact Q21546.fallback
    · exact Q21630.fallback
    · exact Q21660.fallback
    · exact Q21672.fallback
    · exact Q21714.fallback
    · exact Q21720.fallback
    · exact Q21750.fallback
    · exact Q21756.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 21761 22017 586458973389 weights = [21780, 21840, 21900, 21924, 21930, 21960] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 21761≤q) (hi : q<22017) : sumDiv q (wList anchor) 0 ≤ 586458973389 ∨ Ankeny.Checker.checkGen q 199=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=586458973389) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q21780.fallback
    · exact Q21840.fallback
    · exact Q21900.fallback
    · exact Q21924.fallback
    · exact Q21930.fallback
    · exact Q21960.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 22017 22051 586458973389 weights = [22050] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 22017≤q) (hi : q<22051) : sumDiv q (wList anchor) 0 ≤ 586458973389 ∨ Ankeny.Checker.checkGen q 199=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=586458973389) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q22050.fallback
theorem family (q : Nat) (lo : 21505≤q) (hi : q<22051) : sumDiv q (wList anchor) 0 ≤ 586458973389 ∨ Ankeny.Checker.checkGen q 199=true := by
  by_cases bound0 : q < 21761
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 22017
    · exact familyPart1 q (by omega) bound1
    · exact familyPart2 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨21505,21526,14737,14739⟩, ⟨21526,21547,14739,14740⟩, ⟨21547,21568,14740,14742⟩, ⟨21568,21589,14742,14743⟩, ⟨21589,21610,14743,14744⟩, ⟨21610,21631,14744,14746⟩, ⟨21631,21652,14746,14747⟩, ⟨21652,21673,14747,14749⟩, ⟨21673,21694,14749,14750⟩, ⟨21694,21715,14750,14752⟩, ⟨21715,21736,14752,14753⟩, ⟨21736,21757,14753,14755⟩, ⟨21757,21778,14755,14756⟩, ⟨21778,21799,14756,14757⟩, ⟨21799,21820,14757,14759⟩, ⟨21820,21841,14759,14760⟩, ⟨21841,21862,14760,14762⟩, ⟨21862,21883,14762,14763⟩, ⟨21883,21904,14763,14764⟩, ⟨21904,21925,14764,14766⟩, ⟨21925,21946,14766,14767⟩, ⟨21946,21967,14767,14769⟩, ⟨21967,21988,14769,14770⟩, ⟨21988,22009,14770,14772⟩, ⟨22009,22030,14772,14773⟩, ⟨22030,22051,14773,14774⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 21505 22051) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After16389.N199
