import FamilyRows
import Chunk0After16389Lift01
namespace FM06.Chunk0After16389Sum_191
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_24 : terms 191 entries 0 24 = (4121527277386027896461/1652780147200000000000 : Rat) := by
  decide +kernel
theorem s_24_24 : terms 191 entries 24 24 = (2492492759201157959686511/4301087915136000000000000 : Rat) := by
  decide +kernel
theorem s_0_48 : terms 191 entries 0 48 = (8935943109504192200616370042199/2907703173060626304000000000000 : Rat) := by
  rw [terms_split 191 entries 0 24 24, s_0_24, s_24_24]
  decide +kernel
theorem s_48_24 : terms 191 entries 48 24 = (71448329449235851751061/271750463358752000000000 : Rat) := by
  decide +kernel
theorem s_72_24 : terms 191 entries 72 24 = (12521939792665323377789/93735456065280000000000 : Rat) := by
  decide +kernel
theorem s_48_48 : terms 191 entries 48 48 = (1652500766824884643052580575893459/4167646207278105457946880000000000 : Rat) := by
  rw [terms_split 191 entries 48 24 24, s_48_24, s_72_24]
  decide +kernel
theorem s_0_96 : terms 191 entries 0 96 = (8189749893254468580927147105785824988041384154989/2360360201067500295949352264765602944000000000000 : Rat) := by
  rw [terms_split 191 entries 0 48 48, s_0_48, s_48_48]
  decide +kernel
theorem s_96_24 : terms 191 entries 96 24 = (156368395025136499612828431/1300536005177031680000000000 : Rat) := by
  decide +kernel
theorem s_120_24 : terms 191 entries 120 24 = (24615956059321765719956523/426006681274240000000000000 : Rat) := by
  decide +kernel
theorem s_96_48 : terms 191 entries 96 48 = (50427395992433663632341283340483121171/283273185660956457321868480000000000000 : Rat) := by
  rw [terms_split 191 entries 96 24 24, s_96_24, s_120_24]
  decide +kernel
theorem s_144_24 : terms 191 entries 144 24 = (2680511951105108905553763/94030830496629760000000000 : Rat) := by
  decide +kernel
theorem s_168_24 : terms 191 entries 168 24 = (42190632519110046921/5354533483520000000000 : Rat) := by
  decide +kernel
theorem s_144_48 : terms 191 entries 144 48 = (1170859529033424447888001940151/32178707766061998964160000000000 : Rat) := by
  rw [terms_split 191 entries 144 24 24, s_144_24, s_168_24]
  decide +kernel
theorem s_96_96 : terms 191 entries 96 96 = (31975810664181841240580067289970908023605581345108296903/149138826232744470554586706222438396162888640000000000000 : Rat) := by
  rw [terms_split 191 entries 96 48 48, s_96_48, s_144_48]
  decide +kernel
theorem s_0_192 : terms 191 entries 0 192 = (8161020672500002122354343154988846763896784089102825623244985081964340520648783709647291/2215196774779070971406263417751433109099490330523976573431068755819741783680000000000000 : Rat) := by
  rw [terms_split 191 entries 0 96 96, s_0_96, s_96_96]
  decide +kernel
theorem cesaro : cesLo 191 = (8161020672500002122354343154988846763896784089102825623244985081964340520648783709647291/2215196774779070971406263417751433109099490330523976573431068755819741783680000000000000 : Rat) := by
  rw [ces_terms_cap 191 700 (by decide), primes_eq, entries_eq]
  exact s_0_192
end FM06.Chunk0After16389Sum_191
namespace FM06.Lower.C0.Chunk0After16389.N191
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨191, (1811451/131072 : Rat), (14491609/1048576 : Rat), (53781289719477/10240000000000 : Rat), (10505511959/2000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (8161020672500002122354343154988846763896784089102825623244985081964340520648783709647291/2215196774779070971406263417751433109099490330523976573431068755819741783680000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (391953069893/40000000000 : Rat)
theorem core_eq : coreData 191 = base := by
  unfold coreData; simp only [show 191<NP by decide,ite_true,FM06.Chunk0After16389Sum_191.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((567188368010+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,277192211240), (3,178910178984), (5,112576131401), (7,95826910913), (11,77060464973), (13,71085183172), (17,62447797583), (19,59187015767), (23,53987932513), (29,48304767146), (31,46786147265), (37,42993003941), (41,40937912416), (43,40019981390), (47,38361434527), (53,36229697741), (59,34430748837), (61,33887851320), (67,32412716336), (71,31531460350), (73,31118339618), (79,29971619631), (83,29276339073), (89,28321284861), (97,27185438614), (101,26666411191), (103,26421468430), (107,25943792991), (109,25716790169), (113,25279084645), (127,23904907263), (131,23551817733), (137,23051836046), (139,22893309737), (149,22140084113), (151,21997406847), (157,21589830772), (163,21200466175), (167,20955986242), (173,20598135096), (179,20261452105), (181,20153748241), (191,19631618734)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 17549 17805 567188368010 weights = [17550, 17556, 17580, 17610, 17640, 17670, 17700, 17710, 17730, 17760, 17766, 17784, 17790] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 17549≤q) (hi : q<17805) : sumDiv q (wList anchor) 0 ≤ 567188368010 ∨ Ankeny.Checker.checkGen q 191=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=567188368010) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q17550.fallback
    · exact Q17556.fallback
    · exact Q17580.fallback
    · exact Q17610.fallback
    · exact Q17640.fallback
    · exact Q17670.fallback
    · exact Q17700.fallback
    · exact Q17710.fallback
    · exact Q17730.fallback
    · exact Q17760.fallback
    · exact Q17766.fallback
    · exact Q17784.fallback
    · exact Q17790.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 17805 18008 567188368010 weights = [17808, 17820, 17850, 17880, 17892, 17910, 17934, 17940, 17952, 17970, 17976, 18000] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 17805≤q) (hi : q<18008) : sumDiv q (wList anchor) 0 ≤ 567188368010 ∨ Ankeny.Checker.checkGen q 191=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=567188368010) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q17808.fallback
    · exact Q17820.fallback
    · exact Q17850.fallback
    · exact Q17880.fallback
    · exact Q17892.fallback
    · exact Q17910.fallback
    · exact Q17934.fallback
    · exact Q17940.fallback
    · exact Q17952.fallback
    · exact Q17970.fallback
    · exact Q17976.fallback
    · exact Q18000.fallback
theorem family (q : Nat) (lo : 17549≤q) (hi : q<18008) : sumDiv q (wList anchor) 0 ≤ 567188368010 ∨ Ankeny.Checker.checkGen q 191=true := by
  by_cases bound0 : q < 17805
  · exact familyPart0 q (by omega) bound0
  · exact familyPart1 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨17549,17566,14437,14438⟩, ⟨17566,17583,14438,14440⟩, ⟨17583,17600,14440,14441⟩, ⟨17600,17617,14441,14443⟩, ⟨17617,17634,14443,14444⟩, ⟨17634,17651,14444,14446⟩, ⟨17651,17668,14446,14447⟩, ⟨17668,17685,14447,14448⟩, ⟨17685,17702,14448,14450⟩, ⟨17702,17719,14450,14451⟩, ⟨17719,17736,14451,14453⟩, ⟨17736,17753,14453,14454⟩, ⟨17753,17770,14454,14455⟩, ⟨17770,17787,14455,14457⟩, ⟨17787,17804,14457,14458⟩, ⟨17804,17821,14458,14460⟩, ⟨17821,17838,14460,14461⟩, ⟨17838,17855,14461,14463⟩, ⟨17855,17872,14463,14464⟩, ⟨17872,17889,14464,14465⟩, ⟨17889,17906,14465,14467⟩, ⟨17906,17923,14467,14468⟩, ⟨17923,17940,14468,14470⟩, ⟨17940,17957,14470,14471⟩, ⟨17957,17974,14471,14472⟩, ⟨17974,17991,14472,14474⟩, ⟨17991,18008,14474,14475⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 17549 18008) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After16389.N191
namespace FM06.Chunk0After16389Sum_192
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_24 : terms 192 entries 0 24 = (2762747154168208463813/1107622297600000000000 : Rat) := by
  decide +kernel
theorem s_24_24 : terms 192 entries 24 24 = (836168662020679624410319/1441202233344000000000000 : Rat) := by
  decide +kernel
theorem s_0_48 : terms 192 entries 0 48 = (374438203686558940200311399987/121788614578455552000000000000 : Rat) := by
  rw [terms_split 192 entries 0 24 24, s_0_24, s_24_24]
  decide +kernel
theorem s_48_24 : terms 192 entries 48 24 = (7679540623892053617879007/29138479003074560000000000 : Rat) := by
  decide +kernel
theorem s_72_24 : terms 192 entries 72 24 = (33694558874382716697173/251269913640960000000000 : Rat) := by
  decide +kernel
theorem s_48_48 : terms 192 entries 48 48 = (444251358893838617496031336310971/1117191025197062824329216000000000 : Rat) := by
  rw [terms_split 192 entries 48 24 24, s_48_24, s_72_24]
  decide +kernel
theorem s_0_96 : terms 192 entries 0 96 = (2746138847271497480007989765661742527158155893131/790906035959790675082505470916222976000000000000 : Rat) := by
  rw [terms_split 192 entries 0 48 48, s_0_48, s_48_48]
  decide +kernel
theorem s_96_24 : terms 192 entries 96 24 = (10545480350573254191637077/87156339613958144000000000 : Rat) := by
  decide +kernel
theorem s_120_24 : terms 192 entries 120 24 = (8342758492702911103311367/142745694248960000000000000 : Rat) := by
  decide +kernel
theorem s_96_48 : terms 192 entries 96 48 = (8516106438974738013952435627890994367/47459381890840872430888960000000000000 : Rat) := by
  rw [terms_split 192 entries 96 24 24, s_96_24, s_120_24]
  decide +kernel
theorem s_144_24 : terms 192 entries 144 24 = (919908596813864628863059/31507712836567040000000000 : Rat) := by
  decide +kernel
theorem s_168_25 : terms 192 entries 168 25 = (5836896064478050847481/685380285890560000000000 : Rat) := by
  decide +kernel
theorem s_144_49 : terms 192 entries 144 49 = (2485334662273965915319754953585121/65901993504894973878599680000000000 : Rat) := by
  rw [terms_split 192 entries 144 24 25, s_144_24, s_168_25]
  decide +kernel
theorem s_96_97 : terms 192 entries 96 97 = (8290781714986714152891781718721905710248383227855186473293/38179539515582584461974196792944229417699491840000000000000 : Rat) := by
  rw [terms_split 192 entries 96 48 49, s_96_48, s_144_49]
  decide +kernel
theorem s_0_193 : terms 192 entries 0 193 = (1046081974307829429664615458022623680676889167242325159825854169344566020454777206013610873/283545187171721084340001717472183437964734762307069001399176800744926948311040000000000000 : Rat) := by
  rw [terms_split 192 entries 0 96 97, s_0_96, s_96_97]
  decide +kernel
theorem cesaro : cesLo 192 = (1046081974307829429664615458022623680676889167242325159825854169344566020454777206013610873/283545187171721084340001717472183437964734762307069001399176800744926948311040000000000000 : Rat) := by
  rw [ces_terms_cap 192 700 (by decide), primes_eq, entries_eq]
  exact s_0_193
end FM06.Chunk0After16389Sum_192
namespace FM06.Lower.C0.Chunk0After16389.N192
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨192, (14529495/1048576 : Rat), (1816187/131072 : Rat), (53836741493901/10240000000000 : Rat), (105163423837/20000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1046081974307829429664615458022623680676889167242325159825854169344566020454777206013610873/283545187171721084340001717472183437964734762307069001399176800744926948311040000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (314407229041/32000000000 : Rat)
theorem core_eq : coreData 192 = base := by
  unfold coreData; simp only [show 192<NP by decide,ite_true,FM06.Chunk0After16389Sum_192.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((569503945846+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,277741152332), (3,179288805490), (5,112807107950), (7,96029248813), (11,77230774298), (13,71245301281), (17,62593176720), (19,59326825057), (23,54118851747), (29,48425938146), (31,46904706943), (37,43105019991), (41,41046369495), (43,40126844334), (47,38465410217), (53,36329947305), (59,34527836808), (61,33983982127), (67,32506236070), (71,31623413440), (73,31209556243), (79,30060784901), (83,29364254958), (89,28407477014), (97,27269568237), (101,26749593367), (103,26504202396), (107,26025650478), (109,25798230130), (113,25359717473), (127,23982987220), (131,23629236752), (137,23128315503), (139,22969490443), (149,22214838002), (151,22071889095), (157,21663535158), (163,21273423632), (167,21028473393), (173,20669930463), (179,20332594202), (181,20224680881), (191,19701530467)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 18008 18264 569503945846 weights = [18018, 18030, 18060, 18090, 18096, 18120, 18150, 18180, 18210, 18216, 18228, 18240] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 18008≤q) (hi : q<18264) : sumDiv q (wList anchor) 0 ≤ 569503945846 ∨ Ankeny.Checker.checkGen q 192=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=569503945846) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q18018.fallback
    · exact Q18030.fallback
    · exact Q18060.fallback
    · exact Q18090.fallback
    · exact Q18096.fallback
    · exact Q18120.fallback
    · exact Q18150.fallback
    · exact Q18180.fallback
    · exact Q18210.fallback
    · exact Q18216.fallback
    · exact Q18228.fallback
    · exact Q18240.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 18264 18487 569503945846 weights = [18270, 18300, 18312, 18330, 18354, 18360, 18390, 18396, 18414, 18420, 18450, 18480] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 18264≤q) (hi : q<18487) : sumDiv q (wList anchor) 0 ≤ 569503945846 ∨ Ankeny.Checker.checkGen q 192=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=569503945846) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q18270.fallback
    · exact Q18300.fallback
    · exact Q18312.fallback
    · exact Q18330.fallback
    · exact Q18354.fallback
    · exact Q18360.fallback
    · exact Q18390.fallback
    · exact Q18396.fallback
    · exact Q18414.fallback
    · exact Q18420.fallback
    · exact Q18450.fallback
    · exact Q18480.fallback
theorem family (q : Nat) (lo : 18008≤q) (hi : q<18487) : sumDiv q (wList anchor) 0 ≤ 569503945846 ∨ Ankeny.Checker.checkGen q 192=true := by
  by_cases bound0 : q < 18264
  · exact familyPart0 q (by omega) bound0
  · exact familyPart1 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨18008,18025,14475,14477⟩, ⟨18025,18042,14477,14478⟩, ⟨18042,18059,14478,14479⟩, ⟨18059,18076,14479,14481⟩, ⟨18076,18093,14481,14482⟩, ⟨18093,18110,14482,14483⟩, ⟨18110,18127,14483,14485⟩, ⟨18127,18144,14485,14486⟩, ⟨18144,18161,14486,14488⟩, ⟨18161,18178,14488,14489⟩, ⟨18178,18195,14489,14490⟩, ⟨18195,18212,14490,14492⟩, ⟨18212,18229,14492,14493⟩, ⟨18229,18246,14493,14495⟩, ⟨18246,18263,14495,14496⟩, ⟨18263,18280,14496,14497⟩, ⟨18280,18297,14497,14499⟩, ⟨18297,18314,14499,14500⟩, ⟨18314,18331,14500,14501⟩, ⟨18331,18348,14501,14503⟩, ⟨18348,18365,14503,14504⟩, ⟨18365,18382,14504,14505⟩, ⟨18382,18399,14505,14507⟩, ⟨18399,18416,14507,14508⟩, ⟨18416,18433,14508,14510⟩, ⟨18433,18451,14510,14511⟩, ⟨18451,18469,14511,14512⟩, ⟨18469,18487,14512,14514⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 18008 18487) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After16389.N192
namespace FM06.Chunk0After16389Sum_193
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_24 : terms 193 entries 0 24 = (2083357092559298747489/835043372800000000000 : Rat) := by
  decide +kernel
theorem s_24_24 : terms 193 entries 24 24 = (2524519212922919786775403/4346125484928000000000000 : Rat) := by
  decide +kernel
theorem s_0_48 : terms 193 entries 0 48 = (9037090667450636928998577157177/2938150326705240192000000000000 : Rat) := by
  rw [terms_split 193 entries 0 24 24, s_0_24, s_24_24]
  decide +kernel
theorem s_48_24 : terms 193 entries 48 24 = (11606889159798424573467261/43935362871823360000000000 : Rat) := by
  decide +kernel
theorem s_72_25 : terms 193 entries 72 25 = (50995917452486856580363/378867916661760000000000 : Rat) := by
  decide +kernel
theorem s_48_49 : terms 193 entries 48 49 = (3358768849757809976335308892877647/8422572963399731449044480000000000 : Rat) := by
  rw [terms_split 193 entries 48 24 25, s_48_24, s_72_25]
  decide +kernel
theorem s_0_97 : terms 193 entries 0 97 = (8287083190374516299120791488184630174907551203797/2385076014691243754545680560731734912000000000000 : Rat) := by
  rw [terms_split 193 entries 0 48 49, s_0_48, s_48_49]
  decide +kernel
theorem s_97_24 : terms 193 entries 97 24 = (159996015492061126136283879/1314154183241712640000000000 : Rat) := by
  decide +kernel
theorem s_121_24 : terms 193 entries 121 24 = (25440594896895700899911679/430467484219520000000000000 : Rat) := by
  decide +kernel
theorem s_97_48 : terms 193 entries 97 48 = (51765881275263192535087944194208811233/286239397029134011848799040000000000000 : Rat) := by
  rw [terms_split 193 entries 97 24 24, s_97_24, s_121_24]
  decide +kernel
theorem s_145_24 : terms 193 entries 145 24 = (2838939629778078867624591/95015446522772480000000000 : Rat) := by
  decide +kernel
theorem s_169_25 : terms 193 entries 169 25 = (2363069345571033395133/258356240579840000000000 : Rat) := by
  decide +kernel
theorem s_145_49 : terms 193 entries 145 49 = (3877857266095752633213530931653907/99367849581599452801326080000000000 : Rat) := by
  rw [terms_split 193 entries 145 24 25, s_145_24, s_169_25]
  decide +kernel
theorem s_97_97 : terms 193 entries 97 97 = (12657585471242679104773759451396830265727817609734190002933/57567586925839365634070468601861220918875015040000000000000 : Rat) := by
  rw [terms_split 193 entries 97 48 49, s_97_48, s_145_49]
  decide +kernel
theorem s_0_194 : terms 193 entries 0 194 = (789745487237993941812083415732500655063190870354167892718885178689254510960206964749100019/213766488766180348740704419813013295028100816895563739336098134936605082125120000000000000 : Rat) := by
  rw [terms_split 193 entries 0 97 97, s_0_97, s_97_97]
  decide +kernel
theorem cesaro : cesLo 193 = (789745487237993941812083415732500655063190870354167892718885178689254510960206964749100019/213766488766180348740704419813013295028100816895563739336098134936605082125120000000000000 : Rat) := by
  rw [ces_terms_cap 193 700 (by decide), primes_eq, entries_eq]
  exact s_0_194
end FM06.Chunk0After16389Sum_193
namespace FM06.Lower.C0.Chunk0After16389.N193
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨193, (14567283/1048576 : Rat), (3641821/262144 : Rat), (26942630898261/5120000000000 : Rat), (33682620817/6400000000 : Rat), (0/1 : Rat), (0/1 : Rat), (789745487237993941812083415732500655063190870354167892718885178689254510960206964749100019/213766488766180348740704419813013295028100816895563739336098134936605082125120000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (197005425293/20000000000 : Rat)
theorem core_eq : coreData 193 = base := by
  unfold coreData; simp only [show 193<NP by decide,ite_true,FM06.Chunk0After16389Sum_193.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((571960091462+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,278258567475), (3,179639658248), (5,113023623752), (7,96217930036), (11,77388425315), (13,71393109196), (17,62726783387), (19,59455077765), (23,54238577746), (29,48536342329), (31,47012620558), (37,43206703990), (41,41144674186), (43,40223637058), (47,38559468236), (53,36420483966), (59,34615391777), (61,34070636312), (67,32590434397), (71,31706141078), (73,31291593031), (79,30140899860), (83,29443200959), (89,28484812262), (97,27344979463), (101,26824122236), (103,26578313509), (107,26098946649), (109,25871137953), (113,25431875282), (127,24052777560), (131,23698415224), (137,23196624707), (139,23037523257), (149,22281553198), (151,22138353783), (157,21729282266), (163,21338482812), (167,21093099188), (173,20733920123), (179,20395983099), (181,20287877130), (191,19763789508), (193,19665257403)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 18487 18743 571960091462 weights = [18540, 18564, 18600, 18612, 18630, 18648, 18690, 18720] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 18487≤q) (hi : q<18743) : sumDiv q (wList anchor) 0 ≤ 571960091462 ∨ Ankeny.Checker.checkGen q 193=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=571960091462) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q18540.fallback
    · exact Q18564.fallback
    · exact Q18600.fallback
    · exact Q18612.fallback
    · exact Q18630.fallback
    · exact Q18648.fallback
    · exact Q18690.fallback
    · exact Q18720.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 18743 18955 571960091462 weights = [18768, 18774, 18810, 18840, 18870, 18876, 18900, 18942] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 18743≤q) (hi : q<18955) : sumDiv q (wList anchor) 0 ≤ 571960091462 ∨ Ankeny.Checker.checkGen q 193=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=571960091462) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q18768.fallback
    · exact Q18774.fallback
    · exact Q18810.fallback
    · exact Q18840.fallback
    · exact Q18870.fallback
    · exact Q18876.fallback
    · exact Q18900.fallback
    · exact Q18942.fallback
theorem family (q : Nat) (lo : 18487≤q) (hi : q<18955) : sumDiv q (wList anchor) 0 ≤ 571960091462 ∨ Ankeny.Checker.checkGen q 193=true := by
  by_cases bound0 : q < 18743
  · exact familyPart0 q (by omega) bound0
  · exact familyPart1 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨18487,18505,14514,14515⟩, ⟨18505,18523,14515,14517⟩, ⟨18523,18541,14517,14518⟩, ⟨18541,18559,14518,14520⟩, ⟨18559,18577,14520,14521⟩, ⟨18577,18595,14521,14523⟩, ⟨18595,18613,14523,14524⟩, ⟨18613,18631,14524,14525⟩, ⟨18631,18649,14525,14527⟩, ⟨18649,18667,14527,14528⟩, ⟨18667,18685,14528,14530⟩, ⟨18685,18703,14530,14531⟩, ⟨18703,18721,14531,14532⟩, ⟨18721,18739,14532,14534⟩, ⟨18739,18757,14534,14535⟩, ⟨18757,18775,14535,14537⟩, ⟨18775,18793,14537,14538⟩, ⟨18793,18811,14538,14540⟩, ⟨18811,18829,14540,14541⟩, ⟨18829,18847,14541,14542⟩, ⟨18847,18865,14542,14544⟩, ⟨18865,18883,14544,14545⟩, ⟨18883,18901,14545,14547⟩, ⟨18901,18919,14547,14548⟩, ⟨18919,18937,14548,14549⟩, ⟨18937,18955,14549,14551⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 18487 18955) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After16389.N193
