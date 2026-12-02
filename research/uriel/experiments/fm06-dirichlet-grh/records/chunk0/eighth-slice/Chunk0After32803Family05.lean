import FamilyRows
import Chunk0After32803Lift05
namespace FM06.Chunk0After32803Sum_231
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_29 : terms 231 entries 0 29 = (7445456613725024895941/2855588736000000000000 : Rat) := by
  decide +kernel
theorem s_29_29 : terms 231 entries 29 29 = (1025777685501801491594299/1715451008330752000000000 : Rat) := by
  decide +kernel
theorem s_0_58 : terms 231 entries 0 58 = (3111507913139948680050251333881/970740890809916226000000000000 : Rat) := by
  rw [terms_split 231 entries 0 29 29, s_0_29, s_29_29]
  decide +kernel
theorem s_58_29 : terms 231 entries 58 29 = (285785392104382806752493077/908649222113334240000000000 : Rat) := by
  decide +kernel
theorem s_87_29 : terms 231 entries 87 29 = (4118978873478883275630859081/23331343569314654720000000000 : Rat) := by
  decide +kernel
theorem s_58_58 : terms 231 entries 58 58 = (845005204510268178539303649744083648371559/1720779803986745468842028535191040000000000 : Rat) := by
  rw [terms_split 231 entries 58 29 29, s_58_29, s_87_29]
  decide +kernel
theorem s_0_116 : terms 231 entries 0 116 = (30374365809924643386487500427431275422562930848383158304683/8217391380410302682256703531109222899605643968000000000000 : Rat) := by
  rw [terms_split 231 entries 0 58 58, s_0_58, s_58_58]
  decide +kernel
theorem s_116_29 : terms 231 entries 116 29 = (1245719176084862706638171/15612810308480000000000000 : Rat) := by
  decide +kernel
theorem s_145_29 : terms 231 entries 145 29 = (403506714341350372248078449/6406404174097607680000000000 : Rat) := by
  decide +kernel
theorem s_116_58 : terms 231 entries 116 58 = (9055685825026016465916165060913502193/63427083204165248191463840000000000000 : Rat) := by
  rw [terms_split 231 entries 116 29 29, s_116_29, s_145_29]
  decide +kernel
theorem s_174_29 : terms 231 entries 174 29 = (546694634005795262883425149/18458749274739952640000000000 : Rat) := by
  decide +kernel
theorem s_203_29 : terms 231 entries 203 29 = (3524383794644578350789/964293732469760000000000 : Rat) := by
  decide +kernel
theorem s_174_58 : terms 231 entries 174 58 = (150220658979286360531205495447829503/4514929036846201379877915136000000000 : Rat) := by
  rw [terms_split 231 entries 174 29 29, s_174_29, s_203_29]
  decide +kernel
theorem s_116_116 : terms 231 entries 116 116 = (365360020843215448402922334462504822141717912560457372004547/2075376708030972290488625829812298868485607687360000000000000 : Rat) := by
  rw [terms_split 231 entries 116 58 58, s_116_58, s_174_58]
  decide +kernel
theorem s_0_232 : terms 231 entries 0 232 = (39687835101654742160171584205361984916450561439640471997676884338203218879890987930591499883143827432109/10248907855575733835864354135296564491887376666016901815299967265776013979243797143812508320000000000000 : Rat) := by
  rw [terms_split 231 entries 0 116 116, s_0_116, s_116_116]
  decide +kernel
theorem cesaro : cesLo 231 = (39687835101654742160171584205361984916450561439640471997676884338203218879890987930591499883143827432109/10248907855575733835864354135296564491887376666016901815299967265776013979243797143812508320000000000000 : Rat) := by
  rw [ces_terms_cap 231 700 (by decide), primes_eq, entries_eq]
  exact s_0_232
end FM06.Chunk0After32803Sum_231
namespace FM06.Lower.C0.Chunk0After32803.N231
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨231, (15936975/1048576 : Rat), (996061/65536 : Rat), (1393225832403/256000000000 : Rat), (870874450127/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (39687835101654742160171584205361984916450561439640471997676884338203218879890987930591499883143827432109/10248907855575733835864354135296564491887376666016901815299967265776013979243797143812508320000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1723445482511/160000000000 : Rat)
theorem core_eq : coreData 231 = base := by
  unfold coreData; simp only [show 231<NP by decide,ite_true,FM06.Chunk0After32803Sum_231.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((661720027824+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,297604483160), (3,192879161549), (5,121142949563), (7,103314409260), (11,83343506244), (13,76985781432), (17,67796196375), (19,64327074093), (23,58795953930), (29,52749439509), (31,51133659559), (37,47097347779), (41,44910235657), (43,43933214717), (47,42167744354), (53,39898226985), (59,37982534952), (61,37404344385), (67,35832969978), (71,34894045062), (73,34453828099), (79,33231699386), (83,32490531560), (89,31472221653), (97,30260774670), (101,29707057927), (103,29445695704), (107,28935964263), (109,28693687416), (113,28226474061), (127,26759092060), (131,26381900130), (137,25847669726), (139,25678253674), (149,24873082777), (151,24720525147), (157,24284649714), (163,23868140667), (167,23606563097), (173,23223598110), (179,22863198262), (181,22747889411), (191,22188739519), (193,22083592923), (197,21876312240), (199,21774124004), (211,21190045187), (223,20651865083), (227,20482710738), (229,20399123883)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 46538 46794 661720027824 weights = [46620, 46662, 46740] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 46538≤q) (hi : q<46794) : sumDiv q (wList anchor) 0 ≤ 661720027824 ∨ Ankeny.Checker.checkGen q 231=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=661720027824) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q46620.fallback
    · exact Q46662.fallback
    · exact Q46740.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 46794 47050 661720027824 weights = [46800, 46830, 46860, 46920, 46956, 46980, 47040] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 46794≤q) (hi : q<47050) : sumDiv q (wList anchor) 0 ≤ 661720027824 ∨ Ankeny.Checker.checkGen q 231=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=661720027824) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q46800.fallback
    · exact Q46830.fallback
    · exact Q46860.fallback
    · exact Q46920.fallback
    · exact Q46956.fallback
    · exact Q46980.fallback
    · exact Q47040.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 47050 47306 661720027824 weights = [47058, 47082, 47124, 47190, 47250] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 47050≤q) (hi : q<47306) : sumDiv q (wList anchor) 0 ≤ 661720027824 ∨ Ankeny.Checker.checkGen q 231=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=661720027824) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q47058.fallback
    · exact Q47082.fallback
    · exact Q47124.fallback
    · exact Q47190.fallback
    · exact Q47250.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 47306 47562 661720027824 weights = [47310, 47430, 47460, 47502, 47520] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 47306≤q) (hi : q<47562) : sumDiv q (wList anchor) 0 ≤ 661720027824 ∨ Ankeny.Checker.checkGen q 231=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=661720027824) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q47310.fallback
    · exact Q47430.fallback
    · exact Q47460.fallback
    · exact Q47502.fallback
    · exact Q47520.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 47562 47629 661720027824 weights = [47580, 47586, 47610] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 47562≤q) (hi : q<47629) : sumDiv q (wList anchor) 0 ≤ 661720027824 ∨ Ankeny.Checker.checkGen q 231=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=661720027824) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q47580.fallback
    · exact Q47586.fallback
    · exact Q47610.fallback
theorem family (q : Nat) (lo : 46538≤q) (hi : q<47629) : sumDiv q (wList anchor) 0 ≤ 661720027824 ∨ Ankeny.Checker.checkGen q 231=true := by
  by_cases bound0 : q < 46794
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 47050
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 47306
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 47562
        · exact familyPart3 q (by omega) bound3
        · exact familyPart4 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨46538,46583,15878,15879⟩, ⟨46583,46628,15879,15881⟩, ⟨46628,46673,15881,15882⟩, ⟨46673,46718,15882,15883⟩, ⟨46718,46763,15883,15885⟩, ⟨46763,46808,15885,15886⟩, ⟨46808,46853,15886,15888⟩, ⟨46853,46898,15888,15889⟩, ⟨46898,46943,15889,15891⟩, ⟨46943,46988,15891,15892⟩, ⟨46988,47033,15892,15893⟩, ⟨47033,47078,15893,15895⟩, ⟨47078,47123,15895,15896⟩, ⟨47123,47169,15896,15898⟩, ⟨47169,47215,15898,15899⟩, ⟨47215,47261,15899,15901⟩, ⟨47261,47307,15901,15902⟩, ⟨47307,47353,15902,15903⟩, ⟨47353,47399,15903,15905⟩, ⟨47399,47445,15905,15906⟩, ⟨47445,47491,15906,15908⟩, ⟨47491,47537,15908,15909⟩, ⟨47537,47583,15909,15911⟩, ⟨47583,47629,15911,15912⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 46538 47629) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After32803.N231
namespace FM06.Chunk0After32803Sum_232
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_29 : terms 232 entries 0 29 = (157059663143681760188017/60226962432000000000000 : Rat) := by
  decide +kernel
theorem s_29_29 : terms 232 entries 29 29 = (7466799697426661479750353/12476007333314560000000000 : Rat) := by
  decide +kernel
theorem s_0_58 : terms 232 entries 0 58 = (289743228286237765112500736520929/90367152017214019584000000000000 : Rat) := by
  rw [terms_split 232 entries 0 29 29, s_0_29, s_29_29]
  decide +kernel
theorem s_58_29 : terms 232 entries 58 29 = (110422798423035233427164789/350431783115293163520000000 : Rat) := by
  decide +kernel
theorem s_87_29 : terms 232 entries 87 29 = (49811730360380501152333797741/281188140679532462080000000000 : Rat) := by
  decide +kernel
theorem s_58_58 : terms 232 entries 58 58 = (10208697060936323510514537111914659507726087/20738748806489607728381850398146560000000000 : Rat) := by
  rw [terms_split 232 entries 58 29 29, s_58_29, s_87_29]
  decide +kernel
theorem s_0_116 : terms 232 entries 0 116 = (243138908614690605125134479595050170805822081355195236832189/65739131043282421458053628248873783196845151744000000000000 : Rat) := by
  rw [terms_split 232 entries 0 58 58, s_0_58, s_58_58]
  decide +kernel
theorem s_116_29 : terms 232 entries 116 29 = (41521052229587436909037221/517453141652480000000000000 : Rat) := by
  decide +kernel
theorem s_145_29 : terms 232 entries 145 29 = (306912067978725534566960691/4825603144125470720000000000 : Rat) := by
  decide +kernel
theorem s_116_58 : terms 232 entries 116 58 = (1209512169898794641847024238477523037747/8408619030495050045954063360000000000000 : Rat) := by
  rw [terms_split 232 entries 116 29 29, s_116_29, s_145_29]
  decide +kernel
theorem s_174_29 : terms 232 entries 174 29 = (1679847078434633967846122991/55615971840774922240000000000 : Rat) := by
  decide +kernel
theorem s_203_30 : terms 232 entries 203 30 = (23581691128284499903593/5810808985272320000000000 : Rat) := by
  decide +kernel
theorem s_174_59 : terms 232 entries 174 59 = (9321785061119299992427095779301439941/272068451051511355878357483520000000000 : Rat) := by
  rw [terms_split 232 entries 174 29 30, s_174_29, s_203_30]
  decide +kernel
theorem s_116_117 : terms 232 entries 116 117 = (343020475699950924313681302595576637647455211324946631104550741/1925949585052742285573444770065813349954643933870080000000000000 : Rat) := by
  rw [terms_split 232 entries 116 58 59, s_116_58, s_174_59]
  decide +kernel
theorem s_0_233 : terms 232 entries 0 233 = (2542808915778391002680178765124007964129084977556977253482126289676345149353570749099281969234067906391851/655930102756846965495318664658980127480792106625081716179197905009664894671603017204000532480000000000000 : Rat) := by
  rw [terms_split 232 entries 0 116 117, s_0_116, s_116_117]
  decide +kernel
theorem cesaro : cesLo 232 = (2542808915778391002680178765124007964129084977556977253482126289676345149353570749099281969234067906391851/655930102756846965495318664658980127480792106625081716179197905009664894671603017204000532480000000000000 : Rat) := by
  rw [ces_terms_cap 232 700 (by decide), primes_eq, entries_eq]
  exact s_0_233
end FM06.Chunk0After32803Sum_232
namespace FM06.Lower.C0.Chunk0After32803.N232
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨232, (15971433/1048576 : Rat), (7985717/524288 : Rat), (27885311063469/5120000000000 : Rat), (871524275609/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (2542808915778391002680178765124007964129084977556977253482126289676345149353570749099281969234067906391851/655930102756846965495318664658980127480792106625081716179197905009664894671603017204000532480000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1727127826909/160000000000 : Rat)
theorem core_eq : coreData 232 = base := by
  unfold coreData; simp only [show 232<NP by decide,ite_true,FM06.Chunk0After32803Sum_232.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((664063842680+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,298074054096), (3,193196851132), (5,121339287946), (7,103485427476), (11,83486344341), (13,77119694984), (17,67917250287), (19,64443285907), (23,58904463223), (29,52849541480), (31,51231518439), (37,47189601568), (41,44999453215), (43,44021074629), (47,42253150493), (53,39980477353), (59,38062116191), (61,37483120201), (67,35909550620), (71,34969312512), (73,34528478929), (79,33304636101), (83,32562426417), (89,31542681887), (97,30329522902), (101,29775021761), (103,29513287993), (107,29002832736), (109,28760210899), (113,28292331620), (127,26822849938), (131,26445115881), (137,25910115556), (139,25740454710), (149,24934118002), (151,24781338899), (157,24344828933), (163,23927712136), (167,23665751576), (173,23282225095), (179,22921294953), (181,22805816038), (191,22245839698), (193,22140537131), (197,21932948636), (199,21830608474), (211,21245658387), (223,20706670823), (227,20537261682), (229,20453548763)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 47629 47885 664063842680 weights = [47670, 47730, 47838, 47850, 47880] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 47629≤q) (hi : q<47885) : sumDiv q (wList anchor) 0 ≤ 664063842680 ∨ Ankeny.Checker.checkGen q 232=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=664063842680) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q47670.fallback
    · exact Q47730.fallback
    · exact Q47838.fallback
    · exact Q47850.fallback
    · exact Q47880.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 47885 48141 664063842680 weights = [47940, 47970, 48048, 48090] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 47885≤q) (hi : q<48141) : sumDiv q (wList anchor) 0 ≤ 664063842680 ∨ Ankeny.Checker.checkGen q 232=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=664063842680) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q47940.fallback
    · exact Q47970.fallback
    · exact Q48048.fallback
    · exact Q48090.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 48141 48397 664063842680 weights = [48174, 48180, 48246, 48300, 48360] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 48141≤q) (hi : q<48397) : sumDiv q (wList anchor) 0 ≤ 664063842680 ∨ Ankeny.Checker.checkGen q 232=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=664063842680) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q48174.fallback
    · exact Q48180.fallback
    · exact Q48246.fallback
    · exact Q48300.fallback
    · exact Q48360.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 48397 48653 664063842680 weights = [48450, 48510, 48594] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 48397≤q) (hi : q<48653) : sumDiv q (wList anchor) 0 ≤ 664063842680 ∨ Ankeny.Checker.checkGen q 232=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=664063842680) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q48450.fallback
    · exact Q48510.fallback
    · exact Q48594.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 48653 48746 664063842680 weights = [48678, 48720] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 48653≤q) (hi : q<48746) : sumDiv q (wList anchor) 0 ≤ 664063842680 ∨ Ankeny.Checker.checkGen q 232=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=664063842680) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q48678.fallback
    · exact Q48720.fallback
theorem family (q : Nat) (lo : 47629≤q) (hi : q<48746) : sumDiv q (wList anchor) 0 ≤ 664063842680 ∨ Ankeny.Checker.checkGen q 232=true := by
  by_cases bound0 : q < 47885
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 48141
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 48397
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 48653
        · exact familyPart3 q (by omega) bound3
        · exact familyPart4 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨47629,47675,15912,15913⟩, ⟨47675,47721,15913,15915⟩, ⟨47721,47767,15915,15916⟩, ⟨47767,47813,15916,15918⟩, ⟨47813,47859,15918,15919⟩, ⟨47859,47905,15919,15921⟩, ⟨47905,47951,15921,15922⟩, ⟨47951,47997,15922,15923⟩, ⟨47997,48043,15923,15925⟩, ⟨48043,48089,15925,15926⟩, ⟨48089,48135,15926,15928⟩, ⟨48135,48182,15928,15929⟩, ⟨48182,48229,15929,15930⟩, ⟨48229,48276,15930,15932⟩, ⟨48276,48323,15932,15933⟩, ⟨48323,48370,15933,15935⟩, ⟨48370,48417,15935,15936⟩, ⟨48417,48464,15936,15938⟩, ⟨48464,48511,15938,15939⟩, ⟨48511,48558,15939,15941⟩, ⟨48558,48605,15941,15942⟩, ⟨48605,48652,15942,15943⟩, ⟨48652,48699,15943,15945⟩, ⟨48699,48746,15945,15946⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 47629 48746) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After32803.N232
namespace FM06.Chunk0After32803Sum_233
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_29 : terms 233 entries 0 29 = (157764737399137997561273/60486561408000000000000 : Rat) := by
  decide +kernel
theorem s_29_29 : terms 233 entries 29 29 = (54415267123842013147679421/90840928395696640000000000 : Rat) := by
  decide +kernel
theorem s_0_58 : terms 233 entries 0 58 = (4220686985040804162274983566370877/1315971651250679160192000000000000 : Rat) := by
  rw [terms_split 233 entries 0 29 29, s_0_29, s_29_29]
  decide +kernel
theorem s_58_29 : terms 233 entries 58 29 = (6944000392374216816335764777/21996391558691623680000000000 : Rat) := by
  decide +kernel
theorem s_87_30 : terms 233 entries 87 30 = (5019571423901440299709728651/28240015852728906752000000000 : Rat) := by
  decide +kernel
theorem s_58_59 : terms 233 entries 58 59 = (5138665833874714439278715213450157617496733/10414069982569134915329679187000320000000000 : Rat) := by
  rw [terms_split 233 entries 58 29 30, s_58_29, s_87_30]
  decide +kernel
theorem s_0_117 : terms 233 entries 0 117 = (7085578197559462474979187217776285284125643692624814167885189/1914652191635600524965811922748448935608115044544000000000000 : Rat) := by
  rw [terms_split 233 entries 0 58 59, s_0_58, s_58_59]
  decide +kernel
theorem s_117_29 : terms 233 entries 117 29 = (41933371648374404499014799/519683543125120000000000000 : Rat) := by
  decide +kernel
theorem s_146_29 : terms 233 entries 146 29 = (1244776400805753159791450181/19385612630710942720000000000 : Rat) := by
  decide +kernel
theorem s_117_58 : terms 233 entries 117 58 = (611836905447077555096557344457231893009/4222431539020143665317449920000000000000 : Rat) := by
  rw [terms_split 233 entries 117 29 29, s_117_29, s_146_29]
  decide +kernel
theorem s_175_29 : terms 233 entries 175 29 = (343922050970376429408394107/11171139171465997312000000000 : Rat) := by
  decide +kernel
theorem s_204_30 : terms 233 entries 204 30 = (6504269872175382425613/1458963893931520000000000 : Rat) := by
  decide +kernel
theorem s_175_59 : terms 233 entries 175 59 = (4815165291740709176490930915866554851/136620579946125314482020029440000000000 : Rat) := by
  rw [terms_split 233 entries 175 29 30, s_175_29, s_204_30]
  decide +kernel
theorem s_117_117 : terms 233 entries 117 117 = (174224146070385387151531184073899409817981535722015325238450027/967125545942433087367699636692531272714293182309760000000000000 : Rat) := by
  rw [terms_split 233 entries 117 58 59, s_117_58, s_175_59]
  decide +kernel
theorem s_0_234 : terms 233 entries 0 234 = (37069898923644357321726640382841756896943145578924544225128221272114235086234278876012631215763072738094963/9551982121396583935025578054096398106439035052727752491859569491703245028655218938033257754240000000000000 : Rat) := by
  rw [terms_split 233 entries 0 117 117, s_0_117, s_117_117]
  decide +kernel
theorem cesaro : cesLo 233 = (37069898923644357321726640382841756896943145578924544225128221272114235086234278876012631215763072738094963/9551982121396583935025578054096398106439035052727752491859569491703245028655218938033257754240000000000000 : Rat) := by
  rw [ces_terms_cap 233 700 (by decide), primes_eq, entries_eq]
  exact s_0_234
end FM06.Chunk0After32803Sum_233
namespace FM06.Lower.C0.Chunk0After32803.N233
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨233, (16005817/1048576 : Rat), (8002909/524288 : Rat), (13953052739439/2560000000000 : Rat), (872174101091/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (37069898923644357321726640382841756896943145578924544225128221272114235086234278876012631215763072738094963/9551982121396583935025578054096398106439035052727752491859569491703245028655218938033257754240000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (43213394553/4000000000 : Rat)
theorem core_eq : coreData 233 = base := by
  unfold coreData; simp only [show 233<NP by decide,ite_true,FM06.Chunk0After32803Sum_233.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((667884927908+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,298543240027), (3,193514410398), (5,121535491304), (7,103656350606), (11,83629130592), (13,77253570011), (17,68038284447), (19,64559484881), (23,59012970436), (29,52949652768), (31,51329389596), (37,47281874885), (41,45088694116), (43,44108959569), (47,42338584657), (53,40062759503), (59,38141732309), (61,37561931807), (67,35986169514), (71,35044619651), (73,34603170117), (79,33377615000), (83,32634364547), (89,31613186869), (97,30398317598), (101,29843032826), (103,29580927881), (107,29069749500), (109,28826783005), (113,28358238431), (127,26886658992), (131,26508383290), (137,25972613723), (139,25802708297), (149,24995206774), (151,24842206383), (157,24405062417), (163,23987338362), (167,23724995127), (173,23340907597), (179,22979447580), (181,22863798735), (191,22302996579), (193,22197538162), (197,21989642087), (199,21887150112), (211,21301329393), (223,20761534948), (227,20591871192), (229,20508032295), (233,20345682798)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 48746 49002 667884927908 weights = [48750, 48840, 48906, 48930, 48960, 48972, 48990] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 48746≤q) (hi : q<49002) : sumDiv q (wList anchor) 0 ≤ 667884927908 ∨ Ankeny.Checker.checkGen q 233=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=667884927908) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q48750.fallback
    · exact Q48840.fallback
    · exact Q48906.fallback
    · exact Q48930.fallback
    · exact Q48960.fallback
    · exact Q48972.fallback
    · exact Q48990.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 49002 49169 667884927908 weights = [49020, 49062, 49140] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 49002≤q) (hi : q<49169) : sumDiv q (wList anchor) 0 ≤ 667884927908 ∨ Ankeny.Checker.checkGen q 233=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=667884927908) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q49020.fallback
    · exact Q49062.fallback
    · exact Q49140.fallback
theorem family (q : Nat) (lo : 48746≤q) (hi : q<49169) : sumDiv q (wList anchor) 0 ≤ 667884927908 ∨ Ankeny.Checker.checkGen q 233=true := by
  by_cases bound0 : q < 49002
  · exact familyPart0 q (by omega) bound0
  · exact familyPart1 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨48746,48793,15946,15948⟩, ⟨48793,48840,15948,15949⟩, ⟨48840,48887,15949,15951⟩, ⟨48887,48934,15951,15952⟩, ⟨48934,48981,15952,15953⟩, ⟨48981,49028,15953,15955⟩, ⟨49028,49075,15955,15956⟩, ⟨49075,49122,15956,15958⟩, ⟨49122,49169,15958,15959⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 48746 49169) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After32803.N233
