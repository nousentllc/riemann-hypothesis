import FamilyRows
import Chunk0After65595Lift04
namespace FM06.Chunk0After65595Sum_258
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_32 : terms 258 entries 0 32 = (113166840671443590373773143/40141270460928000000000000 : Rat) := by
  decide +kernel
theorem s_32_32 : terms 258 entries 32 32 = (643111203416228630948803/1248641557080064000000000 : Rat) := by
  decide +kernel
theorem s_0_64 : terms 258 entries 0 64 = (271101732666188480907357079049277949/81307845027488314120704000000000000 : Rat) := by
  rw [terms_split 258 entries 0 32 32, s_0_32, s_32_32]
  decide +kernel
theorem s_64_32 : terms 258 entries 64 32 = (412911346577162559616510271/1606172253286625280000000000 : Rat) := by
  decide +kernel
theorem s_96_16 : terms 258 entries 96 16 = (1395835131300170503104367/10364277111173120000000000 : Rat) := by
  decide +kernel
theorem s_112_17 : terms 258 entries 112 17 = (545311951441149732313/8688669440000000000000 : Rat) := by
  decide +kernel
theorem s_96_33 : terms 258 entries 96 33 = (40379074821440849737193935121833/204514393630862487040000000000000 : Rat) := by
  rw [terms_split 258 entries 96 16 17, s_96_16, s_112_17]
  decide +kernel
theorem s_64_65 : terms 258 entries 64 65 = (42384533765248624161536140962767395978240429/93251880577656660633373534619520000000000000 : Rat) := by
  rw [terms_split 258 entries 64 32 33, s_64_32, s_96_33]
  decide +kernel
theorem s_0_129 : terms 258 entries 0 129 = (1739761476618846339669048187272960954498342411720101935744590583/459187830337327713884504593318383375629963384931840000000000000 : Rat) := by
  rw [terms_split 258 entries 0 64 65, s_0_64, s_64_65]
  decide +kernel
theorem s_129_32 : terms 258 entries 129 32 = (831110619422025531021793/9023385001081856000000000 : Rat) := by
  decide +kernel
theorem s_161_16 : terms 258 entries 161 16 = (151369965589177135551/4051251343360000000000 : Rat) := by
  decide +kernel
theorem s_177_17 : terms 258 entries 177 17 = (33082468200372562089083/1051769784135680000000000 : Rat) := by
  decide +kernel
theorem s_161_33 : terms 258 entries 161 33 = (3871810852292122237516954589/56261721798590597120000000000 : Rat) := by
  rw [terms_split 258 entries 161 16 17, s_161_16, s_177_17]
  decide +kernel
theorem s_129_65 : terms 258 entries 129 65 = (79781791431030274156081711195104163112181/495772633410588375480260965857280000000000 : Rat) := by
  rw [terms_split 258 entries 129 32 33, s_129_32, s_161_33]
  decide +kernel
theorem s_194_32 : terms 258 entries 194 32 = (33027901759838714855527/1624445063925760000000000 : Rat) := by
  decide +kernel
theorem s_226_16 : terms 258 entries 226 16 = (6753092525959667680433813/614370864691671040000000000 : Rat) := by
  decide +kernel
theorem s_242_17 : terms 258 entries 242 17 = (17205870000585047/17834895360000000000 : Rat) := by
  decide +kernel
theorem s_226_33 : terms 258 entries 226 33 = (12794090213566472118085062727319/1070042976953971841986560000000000 : Rat) := by
  rw [terms_split 258 entries 226 16 17, s_226_16, s_242_17]
  decide +kernel
theorem s_194_65 : terms 258 entries 194 65 = (7966446421989983451448624998838446497663/246727668528187642410774050234880000000000 : Rat) := by
  rw [terms_split 258 entries 194 32 33, s_194_32, s_226_33]
  decide +kernel
theorem s_129_130 : terms 258 entries 129 130 = (9232000590755692263008281899779981833459104144390648182366009989511957/47781572641200912032450309623673339194635047409636845017405440000000000 : Rat) := by
  rw [terms_split 258 entries 129 65 65, s_129_65, s_194_65]
  decide +kernel
theorem s_0_259 : terms 258 entries 0 259 = (1695887095600410317496723553836733658563986707407075774237057572882977060195687497563073213111365179553959182795695433/425889110002718769703316798456241771796874006207919114941176775624948992531540316647787262080652057699840000000000000 : Rat) := by
  rw [terms_split 258 entries 0 129 130, s_0_129, s_129_130]
  decide +kernel
theorem cesaro : cesLo 258 = (1695887095600410317496723553836733658563986707407075774237057572882977060195687497563073213111365179553959182795695433/425889110002718769703316798456241771796874006207919114941176775624948992531540316647787262080652057699840000000000000 : Rat) := by
  rw [ces_terms_cap 258 700 (by decide), primes_eq, entries_eq]
  exact s_0_259
end FM06.Chunk0After65595Sum_258
namespace FM06.Lower.C0.Chunk0After65595.N258
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨258, (131583/8192 : Rat), (16842625/1048576 : Rat), (56858863200009/10240000000000 : Rat), (222132010597/40000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1695887095600410317496723553836733658563986707407075774237057572882977060195687497563073213111365179553959182795695433/425889110002718769703316798456241771796874006207919114941176775624948992531540316647787262080652057699840000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1820919304811/160000000000 : Rat)
theorem core_eq : coreData 258 = base := by
  unfold coreData; simp only [show 258<NP by decide,ite_true,FM06.Chunk0After65595Sum_258.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((723834898159+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,310188030565), (3,201444152057), (5,126414822511), (7,107915328155), (11,87197173517), (13,80602638646), (17,71071648229), (19,67473908633), (23,61738093054), (29,55468005403), (31,53792541076), (37,49607027773), (41,47339047068), (43,46325856803), (47,44494994960), (53,42141335878), (59,40154444125), (61,39554758338), (67,37924791164), (71,36950799645), (73,36494114143), (79,35226191700), (83,34457181509), (89,33400522051), (97,32143292532), (101,31568591258), (103,31297291182), (107,30768188655), (109,30516679785), (113,30031642169), (127,28508033403), (131,28116318056), (137,27561458724), (139,27385483678), (149,26549062902), (151,26390566704), (157,25937678270), (163,25504867998), (167,25233019082), (173,24834987988), (179,24460359420), (181,24340487591), (191,23759153375), (193,23649820518), (197,23434276322), (199,23328008631), (211,22720530471), (223,22160658654), (227,21984658877), (229,21897684509), (233,21729254496), (239,21479543590), (241,21399867023), (251,21009891864), (257,20785746764)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 85719 85975 723834898159 weights = [85722, 85800, 85890, 85932] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 85719≤q) (hi : q<85975) : sumDiv q (wList anchor) 0 ≤ 723834898159 ∨ Ankeny.Checker.checkGen q 258=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=723834898159) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q85722.fallback
    · exact Q85800.fallback
    · exact Q85890.fallback
    · exact Q85932.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 85975 86231 723834898159 weights = [86070, 86100, 86130, 86190] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 85975≤q) (hi : q<86231) : sumDiv q (wList anchor) 0 ≤ 723834898159 ∨ Ankeny.Checker.checkGen q 258=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=723834898159) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q86070.fallback
    · exact Q86100.fallback
    · exact Q86130.fallback
    · exact Q86190.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 86231 86487 723834898159 weights = [86268, 86310, 86394, 86460] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 86231≤q) (hi : q<86487) : sumDiv q (wList anchor) 0 ≤ 723834898159 ∨ Ankeny.Checker.checkGen q 258=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=723834898159) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q86268.fallback
    · exact Q86310.fallback
    · exact Q86394.fallback
    · exact Q86460.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 86487 86743 723834898159 weights = [86520, 86526, 86580, 86730] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 86487≤q) (hi : q<86743) : sumDiv q (wList anchor) 0 ≤ 723834898159 ∨ Ankeny.Checker.checkGen q 258=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=723834898159) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q86520.fallback
    · exact Q86526.fallback
    · exact Q86580.fallback
    · exact Q86730.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 86743 86999 723834898159 weights = [86790, 86814, 86856, 86940, 86970] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 86743≤q) (hi : q<86999) : sumDiv q (wList anchor) 0 ≤ 723834898159 ∨ Ankeny.Checker.checkGen q 258=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=723834898159) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q86790.fallback
    · exact Q86814.fallback
    · exact Q86856.fallback
    · exact Q86940.fallback
    · exact Q86970.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 86999 87255 723834898159 weights = [87108, 87120, 87150, 87210] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 86999≤q) (hi : q<87255) : sumDiv q (wList anchor) 0 ≤ 723834898159 ∨ Ankeny.Checker.checkGen q 258=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=723834898159) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q87108.fallback
    · exact Q87120.fallback
    · exact Q87150.fallback
    · exact Q87210.fallback
theorem candidates_eq6 : FM06.Chunk0.CRT.budgetMisses 87255 87511 723834898159 weights = [87360, 87420, 87450] := by decide +kernel
theorem familyPart6 (q : Nat) (lo : 87255≤q) (hi : q<87511) : sumDiv q (wList anchor) 0 ≤ 723834898159 ∨ Ankeny.Checker.checkGen q 258=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=723834898159) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq6] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q87360.fallback
    · exact Q87420.fallback
    · exact Q87450.fallback
theorem candidates_eq7 : FM06.Chunk0.CRT.budgetMisses 87511 87569 723834898159 weights = [87516] := by decide +kernel
theorem familyPart7 (q : Nat) (lo : 87511≤q) (hi : q<87569) : sumDiv q (wList anchor) 0 ≤ 723834898159 ∨ Ankeny.Checker.checkGen q 258=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=723834898159) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq7] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q87516.fallback
theorem family (q : Nat) (lo : 85719≤q) (hi : q<87569) : sumDiv q (wList anchor) 0 ≤ 723834898159 ∨ Ankeny.Checker.checkGen q 258=true := by
  by_cases bound0 : q < 85975
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 86231
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 86487
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 86743
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 86999
          · exact familyPart4 q (by omega) bound4
          · by_cases bound5 : q < 87255
            · exact familyPart5 q (by omega) bound5
            · by_cases bound6 : q < 87511
              · exact familyPart6 q (by omega) bound6
              · exact familyPart7 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨85719,85802,16780,16782⟩, ⟨85802,85885,16782,16783⟩, ⟨85885,85968,16783,16784⟩, ⟨85968,86051,16784,16786⟩, ⟨86051,86135,16786,16787⟩, ⟨86135,86219,16787,16789⟩, ⟨86219,86303,16789,16790⟩, ⟨86303,86387,16790,16792⟩, ⟨86387,86471,16792,16793⟩, ⟨86471,86555,16793,16794⟩, ⟨86555,86639,16794,16796⟩, ⟨86639,86723,16796,16797⟩, ⟨86723,86807,16797,16799⟩, ⟨86807,86891,16799,16800⟩, ⟨86891,86975,16800,16802⟩, ⟨86975,87059,16802,16803⟩, ⟨87059,87144,16803,16804⟩, ⟨87144,87229,16804,16806⟩, ⟨87229,87314,16806,16807⟩, ⟨87314,87399,16807,16809⟩, ⟨87399,87484,16809,16810⟩, ⟨87484,87569,16810,16812⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 85719 87569) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After65595.N258
namespace FM06.Chunk0After65595Sum_259
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_32 : terms 259 entries 0 32 = (24348152859978537496443053/8635040738688000000000000 : Rat) := by
  decide +kernel
theorem s_32_16 : terms 259 entries 32 16 = (74542316228801949/233787904000000000 : Rat) := by
  decide +kernel
theorem s_48_17 : terms 259 entries 48 17 = (2833018962863258523/13832972440000000000 : Rat) := by
  decide +kernel
theorem s_32_33 : terms 259 entries 32 33 = (817310507397122173473741/1560801946350080000000000 : Rat) := by
  rw [terms_split 259 entries 32 16 17, s_32_16, s_48_17]
  decide +kernel
theorem s_0_65 : terms 259 entries 0 65 = (67959932887028954719023962613034981/20326961256872078530176000000000000 : Rat) := by
  rw [terms_split 259 entries 0 32 33, s_0_32, s_32_33]
  decide +kernel
theorem s_65_32 : terms 259 entries 65 32 = (37690820175835416163139729/151162286919053760000000000 : Rat) := by
  decide +kernel
theorem s_97_16 : terms 259 entries 97 16 = (1053641769834307091093247/7803336545912320000000000 : Rat) := by
  decide +kernel
theorem s_113_17 : terms 259 entries 113 17 = (205983112158923769759/3270879920000000000000 : Rat) := by
  decide +kernel
theorem s_97_33 : terms 259 entries 97 33 = (30488002260948256543707241410363/153980313809283093440000000000000 : Rat) := by
  rw [terms_split 259 entries 97 16 17, s_97_16, s_113_17]
  decide +kernel
theorem s_65_65 : terms 259 entries 65 65 = (125630797101382915819867359209142764422334651/280839965925733431442369133330880000000000000 : Rat) := by
  rw [terms_split 259 entries 65 32 33, s_65_32, s_97_33]
  decide +kernel
theorem s_0_130 : terms 259 entries 0 130 = (435158413402069458336379249827862402778941688397981327968005177/114796957584331928471126148329595843907490846232960000000000000 : Rat) := by
  rw [terms_split 259 entries 0 65 65, s_0_65, s_65_65]
  decide +kernel
theorem s_130_32 : terms 259 entries 130 32 = (1081500363710074063453130799/11685283576401003520000000000 : Rat) := by
  decide +kernel
theorem s_162_16 : terms 259 entries 162 16 = (57392955061933816569/1525107700480000000000 : Rat) := by
  decide +kernel
theorem s_178_17 : terms 259 entries 178 17 = (50311384065772100736351/1583769616808960000000000 : Rat) := by
  decide +kernel
theorem s_162_33 : terms 259 entries 162 33 = (505633137386850215496973745511/7285892972917482327040000000000 : Rat) := by
  rw [terms_split 259 entries 162 16 17, s_162_16, s_178_17]
  decide +kernel
theorem s_130_65 : terms 259 entries 130 65 = (2599421320009653072277613602442633313991899/16050639006667798656173448769629440000000000 : Rat) := by
  rw [terms_split 259 entries 130 32 33, s_130_32, s_162_33]
  decide +kernel
theorem s_195_32 : terms 259 entries 195 32 = (25257416278988354682909/1223056021967360000000000 : Rat) := by
  decide +kernel
theorem s_227_16 : terms 259 entries 227 16 = (1506632976559423493928963/132161174381347840000000000 : Rat) := by
  decide +kernel
theorem s_243_17 : terms 259 entries 243 17 = (2672829410188105921/2309618949120000000000 : Rat) := by
  decide +kernel
theorem s_227_33 : terms 259 entries 227 33 = (2023327885241859504276113632103/161128564552952736671232000000000 : Rat) := by
  rw [terms_split 259 entries 227 16 17, s_227_16, s_243_17]
  decide +kernel
theorem s_195_65 : terms 259 entries 195 65 = (24675489351356306506769877476423555158273/743051931962797667260354407102720000000000 : Rat) := by
  rw [terms_split 259 entries 195 32 33, s_195_32, s_227_33]
  decide +kernel
theorem s_130_130 : terms 259 entries 130 130 = (87761010109116865799159882225645647701786981063682135762925315800589/449688492517116141584470573856518708263462110432265365534448000000000 : Rat) := by
  rw [terms_split 259 entries 130 65 65, s_130_65, s_195_65]
  decide +kernel
theorem s_0_260 : terms 259 entries 0 260 = (424381306891997200252030582317751077125000787789688695860583989785958162152647994290690763524983408967540386687865577/106472277500679692425829199614060442949218501551979778735294193906237248132885079161946815520163014424960000000000000 : Rat) := by
  rw [terms_split 259 entries 0 130 130, s_0_130, s_130_130]
  decide +kernel
theorem cesaro : cesLo 259 = (424381306891997200252030582317751077125000787789688695860583989785958162152647994290690763524983408967540386687865577/106472277500679692425829199614060442949218501551979778735294193906237248132885079161946815520163014424960000000000000 : Rat) := by
  rw [ces_terms_cap 259 700 (by decide), primes_eq, entries_eq]
  exact s_0_260
end FM06.Chunk0After65595Sum_259
namespace FM06.Lower.C0.Chunk0After65595.N259
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨259, (16875233/1048576 : Rat), (8437617/524288 : Rat), (56900452030827/10240000000000 : Rat), (88917786787/16000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (424381306891997200252030582317751077125000787789688695860583989785958162152647994290690763524983408967540386687865577/106472277500679692425829199614060442949218501551979778735294193906237248132885079161946815520163014424960000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (912246672481/80000000000 : Rat)
theorem core_eq : coreData 259 = base := by
  unfold coreData; simp only [show 259<NP by decide,ite_true,FM06.Chunk0After65595Sum_259.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((726062631919+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,310648132007), (3,201758799869), (5,126607884227), (7,108084078761), (11,87338836468), (13,80735713599), (17,71192337813), (19,67589930736), (23,61846684519), (29,55568477497), (31,53890844842), (37,49699909643), (41,47428989117), (43,46414483774), (47,44581243901), (53,42224523927), (59,40235041311), (61,39634573100), (67,38002472976), (71,37027204571), (73,36569919333), (79,35300328905), (83,34530304390), (89,33472247566), (97,32213349418), (101,31637883135), (103,31366220810), (107,30836411925), (109,30584566431), (113,30098878804), (127,28573218963), (131,28180973683), (137,27625361572), (139,27449147176), (149,26611585729), (151,26452872719), (157,25999363186), (163,25565957655), (167,25293733699), (173,24895152317), (179,24520004052), (181,24399965567), (191,23817820865), (193,23708335077), (197,23492488959), (199,23386072198), (211,22777738889), (223,22217074188), (227,22040824182), (229,21953725971), (233,21785055815), (239,21534987964), (241,21455197310), (251,21064662092), (257,20840193855)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 87569 87825 726062631919 weights = [87570, 87630, 87720, 87780, 87822] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 87569≤q) (hi : q<87825) : sumDiv q (wList anchor) 0 ≤ 726062631919 ∨ Ankeny.Checker.checkGen q 259=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=726062631919) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q87570.fallback
    · exact Q87630.fallback
    · exact Q87720.fallback
    · exact Q87780.fallback
    · exact Q87822.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 87825 88081 726062631919 weights = [87870, 87906, 87990] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 87825≤q) (hi : q<88081) : sumDiv q (wList anchor) 0 ≤ 726062631919 ∨ Ankeny.Checker.checkGen q 259=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=726062631919) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q87870.fallback
    · exact Q87906.fallback
    · exact Q87990.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 88081 88337 726062631919 weights = [88110, 88140, 88200, 88230, 88242] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 88081≤q) (hi : q<88337) : sumDiv q (wList anchor) 0 ≤ 726062631919 ∨ Ankeny.Checker.checkGen q 259=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=726062631919) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q88110.fallback
    · exact Q88140.fallback
    · exact Q88200.fallback
    · exact Q88230.fallback
    · exact Q88242.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 88337 88593 726062631919 weights = [88350, 88410, 88440, 88530, 88536, 88578] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 88337≤q) (hi : q<88593) : sumDiv q (wList anchor) 0 ≤ 726062631919 ∨ Ankeny.Checker.checkGen q 259=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=726062631919) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q88350.fallback
    · exact Q88410.fallback
    · exact Q88440.fallback
    · exact Q88530.fallback
    · exact Q88536.fallback
    · exact Q88578.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 88593 88849 726062631919 weights = [88620, 88740, 88770, 88830] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 88593≤q) (hi : q<88849) : sumDiv q (wList anchor) 0 ≤ 726062631919 ∨ Ankeny.Checker.checkGen q 259=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=726062631919) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q88620.fallback
    · exact Q88740.fallback
    · exact Q88770.fallback
    · exact Q88830.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 88849 89105 726062631919 weights = [88920, 88998, 89010, 89040, 89100] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 88849≤q) (hi : q<89105) : sumDiv q (wList anchor) 0 ≤ 726062631919 ∨ Ankeny.Checker.checkGen q 259=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=726062631919) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q88920.fallback
    · exact Q88998.fallback
    · exact Q89010.fallback
    · exact Q89040.fallback
    · exact Q89100.fallback
theorem candidates_eq6 : FM06.Chunk0.CRT.budgetMisses 89105 89361 726062631919 weights = [89166, 89250, 89310] := by decide +kernel
theorem familyPart6 (q : Nat) (lo : 89105≤q) (hi : q<89361) : sumDiv q (wList anchor) 0 ≤ 726062631919 ∨ Ankeny.Checker.checkGen q 259=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=726062631919) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq6] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q89166.fallback
    · exact Q89250.fallback
    · exact Q89310.fallback
theorem candidates_eq7 : FM06.Chunk0.CRT.budgetMisses 89361 89546 726062631919 weights = [89430, 89460, 89490, 89544] := by decide +kernel
theorem familyPart7 (q : Nat) (lo : 89361≤q) (hi : q<89546) : sumDiv q (wList anchor) 0 ≤ 726062631919 ∨ Ankeny.Checker.checkGen q 259=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=726062631919) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq7] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q89430.fallback
    · exact Q89460.fallback
    · exact Q89490.fallback
    · exact Q89544.fallback
theorem family (q : Nat) (lo : 87569≤q) (hi : q<89546) : sumDiv q (wList anchor) 0 ≤ 726062631919 ∨ Ankeny.Checker.checkGen q 259=true := by
  by_cases bound0 : q < 87825
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 88081
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 88337
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 88593
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 88849
          · exact familyPart4 q (by omega) bound4
          · by_cases bound5 : q < 89105
            · exact familyPart5 q (by omega) bound5
            · by_cases bound6 : q < 89361
              · exact familyPart6 q (by omega) bound6
              · exact familyPart7 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨87569,87654,16812,16813⟩, ⟨87654,87739,16813,16815⟩, ⟨87739,87824,16815,16816⟩, ⟨87824,87909,16816,16817⟩, ⟨87909,87994,16817,16819⟩, ⟨87994,88079,16819,16820⟩, ⟨88079,88165,16820,16822⟩, ⟨88165,88251,16822,16823⟩, ⟨88251,88337,16823,16825⟩, ⟨88337,88423,16825,16826⟩, ⟨88423,88509,16826,16827⟩, ⟨88509,88595,16827,16829⟩, ⟨88595,88681,16829,16830⟩, ⟨88681,88767,16830,16832⟩, ⟨88767,88853,16832,16833⟩, ⟨88853,88939,16833,16835⟩, ⟨88939,89025,16835,16836⟩, ⟨89025,89111,16836,16837⟩, ⟨89111,89198,16837,16839⟩, ⟨89198,89285,16839,16840⟩, ⟨89285,89372,16840,16842⟩, ⟨89372,89459,16842,16843⟩, ⟨89459,89546,16843,16845⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 87569 89546) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After65595.N259
namespace FM06.Chunk0After65595Sum_260
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_32 : terms 260 entries 0 32 = (5265350124077973519678247/1867035835392000000000000 : Rat) := by
  decide +kernel
theorem s_32_16 : terms 260 entries 32 16 = (55414595970855228249/173671014400000000000 : Rat) := by
  decide +kernel
theorem s_48_17 : terms 260 entries 48 17 = (5101839174226551623049/24884395827200000000000 : Rat) := by
  decide +kernel
theorem s_32_33 : terms 260 entries 32 33 = (425368150059477788920448733/811617012102041600000000000 : Rat) := by
  rw [terms_split 260 entries 32 16 17, s_32_16, s_48_17]
  decide +kernel
theorem s_0_65 : terms 260 entries 0 65 = (543829983127009529790721155594493343/162615690054976628241408000000000000 : Rat) := by
  rw [terms_split 260 entries 0 32 33, s_0_32, s_32_33]
  decide +kernel
theorem s_65_32 : terms 260 entries 65 32 = (1212719525482315804025956067/4855869602959564800000000000 : Rat) := by
  decide +kernel
theorem s_97_16 : terms 260 entries 97 16 = (2610233086014735519651/19282376020787200000000 : Rat) := by
  decide +kernel
theorem s_113_17 : terms 260 entries 113 17 = (331958788043866223841/5253614080000000000000 : Rat) := by
  decide +kernel
theorem s_97_33 : terms 260 entries 97 33 = (24553358724652700627615225183481/123659865916335457280000000000000 : Rat) := by
  rw [terms_split 260 entries 97 16 17, s_97_16, s_113_17]
  decide +kernel
theorem s_65_65 : terms 260 entries 65 65 = (1944404139388898744389326042182111651129831/4337296771053798168994117889280000000000000 : Rat) := by
  rw [terms_split 260 entries 65 32 33, s_65_32, s_97_33]
  decide +kernel
theorem s_0_130 : terms 260 entries 0 130 = (3482998243087888938756641333283899786903037201052546247135402741/918375660674655427769009186636766751259926769863680000000000000 : Rat) := by
  rw [terms_split 260 entries 0 65 65, s_0_65, s_65_65]
  decide +kernel
theorem s_130_32 : terms 260 entries 130 32 = (272717007091433797972037157/2932600125351603200000000000 : Rat) := by
  decide +kernel
theorem s_162_16 : terms 260 entries 162 16 = (35705952632569973727/942151475200000000000 : Rat) := by
  decide +kernel
theorem s_178_17 : terms 260 entries 178 17 = (1569202025568780256587/48919524843520000000000 : Rat) := by
  decide +kernel
theorem s_162_33 : terms 260 entries 162 33 = (39369436525232050950327719157/562617217985905971200000000000 : Rat) := by
  rw [terms_split 260 entries 162 16 17, s_162_16, s_178_17]
  decide +kernel
theorem s_130_65 : terms 260 entries 130 65 = (807963035805716862468182159644048420804911/4957726334105883754802609658572800000000000 : Rat) := by
  rw [terms_split 260 entries 130 32 33, s_130_32, s_162_33]
  decide +kernel
theorem s_195_16 : terms 260 entries 195 16 = (1329454011361176813/104374067200000000000 : Rat) := by
  decide +kernel
theorem s_211_17 : terms 260 entries 211 17 = (80076257568259547319/7109294233600000000000 : Rat) := by
  decide +kernel
theorem s_195_33 : terms 260 entries 195 33 = (26756857610216997870321231/1114822647359283200000000000 : Rat) := by
  rw [terms_split 260 entries 195 16 17, s_195_16, s_211_17]
  decide +kernel
theorem s_228_16 : terms 260 entries 228 16 = (1001604059340471572075399/110462131701043200000000000 : Rat) := by
  decide +kernel
theorem s_244_17 : terms 260 entries 244 17 = (180794681141665677/171743436800000000000 : Rat) := by
  decide +kernel
theorem s_228_33 : terms 260 entries 228 33 = (144223174085849244668298211783/14251161459278387404800000000000 : Rat) := by
  rw [terms_split 260 entries 228 16 17, s_228_16, s_244_17]
  decide +kernel
theorem s_195_66 : terms 260 entries 195 66 = (25451639436742662659193879956331770823557/745920858341032407288386663500800000000000 : Rat) := by
  rw [terms_split 260 entries 195 33 33, s_195_33, s_228_33]
  decide +kernel
theorem s_130_131 : terms 260 entries 130 131 = (2190080361351362870956729148082559156058950419044970949321090164910853/11111993637488584193593095261319381208054662188287638376140800000000000 : Rat) := by
  rw [terms_split 260 entries 130 65 66, s_130_65, s_195_66]
  decide +kernel
theorem s_0_261 : terms 260 entries 0 261 = (3398301517040864130831174535942330368411485090686226369768993638713055618844609767684910561854103131198632400430523491/851778220005437539406633596912483543593748012415838229882353551249897985063080633295574524161304115399680000000000000 : Rat) := by
  rw [terms_split 260 entries 0 130 131, s_0_130, s_130_131]
  decide +kernel
theorem cesaro : cesLo 260 = (3398301517040864130831174535942330368411485090686226369768993638713055618844609767684910561854103131198632400430523491/851778220005437539406633596912483543593748012415838229882353551249897985063080633295574524161304115399680000000000000 : Rat) := by
  rw [ces_terms_cap 260 700 (by decide), primes_eq, entries_eq]
  exact s_0_261
end FM06.Chunk0After65595Sum_260
namespace FM06.Lower.C0.Chunk0After65595.N260
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨260, (16907779/1048576 : Rat), (4226945/262144 : Rat), (28467554694921/5120000000000 : Rat), (177943877821/32000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (3398301517040864130831174535942330368411485090686226369768993638713055618844609767684910561854103131198632400430523491/851778220005437539406633596912483543593748012415838229882353551249897985063080633295574524161304115399680000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1828067385113/160000000000 : Rat)
theorem core_eq : coreData 260 = base := by
  unfold coreData; simp only [show 260<NP by decide,ite_true,FM06.Chunk0After65595Sum_260.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((728306823627+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,311075158827), (3,202043982701), (5,126785679116), (7,108238344317), (11,87466988602), (13,80855618412), (17,71300384504), (19,67693521975), (23,61943202462), (29,55657296126), (31,53977614245), (37,49781567114), (41,47507884299), (43,46492145106), (47,44656678078), (53,42297099885), (59,40305204578), (61,39704009814), (67,38069930580), (71,37093480444), (73,36635640711), (79,35364510803), (83,34593551785), (89,33534209751), (97,32273780519), (101,31697613892), (103,31425619566), (107,30895165474), (109,30643012350), (113,30156731478), (127,28629204890), (131,28236478479), (137,27680183502), (139,27503752001), (149,26665158525), (151,26506249734), (157,26052179085), (163,25618237022), (167,25345674770), (173,24946598501), (179,24570982813), (181,24450794403), (191,23867922565), (193,23758299486), (197,23542182675), (199,23435632433), (211,22826534257), (223,22265161586), (227,22088688257), (229,22001479641), (233,21832595207), (239,21582209618), (241,21502317277), (251,21111283857), (257,20886528518)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 89546 89802 728306823627 weights = [89628, 89670, 89700, 89760] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 89546≤q) (hi : q<89802) : sumDiv q (wList anchor) 0 ≤ 728306823627 ∨ Ankeny.Checker.checkGen q 260=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=728306823627) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q89628.fallback
    · exact Q89670.fallback
    · exact Q89700.fallback
    · exact Q89760.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 89802 90058 728306823627 weights = [89838, 89880] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 89802≤q) (hi : q<90058) : sumDiv q (wList anchor) 0 ≤ 728306823627 ∨ Ankeny.Checker.checkGen q 260=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=728306823627) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q89838.fallback
    · exact Q89880.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 90058 90314 728306823627 weights = [90060, 90090, 90270, 90300] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 90058≤q) (hi : q<90314) : sumDiv q (wList anchor) 0 ≤ 728306823627 ∨ Ankeny.Checker.checkGen q 260=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=728306823627) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q90060.fallback
    · exact Q90090.fallback
    · exact Q90270.fallback
    · exact Q90300.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 90314 90570 728306823627 weights = [90390, 90420, 90480, 90510] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 90314≤q) (hi : q<90570) : sumDiv q (wList anchor) 0 ≤ 728306823627 ∨ Ankeny.Checker.checkGen q 260=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=728306823627) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q90390.fallback
    · exact Q90420.fallback
    · exact Q90480.fallback
    · exact Q90510.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 90570 90826 728306823627 weights = [90630, 90636, 90720, 90780] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 90570≤q) (hi : q<90826) : sumDiv q (wList anchor) 0 ≤ 728306823627 ∨ Ankeny.Checker.checkGen q 260=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=728306823627) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q90630.fallback
    · exact Q90636.fallback
    · exact Q90720.fallback
    · exact Q90780.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 90826 91082 728306823627 weights = [90870, 90930, 91014, 91020, 91080] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 90826≤q) (hi : q<91082) : sumDiv q (wList anchor) 0 ≤ 728306823627 ∨ Ankeny.Checker.checkGen q 260=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=728306823627) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q90870.fallback
    · exact Q90930.fallback
    · exact Q91014.fallback
    · exact Q91020.fallback
    · exact Q91080.fallback
theorem candidates_eq6 : FM06.Chunk0.CRT.budgetMisses 91082 91338 728306823627 weights = [91140, 91290] := by decide +kernel
theorem familyPart6 (q : Nat) (lo : 91082≤q) (hi : q<91338) : sumDiv q (wList anchor) 0 ≤ 728306823627 ∨ Ankeny.Checker.checkGen q 260=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=728306823627) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq6] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q91140.fallback
    · exact Q91290.fallback
theorem candidates_eq7 : FM06.Chunk0.CRT.budgetMisses 91338 91567 728306823627 weights = [91350, 91560] := by decide +kernel
theorem familyPart7 (q : Nat) (lo : 91338≤q) (hi : q<91567) : sumDiv q (wList anchor) 0 ≤ 728306823627 ∨ Ankeny.Checker.checkGen q 260=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=728306823627) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq7] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q91350.fallback
    · exact Q91560.fallback
theorem family (q : Nat) (lo : 89546≤q) (hi : q<91567) : sumDiv q (wList anchor) 0 ≤ 728306823627 ∨ Ankeny.Checker.checkGen q 260=true := by
  by_cases bound0 : q < 89802
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 90058
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 90314
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 90570
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 90826
          · exact familyPart4 q (by omega) bound4
          · by_cases bound5 : q < 91082
            · exact familyPart5 q (by omega) bound5
            · by_cases bound6 : q < 91338
              · exact familyPart6 q (by omega) bound6
              · exact familyPart7 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨89546,89633,16845,16846⟩, ⟨89633,89720,16846,16848⟩, ⟨89720,89807,16848,16849⟩, ⟨89807,89894,16849,16850⟩, ⟨89894,89981,16850,16852⟩, ⟨89981,90068,16852,16853⟩, ⟨90068,90155,16853,16855⟩, ⟨90155,90243,16855,16856⟩, ⟨90243,90331,16856,16858⟩, ⟨90331,90419,16858,16859⟩, ⟨90419,90507,16859,16860⟩, ⟨90507,90595,16860,16862⟩, ⟨90595,90683,16862,16863⟩, ⟨90683,90771,16863,16865⟩, ⟨90771,90859,16865,16866⟩, ⟨90859,90947,16866,16868⟩, ⟨90947,91035,16868,16869⟩, ⟨91035,91123,16869,16870⟩, ⟨91123,91211,16870,16872⟩, ⟨91211,91300,16872,16873⟩, ⟨91300,91389,16873,16875⟩, ⟨91389,91478,16875,16876⟩, ⟨91478,91567,16876,16878⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 89546 91567) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After65595.N260
