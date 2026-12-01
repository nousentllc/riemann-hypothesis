import FamilyRows
import Chunk0MidLift10
namespace FM06.Chunk0MidSum_94
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_23 : terms 94 entries 0 23 = (160539835783377904111/70731315200000000000 : Rat) := by
  decide +kernel
theorem s_23_24 : terms 94 entries 23 24 = (49242041274436422997963729/97371225890304000000000000 : Rat) := by
  decide +kernel
theorem s_0_47 : terms 94 entries 0 47 = (7943365590479210212738775345207/2862032442593705472000000000000 : Rat) := by
  rw [terms_split 94 entries 0 23 24, s_0_23, s_23_24]
  decide +kernel
theorem s_47_24 : terms 94 entries 47 24 = (98553268953526229795391/602776634306560000000000 : Rat) := by
  decide +kernel
theorem s_71_24 : terms 94 entries 71 24 = (77679712208793793377601/1637671292616960000000000 : Rat) := by
  decide +kernel
theorem s_47_48 : terms 94 entries 47 48 = (3461126576427312733800599475109837/16408743182581860232335360000000000 : Rat) := by
  rw [terms_split 94 entries 47 24 24, s_47_24, s_71_24]
  decide +kernel
theorem s_0_95 : terms 94 entries 0 95 = (3469084982932154248535394559443773425032282287801/1161643240315942554027429910408202496000000000000 : Rat) := by
  rw [terms_split 94 entries 0 47 48, s_0_47, s_47_48]
  decide +kernel
theorem cesaro : cesLo 94 = (3469084982932154248535394559443773425032282287801/1161643240315942554027429910408202496000000000000 : Rat) := by
  rw [ces_terms_cap 94 700 (by decide), primes_eq, entries_eq]
  exact s_0_95
end FM06.Chunk0MidSum_94
namespace FM06.Lower.C0.Chunk0Mid.N94
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨94, (10166321/1048576 : Rat), (5083161/524288 : Rat), (46517107269933/10240000000000 : Rat), (90867263233/20000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (3469084982932154248535394559443773425032282287801/1161643240315942554027429910408202496000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1102862147201/160000000000 : Rat)
theorem core_eq : coreData 94 = base := by
  unfold coreData; simp only [show 94<NP by decide,ite_true,FM06.Chunk0MidSum_94.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((317527840639+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,213564195700), (3,134770271809), (5,85746310810), (7,72294954631), (11,57232942755), (13,52441356524), (17,45521484315), (19,42911822931), (23,38755064161), (29,34219418319), (31,33009258918), (37,29990943171), (41,28358718977), (43,27630475557), (47,26316095074), (53,24629811331), (59,23209833110), (61,22781980810), (67,21620912534), (71,20928558983), (73,20604322112), (79,19705584332), (83,19161589650), (89,18415589329)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 950 985 317527840639 weights = [950, 952, 954, 960, 966, 972, 978, 980, 984] := by decide +kernel
theorem family (q : Nat) (lo : 950≤q) (hi : q<985) :
    sumDiv q (wList anchor) 0 ≤ 317527840639 ∨ Ankeny.Checker.checkGen q 94=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=317527840639) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q950.fallback
    · exact Q952.fallback
    · exact Q954.fallback
    · exact Q960.fallback
    · exact Q966.fallback
    · exact Q972.fallback
    · exact Q978.fallback
    · exact Q980.fallback
    · exact Q984.fallback
def rowData : List FM06.LowerRows.Row := [⟨950,951,10129,10130⟩, ⟨951,952,10130,10132⟩, ⟨952,953,10132,10133⟩, ⟨953,954,10133,10135⟩, ⟨954,955,10135,10136⟩, ⟨955,956,10136,10138⟩, ⟨956,957,10138,10140⟩, ⟨957,958,10140,10141⟩, ⟨958,959,10141,10143⟩, ⟨959,960,10143,10144⟩, ⟨960,961,10144,10146⟩, ⟨961,962,10146,10147⟩, ⟨962,963,10147,10149⟩, ⟨963,964,10149,10150⟩, ⟨964,965,10150,10152⟩, ⟨965,966,10152,10153⟩, ⟨966,967,10153,10155⟩, ⟨967,968,10155,10156⟩, ⟨968,969,10156,10158⟩, ⟨969,970,10158,10159⟩, ⟨970,971,10159,10161⟩, ⟨971,972,10161,10163⟩, ⟨972,973,10163,10164⟩, ⟨973,974,10164,10166⟩, ⟨974,975,10166,10167⟩, ⟨975,976,10167,10169⟩, ⟨976,977,10169,10170⟩, ⟨977,978,10170,10172⟩, ⟨978,979,10172,10173⟩, ⟨979,980,10173,10175⟩, ⟨980,981,10175,10176⟩, ⟨981,982,10176,10178⟩, ⟨982,983,10178,10179⟩, ⟨983,984,10179,10181⟩, ⟨984,985,10181,10182⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 950 985) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Mid.N94
namespace FM06.Chunk0MidSum_95
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_24 : terms 95 entries 0 24 = (20553217960238812291/8653299200000000000 : Rat) := by
  decide +kernel
theorem s_24_24 : terms 95 entries 24 24 = (191044596111318051883939/427856913024000000000000 : Rat) := by
  decide +kernel
theorem s_0_48 : terms 95 entries 0 48 = (42956424506051002508109773929/15223576822306944000000000000 : Rat) := by
  rw [terms_split 95 entries 0 24 24, s_0_24, s_24_24]
  decide +kernel
theorem s_48_24 : terms 95 entries 48 24 = (189013950730293637618107/1351638430318400000000000 : Rat) := by
  decide +kernel
theorem s_72_24 : terms 95 entries 72 24 = (324808082151713309461/9324469451520000000000 : Rat) := by
  decide +kernel
theorem s_48_48 : terms 95 entries 48 48 = (362085180231908077529034789715963/2072913035033612662329600000000000 : Rat) := by
  rw [terms_split 95 entries 48 24 24, s_48_24, s_72_24]
  decide +kernel
theorem s_0_96 : terms 95 entries 0 96 = (37028964542022927448760176322559747562793324339/12357906811871729298164147983065984000000000000 : Rat) := by
  rw [terms_split 95 entries 0 48 48, s_0_48, s_48_48]
  decide +kernel
theorem cesaro : cesLo 95 = (37028964542022927448760176322559747562793324339/12357906811871729298164147983065984000000000000 : Rat) := by
  rw [ces_terms_cap 95 700 (by decide), primes_eq, entries_eq]
  exact s_0_96
end FM06.Chunk0MidSum_95
namespace FM06.Lower.C0.Chunk0Mid.N95
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨95, (5110127/524288 : Rat), (10220255/1048576 : Rat), (46628010818781/10240000000000 : Rat), (91083871727/20000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (37028964542022927448760176322559747562793324339/12357906811871729298164147983065984000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (554409440393/80000000000 : Rat)
theorem core_eq : coreData 95 = base := by
  unfold coreData; simp only [show 95<NP by decide,ite_true,FM06.Chunk0MidSum_95.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((320199637078+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,214391700202), (3,135351956685), (5,86096921404), (7,72603511171), (11,57493923728), (13,52687032414), (17,45744837406), (19,43126670698), (23,38956233612), (29,34405435514), (31,33191181385), (37,30162542178), (41,28524654536), (43,27793865057), (47,26474852782), (53,24782548187), (59,23357427543), (61,22928007891), (67,21762656223), (71,21067717127), (73,20742262043), (79,19840117480), (83,19294039448), (89,18545153732)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 985 1022 320199637078 weights = [990, 996, 1002, 1008, 1014, 1020] := by decide +kernel
theorem family (q : Nat) (lo : 985≤q) (hi : q<1022) :
    sumDiv q (wList anchor) 0 ≤ 320199637078 ∨ Ankeny.Checker.checkGen q 95=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=320199637078) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q990.fallback
    · exact Q996.fallback
    · exact Q1002.fallback
    · exact Q1008.fallback
    · exact Q1014.fallback
    · exact Q1020.fallback
def rowData : List FM06.LowerRows.Row := [⟨985,986,10182,10184⟩, ⟨986,987,10184,10185⟩, ⟨987,988,10185,10187⟩, ⟨988,989,10187,10188⟩, ⟨989,990,10188,10190⟩, ⟨990,991,10190,10191⟩, ⟨991,992,10191,10193⟩, ⟨992,993,10193,10194⟩, ⟨993,994,10194,10196⟩, ⟨994,995,10196,10197⟩, ⟨995,996,10197,10199⟩, ⟨996,997,10199,10200⟩, ⟨997,998,10200,10202⟩, ⟨998,999,10202,10203⟩, ⟨999,1000,10203,10204⟩, ⟨1000,1001,10204,10206⟩, ⟨1001,1002,10206,10207⟩, ⟨1002,1003,10207,10209⟩, ⟨1003,1004,10209,10210⟩, ⟨1004,1005,10210,10212⟩, ⟨1005,1006,10212,10213⟩, ⟨1006,1007,10213,10215⟩, ⟨1007,1008,10215,10216⟩, ⟨1008,1009,10216,10218⟩, ⟨1009,1010,10218,10219⟩, ⟨1010,1011,10219,10221⟩, ⟨1011,1012,10221,10222⟩, ⟨1012,1013,10222,10224⟩, ⟨1013,1014,10224,10225⟩, ⟨1014,1015,10225,10226⟩, ⟨1015,1016,10226,10228⟩, ⟨1016,1017,10228,10229⟩, ⟨1017,1018,10229,10231⟩, ⟨1018,1019,10231,10232⟩, ⟨1019,1020,10232,10234⟩, ⟨1020,1021,10234,10235⟩, ⟨1021,1022,10235,10237⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 985 1022) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Mid.N95
namespace FM06.Chunk0MidSum_96
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_24 : terms 96 entries 0 24 = (1316766106725981311269/553811148800000000000 : Rat) := by
  decide +kernel
theorem s_24_24 : terms 96 entries 24 24 = (323745402472490390988047/720601116672000000000000 : Rat) := by
  decide +kernel
theorem s_0_48 : terms 96 entries 0 48 = (172143087793669483435897170031/60894307289227776000000000000 : Rat) := by
  rw [terms_split 96 entries 0 24 24, s_0_24, s_24_24]
  decide +kernel
theorem s_48_24 : terms 96 entries 48 24 = (82981371617201129294359/582769580061491200000000 : Rat) := by
  decide +kernel
theorem s_72_25 : terms 96 entries 72 25 = (4633493855964698482549/125634956820480000000000 : Rat) := by
  decide +kernel
theorem s_48_49 : terms 96 entries 48 49 = (500702679011891000115428966651527/2792977562992657060823040000000000 : Rat) := by
  rw [terms_split 96 entries 48 24 25, s_48_24, s_72_25]
  decide +kernel
theorem s_0_97 : terms 96 entries 0 97 = (1188806093350733988909679647280859537299483112203/395453017979895337541252735458111488000000000000 : Rat) := by
  rw [terms_split 96 entries 0 48 49, s_0_48, s_48_49]
  decide +kernel
theorem cesaro : cesLo 96 = (1188806093350733988909679647280859537299483112203/395453017979895337541252735458111488000000000000 : Rat) := by
  rw [ces_terms_cap 96 700 (by decide), primes_eq, entries_eq]
  exact s_0_97
end FM06.Chunk0MidSum_96
namespace FM06.Lower.C0.Chunk0Mid.N96
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨96, (642119/65536 : Rat), (10273905/1048576 : Rat), (46738914367629/10240000000000 : Rat), (91300480221/20000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1188806093350733988909679647280859537299483112203/395453017979895337541252735458111488000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1109143793527/160000000000 : Rat)
theorem core_eq : coreData 96 = base := by
  unfold coreData; simp only [show 96<NP by decide,ite_true,FM06.Chunk0MidSum_96.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((325603795276+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,215218835095), (3,135933999406), (5,86447474986), (7,72912119496), (11,57755074275), (13,52932914164), (17,45968447492), (19,43341794288), (23,39157708200), (29,34591788892), (31,33373448095), (37,30334505182), (41,28690964488), (43,27957633540), (47,26633997637), (53,24935682421), (59,23505427791), (61,23074443269), (67,21904814916), (71,21207294190), (73,20880622713), (79,19975076341), (83,19426917929), (89,18675150835)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 1022 1024 325603795276 weights = [] := by decide +kernel
theorem family (q : Nat) (lo : 1022≤q) (hi : q<1024) :
    sumDiv q (wList anchor) 0 ≤ 325603795276 ∨ Ankeny.Checker.checkGen q 96=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=325603795276) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
def rowData : List FM06.LowerRows.Row := [⟨1022,1023,10237,10238⟩, ⟨1023,1024,10238,10240⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 1022 1024) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Mid.N96
