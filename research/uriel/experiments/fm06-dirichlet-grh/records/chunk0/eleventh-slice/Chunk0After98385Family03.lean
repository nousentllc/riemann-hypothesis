import FamilyRows
import Chunk0After98385Lift03
namespace FM06.Chunk0After98385Sum_273
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_17 : terms 273 entries 0 17 = (700099446518409/332800000000000 : Rat) := by
  decide +kernel
theorem s_17_17 : terms 273 entries 17 17 = (173043177493845571006499/233379479424000000000000 : Rat) := by
  decide +kernel
theorem s_0_34 : terms 273 entries 0 34 = (25538278227099739700869/8976133824000000000000 : Rat) := by
  rw [terms_split 273 entries 0 17 17, s_0_17, s_17_17]
  decide +kernel
theorem s_34_17 : terms 273 entries 34 17 = (71354195959965158809/212746992640000000000 : Rat) := by
  decide +kernel
theorem s_51_17 : terms 273 entries 51 17 = (662450688092769209471/2977240215040000000000 : Rat) := by
  decide +kernel
theorem s_34_34 : terms 273 entries 34 34 = (303376522482733752822768171/543783398108367872000000000 : Rat) := by
  rw [terms_split 273 entries 34 17 17, s_34_17, s_51_17]
  decide +kernel
theorem s_0_68 : terms 273 entries 0 68 = (4634609369708148409645001326178238277/1361906404210429261521792000000000000 : Rat) := by
  rw [terms_split 273 entries 0 34 34, s_0_34, s_34_34]
  decide +kernel
theorem s_68_17 : terms 273 entries 68 17 = (1235341939871636039537/7125416573184000000000 : Rat) := by
  decide +kernel
theorem s_85_17 : terms 273 entries 85 17 = (2366002445869135399/25390688960000000000 : Rat) := by
  decide +kernel
theorem s_68_34 : terms 273 entries 68 34 = (8280380493563452990636283989/31064429244530223360000000000 : Rat) := by
  rw [terms_split 273 entries 68 17 17, s_68_17, s_85_17]
  decide +kernel
theorem s_102_17 : terms 273 entries 102 17 = (6637037471623709542429/63246616509440000000000 : Rat) := by
  decide +kernel
theorem s_119_18 : terms 273 entries 119 18 = (23083401204219344737/380654560000000000000 : Rat) := by
  decide +kernel
theorem s_102_35 : terms 273 entries 102 35 = (239565240514497717985052602227/1446821693442885760000000000000 : Rat) := by
  rw [terms_split 273 entries 102 17 18, s_102_17, s_119_18]
  decide +kernel
theorem s_68_69 : terms 273 entries 68 69 = (23820388038977130188052227794369459186079327/55122510456004614043261065413760000000000000 : Rat) := by
  rw [terms_split 273 entries 68 34 35, s_68_34, s_102_35]
  decide +kernel
theorem s_0_137 : terms 273 entries 0 137 = (28837384060726645286863067637615210117813347593258700472947007781/7519200721773741314858762715588527775940650428258880000000000000 : Rat) := by
  rw [terms_split 273 entries 0 68 69, s_0_68, s_68_69]
  decide +kernel
theorem s_137_17 : terms 273 entries 137 17 = (13058110429739073697629/199622705085440000000000 : Rat) := by
  decide +kernel
theorem s_154_17 : terms 273 entries 154 17 = (1137773647009264975443/25885611781120000000000 : Rat) := by
  decide +kernel
theorem s_137_34 : terms 273 entries 137 34 = (60648032963828095700453188941/554532521306094286592000000000 : Rat) := by
  rw [terms_split 273 entries 137 17 17, s_137_17, s_154_17]
  decide +kernel
theorem s_171_17 : terms 273 entries 171 17 = (461416966482590177/15095342080000000000 : Rat) := by
  decide +kernel
theorem s_188_17 : terms 273 entries 188 17 = (10410715105812858889669/336659858429440000000000 : Rat) := by
  decide +kernel
theorem s_171_34 : terms 273 entries 171 34 = (268281143915383732786419063/4362977101302170624000000000 : Rat) := by
  rw [terms_split 273 entries 171 17 17, s_171_17, s_188_17]
  decide +kernel
theorem s_137_68 : terms 273 entries 137 68 = (3548906234671034290726946313938666068178451/20771056768422453830178426642980249600000000 : Rat) := by
  rw [terms_split 273 entries 137 34 34, s_137_34, s_171_34]
  decide +kernel
theorem s_205_17 : terms 273 entries 205 17 = (283134449718343/49154560000000000 : Rat) := by
  decide +kernel
theorem s_222_17 : terms 273 entries 222 17 = (706484596055996560873/44944385358080000000000 : Rat) := by
  decide +kernel
theorem s_205_34 : terms 273 entries 205 34 = (2851697312632174244015913/132765714347768320000000000 : Rat) := by
  rw [terms_split 273 entries 205 17 17, s_205_17, s_222_17]
  decide +kernel
theorem s_239_17 : terms 273 entries 239 17 = (202438864243394068291/25981591034880000000000 : Rat) := by
  decide +kernel
theorem s_256_18 : terms 273 entries 256 18 = (6120669606403726687617/2295735214689280000000000 : Rat) := by
  decide +kernel
theorem s_239_35 : terms 273 entries 239 35 = (146430561720267393457234968491/14002134698117607546960000000000 : Rat) := by
  rw [terms_split 273 entries 239 17 18, s_239_17, s_256_18]
  decide +kernel
theorem s_205_69 : terms 273 entries 205 69 = (125466627258816527955009845616939967029803/3928578646638329421644126095658496000000000 : Rat) := by
  rw [terms_split 273 entries 205 34 35, s_205_34, s_239_35]
  decide +kernel
theorem s_137_137 : terms 273 entries 137 137 = (23086260727937555247524631909477674929968976964548975547914748711114098561/113840304252981300053130989139580962720067429276991465077663552512000000000 : Rat) := by
  rw [terms_split 273 entries 137 68 69, s_137_68, s_205_69]
  decide +kernel
theorem s_0_274 : terms 273 entries 0 274 = (8242823764837453053842563342000156347868508398477665599505446085142508552421724085042458969745668060596257893812863417507149/2041333032628298860213587502360998156635985920239734533076367609133117546881106808472438117910947623792636827520000000000000 : Rat) := by
  rw [terms_split 273 entries 0 137 137, s_0_137, s_137_137]
  decide +kernel
theorem cesaro : cesLo 273 = (8242823764837453053842563342000156347868508398477665599505446085142508552421724085042458969745668060596257893812863417507149/2041333032628298860213587502360998156635985920239734533076367609133117546881106808472438117910947623792636827520000000000000 : Rat) := by
  rw [ces_terms_cap 273 700 (by decide), primes_eq, entries_eq]
  exact s_0_274
end FM06.Chunk0After98385Sum_273
namespace FM06.Lower.C0.Chunk0After98385.N273
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨273, (8662659/524288 : Rat), (17325319/1048576 : Rat), (28717087679829/5120000000000 : Rat), (897517294889/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (8242823764837453053842563342000156347868508398477665599505446085142508552421724085042458969745668060596257893812863417507149/2041333032628298860213587502360998156635985920239734533076367609133117546881106808472438117910947623792636827520000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1872905343371/160000000000 : Rat)
theorem core_eq : coreData 273 = base := by
  unfold coreData; simp only [show 273<NP by decide,ite_true,FM06.Chunk0After98385Sum_273.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((757800851676+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,316826039409), (3,205946717556), (5,129192699387), (7,110337326437), (11,89223266295), (13,82503402039), (17,72791880211), (19,69126186368), (23,63282305978), (29,56894314330), (31,55187404459), (37,50923334421), (41,48612815913), (43,47580607950), (47,45715380662), (53,43317538673), (59,41293288346), (61,40682332868), (67,39021652785), (71,38029293361), (73,37563983989), (79,36272092877), (83,35488517047), (89,34411804611), (97,33130650987), (101,32544990948), (103,32268499420), (107,31729286945), (109,31472959159), (113,30978621027), (127,29425696140), (131,29026413486), (137,28460808178), (139,28281416493), (149,27428728751), (151,27267142906), (157,26805402011), (163,26364114984), (167,26086923792), (173,25681063010), (179,25299039726), (181,25176796368), (191,24583940768), (193,24472433413), (197,24252598351), (199,24144213118), (211,23524592662), (223,22953469873), (227,22773920008), (229,22685189367), (233,22513352622), (239,22258582555), (241,22177288185), (251,21779377070), (257,21550655231), (263,21329984590), (269,21113501898), (271,21043425427)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 118675 118931 757800851676 weights = [118680, 118860] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 118675≤q) (hi : q<118931) : sumDiv q (wList anchor) 0 ≤ 757800851676 ∨ Ankeny.Checker.checkGen q 273=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=757800851676) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q118680.fallback
    · exact Q118860.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 118931 119187 757800851676 weights = [118950, 119070, 119130] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 118931≤q) (hi : q<119187) : sumDiv q (wList anchor) 0 ≤ 757800851676 ∨ Ankeny.Checker.checkGen q 273=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=757800851676) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q118950.fallback
    · exact Q119070.fallback
    · exact Q119130.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 119187 119443 757800851676 weights = [119196, 119280, 119340] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 119187≤q) (hi : q<119443) : sumDiv q (wList anchor) 0 ≤ 757800851676 ∨ Ankeny.Checker.checkGen q 273=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=757800851676) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q119196.fallback
    · exact Q119280.fallback
    · exact Q119340.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 119443 119699 757800851676 weights = [119460, 119490, 119658] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 119443≤q) (hi : q<119699) : sumDiv q (wList anchor) 0 ≤ 757800851676 ∨ Ankeny.Checker.checkGen q 273=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=757800851676) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q119460.fallback
    · exact Q119490.fallback
    · exact Q119658.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 119699 119955 757800851676 weights = [119700, 119850, 119910] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 119699≤q) (hi : q<119955) : sumDiv q (wList anchor) 0 ≤ 757800851676 ∨ Ankeny.Checker.checkGen q 273=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=757800851676) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q119700.fallback
    · exact Q119850.fallback
    · exact Q119910.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 119955 120211 757800851676 weights = [120060, 120120] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 119955≤q) (hi : q<120211) : sumDiv q (wList anchor) 0 ≤ 757800851676 ∨ Ankeny.Checker.checkGen q 273=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=757800851676) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q120060.fallback
    · exact Q120120.fallback
theorem candidates_eq6 : FM06.Chunk0.CRT.budgetMisses 120211 120467 757800851676 weights = [120330, 120360, 120450] := by decide +kernel
theorem familyPart6 (q : Nat) (lo : 120211≤q) (hi : q<120467) : sumDiv q (wList anchor) 0 ≤ 757800851676 ∨ Ankeny.Checker.checkGen q 273=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=757800851676) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq6] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q120330.fallback
    · exact Q120360.fallback
    · exact Q120450.fallback
theorem candidates_eq7 : FM06.Chunk0.CRT.budgetMisses 120467 120723 757800851676 weights = [120510, 120540, 120582, 120666] := by decide +kernel
theorem familyPart7 (q : Nat) (lo : 120467≤q) (hi : q<120723) : sumDiv q (wList anchor) 0 ≤ 757800851676 ∨ Ankeny.Checker.checkGen q 273=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=757800851676) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq7] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q120510.fallback
    · exact Q120540.fallback
    · exact Q120582.fallback
    · exact Q120666.fallback
theorem candidates_eq8 : FM06.Chunk0.CRT.budgetMisses 120723 120979 757800851676 weights = [120750, 120780, 120840, 120870, 120900, 120960] := by decide +kernel
theorem familyPart8 (q : Nat) (lo : 120723≤q) (hi : q<120979) : sumDiv q (wList anchor) 0 ≤ 757800851676 ∨ Ankeny.Checker.checkGen q 273=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=757800851676) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq8] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q120750.fallback
    · exact Q120780.fallback
    · exact Q120840.fallback
    · exact Q120870.fallback
    · exact Q120900.fallback
    · exact Q120960.fallback
theorem candidates_eq9 : FM06.Chunk0.CRT.budgetMisses 120979 121235 757800851676 weights = [121170, 121212] := by decide +kernel
theorem familyPart9 (q : Nat) (lo : 120979≤q) (hi : q<121235) : sumDiv q (wList anchor) 0 ≤ 757800851676 ∨ Ankeny.Checker.checkGen q 273=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=757800851676) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq9] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q121170.fallback
    · exact Q121212.fallback
theorem candidates_eq10 : FM06.Chunk0.CRT.budgetMisses 121235 121241 757800851676 weights = [] := by decide +kernel
theorem familyPart10 (q : Nat) (lo : 121235≤q) (hi : q<121241) : sumDiv q (wList anchor) 0 ≤ 757800851676 ∨ Ankeny.Checker.checkGen q 273=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=757800851676) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq10] at bad
    simp at bad
theorem family (q : Nat) (lo : 118675≤q) (hi : q<121241) : sumDiv q (wList anchor) 0 ≤ 757800851676 ∨ Ankeny.Checker.checkGen q 273=true := by
  by_cases bound0 : q < 118931
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 119187
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 119443
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 119699
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 119955
          · exact familyPart4 q (by omega) bound4
          · by_cases bound5 : q < 120211
            · exact familyPart5 q (by omega) bound5
            · by_cases bound6 : q < 120467
              · exact familyPart6 q (by omega) bound6
              · by_cases bound7 : q < 120723
                · exact familyPart7 q (by omega) bound7
                · by_cases bound8 : q < 120979
                  · exact familyPart8 q (by omega) bound8
                  · by_cases bound9 : q < 121235
                    · exact familyPart9 q (by omega) bound9
                    · exact familyPart10 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨118675,118790,17261,17262⟩, ⟨118790,118906,17262,17264⟩, ⟨118906,119022,17264,17265⟩, ⟨119022,119138,17265,17266⟩, ⟨119138,119254,17266,17268⟩, ⟨119254,119370,17268,17269⟩, ⟨119370,119486,17269,17271⟩, ⟨119486,119602,17271,17272⟩, ⟨119602,119718,17272,17274⟩, ⟨119718,119834,17274,17275⟩, ⟨119834,119951,17275,17277⟩, ⟨119951,120068,17277,17278⟩, ⟨120068,120185,17278,17279⟩, ⟨120185,120302,17279,17281⟩, ⟨120302,120419,17281,17282⟩, ⟨120419,120536,17282,17284⟩, ⟨120536,120653,17284,17285⟩, ⟨120653,120770,17285,17287⟩, ⟨120770,120887,17287,17288⟩, ⟨120887,121005,17288,17289⟩, ⟨121005,121123,17289,17291⟩, ⟨121123,121241,17291,17292⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 118675 121241) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After98385.N273
namespace FM06.Chunk0After98385Sum_274
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_17 : terms 274 entries 0 17 = (83931613997446517/39894400000000000 : Rat) := by
  decide +kernel
theorem s_17_17 : terms 274 entries 17 17 = (1042421326006283646291247/1405406095872000000000000 : Rat) := by
  decide +kernel
theorem s_0_34 : terms 274 entries 0 34 = (363925126132783072839178837/127891954724352000000000000 : Rat) := by
  rw [terms_split 274 entries 0 17 17, s_0_17, s_17_17]
  decide +kernel
theorem s_34_17 : terms 274 entries 34 17 = (3009877550203443213297/8968103997440000000000 : Rat) := by
  decide +kernel
theorem s_51_17 : terms 274 entries 51 17 = (399335135302709958471/1792887514112000000000 : Rat) := by
  decide +kernel
theorem s_34_34 : terms 274 entries 34 34 = (63994432182312416069654476533/114612808524379074560000000000 : Rat) := by
  rw [terms_split 274 entries 34 17 17, s_34_17, s_51_17]
  decide +kernel
theorem s_0_68 : terms 274 entries 0 68 = (1270214890132596713122249348506664889473/373162354753657617656971008000000000000 : Rat) := by
  rw [terms_split 274 entries 0 34 34, s_0_34, s_34_34]
  decide +kernel
theorem s_68_17 : terms 274 entries 68 17 = (148995591074534239010849/858182040023040000000000 : Rat) := by
  decide +kernel
theorem s_85_17 : terms 274 entries 85 17 = (228415586001712775793/2446434734080000000000 : Rat) := by
  decide +kernel
theorem s_68_34 : terms 274 entries 68 34 = (24972295509840854215967347333/93534655087926167040000000000 : Rat) := by
  rw [terms_split 274 entries 68 17 17, s_68_17, s_85_17]
  decide +kernel
theorem s_102_17 : terms 274 entries 102 17 = (20031716583821162151843/190434867292160000000000 : Rat) := by
  decide +kernel
theorem s_119_18 : terms 274 entries 119 18 = (3904588589648451828933/64184215040000000000000 : Rat) := by
  decide +kernel
theorem s_102_35 : terms 274 entries 102 35 = (1446517032630372348031944669231/8712728439634081280000000000000 : Rat) := by
  rw [terms_split 274 entries 102 17 18, s_102_17, s_119_18]
  decide +kernel
theorem s_68_69 : terms 274 entries 68 69 = (1006148212298783070041346429365985281050284217/2323625825376194499669774142056960000000000000 : Rat) := by
  rw [terms_split 274 entries 68 34 35, s_68_34, s_102_35]
  decide +kernel
theorem s_0_137 : terms 274 entries 0 137 = (31620293098217801079972638926764553473351039268768160913814842314851/8241043991064020481085203936285026442430952869371732480000000000000 : Rat) := by
  rw [terms_split 274 entries 0 68 69, s_0_68, s_68_69]
  decide +kernel
theorem s_137_17 : terms 274 entries 137 17 = (576314248551008706807/8774624399360000000000 : Rat) := by
  decide +kernel
theorem s_154_17 : terms 274 entries 154 17 = (89554502007164707909641/2026473608007680000000000 : Rat) := by
  decide +kernel
theorem s_137_34 : terms 274 entries 137 34 = (87039373155223496446136282919/792189316151563266560000000000 : Rat) := by
  rw [terms_split 274 entries 137 17 17, s_137_17, s_154_17]
  decide +kernel
theorem s_171_17 : terms 274 entries 171 17 = (2797525862590292451/90903818240000000000 : Rat) := by
  decide +kernel
theorem s_188_18 : terms 274 entries 188 18 = (31632343694586746607297/1013679134172160000000000 : Rat) := by
  decide +kernel
theorem s_171_35 : terms 274 entries 171 35 = (8142242267239787275522675251/131368761072175247360000000000 : Rat) := by
  rw [terms_split 274 entries 171 17 18, s_171_17, s_188_18]
  decide +kernel
theorem s_137_69 : terms 274 entries 137 69 = (10198706631800582127441834249632765855007639/59345876481207010943366933265657856000000000 : Rat) := by
  rw [terms_split 274 entries 137 34 35, s_137_34, s_171_35]
  decide +kernel
theorem s_206_17 : terms 274 entries 206 17 = (1726206806347317/296007680000000000 : Rat) := by
  decide +kernel
theorem s_223_17 : terms 274 entries 223 17 = (34297566837492877494590151/1811217242805678080000000000 : Rat) := by
  decide +kernel
theorem s_206_34 : terms 274 entries 206 34 = (9465441606920040388314321483/382166838231998074880000000000 : Rat) := by
  rw [terms_split 274 entries 206 17 17, s_206_17, s_223_17]
  decide +kernel
theorem s_240_17 : terms 274 entries 240 17 = (4837102397202564893/916505432064000000000 : Rat) := by
  decide +kernel
theorem s_257_18 : terms 274 entries 257 18 = (38652162408388951507539/13824867007139840000000000 : Rat) := by
  decide +kernel
theorem s_240_35 : terms 274 entries 240 35 = (11393661404302130227618582763/1411222550842512103680000000000 : Rat) := by
  rw [terms_split 274 entries 240 17 18, s_240_17, s_257_18]
  decide +kernel
theorem s_206_69 : terms 274 entries 206 69 = (101004357915925173248130676580382558928171183/3075515854796863604372830143458365440000000000 : Rat) := by
  rw [terms_split 274 entries 206 34 35, s_206_34, s_240_35]
  decide +kernel
theorem s_137_138 : terms 274 entries 137 138 = (8322271882989530454264741009965813294943545937494402308342091880709968763/40657251518921892876118210406993200971452653313211237527736983040000000000 : Rat) := by
  rw [terms_split 274 entries 137 69 69, s_137_69, s_206_69]
  decide +kernel
theorem s_0_275 : terms 274 entries 0 275 = (33001181898082748941300173226951971465272034489661477113260084395280238934650750578036401452777730198050205548045703612295221/8165332130513195440854350009443992626543943680958938132305470436532470187524427233889752471643790495170547310080000000000000 : Rat) := by
  rw [terms_split 274 entries 0 137 138, s_0_137, s_137_138]
  decide +kernel
theorem cesaro : cesLo 274 = (33001181898082748941300173226951971465272034489661477113260084395280238934650750578036401452777730198050205548045703612295221/8165332130513195440854350009443992626543943680958938132305470436532470187524427233889752471643790495170547310080000000000000 : Rat) := by
  rw [ces_terms_cap 274 700 (by decide), primes_eq, entries_eq]
  exact s_0_275
end FM06.Chunk0After98385Sum_274
namespace FM06.Lower.C0.Chunk0After98385.N274
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨274, (17357021/1048576 : Rat), (8678511/524288 : Rat), (14368941047619/2560000000000 : Rat), (898167120371/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (33001181898082748941300173226951971465272034489661477113260084395280238934650750578036401452777730198050205548045703612295221/8165332130513195440854350009443992626543943680958938132305470436532470187524427233889752471643790495170547310080000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (75054843171/6400000000 : Rat)
theorem core_eq : coreData 274 = base := by
  unfold coreData; simp only [show 274<NP by decide,ite_true,FM06.Chunk0After98385Sum_274.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((760008334283+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,317281468833), (3,206259885583), (5,129384154236), (7,110504972036), (11,89364367582), (13,82636082710), (17,72912411396), (19,69242136918), (23,63390961112), (29,56994993308), (31,55285952293), (37,51016551472), (41,48703141092), (43,47669639223), (47,45802071577), (53,43401215885), (59,41374413619), (61,40762687156), (67,39099905071), (71,38106286819), (73,37640386109), (79,36346849953), (83,35562273494), (89,34484182222), (97,33201381539), (101,32614966136), (103,32338116983), (107,31798206832), (109,31541546583), (113,31046566354), (127,29491614565), (131,29091808045), (137,28525458482), (139,28345830156), (149,27492014247), (151,27330213908), (157,26867858594), (163,26425982521), (167,26148420242), (173,25742014746), (179,25359477035), (181,25237068716), (191,24643410570), (193,24531751795), (197,24311617742), (199,24203084859), (211,23582617272), (223,23010708848), (227,22830911024), (229,22742057647), (233,22569982931), (239,22314859032), (241,22233451589), (251,21834985249), (257,21605943008), (263,21384962389), (269,21168174611), (271,21097999220)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 121241 121497 760008334283 weights = [121380, 121410, 121440] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 121241≤q) (hi : q<121497) : sumDiv q (wList anchor) 0 ≤ 760008334283 ∨ Ankeny.Checker.checkGen q 274=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=760008334283) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q121380.fallback
    · exact Q121410.fallback
    · exact Q121440.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 121497 121753 760008334283 weights = [121590] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 121497≤q) (hi : q<121753) : sumDiv q (wList anchor) 0 ≤ 760008334283 ∨ Ankeny.Checker.checkGen q 274=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=760008334283) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q121590.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 121753 122009 760008334283 weights = [121770, 121800] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 121753≤q) (hi : q<122009) : sumDiv q (wList anchor) 0 ≤ 760008334283 ∨ Ankeny.Checker.checkGen q 274=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=760008334283) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q121770.fallback
    · exact Q121800.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 122009 122265 760008334283 weights = [122010, 122094, 122100, 122220] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 122009≤q) (hi : q<122265) : sumDiv q (wList anchor) 0 ≤ 760008334283 ∨ Ankeny.Checker.checkGen q 274=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=760008334283) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q122010.fallback
    · exact Q122094.fallback
    · exact Q122100.fallback
    · exact Q122220.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 122265 122521 760008334283 weights = [122430, 122460] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 122265≤q) (hi : q<122521) : sumDiv q (wList anchor) 0 ≤ 760008334283 ∨ Ankeny.Checker.checkGen q 274=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=760008334283) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q122430.fallback
    · exact Q122460.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 122521 122777 760008334283 weights = [122550, 122640, 122760] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 122521≤q) (hi : q<122777) : sumDiv q (wList anchor) 0 ≤ 760008334283 ∨ Ankeny.Checker.checkGen q 274=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=760008334283) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q122550.fallback
    · exact Q122640.fallback
    · exact Q122760.fallback
theorem candidates_eq6 : FM06.Chunk0.CRT.budgetMisses 122777 123033 760008334283 weights = [122850, 122892] := by decide +kernel
theorem familyPart6 (q : Nat) (lo : 122777≤q) (hi : q<123033) : sumDiv q (wList anchor) 0 ≤ 760008334283 ∨ Ankeny.Checker.checkGen q 274=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=760008334283) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq6] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q122850.fallback
    · exact Q122892.fallback
theorem candidates_eq7 : FM06.Chunk0.CRT.budgetMisses 123033 123289 760008334283 weights = [123060, 123240, 123270] := by decide +kernel
theorem familyPart7 (q : Nat) (lo : 123033≤q) (hi : q<123289) : sumDiv q (wList anchor) 0 ≤ 760008334283 ∨ Ankeny.Checker.checkGen q 274=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=760008334283) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq7] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q123060.fallback
    · exact Q123240.fallback
    · exact Q123270.fallback
theorem candidates_eq8 : FM06.Chunk0.CRT.budgetMisses 123289 123545 760008334283 weights = [123420, 123480] := by decide +kernel
theorem familyPart8 (q : Nat) (lo : 123289≤q) (hi : q<123545) : sumDiv q (wList anchor) 0 ≤ 760008334283 ∨ Ankeny.Checker.checkGen q 274=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=760008334283) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq8] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q123420.fallback
    · exact Q123480.fallback
theorem candidates_eq9 : FM06.Chunk0.CRT.budgetMisses 123545 123801 760008334283 weights = [123690] := by decide +kernel
theorem familyPart9 (q : Nat) (lo : 123545≤q) (hi : q<123801) : sumDiv q (wList anchor) 0 ≤ 760008334283 ∨ Ankeny.Checker.checkGen q 274=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=760008334283) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq9] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q123690.fallback
theorem candidates_eq10 : FM06.Chunk0.CRT.budgetMisses 123801 123861 760008334283 weights = [123816] := by decide +kernel
theorem familyPart10 (q : Nat) (lo : 123801≤q) (hi : q<123861) : sumDiv q (wList anchor) 0 ≤ 760008334283 ∨ Ankeny.Checker.checkGen q 274=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=760008334283) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq10] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q123816.fallback
theorem family (q : Nat) (lo : 121241≤q) (hi : q<123861) : sumDiv q (wList anchor) 0 ≤ 760008334283 ∨ Ankeny.Checker.checkGen q 274=true := by
  by_cases bound0 : q < 121497
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 121753
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 122009
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 122265
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 122521
          · exact familyPart4 q (by omega) bound4
          · by_cases bound5 : q < 122777
            · exact familyPart5 q (by omega) bound5
            · by_cases bound6 : q < 123033
              · exact familyPart6 q (by omega) bound6
              · by_cases bound7 : q < 123289
                · exact familyPart7 q (by omega) bound7
                · by_cases bound8 : q < 123545
                  · exact familyPart8 q (by omega) bound8
                  · by_cases bound9 : q < 123801
                    · exact familyPart9 q (by omega) bound9
                    · exact familyPart10 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨121241,121359,17292,17294⟩, ⟨121359,121477,17294,17295⟩, ⟨121477,121595,17295,17297⟩, ⟨121595,121713,17297,17298⟩, ⟨121713,121831,17298,17299⟩, ⟨121831,121949,17299,17301⟩, ⟨121949,122068,17301,17302⟩, ⟨122068,122187,17302,17304⟩, ⟨122187,122306,17304,17305⟩, ⟨122306,122425,17305,17307⟩, ⟨122425,122544,17307,17308⟩, ⟨122544,122663,17308,17310⟩, ⟨122663,122782,17310,17311⟩, ⟨122782,122901,17311,17312⟩, ⟨122901,123021,17312,17314⟩, ⟨123021,123141,17314,17315⟩, ⟨123141,123261,17315,17317⟩, ⟨123261,123381,17317,17318⟩, ⟨123381,123501,17318,17320⟩, ⟨123501,123621,17320,17321⟩, ⟨123621,123741,17321,17322⟩, ⟨123741,123861,17322,17324⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 121241 123861) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After98385.N274
