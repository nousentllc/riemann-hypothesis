import SieveBridge
import LowerNumeric
import FastPrimeTable
import ChunkTools
import Closed11
import FullChunk
import Closed13
import Cover
import LowerLift10
import LowerLift9
import LowerLift8
import FastCertifiedFamily10_00
import FastCertifiedFamily10_01
import FastCertifiedFamily10_02
import FastCertifiedFamily10_03
import FastCertifiedFamily9_00
import FastCertifiedFamily9_01
import FastCertifiedFamily9_02
import FastCertifiedFamily9_03
import FastCertifiedFamily8_00
import FastCertifiedFamily8_01

namespace FM06.Numeric
open LLS.Check W03Uniform FM06.C11

theorem bound {q k : Nat} (ws : List (Nat × Nat))
    (cnt : (selected q ws).length ≤ k) : sumDiv q ws 0 ≤ cap ws k := by
  rw [sumDiv_eq, Nat.zero_add]
  unfold cap
  let t := ((ws[k]?).getD (0, 0)).2
  exact (capped_filter ws (fun z => q % z.1 == 0) t).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ cnt) _)

theorem mem_multiples {a b d q : Nat} (hd : 0 < d) (lo : a ≤ q) (hi : q < b)
    (dvd : d ∣ q) : q ∈ multiples a b d := by
  obtain ⟨k, rfl⟩ := dvd
  have l : first a d ≤ k := by
    unfold first
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    rw [Nat.succ_mul, Nat.mul_comm k d]
    omega
  have u : k ≤ (b-1)/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.mul_comm k d]
    omega
  apply List.mem_map.mpr
  refine ⟨k-first a d, List.mem_range.mpr ?_, ?_⟩
  · unfold count
    omega
  · rw [Nat.add_sub_of_le l]

theorem part_pos {d p : Nat} (h : 0 < d) : 0 < part d p := by
  unfold part
  split
  · rename_i good
    exact Nat.mul_pos h good.2
  · exact h

theorem part_dvd {d p q : Nat} (h1 : d ∣ q) (h2 : p ∣ q) : part d p ∣ q := by
  unfold part
  split
  · rename_i h
    exact (show d.Coprime p from h.1).mul_dvd_of_dvd_of_dvd h1 h2
  · exact h1

theorem cover {a b budget q : Nat} (lo : a ≤ q) (hi : q < b)
    (ws : List (Nat × Nat)) (k d acc : Nat)
    (cnt : (selected q ws).length ≤ k) (hd : 0 < d) (dvd : d ∣ q) :
    acc + sumDiv q ws 0 ≤ budget ∨ q ∈ shortlist a b budget ws k d acc := by
  induction ws generalizing k d acc with
  | nil =>
    rw [shortlist]
    split
    · exact .inl ((Nat.add_le_add_left (bound [] cnt) _).trans (by assumption))
    · exact .inr (mem_multiples hd lo hi dvd)
  | cons w ws ih =>
    rw [shortlist]
    split
    · exact .inl ((Nat.add_le_add_left (bound (w::ws) cnt) _).trans (by assumption))
    split
    · exact .inr (mem_multiples hd lo hi dvd)
    · by_cases h : q % w.1 = 0
      · have hc : (selected q ws).length ≤ k-1 := by
          simp [selected, h] at cnt ⊢
          omega
        rcases ih (k-1) (part d w.1) (acc+w.2) hc (part_pos hd) (part_dvd dvd (Nat.dvd_of_mod_eq_zero h)) with ht | ht
        · apply Or.inl
          rw [sumDiv_eq] at ht ⊢
          simp [h, Nat.add_assoc] at ht ⊢
          exact ht
        · exact .inr (List.mem_append_left _ ht)
      · have hc : (selected q ws).length ≤ k := by simpa [selected, h] using cnt
        rcases ih k d acc hc hd dvd with ht | ht
        · apply Or.inl
          rw [sumDiv_eq] at ht ⊢
          simpa [h] using ht
        · exact .inr (List.mem_append_right _ ht)

theorem passes_or_mem {a b q budget k : Nat} (ws : List (Nat × Nat))
    (lo : a ≤ q) (hi : q < b) (cnt : (selected q ws).length ≤ k) :
    sumDiv q ws 0 ≤ budget ∨ q ∈ bad a b budget k ws := by
  rcases cover lo hi ws k 1 0 cnt (by decide) (Nat.one_dvd q) with h | h
  · exact .inl (by simpa using h)
  · by_cases pass : sumDiv q ws 0 ≤ budget
    · exact .inl pass
    · exact .inr (List.mem_filter.mpr ⟨h, decide_eq_true ⟨lo, hi, Nat.lt_of_not_ge pass⟩⟩)

#print axioms passes_or_mem
end FM06.Numeric


namespace FM06.LightRows
open LLS.Check W03Uniform FM06.C11

theorem bits {n k : Nat} (h : certifiesBits n k = true) : (n^1024).log2 = k := by
  obtain ⟨pos, lower, upper⟩ := of_decide_eq_true h
  exact certified_bits _ _ _ (pow_ne_zero _ pos.ne') lower upper

theorem all_accepted {A B budget : Nat} {rows : List Row} (base anchor : BD)
    (core : coreData anchor.x = base)
    (hanchor : anchor = endpoints base 0 anchor.Lb)
    (h64 : ¬anchor.x < 64) (side : sideOK anchor=true)
    (np : anchor.x < NP) (weights : wListOK anchor=true)
    (hk : 0≤k2 anchor.x anchor.s1 anchor.s2 anchor.l2)
    (room : ((budget+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat))
    (ready : rows.all (rowOK anchor A B) = true)
    (family : ∀ q, A≤q → q<B → sumDiv q (wList anchor) 0 ≤ budget ∨ Ankeny.Checker.checkGen q anchor.x=true) :
    accepted 1024 (rows.map Row.pair) := by
  intro pair member
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp member
  have checked := List.all_eq_true.mp ready r hr
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨lowBit, highBit⟩, hlo, hhi, loPos, enough, hx, hiPos, orient⟩ := checked
  have ha : logLo r.a 1024 = smallLog r.lowBit := lo_bits (bits lowBit) rfl
  have hb : logHi r.b 1024 = bigLog r.highBit := hi_bits (bits highBit) rfl
  have hd := mkBD_endpoints ha hb hx
  rw [core] at hd
  have eq : endpoints anchor (smallLog r.lowBit) (bigLog r.highBit) =
    endpoints base (smallLog r.lowBit) (bigLog r.highBit) := by
    conv_lhs => rw [hanchor]
    rfl
  rw [← eq] at hd
  exact accepted_by anchor hd loPos enough h64 side hiPos orient np weights hk room
    (fun q qa qb => family q (hlo.trans qa) (qb.trans_le hhi))

#print axioms all_accepted
end FM06.LightRows
namespace FM06.LowerSum553
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 553 = (4096764122402044606903050134914213512930002174083941357204675921658709690586515163463995339973706641761727157925504146409913317651806618403199663368041033289479997588805219465028277701396239775115525144497105561700443460334443691147565161883/864041382425564154428021404070276008887581227182468456297890335058501077802427830656908964210043465879832432226000138202050121213653908568173451874815018330675404443301842104789705523923275872788865953899408625820239552699635840000000000000 : Rat) := by
  rw [ces_terms_cap 553 700 (by decide), primes_eq, entries_eq]
  exact s_0_554
end FM06.LowerSum553
namespace FM06.Lower.C10.N553
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 553 = base := by
  unfold coreData; simp only [show 553<NP by decide,ite_true,FM06.LowerSum553.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 16777216≤q) (hi : q<16925248) :
    sumDiv q (wList anchor) 0 ≤ 1349357788367 ∨ Ankeny.Checker.checkGen q 553=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1349357788367) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N553
namespace FM06.LowerSum554
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 554 = (16393182382856779378464643215888730835432829111114802800983814449545813606958145314261036679454634836295015562947803280263376929526504238131683144218936773252885821176658781649309524575824786084557549385371885676374161455957785976433315898657/3456165529702256617712085616281104035550324908729873825191561340234004311209711322627635856840173863519329728904000552808200484854615634272693807499260073322701617773207368419158822095693103491155463815597634503280958210798543360000000000000 : Rat) := by
  rw [ces_terms_cap 554 700 (by decide), primes_eq, entries_eq]
  exact s_0_555
end FM06.LowerSum554
namespace FM06.Lower.C10.N554
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 554 = base := by
  unfold coreData; simp only [show 554<NP by decide,ite_true,FM06.LowerSum554.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 16925248≤q) (hi : q<17174870) :
    sumDiv q (wList anchor) 0 ≤ 1351364833593 ∨ Ankeny.Checker.checkGen q 554=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1351364833593) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact FM06.C10Pilot.Q17160990.fallback
    · exact FM06.C10Pilot.Q17160990.fallback
    · exact FM06.C10Pilot.Q17160990.fallback
    · exact FM06.C10Pilot.Q17160990.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N554
namespace FM06.LowerSum555
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 555 = (2049910775101799297493080582156412944832975190549892617421919655717949468678435465454700664147273943026562335679042987088534544880533886473429564960467382686456697116509185723151442106875085720525725923280281943004772513275098517358040512979/432020691212782077214010702035138004443790613591234228148945167529250538901213915328454482105021732939916216113000069101025060606826954284086725937407509165337702221650921052394852761961637936394432976949704312910119776349817920000000000000 : Rat) := by
  rw [ces_terms_cap 555 700 (by decide), primes_eq, entries_eq]
  exact s_0_556
end FM06.LowerSum555
namespace FM06.Lower.C10.N555
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 555 = base := by
  unfold coreData; simp only [show 555<NP by decide,ite_true,FM06.LowerSum555.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 17174870≤q) (hi : q<17428174) :
    sumDiv q (wList anchor) 0 ≤ 1353368384211 ∨ Ankeny.Checker.checkGen q 555=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1353368384211) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N555
namespace FM06.LowerSum556
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 556 = (32810736125184611460680371323548885134126015699731819032236019200456872459027677802651538047517715520749765895528124849209625681947689078989575809178630884437542177923498576215350105374258380242530805177096687011406814644900220874803391177689/6912331059404513235424171232562208071100649817459747650383122680468008622419422645255271713680347727038659457808001105616400969709231268545387614998520146645403235546414736838317644191386206982310927631195269006561916421597086720000000000000 : Rat) := by
  rw [ces_terms_cap 556 700 (by decide), primes_eq, entries_eq]
  exact s_0_557
end FM06.LowerSum556
namespace FM06.Lower.C10.N556
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 556 = base := by
  unfold coreData; simp only [show 556<NP by decide,ite_true,FM06.LowerSum556.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 17428174≤q) (hi : q<17702484) :
    sumDiv q (wList anchor) 0 ≤ 1355310971635 ∨ Ankeny.Checker.checkGen q 556=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1355310971635) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact FM06.C10Pilot.Q17687670.fallback
    · exact FM06.C10Pilot.Q17687670.fallback
    · exact FM06.C10Pilot.Q17687670.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N556
namespace FM06.LowerSum557
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 557 = (2285291361037663772817252167779676664878913720752342040142475851016581361571783847913846051401488380624733266874671638371864624973336167994044220369710898154851428932041105941235563908390569703928226144775326537850249745905771347330246404292081/481271050011039234016407922067143736950382743540634930157924916627585100335952301675898293064994210495066664749882076978541917516005227072472612694271965210186200274919126052367865976825264661143398336321970604581873430853697162880000000000000 : Rat) := by
  rw [ces_terms_cap 557 700 (by decide), primes_eq, entries_eq]
  exact s_0_558
end FM06.LowerSum557
namespace FM06.Lower.C10.N557
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 557 = base := by
  unfold coreData; simp only [show 557<NP by decide,ite_true,FM06.LowerSum557.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 17702484≤q) (hi : q<17981116) :
    sumDiv q (wList anchor) 0 ≤ 1357210483178 ∨ Ankeny.Checker.checkGen q 557=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1357210483178) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N557
namespace FM06.LowerSum558
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 558 = (9144567938211480853247405768639584780490628897791526385991206307097345480114828858492606598140088253359279083214137473912034511115474379238813285606175775066158121089723301481239154049000443662712008900580113927226324589065232950362536806722199/1925084200044156936065631688268574947801530974162539720631699666510340401343809206703593172259976841980266658999528307914167670064020908289890450777087860840744801099676504209471463907301058644573593345287882418327493723414788651520000000000000 : Rat) := by
  rw [ces_terms_cap 558 700 (by decide), primes_eq, entries_eq]
  exact s_0_559
end FM06.LowerSum558
namespace FM06.Lower.C10.N558
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 558 = base := by
  unfold coreData; simp only [show 558<NP by decide,ite_true,FM06.LowerSum558.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 17981116≤q) (hi : q<18246311) :
    sumDiv q (wList anchor) 0 ≤ 1359208797632 ∨ Ankeny.Checker.checkGen q 558=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1359208797632) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N558
namespace FM06.LowerSum559
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 559 = (571747391173087851787485130589071668792187173535233159808670621942720738173771756811907419611116097799312358930032313348984361579190119067507279042126149808231605486979385109122323292798558343832123667541142622591035533041004182776476083132739/120317762502759808504101980516785934237595685885158732539481229156896275083988075418974573266248552623766666187470519244635479379001306768118153173567991302546550068729781513091966494206316165285849584080492651145468357713424290720000000000000 : Rat) := by
  rw [ces_terms_cap 559 700 (by decide), primes_eq, entries_eq]
  exact s_0_560
end FM06.LowerSum559
namespace FM06.Lower.C10.N559
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 559 = base := by
  unfold coreData; simp only [show 559<NP by decide,ite_true,FM06.LowerSum559.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 18246311≤q) (hi : q<18515418) :
    sumDiv q (wList anchor) 0 ≤ 1361340461080 ∨ Ankeny.Checker.checkGen q 559=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1361340461080) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N559
namespace FM06.LowerSum560
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 560 = (73210691768316988238035451386806081483441046217579700561062956656443854093547924040178934860592507315137453544384704439195957181801687803775891344818664075467581819757451980077838158603405201295367531406460795164516492776272611931475837670392117/15400673600353255488525053506148599582412247793300317765053597332082723210750473653628745378079814735842133271996226463313341360512167266319123606216702886725958408797412033675771711258408469156588746762303059346619949787318309212160000000000000 : Rat) := by
  rw [ces_terms_cap 560 700 (by decide), primes_eq, entries_eq]
  exact s_0_561
end FM06.LowerSum560
namespace FM06.Lower.C10.N560
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 560 = base := by
  unfold coreData; simp only [show 560<NP by decide,ite_true,FM06.LowerSum560.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 18515418≤q) (hi : q<18788495) :
    sumDiv q (wList anchor) 0 ≤ 1363331918784 ∨ Ankeny.Checker.checkGen q 560=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1363331918784) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N560
namespace FM06.LowerSum561
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 561 = (2288675659943084049437476018789747950982363810321761451524092642266686849764035103698462976595868380304007913522125495050854668221015983773992729287806010107236174371880417466536222225350455594526265737262269031451910508538067851895639566094331/481271050011039234016407922067143736950382743540634930157924916627585100335952301675898293064994210495066664749882076978541917516005227072472612694271965210186200274919126052367865976825264661143398336321970604581873430853697162880000000000000 : Rat) := by
  rw [ces_terms_cap 561 700 (by decide), primes_eq, entries_eq]
  exact s_0_562
end FM06.LowerSum561
namespace FM06.Lower.C10.N561
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 561 = base := by
  unfold coreData; simp only [show 561<NP by decide,ite_true,FM06.LowerSum561.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 18788495≤q) (hi : q<19084216) :
    sumDiv q (wList anchor) 0 ≤ 1365222631673 ∨ Ankeny.Checker.checkGen q 561=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1365222631673) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact FM06.C10Pilot.Q18888870.fallback
    · exact FM06.C10Pilot.Q18888870.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N561
namespace FM06.LowerSum562
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 562 = (9158056829256889745930446219309542882861166451056025542999503225163382197851663456559032737937334125880366134840515855951100975533454784543357606594958875584600041277540346947270274457534663020566109306727415928185088733060081288441853622248949/1925084200044156936065631688268574947801530974162539720631699666510340401343809206703593172259976841980266658999528307914167670064020908289890450777087860840744801099676504209471463907301058644573593345287882418327493723414788651520000000000000 : Rat) := by
  rw [ces_terms_cap 562 700 (by decide), primes_eq, entries_eq]
  exact s_0_563
end FM06.LowerSum562
namespace FM06.Lower.C10.N562
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 562 = base := by
  unfold coreData; simp only [show 562<NP by decide,ite_true,FM06.LowerSum562.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 19084216≤q) (hi : q<19365682) :
    sumDiv q (wList anchor) 0 ≤ 1367344228565 ∨ Ankeny.Checker.checkGen q 562=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1367344228565) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N562
namespace FM06.LowerSum563
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 563 = (644733461896557933436015670542466474791440837578117501638922216979649537439346869059125234745054364010917222202136276399364952626455413779736783161362136184556558888181961646728063227072817360124920818293135474587744069350013388569353535636517489/135477800578107544375618830061900961951532742306688732839455864030665205744570572921765369497795870254361266127091804669459549780755471420901040473437558206667415377389733983741554272476312002111866631674634725189797370785315751350720000000000000 : Rat) := by
  rw [ces_terms_cap 563 700 (by decide), primes_eq, entries_eq]
  exact s_0_564
end FM06.LowerSum563
namespace FM06.Lower.C10.N563
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 563 = base := by
  unfold coreData; simp only [show 563<NP by decide,ite_true,FM06.LowerSum563.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 19365682≤q) (hi : q<19651298) :
    sumDiv q (wList anchor) 0 ≤ 1369325398561 ∨ Ankeny.Checker.checkGen q 563=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1369325398561) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact FM06.C10Pilot.Q19399380.fallback
    · exact FM06.C10Pilot.Q19399380.fallback
    · exact FM06.C10Pilot.Q19399380.fallback
    · exact FM06.C10Pilot.Q19399380.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N563
namespace FM06.LowerSum564
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 564 = (485017847896574923707859987369904356415902617055770140448818383998545679324506943540848005368064754925509808709765071024265190486267892732600549837216244392961365141942221074215622920256593806325871080802946227198035099438375619102065287940340312103/101879306034736873370465360206549523387552622214629927095270809751060234719917070837167557862342494431279672127573037111433581435128114508517582436025043771413896363797079955773648812902186625588123707019325313342727622830557445015741440000000000000 : Rat) := by
  rw [ces_terms_cap 564 700 (by decide), primes_eq, entries_eq]
  exact s_0_565
end FM06.LowerSum564
namespace FM06.Lower.C10.N564
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 564 = base := by
  unfold coreData; simp only [show 564<NP by decide,ite_true,FM06.LowerSum564.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 19651298≤q) (hi : q<19941126) :
    sumDiv q (wList anchor) 0 ≤ 1371348115638 ∨ Ankeny.Checker.checkGen q 564=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1371348115638) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N564
namespace FM06.LowerSum565
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 565 = (1290413567423363784202878437307780209969107023105044450444298647215135679321798683295520357134978851150861298990601355481611743011353773950120410038858350150572407288024379483948795693957148799074252037187200242846558365003560675711688110963366803/270955601156215088751237660123801923903065484613377465678911728061330411489141145843530738995591740508722532254183609338919099561510942841802080946875116413334830754779467967483108544952624004223733263349269450379594741570631502701440000000000000 : Rat) := by
  rw [ces_terms_cap 565 700 (by decide), primes_eq, entries_eq]
  exact s_0_566
end FM06.LowerSum565
namespace FM06.Lower.C10.N565
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 565 = base := by
  unfold coreData; simp only [show 565<NP by decide,ite_true,FM06.LowerSum565.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 19941126≤q) (hi : q<20254989) :
    sumDiv q (wList anchor) 0 ≤ 1373230072550 ∨ Ankeny.Checker.checkGen q 565=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1373230072550) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact FM06.C10Pilot.Q20030010.fallback
    · exact FM06.C10Pilot.Q20030010.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N565
namespace FM06.LowerSum566
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 566 = (5163537521862464244434365039596714506298494774028586701970529295797065714818884076414600674985363741429035722930967668959883278257441169362086491788590594209927721007450298272358337482591430625195040147117434159855535712342474451597947939774516037/1083822404624860355004950640495207695612261938453509862715646912245321645956564583374122955982366962034890129016734437355676398246043771367208323787500465653339323019117871869932434179810496016894933053397077801518378966282526010805760000000000000 : Rat) := by
  rw [ces_terms_cap 566 700 (by decide), primes_eq, entries_eq]
  exact s_0_567
end FM06.LowerSum566
namespace FM06.Lower.C10.N566
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 566 = base := by
  unfold coreData; simp only [show 566<NP by decide,ite_true,FM06.LowerSum566.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 20254989≤q) (hi : q<20553722) :
    sumDiv q (wList anchor) 0 ≤ 1375303695513 ∨ Ankeny.Checker.checkGen q 566=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1375303695513) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact FM06.C10Pilot.Q20281170.fallback
    · exact FM06.C10Pilot.Q20281170.fallback
    · exact FM06.C10Pilot.Q20281170.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N566
namespace FM06.LowerSum567
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 567 = (161419191598958739660559741871026099349631515210701041039821661162702367389093460662117061119840142840427794457622152660612066345996686209799921848372171588698442444306582892999634025680684699173995582148030363763406333854918097007300591768493341/33869450144526886093904707515475240487883185576672183209863966007666301436142643230441342374448967563590316531772951167364887445188867855225260118359389551666853844347433495935388568119078000527966657918658681297449342696328937837680000000000000 : Rat) := by
  rw [ces_terms_cap 567 700 (by decide), primes_eq, entries_eq]
  exact s_0_568
end FM06.LowerSum567
namespace FM06.Lower.C10.N567
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 567 = base := by
  unfold coreData; simp only [show 567<NP by decide,ite_true,FM06.LowerSum567.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 20553722≤q) (hi : q<20856861) :
    sumDiv q (wList anchor) 0 ≤ 1377316279564 ∨ Ankeny.Checker.checkGen q 567=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1377316279564) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N567
namespace FM06.LowerSum568
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 568 = (20669136530766619594736206342282075229820284379336192281251611682049326149492500797579154449824248068624011169713133627584484000491662305086469082263289340055422460061833881683210566963055891758912387054360972575832787533390333553496375635089509023/4335289618499441420019802561980830782449047753814039450862587648981286583826258333496491823929467848139560516066937749422705592984175085468833295150001862613357292076471487479729736719241984067579732213588311206073515865130104043223040000000000000 : Rat) := by
  rw [ces_terms_cap 568 700 (by decide), primes_eq, entries_eq]
  exact s_0_569
end FM06.LowerSum568
namespace FM06.Lower.C10.N568
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 568 = base := by
  unfold coreData; simp only [show 568<NP by decide,ite_true,FM06.LowerSum568.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 20856861≤q) (hi : q<21164469) :
    sumDiv q (wList anchor) 0 ≤ 1379285512710 ∨ Ankeny.Checker.checkGen q 568=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1379285512710) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact FM06.C10Pilot.Q20930910.fallback
    · exact FM06.C10Pilot.Q21111090.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N568
namespace FM06.LowerSum569
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 569 = (735311240591553148125971661175052954667311637937129729812233374391484218137039619064756976697926724948124317389858403089962031089467055013486859336477372817598859737015545596861610313889382519429535520236163322853316784504805194273127185829469345857/154173737057886385499454228610443294700844260745011777971300773266897004137321311984968990488491700349463120852630473713844967650499726476985384058771941239187518699469517273497888762078043058403304226845734317265989407953689325037119360000000000000 : Rat) := by
  rw [ces_terms_cap 569 700 (by decide), primes_eq, entries_eq]
  exact s_0_570
end FM06.LowerSum569
namespace FM06.Lower.C10.N569
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 569 = base := by
  unfold coreData; simp only [show 569<NP by decide,ite_true,FM06.LowerSum569.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 21164469≤q) (hi : q<21497589) :
    sumDiv q (wList anchor) 0 ≤ 1381193517099 ∨ Ankeny.Checker.checkGen q 569=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1381193517099) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact FM06.C10Pilot.Q21411390.fallback
    · exact FM06.C10Pilot.Q21411390.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N569
namespace FM06.LowerSum570
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 570 = (1471156797114233371783205498775949499757367041029952350228204357420040659886604015492771018537622872323377976635998244432255846870740144998322751422857231133240257321794405313735959876537996294190702584472598303908445434042733139620490783202605622089/308347474115772770998908457220886589401688521490023555942601546533794008274642623969937980976983400698926241705260947427689935300999452953970768117543882478375037398939034546995777524156086116806608453691468634531978815907378650074238720000000000000 : Rat) := by
  rw [ces_terms_cap 570 700 (by decide), primes_eq, entries_eq]
  exact s_0_571
end FM06.LowerSum570
namespace FM06.Lower.C10.N570
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 570 = base := by
  unfold coreData; simp only [show 570<NP by decide,ite_true,FM06.LowerSum570.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 21497589≤q) (hi : q<21793367) :
    sumDiv q (wList anchor) 0 ≤ 1383356844615 ∨ Ankeny.Checker.checkGen q 570=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1383356844615) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact FM06.C10Pilot.Q21637770.fallback
    · exact FM06.C10Pilot.Q21637770.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N570
namespace FM06.LowerSum571
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 571 = (420167278458519280632749259093686083655998891400846023366915693700668656015388745583032760825324730728842710087689567968197437026415128346369945348572996612733195483060965584215240861023599234133294762135004102524276647021123734042270377688517146798097/88033203860053126120188364536563121274182072885401725221612741535398189362410469143417293568928760899543442006852000490605476528435343818358654297558778447576073177397094363167294483146562586348286713528914295158879951941556604596195154560000000000000 : Rat) := by
  rw [ces_terms_cap 571 700 (by decide), primes_eq, entries_eq]
  exact s_0_572
end FM06.LowerSum571
namespace FM06.Lower.C10.N571
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 571 = base := by
  unfold coreData; simp only [show 571<NP by decide,ite_true,FM06.LowerSum571.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 21793367≤q) (hi : q<22114790) :
    sumDiv q (wList anchor) 0 ≤ 1385321063916 ∨ Ankeny.Checker.checkGen q 571=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1385321063916) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact FM06.C10Pilot.Q21951930.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N571
namespace FM06.LowerSum572
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 572 = (3362563765162171193622664408711391423631079161136074571319339028114115614055194867945966742494478932239168998765665513320458096975114430251213006007276051743817783333954311453991136710191378242537634197544797379790432974250599212624441323716371931348901/704265630880425008961506916292504970193456583083213801772901932283185514899283753147338348551430087196347536054816003924843812227482750546869234380470227580608585419176754905338355865172500690786293708231314361271039615532452836769561236480000000000000 : Rat) := by
  rw [ces_terms_cap 572 700 (by decide), primes_eq, entries_eq]
  exact s_0_573
end FM06.LowerSum572
namespace FM06.Lower.C10.N572
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 572 = base := by
  unfold coreData; simp only [show 572<NP by decide,ite_true,FM06.LowerSum572.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 22114790≤q) (hi : q<22462867) :
    sumDiv q (wList anchor) 0 ≤ 1387229092962 ∨ Ankeny.Checker.checkGen q 572=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1387229092962) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N572
namespace FM06.LowerSum573
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 573 = (6569892627028140582644556705476500322089576599383060219136033483781542599942896280223645771854550230803664358731986940853642324535294645510095469704551001676900316206578730075638907556525194316993084126031268618255615997730531066403761006525357094273/1375518810313330095627943195883798769909094888834401956587699086490596708787663580365895212014511889055366281357062507665710570756802247161853973399355913243376143396829599424488976299165040411691979898889285861857499249086821946815549290000000000000 : Rat) := by
  rw [ces_terms_cap 573 700 (by decide), primes_eq, entries_eq]
  exact s_0_574
end FM06.LowerSum573
namespace FM06.Lower.C10.N573
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 573 = base := by
  unfold coreData; simp only [show 573<NP by decide,ite_true,FM06.LowerSum573.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 22462867≤q) (hi : q<22794164) :
    sumDiv q (wList anchor) 0 ≤ 1389289671001 ∨ Ankeny.Checker.checkGen q 573=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1389289671001) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N573
namespace FM06.LowerSum574
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 574 = (1682501014826875975954438061209783643440527847274716633191501737451666857458295133927431731028187376118211674669642968554402708829240200120771513592267254127579130895314126200050827603115681586370034264914176675138145937830175796736375558305750506138763/352132815440212504480753458146252485096728291541606900886450966141592757449641876573669174275715043598173768027408001962421906113741375273434617190235113790304292709588377452669177932586250345393146854115657180635519807766226418384780618240000000000000 : Rat) := by
  rw [ces_terms_cap 574 700 (by decide), primes_eq, entries_eq]
  exact s_0_575
end FM06.LowerSum574
namespace FM06.Lower.C10.N574
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 574 = base := by
  unfold coreData; simp only [show 574<NP by decide,ite_true,FM06.LowerSum574.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 22794164≤q) (hi : q<23130349) :
    sumDiv q (wList anchor) 0 ≤ 1391289010052 ∨ Ankeny.Checker.checkGen q 574=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1391289010052) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact FM06.C10Pilot.Q23130030.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N574
namespace FM06.LowerSum575
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 575 = (420776850151195536786404417502562931923065285417857546730094571706768100635521410519671946190677758055469167420466272835006619319362803816548179714739839306295516819178259182749143485532710763992051222540086996514744233545193771123793150612960869392427/88033203860053126120188364536563121274182072885401725221612741535398189362410469143417293568928760899543442006852000490605476528435343818358654297558778447576073177397094363167294483146562586348286713528914295158879951941556604596195154560000000000000 : Rat) := by
  rw [ces_terms_cap 575 700 (by decide), primes_eq, entries_eq]
  exact s_0_576
end FM06.LowerSum575
namespace FM06.Lower.C10.N575
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 575 = base := by
  unfold coreData; simp only [show 575<NP by decide,ite_true,FM06.LowerSum575.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 23130349≤q) (hi : q<23471492) :
    sumDiv q (wList anchor) 0 ≤ 1393244784384 ∨ Ankeny.Checker.checkGen q 575=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1393244784384) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact FM06.C10Pilot.Q23393370.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N575
namespace FM06.LowerSum576
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 576 = (53878773788048481056645159632076315306179851588136520417028501808548693707907615639785841048163229620183592715209432838377960777838056815933265438102325385540497568572760211212049166070114904654835330867981265135473761444076135546820495686228844926750791/11268250094086800143384110660680079523095305329331420828366430916530968238388540050357413576822881395141560576877056062797500995639724008749907750087523641289737366706828078485413693842760011052580699331701029780336633848519245388312979783680000000000000 : Rat) := by
  rw [ces_terms_cap 576 700 (by decide), primes_eq, entries_eq]
  exact s_0_577
end FM06.LowerSum576
namespace FM06.Lower.C10.N576
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 576 = base := by
  unfold coreData; simp only [show 576<NP by decide,ite_true,FM06.LowerSum576.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 23471492≤q) (hi : q<23817667) :
    sumDiv q (wList anchor) 0 ≤ 1395295448055 ∨ Ankeny.Checker.checkGen q 576=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1395295448055) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact FM06.C10Pilot.Q23483460.fallback
    · exact FM06.C10Pilot.Q23483460.fallback
    · exact FM06.C10Pilot.Q23483460.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N576
namespace FM06.LowerSum577
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 577 = (121481137627749447928811948312356575949928062588980297191726068772773292752871864854630600186914677849878781585058394332636420445954449574442092803472760434372277973063671435413842495224862726299044262425640681611642959354099400762601699786803552220055797/25397579313625326885674343168798460487601528027438397726435275932962377631055420347875889194635947519518283018976802141539679978453596691596471764845707582125697111679061723773764458387783306161480716853091774153336866135139080426002302090560000000000000 : Rat) := by
  rw [ces_terms_cap 577 700 (by decide), primes_eq, entries_eq]
  exact s_0_578
end FM06.LowerSum577
namespace FM06.Lower.C10.N577
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 577 = base := by
  unfold coreData; simp only [show 577<NP by decide,ite_true,FM06.LowerSum577.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 23817667≤q) (hi : q<24168946) :
    sumDiv q (wList anchor) 0 ≤ 1397284838007 ∨ Ankeny.Checker.checkGen q 577=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1397284838007) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact FM06.C10Pilot.Q23993970.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N577
namespace FM06.LowerSum578
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 578 = (972199233022061820729888536774026992074840022623299926028314609891188559936655580381651448445488832081577132257565363176477093418056762464746953645551560694378780494697796841881195906439217782913609459445436085508192273736475124365957992164518539118351001/203180634509002615085394745350387683900812224219507181811482207463699021048443362783007113557087580156146264151814417132317439827628773532771774118765660657005576893432493790190115667102266449291845734824734193226694929081112643408018416724480000000000000 : Rat) := by
  rw [ces_terms_cap 578 700 (by decide), primes_eq, entries_eq]
  exact s_0_579
end FM06.LowerSum578
namespace FM06.Lower.C10.N578
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 578 = base := by
  unfold coreData; simp only [show 578<NP by decide,ite_true,FM06.LowerSum578.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 24168946≤q) (hi : q<24549355) :
    sumDiv q (wList anchor) 0 ≤ 1399137163986 ∨ Ankeny.Checker.checkGen q 578=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1399137163986) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact FM06.C10Pilot.Q24534510.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N578
namespace FM06.LowerSum579
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 579 = (243137038896291888222951293221475495791730193973144068502471569766447519835715597043270390302325965859785280264730574953608723321566441353032287579200061311588702559675624267419846938638069694495571770190918276566548518160985496479653710158159859314782469/50795158627250653771348686337596920975203056054876795452870551865924755262110840695751778389271895039036566037953604283079359956907193383192943529691415164251394223358123447547528916775566612322961433706183548306673732270278160852004604181120000000000000 : Rat) := by
  rw [ces_terms_cap 579 700 (by decide), primes_eq, entries_eq]
  exact s_0_580
end FM06.LowerSum579
namespace FM06.Lower.C10.N579
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 579 = base := by
  unfold coreData; simp only [show 579<NP by decide,ite_true,FM06.LowerSum579.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 24549355≤q) (hi : q<24887122) :
    sumDiv q (wList anchor) 0 ≤ 1401321804690 ∨ Ankeny.Checker.checkGen q 579=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1401321804690) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N579
namespace FM06.LowerSum580
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 580 = (1945791749934042392644257986022368603751850777266675751927870574624406635295336965668392795444418375584047709452962907824523608378823957388351092619744420392854948725800569076142757882240244642687662661947832412525922765179317923483559537867257768054019027/406361269018005230170789490700775367801624448439014363622964414927398042096886725566014227114175160312292528303628834264634879655257547065543548237531321314011153786864987580380231334204532898583691469649468386453389858162225286816036833448960000000000000 : Rat) := by
  rw [ces_terms_cap 580 700 (by decide), primes_eq, entries_eq]
  exact s_0_581
end FM06.LowerSum580
namespace FM06.Lower.C10.N580
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 580 = base := by
  unfold coreData; simp only [show 580<NP by decide,ite_true,FM06.LowerSum580.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 24887122≤q) (hi : q<25254176) :
    sumDiv q (wList anchor) 0 ≤ 1403265864177 ∨ Ankeny.Checker.checkGen q 580=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1403265864177) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N580
namespace FM06.LowerSum581
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 581 = (60827649836266412931294582271088268279090611184689143014892510510226268559786802639356023818586028496932547589242951263518275564433091341611537831973367236469065741475428599485631891331064165265393731085152331189426509869100902084077725821505085122449961/12698789656812663442837171584399230243800764013719198863217637966481188815527710173937944597317973759759141509488401070769839989226798345798235882422853791062848555839530861886882229193891653080740358426545887076668433067569540213001151045280000000000000 : Rat) := by
  rw [ces_terms_cap 581 700 (by decide), primes_eq, entries_eq]
  exact s_0_582
end FM06.LowerSum581
namespace FM06.Lower.C10.N581
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 581 = base := by
  unfold coreData; simp only [show 581<NP by decide,ite_true,FM06.LowerSum581.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 25254176≤q) (hi : q<25651668) :
    sumDiv q (wList anchor) 0 ≤ 1405148435982 ∨ Ankeny.Checker.checkGen q 581=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1405148435982) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact FM06.C10Pilot.Q25555530.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N581
namespace FM06.LowerSum582
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 582 = (973587728994833084796897006250148090647450030478358382944671973823108008295375454685692928103556895009615273260903275983195760934847227801752396069283439426984424630634026614356474807177790402465254426753059693885395308564126758998180090192298608008460751/203180634509002615085394745350387683900812224219507181811482207463699021048443362783007113557087580156146264151814417132317439827628773532771774118765660657005576893432493790190115667102266449291845734824734193226694929081112643408018416724480000000000000 : Rat) := by
  rw [ces_terms_cap 582 700 (by decide), primes_eq, entries_eq]
  exact s_0_583
end FM06.LowerSum582
namespace FM06.Lower.C10.N582
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 582 = base := by
  unfold coreData; simp only [show 582<NP by decide,ite_true,FM06.LowerSum582.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 25651668≤q) (hi : q<26004602) :
    sumDiv q (wList anchor) 0 ≤ 1407283081330 ∨ Ankeny.Checker.checkGen q 582=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1407283081330) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N582
namespace FM06.LowerSum583
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 583 = (243482968984585392836309467617125143907034954504261957238918267507304600825059567718135922339178604152533111357671071311652648405313960570162492855326544452312793798157128095322685511895958639863831916197678135911531433715901184262562215157428948723650719/50795158627250653771348686337596920975203056054876795452870551865924755262110840695751778389271895039036566037953604283079359956907193383192943529691415164251394223358123447547528916775566612322961433706183548306673732270278160852004604181120000000000000 : Rat) := by
  rw [ces_terms_cap 583 700 (by decide), primes_eq, entries_eq]
  exact s_0_584
end FM06.LowerSum583
namespace FM06.Lower.C10.N583
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 583 = base := by
  unfold coreData; simp only [show 583<NP by decide,ite_true,FM06.LowerSum583.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 26004602≤q) (hi : q<26388138) :
    sumDiv q (wList anchor) 0 ≤ 1409257698498 ∨ Ankeny.Checker.checkGen q 583=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1409257698498) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact FM06.C10Pilot.Q26246220.fallback
    · exact FM06.C10Pilot.Q26246220.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N583
namespace FM06.LowerSum584
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 584 = (3897099377185708334498310269374558098805445959379953354030929526637121900138145953495292175573006142957659879002275136817315200673309763826150494280274257390972158490245492787873540340447103301987219046408836192123852994976995545641433965769389225932758879/812722538036010460341578981401550735603248896878028727245928829854796084193773451132028454228350320624585056607257668529269759310515094131087096475062642628022307573729975160760462668409065797167382939298936772906779716324450573632073666897920000000000000 : Rat) := by
  rw [ces_terms_cap 584 700 (by decide), primes_eq, entries_eq]
  exact s_0_585
end FM06.LowerSum584
namespace FM06.Lower.C10.N584
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 584 = base := by
  unfold coreData; simp only [show 584<NP by decide,ite_true,FM06.LowerSum584.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 26388138≤q) (hi : q<26803479) :
    sumDiv q (wList anchor) 0 ≤ 1411089640413 ∨ Ankeny.Checker.checkGen q 584=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1411089640413) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N584
namespace FM06.LowerSum585
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 585 = (121827080014139678969921564139793831038458270563035789550400432040813090965021304808105201788964377961523390808242607190573090281071430552909617733166363567386845115779756661488583582407944148721754686533845033152665335706795114877564878687507979818122247/25397579313625326885674343168798460487601528027438397726435275932962377631055420347875889194635947519518283018976802141539679978453596691596471764845707582125697111679061723773764458387783306161480716853091774153336866135139080426002302090560000000000000 : Rat) := by
  rw [ces_terms_cap 585 700 (by decide), primes_eq, entries_eq]
  exact s_0_586
end FM06.LowerSum585
namespace FM06.Lower.C10.N585
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 585 = base := by
  unfold coreData; simp only [show 585<NP by decide,ite_true,FM06.LowerSum585.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 26803479≤q) (hi : q<27172262) :
    sumDiv q (wList anchor) 0 ≤ 1413255350355 ∨ Ankeny.Checker.checkGen q 585=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1413255350355) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact FM06.C10Pilot.Q27057030.fallback
    · exact Q26816790.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N585
namespace FM06.LowerSum586
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 586 = (974957269391184263347632322559359686167874236178398976967973264527287942000733965518006879029091605542731391861465244587774924458234410335522269313169149166653472942188874410415708944766348378746569769933616768359837892404370180188324070840859836367647501/203180634509002615085394745350387683900812224219507181811482207463699021048443362783007113557087580156146264151814417132317439827628773532771774118765660657005576893432493790190115667102266449291845734824734193226694929081112643408018416724480000000000000 : Rat) := by
  rw [ces_terms_cap 586 700 (by decide), primes_eq, entries_eq]
  exact s_0_587
end FM06.LowerSum586
namespace FM06.Lower.C10.N586
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 586 = base := by
  unfold coreData; simp only [show 586<NP by decide,ite_true,FM06.LowerSum586.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 27172262≤q) (hi : q<27599946) :
    sumDiv q (wList anchor) 0 ≤ 1415080570304 ∨ Ankeny.Checker.checkGen q 586=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1415080570304) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N586
namespace FM06.LowerSum587
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 587 = (143124796315073564766048040466333605732190974641519026477647661018744050577140125271292929462435518209037930569765466251247537237409108481403772160953915331986858786599024908310159929399245420968291959345951024340814059697530178388428044691987595668517688803/29816758114196133763781678880169392612444193904212678930835013945297831338859063488406293914502602387914464264278765714167584294704522515934257851928860701415568409111218463710399474147257601433578361585529742856017480842653280420126702654317440000000000000 : Rat) := by
  rw [ces_terms_cap 587 700 (by decide), primes_eq, entries_eq]
  exact s_0_588
end FM06.LowerSum587
namespace FM06.Lower.C10.N587
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 587 = base := by
  unfold coreData; simp only [show 587<NP by decide,ite_true,FM06.LowerSum587.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 27599946≤q) (hi : q<27979687) :
    sumDiv q (wList anchor) 0 ≤ 1417240009012 ∨ Ankeny.Checker.checkGen q 587=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1417240009012) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N587
namespace FM06.LowerSum588
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 588 = (71587497280359805538842216759862975607882590056256814199480515973694984856885500115019242025116830997703772190199733482004664958074297891134271086564094813703719777219295039962179906822017484859509038992835026783048361022627809207183985085596845651814670589/14908379057098066881890839440084696306222096952106339465417506972648915669429531744203146957251301193957232132139382857083792147352261257967128925964430350707784204555609231855199737073628800716789180792764871428008740421326640210063351327158720000000000000 : Rat) := by
  rw [ces_terms_cap 588 700 (by decide), primes_eq, entries_eq]
  exact s_0_589
end FM06.LowerSum588
namespace FM06.Lower.C10.N588
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 588 = base := by
  unfold coreData; simp only [show 588<NP by decide,ite_true,FM06.LowerSum588.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 27979687≤q) (hi : q<28392351) :
    sumDiv q (wList anchor) 0 ≤ 1419162524434 ∨ Ankeny.Checker.checkGen q 588=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1419162524434) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N588
namespace FM06.LowerSum589
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 589 = (143225022353918641951929871078879273454912987602282442198300503484088024948409919755986939980687839249395597532932842886574987475435656980244127906823094570381770472472248408850565810336210632056329167360058967242227321023379274263649356005309104101270325803/29816758114196133763781678880169392612444193904212678930835013945297831338859063488406293914502602387914464264278765714167584294704522515934257851928860701415568409111218463710399474147257601433578361585529742856017480842653280420126702654317440000000000000 : Rat) := by
  rw [ces_terms_cap 589 700 (by decide), primes_eq, entries_eq]
  exact s_0_590
end FM06.LowerSum589
namespace FM06.Lower.C10.N589
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 589 = base := by
  unfold coreData; simp only [show 589<NP by decide,ite_true,FM06.LowerSum589.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 28392351≤q) (hi : q<28811101) :
    sumDiv q (wList anchor) 0 ≤ 1421221584702 ∨ Ankeny.Checker.checkGen q 589=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1421221584702) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N589
namespace FM06.LowerSum590
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 590 = (143274880561378015094398205459865974262741649981916446459337129354559985080558537859813536738496409122861657284949156517877710602318355258904542163454626954227374845021046879034649074836209427741649371685721138838099850174458443143950126972190227364004052853/29816758114196133763781678880169392612444193904212678930835013945297831338859063488406293914502602387914464264278765714167584294704522515934257851928860701415568409111218463710399474147257601433578361585529742856017480842653280420126702654317440000000000000 : Rat) := by
  rw [ces_terms_cap 590 700 (by decide), primes_eq, entries_eq]
  exact s_0_591
end FM06.LowerSum590
namespace FM06.Lower.C10.N590
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 590 = base := by
  unfold coreData; simp only [show 590<NP by decide,ite_true,FM06.LowerSum590.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 28811101≤q) (hi : q<29236028) :
    sumDiv q (wList anchor) 0 ≤ 1423137519799 ∨ Ankeny.Checker.checkGen q 590=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1423137519799) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact FM06.C10Pilot.Q29099070.fallback
    · exact FM06.C10Pilot.Q29099070.fallback
    · exact FM06.C10Pilot.Q29099070.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N590
namespace FM06.LowerSum591
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 591 = (143324570043939048564641604699123447656669030932177746814245035678938977496523911909143258380373308709107865734928189900005128405590621394489963478439352121883992400742269043059056930657697229194531944186254166029248614421473046308919930863041296064088934803/29816758114196133763781678880169392612444193904212678930835013945297831338859063488406293914502602387914464264278765714167584294704522515934257851928860701415568409111218463710399474147257601433578361585529742856017480842653280420126702654317440000000000000 : Rat) := by
  rw [ces_terms_cap 591 700 (by decide), primes_eq, entries_eq]
  exact s_0_592
end FM06.LowerSum591
namespace FM06.Lower.C10.N591
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 591 = base := by
  unfold coreData; simp only [show 591<NP by decide,ite_true,FM06.LowerSum591.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 29236028≤q) (hi : q<29667222) :
    sumDiv q (wList anchor) 0 ≤ 1425090969820 ∨ Ankeny.Checker.checkGen q 591=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1425090969820) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact FM06.C10Pilot.Q29609580.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N591
namespace FM06.LowerSum592
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 592 = (573496366626506260119671861709749934561927169408806711644788688198077568941633287427819896823570064268088645274088635920663598108380303280631465912683002061302215264290164528820015796513747044191646140091736164406033450292234184339275563287314714885072498337/119267032456784535055126715520677570449776775616850715723340055781191325355436253953625175658010409551657857057115062856670337178818090063737031407715442805662273636444873854841597896589030405734313446342118971424069923370613121680506810617269760000000000000 : Rat) := by
  rw [ces_terms_cap 592 700 (by decide), primes_eq, entries_eq]
  exact s_0_593
end FM06.LowerSum592
namespace FM06.Lower.C10.N592
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 592 = base := by
  unfold coreData; simp only [show 592<NP by decide,ite_true,FM06.LowerSum592.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 29667222≤q) (hi : q<30104777) :
    sumDiv q (wList anchor) 0 ≤ 1427099624417 ∨ Ankeny.Checker.checkGen q 592=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1427099624417) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N592
namespace FM06.LowerSum593
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 593 = (85050103625477875293719682688904023065239044864089738279638635620378024706277821140331023756976113576271490351787676001613394152376512526923345494396511506112016209391207696082822029749370062626758878453077692540899970163410748195853887592987749632104899039179/17681337561718307321922535575940449819179406985198118605985163269561613983943424648624932291300043216033277308717308068501377486759781851949014906193814395939432066602952548980266888169323757650111968420219137513618366139693395289135134674010241920000000000000 : Rat) := by
  rw [ces_terms_cap 593 700 (by decide), primes_eq, entries_eq]
  exact s_0_594
end FM06.LowerSum593
namespace FM06.Lower.C10.N593
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 593 = base := by
  unfold coreData; simp only [show 593<NP by decide,ite_true,FM06.LowerSum593.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 30104777≤q) (hi : q<30548784) :
    sumDiv q (wList anchor) 0 ≤ 1429046636414 ∨ Ankeny.Checker.checkGen q 593=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1429046636414) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N593
namespace FM06.LowerSum594
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 594 = (85079592837297049491730144007109991998077141314007980635167802363885947284264040162742429862284728314195843810611583111272549415034476902664245767503278116939543029033072803039925215824672033277329585124140090616959449612799094167509538055229919737393707912679/17681337561718307321922535575940449819179406985198118605985163269561613983943424648624932291300043216033277308717308068501377486759781851949014906193814395939432066602952548980266888169323757650111968420219137513618366139693395289135134674010241920000000000000 : Rat) := by
  rw [ces_terms_cap 594 700 (by decide), primes_eq, entries_eq]
  exact s_0_595
end FM06.LowerSum594
namespace FM06.Lower.C10.N594
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 594 = base := by
  unfold coreData; simp only [show 594<NP by decide,ite_true,FM06.LowerSum594.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 30548784≤q) (hi : q<30999341) :
    sumDiv q (wList anchor) 0 ≤ 1431053730834 ∨ Ankeny.Checker.checkGen q 594=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1431053730834) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N594
namespace FM06.LowerSum595
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 595 = (85108982925715150835293511337691739186603176935523136461770820647751826425013330717851612753793986363925493560330199776865623483532246440167361501876912739159246229113116514679525534047620047724032827234963623489401922408576050740941135910876317842328604823579/17681337561718307321922535575940449819179406985198118605985163269561613983943424648624932291300043216033277308717308068501377486759781851949014906193814395939432066602952548980266888169323757650111968420219137513618366139693395289135134674010241920000000000000 : Rat) := by
  rw [ces_terms_cap 595 700 (by decide), primes_eq, entries_eq]
  exact s_0_596
end FM06.LowerSum595
namespace FM06.Lower.C10.N595
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 595 = base := by
  unfold coreData; simp only [show 595<NP by decide,ite_true,FM06.LowerSum595.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 30999341≤q) (hi : q<31425853) :
    sumDiv q (wList anchor) 0 ≤ 1433098661716 ∨ Ankeny.Checker.checkGen q 595=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1433098661716) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N595
namespace FM06.LowerSum596
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 596 = (85138274389675473315287874079915829505369058075086899148016110682342987850525207546265798387278045561139272002163854641567445625625661046336574163316407647881567874830475515877382227041631995008163239674274325714621433886246373231911553907946721322750297382429/17681337561718307321922535575940449819179406985198118605985163269561613983943424648624932291300043216033277308717308068501377486759781851949014906193814395939432066602952548980266888169323757650111968420219137513618366139693395289135134674010241920000000000000 : Rat) := by
  rw [ces_terms_cap 596 700 (by decide), primes_eq, entries_eq]
  exact s_0_597
end FM06.LowerSum596
namespace FM06.Lower.C10.N596
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 596 = base := by
  unfold coreData; simp only [show 596<NP by decide,ite_true,FM06.LowerSum596.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 31425853≤q) (hi : q<31889346) :
    sumDiv q (wList anchor) 0 ≤ 1435099432605 ∨ Ankeny.Checker.checkGen q 596=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1435099432605) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact FM06.C10Pilot.Q31651620.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N596
namespace FM06.LowerSum597
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 597 = (85167467724778307277761317683975014998946443800447768156920545473937193961378753129023655090666680774442786529619507312417670373608209941932355626560125354229610386056319076535212599456099513658175962289667739155166843147911100002644215060805833669234228827179/17681337561718307321922535575940449819179406985198118605985163269561613983943424648624932291300043216033277308717308068501377486759781851949014906193814395939432066602952548980266888169323757650111968420219137513618366139693395289135134674010241920000000000000 : Rat) := by
  rw [ces_terms_cap 597 700 (by decide), primes_eq, entries_eq]
  exact s_0_598
end FM06.LowerSum597
namespace FM06.Lower.C10.N597
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 597 = base := by
  unfold coreData; simp only [show 597<NP by decide,ite_true,FM06.LowerSum597.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 31889346≤q) (hi : q<32359674) :
    sumDiv q (wList anchor) 0 ≤ 1437038473868 ∨ Ankeny.Checker.checkGen q 597=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1437038473868) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N597
namespace FM06.LowerSum598
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 598 = (85196563423308890959423813316114270106257684423048232921648042356529412760824761770033157758258029582350637128889689572997493032132623222492699693605703536476154427344952458060408087681889883416382622287618365259790695856861229024979777012484815205194802641679/17681337561718307321922535575940449819179406985198118605985163269561613983943424648624932291300043216033277308717308068501377486759781851949014906193814395939432066602952548980266888169323757650111968420219137513618366139693395289135134674010241920000000000000 : Rat) := by
  rw [ces_terms_cap 598 700 (by decide), primes_eq, entries_eq]
  exact s_0_599
end FM06.LowerSum598
namespace FM06.Lower.C10.N598
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 598 = base := by
  unfold coreData; simp only [show 598<NP by decide,ite_true,FM06.LowerSum598.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 32359674≤q) (hi : q<32836938) :
    sumDiv q (wList anchor) 0 ≤ 1438933214638 ∨ Ankeny.Checker.checkGen q 598=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1438933214638) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N598
namespace FM06.LowerSum599
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 599 = (51050111622584784142647374068739583092713163621098368984609493010468672867003299458932534589748594958149018447969222863791652453386516038767652524496026593150403294628940651148726150992248890912062566769059924575075066885503103212297216915630756284880149349622221/10591121199469266085831598809988329441688464784133673044985112798467406776382111364526334442488725886403933107921667533032325114569109329317459928810094823167719807895168576839179866013424930832417069083711263370657401317676343778191945669732134910080000000000000 : Rat) := by
  rw [ces_terms_cap 599 700 (by decide), primes_eq, entries_eq]
  exact s_0_600
end FM06.LowerSum599
namespace FM06.Lower.C10.N599
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 599 = base := by
  unfold coreData; simp only [show 599<NP by decide,ite_true,FM06.LowerSum599.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 32836938≤q) (hi : q<33288734) :
    sumDiv q (wList anchor) 0 ≤ 1441065307969 ∨ Ankeny.Checker.checkGen q 599=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1441065307969) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q33093060.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N599
namespace FM06.LowerSum600
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 600 = (817081796777417472774908287422394319653196130678246020904961292442534369310061800695660141112334395542239007316907945453745105472801373295871892192559046904478349253952487294308682025061831731922263479892356070074864673811656884180190501961115364868216060041555561/169457939191508257373305580959813271067015436546138768719761804775478508422113781832421351079819614182462929726746680528517201833105749269079358860961517170683516926322697229426877856214798893318673105339380213930518421082821500451071130715714158561280000000000000 : Rat) := by
  rw [ces_terms_cap 600 700 (by decide), primes_eq, entries_eq]
  exact s_0_601
end FM06.LowerSum600
namespace FM06.Lower.C10.N600
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 600 = base := by
  unfold coreData; simp only [show 600<NP by decide,ite_true,FM06.LowerSum600.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 33288734≤q) (hi : q<33554432) :
    sumDiv q (wList anchor) 0 ≤ 1443956601667 ∨ Ankeny.Checker.checkGen q 600=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1443956601667) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C10.N600
namespace FM06.Lower.C10
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem push {p : Nat × Nat} {xs : BlockList} (h : blockOK 1024 p.1 p.2 = true) (ht : accepted 1024 xs) : accepted 1024 (p::xs) := by
  intro z hz; rcases List.mem_cons.mp hz with rfl|hm; exact h; exact ht z hm
theorem join {xs ys : BlockList} (a : accepted 1024 xs) (b : accepted 1024 ys) : accepted 1024 (xs++ys) := by
  intro z hz; exact (List.mem_append.mp hz).elim (a z) (b z)
def part0 : BlockList := N553.blocks
theorem partOK0 : accepted 1024 part0 := N553.all_blocks
def part1 : BlockList := N554.blocks
theorem partOK1 : accepted 1024 part1 := N554.all_blocks
def part2 : BlockList := N555.blocks
theorem partOK2 : accepted 1024 part2 := N555.all_blocks
def part3 : BlockList := N556.blocks
theorem partOK3 : accepted 1024 part3 := N556.all_blocks
def part4 : BlockList := N557.blocks
theorem partOK4 : accepted 1024 part4 := N557.all_blocks
def part5 : BlockList := N558.blocks
theorem partOK5 : accepted 1024 part5 := N558.all_blocks
def part6 : BlockList := N559.blocks
theorem partOK6 : accepted 1024 part6 := N559.all_blocks
def part7 : BlockList := N560.blocks
theorem partOK7 : accepted 1024 part7 := N560.all_blocks
def part8 : BlockList := N561.blocks
theorem partOK8 : accepted 1024 part8 := N561.all_blocks
def part9 : BlockList := N562.blocks
theorem partOK9 : accepted 1024 part9 := N562.all_blocks
def part10 : BlockList := N563.blocks
theorem partOK10 : accepted 1024 part10 := N563.all_blocks
def part11 : BlockList := N564.blocks
theorem partOK11 : accepted 1024 part11 := N564.all_blocks
def part12 : BlockList := N565.blocks
theorem partOK12 : accepted 1024 part12 := N565.all_blocks
def part13 : BlockList := N566.blocks
theorem partOK13 : accepted 1024 part13 := N566.all_blocks
def part14 : BlockList := N567.blocks
theorem partOK14 : accepted 1024 part14 := N567.all_blocks
def part15 : BlockList := N568.blocks
theorem partOK15 : accepted 1024 part15 := N568.all_blocks
def part16 : BlockList := N569.blocks
theorem partOK16 : accepted 1024 part16 := N569.all_blocks
def part17 : BlockList := N570.blocks
theorem partOK17 : accepted 1024 part17 := N570.all_blocks
def part18 : BlockList := N571.blocks
theorem partOK18 : accepted 1024 part18 := N571.all_blocks
def part19 : BlockList := N572.blocks
theorem partOK19 : accepted 1024 part19 := N572.all_blocks
def part20 : BlockList := N573.blocks
theorem partOK20 : accepted 1024 part20 := N573.all_blocks
def part21 : BlockList := N574.blocks
theorem partOK21 : accepted 1024 part21 := N574.all_blocks
def part22 : BlockList := N575.blocks
theorem partOK22 : accepted 1024 part22 := N575.all_blocks
def part23 : BlockList := N576.blocks
theorem partOK23 : accepted 1024 part23 := N576.all_blocks
def part24 : BlockList := N577.blocks
theorem partOK24 : accepted 1024 part24 := N577.all_blocks
def part25 : BlockList := N578.blocks
theorem partOK25 : accepted 1024 part25 := N578.all_blocks
def part26 : BlockList := N579.blocks
theorem partOK26 : accepted 1024 part26 := N579.all_blocks
def part27 : BlockList := N580.blocks
theorem partOK27 : accepted 1024 part27 := N580.all_blocks
def part28 : BlockList := N581.blocks
theorem partOK28 : accepted 1024 part28 := N581.all_blocks
def part29 : BlockList := N582.blocks
theorem partOK29 : accepted 1024 part29 := N582.all_blocks
def part30 : BlockList := N583.blocks
theorem partOK30 : accepted 1024 part30 := N583.all_blocks
def part31 : BlockList := N584.blocks
theorem partOK31 : accepted 1024 part31 := N584.all_blocks
def part32 : BlockList := N585.blocks
theorem partOK32 : accepted 1024 part32 := N585.all_blocks
def part33 : BlockList := N586.blocks
theorem partOK33 : accepted 1024 part33 := N586.all_blocks
def part34 : BlockList := N587.blocks
theorem partOK34 : accepted 1024 part34 := N587.all_blocks
def part35 : BlockList := N588.blocks
theorem partOK35 : accepted 1024 part35 := N588.all_blocks
def part36 : BlockList := N589.blocks
theorem partOK36 : accepted 1024 part36 := N589.all_blocks
def part37 : BlockList := N590.blocks
theorem partOK37 : accepted 1024 part37 := N590.all_blocks
def part38 : BlockList := N591.blocks
theorem partOK38 : accepted 1024 part38 := N591.all_blocks
def part39 : BlockList := N592.blocks
theorem partOK39 : accepted 1024 part39 := N592.all_blocks
def part40 : BlockList := N593.blocks
theorem partOK40 : accepted 1024 part40 := N593.all_blocks
def part41 : BlockList := N594.blocks
theorem partOK41 : accepted 1024 part41 := N594.all_blocks
def part42 : BlockList := N595.blocks
theorem partOK42 : accepted 1024 part42 := N595.all_blocks
def part43 : BlockList := N596.blocks
theorem partOK43 : accepted 1024 part43 := N596.all_blocks
def part44 : BlockList := N597.blocks
theorem partOK44 : accepted 1024 part44 := N597.all_blocks
def part45 : BlockList := N598.blocks
theorem partOK45 : accepted 1024 part45 := N598.all_blocks
def part46 : BlockList := N599.blocks
theorem partOK46 : accepted 1024 part46 := N599.all_blocks
def part47 : BlockList := N600.blocks
theorem partOK47 : accepted 1024 part47 := N600.all_blocks
def schedule : BlockList := (((((part0 ++ (part1 ++ part2)) ++ (part3 ++ (part4 ++ part5))) ++ ((part6 ++ (part7 ++ part8)) ++ (part9 ++ (part10 ++ part11)))) ++ (((part12 ++ (part13 ++ part14)) ++ (part15 ++ (part16 ++ part17))) ++ ((part18 ++ (part19 ++ part20)) ++ (part21 ++ (part22 ++ part23))))) ++ ((((part24 ++ (part25 ++ part26)) ++ (part27 ++ (part28 ++ part29))) ++ ((part30 ++ (part31 ++ part32)) ++ (part33 ++ (part34 ++ part35)))) ++ (((part36 ++ (part37 ++ part38)) ++ (part39 ++ (part40 ++ part41))) ++ ((part42 ++ (part43 ++ part44)) ++ (part45 ++ (part46 ++ part47))))))
theorem all_blocks : accepted 1024 schedule := (join (join (join (join (join partOK0 (join partOK1 partOK2)) (join partOK3 (join partOK4 partOK5))) (join (join partOK6 (join partOK7 partOK8)) (join partOK9 (join partOK10 partOK11)))) (join (join (join partOK12 (join partOK13 partOK14)) (join partOK15 (join partOK16 partOK17))) (join (join partOK18 (join partOK19 partOK20)) (join partOK21 (join partOK22 partOK23))))) (join (join (join (join partOK24 (join partOK25 partOK26)) (join partOK27 (join partOK28 partOK29))) (join (join partOK30 (join partOK31 partOK32)) (join partOK33 (join partOK34 partOK35)))) (join (join (join partOK36 (join partOK37 partOK38)) (join partOK39 (join partOK40 partOK41))) (join (join partOK42 (join partOK43 partOK44)) (join partOK45 (join partOK46 partOK47))))))
theorem row_count : schedule.length = 711 := by decide +kernel
theorem closed : checkChunk 1024 10 16777216 33554432 = true :=
  chunk_of_linked _ _ _ _ schedule (by decide) (by decide) (by decide +kernel) all_blocks (by rw [row_count]; decide)
theorem sound : ∀ q : Nat, 16777216 ≤ q → q < 33554432 → LLS.Good2 q := checkChunk_sound closed
#check closed
#check sound
#print axioms all_blocks
#print axioms row_count
#print axioms closed
#print axioms sound
end FM06.Lower.C10
namespace FM06.LowerSum9_508
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 508 = (17050251251737784681119213961523814124407121495320435812288792727491742582934911395085175694367453100097948567707504806723783573739666847480657352132089254780688479034104547712015163472538047133085306920936815428688779781981961/3661212297758873381381248607892058085354338181013032531718726319885803565867929605969607593773706810929609586569833090663992968543807529339235588714976192234591582237543116850768236569312029618977272336667658145280000000000000 : Rat) := by
  rw [ces_terms_cap 508 700 (by decide), primes_eq, entries_eq]
  exact s_0_509
end FM06.LowerSum9_508
namespace FM06.Lower.C9.N508
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 508 = base := by
  unfold coreData; simp only [show 508<NP by decide,ite_true,FM06.LowerSum9_508.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 8388608≤q) (hi : q<8487440) :
    sumDiv q (wList anchor) 0 ≤ 1258295310097 ∨ Ankeny.Checker.checkGen q 508=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1258295310097) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N508
namespace FM06.LowerSum9_509
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 509 = (271319935814412240899871674637302261150507373149298914531765075761179920326313026874587414662871911055147296742800864974290117045507398028798966120793452282856476263518622379238940386896493576440590019971428240224499684012685907/58236158111227079722595485669283048920167441691738548707650990525683562969586755294954070788463023961349102486376407598374138155899938513552216082997590057731472354965920202407532262930619471126857238105119937373360000000000000 : Rat) := by
  rw [ces_terms_cap 509 700 (by decide), primes_eq, entries_eq]
  exact s_0_510
end FM06.LowerSum9_509
namespace FM06.Lower.C9.N509
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 509 = base := by
  unfold coreData; simp only [show 509<NP by decide,ite_true,FM06.LowerSum9_509.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 8487440≤q) (hi : q<8621023) :
    sumDiv q (wList anchor) 0 ≤ 1260341510855 ∨ Ankeny.Checker.checkGen q 509=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1260341510855) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q8558550.fallback
    · exact Q8558550.fallback
    · exact Q8558550.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N509
namespace FM06.LowerSum9_510
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 510 = (8685928392063244017952592360985247658818117298708144011335925755172337617715318802963736730233990295917027292732857910662808837847766031940047586537479392543153190211886851778569890869556664860102057799014759462299822641488829299/1863557059559266551123055541417057565445358134135633558644831696821874015026776169438530265230816766763171279564045043147972420988798032433670914655922881847407115358909446477041032413779823076059431619363837995947520000000000000 : Rat) := by
  rw [ces_terms_cap 510 700 (by decide), primes_eq, entries_eq]
  exact s_0_511
end FM06.LowerSum9_510
namespace FM06.Lower.C9.N510
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 510 = base := by
  unfold coreData; simp only [show 510<NP by decide,ite_true,FM06.LowerSum9_510.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 8621023≤q) (hi : q<8756709) :
    sumDiv q (wList anchor) 0 ≤ 1262389816811 ∨ Ankeny.Checker.checkGen q 510=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1262389816811) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q8678670.fallback
    · exact Q8708700.fallback
    · exact Q8708700.fallback
    · exact Q8678670.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N510
namespace FM06.LowerSum9_511
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 511 = (2172401098512408179322179242520828464958422480834895387313725399353075258216555086736659322313998245875307568121709677189250287753178499748420243685296100592392352561611187622846099640497901557847244965606864713683546106223081131/465889264889816637780763885354264391361339533533908389661207924205468503756694042359632566307704191690792819891011260786993105247199508108417728663980720461851778839727361619260258103444955769014857904840959498986880000000000000 : Rat) := by
  rw [ces_terms_cap 511 700 (by decide), primes_eq, entries_eq]
  exact s_0_512
end FM06.LowerSum9_511
namespace FM06.Lower.C9.N511
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 511 = base := by
  unfold coreData; simp only [show 511<NP by decide,ite_true,FM06.LowerSum9_511.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 8756709≤q) (hi : q<8894531) :
    sumDiv q (wList anchor) 0 ≤ 1264434235941 ∨ Ankeny.Checker.checkGen q 511=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1264434235941) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N511
namespace FM06.LowerSum9_512
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 512 = (2225476105383235093956623319661335229376395639655949448778593648708739735277232302533978788600144889110286709593895812955811334516316515341058843525687984512345905131902120297562105493440761244913743970951667811882713467540326360519/477070607247172237087502218602766736754011682338722191013076914386399747846854699376263747899089092291371847568395531045880939773132296303019754151916257752936221531880818298122504297927634707471214494557142526962565120000000000000 : Rat) := by
  rw [ces_terms_cap 512 700 (by decide), primes_eq, entries_eq]
  exact s_0_513
end FM06.LowerSum9_512
namespace FM06.Lower.C9.N512
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 512 = base := by
  unfold coreData; simp only [show 512<NP by decide,ite_true,FM06.LowerSum9_512.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 8894531≤q) (hi : q<9034524) :
    sumDiv q (wList anchor) 0 ≤ 1266474737742 ∨ Ankeny.Checker.checkGen q 512=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1266474737742) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q8978970.fallback
    · exact Q8953560.fallback
    · exact Q8978970.fallback
    · exact Q8953560.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N512
namespace FM06.LowerSum9_513
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 513 = (2174229580439998636047009784091476904687279292329993861731200035922559977844939456386848955804131923114495623983415908683624977305465233026913375616837904517143598993393056501422599979398905907765115090279545247739600198639546131/465889264889816637780763885354264391361339533533908389661207924205468503756694042359632566307704191690792819891011260786993105247199508108417728663980720461851778839727361619260258103444955769014857904840959498986880000000000000 : Rat) := by
  rw [ces_terms_cap 513 700 (by decide), primes_eq, entries_eq]
  exact s_0_514
end FM06.LowerSum9_513
namespace FM06.Lower.C9.N513
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 513 = base := by
  unfold coreData; simp only [show 513<NP by decide,ite_true,FM06.LowerSum9_513.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 9034524≤q) (hi : q<9176719) :
    sumDiv q (wList anchor) 0 ≤ 1268549824153 ∨ Ankeny.Checker.checkGen q 513=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1268549824153) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q9129120.fallback
    · exact Q9129120.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N513
namespace FM06.LowerSum9_514
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 514 = (8700556395640630767361248082857491747244752794572754690637466245153125833698768334520759800427758043271044010973049150439638594998047248366410129338768076096625525301713741802945796359088691353386273129579607145832475253182966149/1863557059559266551123055541417057565445358134135633558644831696821874015026776169438530265230816766763171279564045043147972420988798032433670914655922881847407115358909446477041032413779823076059431619363837995947520000000000000 : Rat) := by
  rw [ces_terms_cap 514 700 (by decide), primes_eq, entries_eq]
  exact s_0_515
end FM06.LowerSum9_514
namespace FM06.Lower.C9.N514
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 514 = base := by
  unfold coreData; simp only [show 514<NP by decide,ite_true,FM06.LowerSum9_514.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 9176719≤q) (hi : q<9321152) :
    sumDiv q (wList anchor) 0 ≤ 1270583244235 ∨ Ankeny.Checker.checkGen q 514=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1270583244235) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q9189180.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N514
namespace FM06.LowerSum9_515
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 515 = (1088022542634876511572548289374221094113909894407680683908469132598135990899154874607166751827586544235846656035515796609987869472615998337243535484102476251978731765951255978764345509567140725375503061153934295522845862297024403/232944632444908318890381942677132195680669766766954194830603962102734251878347021179816283153852095845396409945505630393496552623599754054208864331990360230925889419863680809630129051722477884507428952420479749493440000000000000 : Rat) := by
  rw [ces_terms_cap 515 700 (by decide), primes_eq, entries_eq]
  exact s_0_516
end FM06.LowerSum9_515
namespace FM06.Lower.C9.N515
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 515 = base := by
  unfold coreData; simp only [show 515<NP by decide,ite_true,FM06.LowerSum9_515.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 9321152≤q) (hi : q<9467858) :
    sumDiv q (wList anchor) 0 ≤ 1272612795737 ∨ Ankeny.Checker.checkGen q 515=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1272612795737) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N515
namespace FM06.LowerSum9_516
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 516 = (17415580480434489305946187557576864563623312377941445443481116289147030567782438925656525184649013528147518698032956979613665917152556359064154751584796950397826471885106534799628169264580047369975197036063955512210688469734249923/3727114119118533102246111082834115130890716268271267117289663393643748030053552338877060530461633533526342559128090086295944841977596064867341829311845763694814230717818892954082064827559646152118863238727675991895040000000000000 : Rat) := by
  rw [ces_terms_cap 516 700 (by decide), primes_eq, entries_eq]
  exact s_0_517
end FM06.LowerSum9_516
namespace FM06.Lower.C9.N516
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 516 = base := by
  unfold coreData; simp only [show 516<NP by decide,ite_true,FM06.LowerSum9_516.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 9467858≤q) (hi : q<9616875) :
    sumDiv q (wList anchor) 0 ≤ 1274638488605 ∨ Ankeny.Checker.checkGen q 516=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1274638488605) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N516
namespace FM06.LowerSum9_517
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 517 = (102358787551102392140666677897451618342734555046775941616667344974898806601618645505846363130664418597100714211788198169261399795989572002901374673255750551071047377658995393729523450934242833053639296787608903335149779493616645907/21896795449821381975695902611650426393982958076093694314076772437657019676564619990902730616462097009467262534877529256988675946618376881095633247207093861707033605467185996105232130861912921143698321527525096452383360000000000000 : Rat) := by
  rw [ces_terms_cap 517 700 (by decide), primes_eq, entries_eq]
  exact s_0_518
end FM06.LowerSum9_517
namespace FM06.Lower.C9.N517
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 517 = base := by
  unfold coreData; simp only [show 517<NP by decide,ite_true,FM06.LowerSum9_517.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 9616875≤q) (hi : q<9768236) :
    sumDiv q (wList anchor) 0 ≤ 1276660291506 ∨ Ankeny.Checker.checkGen q 517=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1276660291506) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q9699690.fallback
    · exact Q9699690.fallback
    · exact Q9669660.fallback
    · exact Q9699690.fallback
    · exact Q9699690.fallback
    · exact Q9699690.fallback
    · exact Q9669660.fallback
    · exact Q9699690.fallback
    · exact Q9699690.fallback
    · exact Q9699690.fallback
    · exact Q9699690.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N517
namespace FM06.LowerSum9_518
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 518 = (8714968224990178122479828697144616518814336391133957408974128098824635317479867879720263432160276730275681518426367834275438948690584547522720164744456438786897566578444225231455590756663546500514782397693210369387689131750633899/1863557059559266551123055541417057565445358134135633558644831696821874015026776169438530265230816766763171279564045043147972420988798032433670914655922881847407115358909446477041032413779823076059431619363837995947520000000000000 : Rat) := by
  rw [ces_terms_cap 518 700 (by decide), primes_eq, entries_eq]
  exact s_0_519
end FM06.LowerSum9_518
namespace FM06.Lower.C9.N518
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 518 = base := by
  unfold coreData; simp only [show 518<NP by decide,ite_true,FM06.LowerSum9_518.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 9768236≤q) (hi : q<9921979) :
    sumDiv q (wList anchor) 0 ≤ 1278583823719 ∨ Ankeny.Checker.checkGen q 518=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1278583823719) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N518
namespace FM06.LowerSum9_519
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 519 = (136227132371186153681953537534740832924233263462085694983256067301504536923107018338540249818425225020868696645322626350609741083210032005836873947856570518307436005487488560202581893749902141142015459578377113317047677106651141/29118079055613539861297742834641524460083720845869274353825495262841781484793377647477035394231511980674551243188203799187069077949969256776108041498795028865736177482960101203766131465309735563428619052559968686680000000000000 : Rat) := by
  rw [ces_terms_cap 519 700 (by decide), primes_eq, entries_eq]
  exact s_0_520
end FM06.LowerSum9_519
namespace FM06.Lower.C9.N519
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 519 = base := by
  unfold coreData; simp only [show 519<NP by decide,ite_true,FM06.LowerSum9_519.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 9921979≤q) (hi : q<10078142) :
    sumDiv q (wList anchor) 0 ≤ 1280597868965 ∨ Ankeny.Checker.checkGen q 519=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1280597868965) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N519
namespace FM06.LowerSum9_520
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 520 = (34888363977982509953499893387592243508283368520814515009838990059864525403240568312083149369835393863873432530747801350530991878600661927653739728972148133696820378683928702780645571951090630408305490220812810927194525502324771071/7454228238237066204492222165668230261781432536542534234579326787287496060107104677754121060923267067052685118256180172591889683955192129734683658623691527389628461435637785908164129655119292304237726477455351983790080000000000000 : Rat) := by
  rw [ces_terms_cap 520 700 (by decide), primes_eq, entries_eq]
  exact s_0_521
end FM06.LowerSum9_520
namespace FM06.Lower.C9.N520
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 520 = base := by
  unfold coreData; simp only [show 520<NP by decide,ite_true,FM06.LowerSum9_520.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 10078142≤q) (hi : q<10226777) :
    sumDiv q (wList anchor) 0 ≤ 1282835318443 ∨ Ankeny.Checker.checkGen q 520=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1282835318443) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q10210200.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N520
namespace FM06.LowerSum9_521
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 521 = (1136513551358533326802550894505007951435585934063783864498575971019500476601156260002166474547097532578479457555847998569051182154066919521023681120188667106268376024887260676819722131121703596496560488013989161282880246957479044751/242728307007594468283777984269571747899257896971166271013489328511049090457237596069368567046313883870903059163216866870023407833790943724485636633933955360624776775497955403634594471894821955656740968422139898972164480000000000000 : Rat) := by
  rw [ces_terms_cap 521 700 (by decide), primes_eq, entries_eq]
  exact s_0_522
end FM06.LowerSum9_521
namespace FM06.Lower.C9.N521
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 521 = base := by
  unfold coreData; simp only [show 521<NP by decide,ite_true,FM06.LowerSum9_521.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 10226777≤q) (hi : q<10387738) :
    sumDiv q (wList anchor) 0 ≤ 1284841870022 ∨ Ankeny.Checker.checkGen q 521=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1284841870022) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q10270260.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N521
namespace FM06.LowerSum9_522
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 522 = (2273957132991971457130149891998332336104833860735844914680288784839195221978384639037319110187193843397870028851138145664736865857245777089410960232357305242371868497772124381174671329238412416877097897493445520055401748098885706627/485456614015188936567555968539143495798515793942332542026978657022098180914475192138737134092627767741806118326433733740046815667581887448971273267867910721249553550995910807269188943789643911313481936844279797944328960000000000000 : Rat) := by
  rw [ces_terms_cap 522 700 (by decide), primes_eq, entries_eq]
  exact s_0_523
end FM06.LowerSum9_522
namespace FM06.Lower.C9.N522
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 522 = base := by
  unfold coreData; simp only [show 522<NP by decide,ite_true,FM06.LowerSum9_522.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 10387738≤q) (hi : q<10551230) :
    sumDiv q (wList anchor) 0 ≤ 1286850450000 ∨ Ankeny.Checker.checkGen q 522=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1286850450000) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N522
namespace FM06.LowerSum9_523
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 523 = (594882063164013237357809227586020336748783003656879652059352664784900157563514370116351842278677371780300357673697304782516978075213430570219183377672217774152291446870786114350103203548043707835137088236290208440539103842771756544023/126946904564971906912415885772986024151311880115919959740054918811278674309135262744279760565222161264482299942362421373022242297072663567905987959547458653606758253585430676100892908800991882808475526484779167162442023040000000000000 : Rat) := by
  rw [ces_terms_cap 523 700 (by decide), primes_eq, entries_eq]
  exact s_0_524
end FM06.LowerSum9_523
namespace FM06.Lower.C9.N523
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 523 = base := by
  unfold coreData; simp only [show 523<NP by decide,ite_true,FM06.LowerSum9_523.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 10551230≤q) (hi : q<10717297) :
    sumDiv q (wList anchor) 0 ≤ 1288855184011 ∨ Ankeny.Checker.checkGen q 523=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1288855184011) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N523
namespace FM06.LowerSum9_524
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 524 = (4761010486353085985255765980596476818377129093990462099676298428803938925444362517933537051396925667894089690812805326122267102661259848885290409445558481428125495071587178186641347737035118183532446816951862426953173700898840529746059/1015575236519775255299327086183888193210495040927359677920439350490229394473082101954238084521777290115858399538899370984177938376581308543247903676379669228854066028683445408807143270407935062467804211878233337299536184320000000000000 : Rat) := by
  rw [ces_terms_cap 524 700 (by decide), primes_eq, entries_eq]
  exact s_0_525
end FM06.LowerSum9_524
namespace FM06.Lower.C9.N524
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 524 = base := by
  unfold coreData; simp only [show 524<NP by decide,ite_true,FM06.LowerSum9_524.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 10717297≤q) (hi : q<10885980) :
    sumDiv q (wList anchor) 0 ≤ 1290861920219 ∨ Ankeny.Checker.checkGen q 524=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1290861920219) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q10720710.fallback
    · exact Q10840830.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N524
namespace FM06.LowerSum9_525
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 525 = (148842406989273971871605294014595155756090666857239274776454119281339627060711178227829209629166189072870791634825622533695529007280198102737338443259805319620376870316428192688053608617130296592844683749101999484030382622846895582957/31736726141242976728103971443246506037827970028979989935013729702819668577283815686069940141305540316120574985590605343255560574268165891976496989886864663401689563396357669025223227200247970702118881621194791790610505760000000000000 : Rat) := by
  rw [ces_terms_cap 525 700 (by decide), primes_eq, entries_eq]
  exact s_0_526
end FM06.LowerSum9_525
namespace FM06.Lower.C9.N525
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 525 = base := by
  unfold coreData; simp only [show 525<NP by decide,ite_true,FM06.LowerSum9_525.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 10885980≤q) (hi : q<11057318) :
    sumDiv q (wList anchor) 0 ≤ 1292769907289 ∨ Ankeny.Checker.checkGen q 525=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1292769907289) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N525
namespace FM06.LowerSum9_526
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 526 = (2382448079838962356094977666404794087999078670296803699865473413649950068732936909750844133657789831627334221429877306315686133887941535585629655079901914896299337856578237551823702505065756689494847188105562044619731784084280659696217/507787618259887627649663543091944096605247520463679838960219675245114697236541050977119042260888645057929199769449685492088969188290654271623951838189834614427033014341722704403571635203967531233902105939116668649768092160000000000000 : Rat) := by
  rw [ces_terms_cap 526 700 (by decide), primes_eq, entries_eq]
  exact s_0_527
end FM06.LowerSum9_526
namespace FM06.Lower.C9.N526
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 526 = base := by
  unfold coreData; simp only [show 526<NP by decide,ite_true,FM06.LowerSum9_526.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 11057318≤q) (hi : q<11220395) :
    sumDiv q (wList anchor) 0 ≤ 1294997203998 ∨ Ankeny.Checker.checkGen q 526=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1294997203998) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N526
namespace FM06.LowerSum9_527
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 527 = (595853492068637113325631895320324512440165635460829024732572784248811482446430612876718533075426430104288876286383157951166683675977623991028820787796228551278812957524814556897004138019583276076225758251705159048435779328628714944773/126946904564971906912415885772986024151311880115919959740054918811278674309135262744279760565222161264482299942362421373022242297072663567905987959547458653606758253585430676100892908800991882808475526484779167162442023040000000000000 : Rat) := by
  rw [ces_terms_cap 527 700 (by decide), primes_eq, entries_eq]
  exact s_0_528
end FM06.LowerSum9_527
namespace FM06.Lower.C9.N527
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 527 = base := by
  unfold coreData; simp only [show 527<NP by decide,ite_true,FM06.LowerSum9_527.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 11220395≤q) (hi : q<11396997) :
    sumDiv q (wList anchor) 0 ≤ 1296992597807 ∨ Ankeny.Checker.checkGen q 527=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1296992597807) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q11231220.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N527
namespace FM06.LowerSum9_528
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 528 = (19075009584334543492044027547599491729700347553435400335504361254744173846070100747868201835484854210359153059867817133334361090194915379214186513171522611162697329035825230600280332245848107170652699634025201743609489806381318715256861/4062300946079101021197308344735552772841980163709438711681757401960917577892328407816952338087109160463433598155597483936711753506325234172991614705518676915416264114733781635228573081631740249871216847512933349198144737280000000000000 : Rat) := by
  rw [ces_terms_cap 528 700 (by decide), primes_eq, entries_eq]
  exact s_0_529
end FM06.LowerSum9_528
namespace FM06.Lower.C9.N528
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 528 = base := by
  unfold coreData; simp only [show 528<NP by decide,ite_true,FM06.LowerSum9_528.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 11396997≤q) (hi : q<11576381) :
    sumDiv q (wList anchor) 0 ≤ 1298984179400 ∨ Ankeny.Checker.checkGen q 528=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1298984179400) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N528
namespace FM06.LowerSum9_529
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 529 = (6857837520931916880757497831238526283133569116858941631251697045813784471109660688991738992179357832106343764624218286081936384330260862408607964771557254822719074555796855180968038769057981524768872028786587798273641476182525757121327/1459889402497176929492782686389339277740086621333079537010631566329704754555055521559217246500054854541546449337167845789755786416335631030918861534795774516477719916232452775160268451211406652297468554574960422368083264960000000000000 : Rat) := by
  rw [ces_terms_cap 529 700 (by decide), primes_eq, entries_eq]
  exact s_0_530
end FM06.LowerSum9_529
namespace FM06.Lower.C9.N529
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 529 = base := by
  unfold coreData; simp only [show 529<NP by decide,ite_true,FM06.LowerSum9_529.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 11576381≤q) (hi : q<11758586) :
    sumDiv q (wList anchor) 0 ≤ 1300971979206 ∨ Ankeny.Checker.checkGen q 529=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1300971979206) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q11741730.fallback
    · exact Q11741730.fallback
    · exact Q11741730.fallback
    · exact Q11741730.fallback
    · exact Q11741730.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N529
namespace FM06.LowerSum9_530
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 530 = (54884795190216263883150690081837833798798859030216016984898056335154719087976540932565029738255778887528881776661480484519311951185896482831864381296810336203354035123115988436668623634424773643095573980394973629787010811267908695168141/11679115219977415435942261491114714221920692970664636296085052530637638036440444172473737972000438836332371594697342766318046291330685048247350892278366196131821759329859622201282147609691253218379748436599683378944666119680000000000000 : Rat) := by
  rw [ces_terms_cap 530 700 (by decide), primes_eq, entries_eq]
  exact s_0_531
end FM06.LowerSum9_530
namespace FM06.Lower.C9.N530
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 530 = base := by
  unfold coreData; simp only [show 530<NP by decide,ite_true,FM06.LowerSum9_530.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 11758586≤q) (hi : q<11932005) :
    sumDiv q (wList anchor) 0 ≤ 1303054105074 ∨ Ankeny.Checker.checkGen q 530=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1303054105074) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N530
namespace FM06.LowerSum9_531
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 531 = (13726701748138120280967043627564341147130661991281514604771543228521688489415748282818216623186479884795935909308605238649583752246415396463534527900842115803111183479458877879949153004631300493813296607059243166327768706562869215038029/2919778804994353858985565372778678555480173242666159074021263132659409509110111043118434493000109709083092898674335691579511572832671262061837723069591549032955439832464905550320536902422813304594937109149920844736166529920000000000000 : Rat) := by
  rw [ces_terms_cap 531 700 (by decide), primes_eq, entries_eq]
  exact s_0_532
end FM06.LowerSum9_531
namespace FM06.Lower.C9.N531
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 531 = base := by
  unfold coreData; simp only [show 531<NP by decide,ite_true,FM06.LowerSum9_531.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 11932005≤q) (hi : q<12119807) :
    sumDiv q (wList anchor) 0 ≤ 1305075784789 ∨ Ankeny.Checker.checkGen q 531=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1305075784789) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N531
namespace FM06.LowerSum9_532
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 532 = (109857472087504192088263667618493493532509988168982650522832878861383953332370421094557588173009788497078302259820941342060888892534764918331603580584465525352776950396578343468382073073039979198790337508189206566816713291379988033994107/23358230439954830871884522982229428443841385941329272592170105061275276072880888344947475944000877672664743189394685532636092582661370096494701784556732392263643518659719244402564295219382506436759496873199366757889332239360000000000000 : Rat) := by
  rw [ces_terms_cap 532 700 (by decide), primes_eq, entries_eq]
  exact s_0_533
end FM06.LowerSum9_532
namespace FM06.Lower.C9.N532
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 532 = base := by
  unfold coreData; simp only [show 532<NP by decide,ite_true,FM06.LowerSum9_532.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 12119807≤q) (hi : q<12298554) :
    sumDiv q (wList anchor) 0 ≤ 1307150601343 ∨ Ankeny.Checker.checkGen q 532=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1307150601343) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N532
namespace FM06.LowerSum9_533
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 533 = (858602856399708686508626597915451394312552404913720481285539802323997327078506527603152697009648340910503310590210578889677444918418991394930398909754544017409392117161380807579950219659368746625733394728037799257337908603266282286119/182486175312147116186597835798667409717510827666634942126328945791213094319381940194902155812506856817693306167145980723719473302041953878864857691849471814559714989529056596895033556401425831537183569321870052796010408120000000000000 : Rat) := by
  rw [ces_terms_cap 533 700 (by decide), primes_eq, entries_eq]
  exact s_0_534
end FM06.LowerSum9_533
namespace FM06.Lower.C9.N533
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 533 = base := by
  unfold coreData; simp only [show 533<NP by decide,ite_true,FM06.LowerSum9_533.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 12298554≤q) (hi : q<12492125) :
    sumDiv q (wList anchor) 0 ≤ 1309126332102 ∨ Ankeny.Checker.checkGen q 533=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1309126332102) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N533
namespace FM06.LowerSum9_534
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 534 = (54972347752317622346229223651057091097250783557835732352342924525513599356167597992593953458362630468268444682760592017193178945131029589235065510830760639138388949430202630812256352712756814424935965065069891141871490151764348362632491/11679115219977415435942261491114714221920692970664636296085052530637638036440444172473737972000438836332371594697342766318046291330685048247350892278366196131821759329859622201282147609691253218379748436599683378944666119680000000000000 : Rat) := by
  rw [ces_terms_cap 534 700 (by decide), primes_eq, entries_eq]
  exact s_0_535
end FM06.LowerSum9_534
namespace FM06.Lower.C9.N534
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 534 = base := by
  unfold coreData; simp only [show 534<NP by decide,ite_true,FM06.LowerSum9_534.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 12492125≤q) (hi : q<12688744) :
    sumDiv q (wList anchor) 0 ≤ 1311098299346 ∨ Ankeny.Checker.checkGen q 534=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1311098299346) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N534
namespace FM06.LowerSum9_535
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 535 = (13748507832695494369902121659456586602371051029603611726490611988959031444432233638547475464083254735968042051558434115550298183337771479831394485026965120129873931818152984859496505983272846318193735106790569313669364833555936742966079/2919778804994353858985565372778678555480173242666159074021263132659409509110111043118434493000109709083092898674335691579511572832671262061837723069591549032955439832464905550320536902422813304594937109149920844736166529920000000000000 : Rat) := by
  rw [ces_terms_cap 535 700 (by decide), primes_eq, entries_eq]
  exact s_0_536
end FM06.LowerSum9_535
namespace FM06.Lower.C9.N535
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 535 = base := by
  unfold coreData; simp only [show 535<NP by decide,ite_true,FM06.LowerSum9_535.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 12688744≤q) (hi : q<12875882) :
    sumDiv q (wList anchor) 0 ≤ 1313200777764 ∨ Ankeny.Checker.checkGen q 535=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1313200777764) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N535
namespace FM06.LowerSum9_536
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 536 = (220062536001485862464885636364251522479225223782232665024094758329256660641615392872671819697840937312596048657283148338612825880490239798707786665162571140716124844671392316006717561640265995066816275465047125318996311541621248016784089/46716460879909661743769045964458856887682771882658545184340210122550552145761776689894951888001755345329486378789371065272185165322740192989403569113464784527287037319438488805128590438765012873518993746398733515778664478720000000000000 : Rat) := by
  rw [ces_terms_cap 536 700 (by decide), primes_eq, entries_eq]
  exact s_0_537
end FM06.LowerSum9_536
namespace FM06.Lower.C9.N536
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 536 = base := by
  unfold coreData; simp only [show 536<NP by decide,ite_true,FM06.LowerSum9_536.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 12875882≤q) (hi : q<13078540) :
    sumDiv q (wList anchor) 0 ≤ 1315165374614 ∨ Ankeny.Checker.checkGen q 536=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1315165374614) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N536
namespace FM06.LowerSum9_537
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 537 = (6879644526636371785148698834818974091098303251928916464564126065146289050481365294083903674553818916388298661502987604159822910528061754938198935825387269235100382746993890384189428239149766191101529026094229807783652409065360763163577/1459889402497176929492782686389339277740086621333079537010631566329704754555055521559217246500054854541546449337167845789755786416335631030918861534795774516477719916232452775160268451211406652297468554574960422368083264960000000000000 : Rat) := by
  rw [ces_terms_cap 537 700 (by decide), primes_eq, entries_eq]
  exact s_0_538
end FM06.LowerSum9_537
namespace FM06.Lower.C9.N537
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 537 = base := by
  unfold coreData; simp only [show 537<NP by decide,ite_true,FM06.LowerSum9_537.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 13078540≤q) (hi : q<13284388) :
    sumDiv q (wList anchor) 0 ≤ 1317126235018 ∨ Ankeny.Checker.checkGen q 537=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1317126235018) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q13123110.fallback
    · exact Q13123110.fallback
    · exact Q13123110.fallback
    · exact Q13123110.fallback
    · exact Q13123110.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N537
namespace FM06.LowerSum9_538
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 538 = (55058598417584759865618857092853013714684835601773370167855527017874578059032393981098283517203952657472846802151910069827285835076978560227066623568667071397809961665808430922036085819663843447938580817630683486490029279019205284112241/11679115219977415435942261491114714221920692970664636296085052530637638036440444172473737972000438836332371594697342766318046291330685048247350892278366196131821759329859622201282147609691253218379748436599683378944666119680000000000000 : Rat) := by
  rw [ces_terms_cap 538 700 (by decide), primes_eq, entries_eq]
  exact s_0_539
end FM06.LowerSum9_538
namespace FM06.Lower.C9.N538
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 538 = base := by
  unfold coreData; simp only [show 538<NP by decide,ite_true,FM06.LowerSum9_538.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 13284388≤q) (hi : q<13493476) :
    sumDiv q (wList anchor) 0 ≤ 1319083367903 ∨ Ankeny.Checker.checkGen q 538=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1319083367903) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N538
namespace FM06.LowerSum9_539
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 539 = (13769990264791905578110890555439485186290617967171392007813108300261868381563502142985762003074326064302714336409378704853228355711630626896948542974963849809857270162951817523948536468724907232379287691869111399454870479999942044134529/2919778804994353858985565372778678555480173242666159074021263132659409509110111043118434493000109709083092898674335691579511572832671262061837723069591549032955439832464905550320536902422813304594937109149920844736166529920000000000000 : Rat) := by
  rw [ces_terms_cap 539 700 (by decide), primes_eq, entries_eq]
  exact s_0_540
end FM06.LowerSum9_539
namespace FM06.Lower.C9.N539
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 539 = base := by
  unfold coreData; simp only [show 539<NP by decide,ite_true,FM06.LowerSum9_539.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 13493476≤q) (hi : q<13692483) :
    sumDiv q (wList anchor) 0 ≤ 1321267304645 ∨ Ankeny.Checker.checkGen q 539=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1321267304645) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N539
namespace FM06.LowerSum9_540
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 540 = (110202489159711466833745240589259773128832233780329515508829072055972790613119975106384182314817657257603380144590790213926077372433839991768445458622597170252158479875715930841521018822824637818624192768349261624880613917212657968354457/23358230439954830871884522982229428443841385941329272592170105061275276072880888344947475944000877672664743189394685532636092582661370096494701784556732392263643518659719244402564295219382506436759496873199366757889332239360000000000000 : Rat) := by
  rw [ces_terms_cap 540 700 (by decide), primes_eq, entries_eq]
  exact s_0_541
end FM06.LowerSum9_540
namespace FM06.Lower.C9.N540
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 540 = base := by
  unfold coreData; simp only [show 540<NP by decide,ite_true,FM06.LowerSum9_540.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 13692483≤q) (hi : q<13907993) :
    sumDiv q (wList anchor) 0 ≤ 1323217184425 ∨ Ankeny.Checker.checkGen q 540=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1323217184425) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N540
namespace FM06.LowerSum9_541
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 541 = (1863827820959552728988459367542046714245427119009776075370164838428794918777117246073134723210830495279323323048775389241032590387499872747821218062636275734132081541347655254549269096109650276815457489452424818763176922525935015984835141/394900083375486359427797716668316274628693431070598014761375838692185136107142518581768265178264838153488314545703902286128940225618788193863552045162257006707223237340878475680852616052685499446465244012526794250566523171680000000000000 : Rat) := by
  rw [ces_terms_cap 541 700 (by decide), primes_eq, entries_eq]
  exact s_0_542
end FM06.LowerSum9_541
namespace FM06.Lower.C9.N541
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 541 = base := by
  unfold coreData; simp only [show 541<NP by decide,ite_true,FM06.LowerSum9_541.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 13907993≤q) (hi : q<14113115) :
    sumDiv q (wList anchor) 0 ≤ 1325259348668 ∨ Ankeny.Checker.checkGen q 541=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1325259348668) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N541
namespace FM06.LowerSum9_542
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 542 = (14916405113800065906223305545648399010185814658830854149372385760643040068108615423490643659729178703505168700478626700365551168855337393053294157333847919968158020775502864252074132611609850535008389791041837304584439791348042674369450503/3159200667003890875422381733346530197029547448564784118091006709537481088857140148654146121426118705227906516365631218289031521804950305550908416361298056053657785898727027805446820928421483995571721952100214354004532185373440000000000000 : Rat) := by
  rw [ces_terms_cap 542 700 (by decide), primes_eq, entries_eq]
  exact s_0_543
end FM06.LowerSum9_542
namespace FM06.Lower.C9.N542
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 542 = base := by
  unfold coreData; simp only [show 542<NP by decide,ite_true,FM06.LowerSum9_542.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 14113115≤q) (hi : q<14335246) :
    sumDiv q (wList anchor) 0 ≤ 1327207401410 ∨ Ankeny.Checker.checkGen q 542=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1327207401410) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N542
namespace FM06.LowerSum9_543
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 543 = (3730541590352821008878458134788621707084352909345458123258560195127638593629086407946284827389482196607132379909636951455372198822323335551197345660589937324198731864499287710662579697524176603080936703102788684421041902913918743017549657/789800166750972718855595433336632549257386862141196029522751677384370272214285037163536530356529676306976629091407804572257880451237576387727104090324514013414446474681756951361705232105370998892930488025053588501133046343360000000000000 : Rat) := by
  rw [ces_terms_cap 543 700 (by decide), primes_eq, entries_eq]
  exact s_0_544
end FM06.LowerSum9_543
namespace FM06.Lower.C9.N543
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 543 = base := by
  unfold coreData; simp only [show 543<NP by decide,ite_true,FM06.LowerSum9_543.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 14335246≤q) (hi : q<14546670) :
    sumDiv q (wList anchor) 0 ≤ 1329286896631 ∨ Ankeny.Checker.checkGen q 543=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1329286896631) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N543
namespace FM06.LowerSum9_544
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 544 = (238846502847441727688087956817068836236874043915010209955157423687233362759114170487845071370785170728281812431413154280117885240134697135279877537489915150399342469384186864426296068545661299229677699162759947824712931157277173239999809923/50547210672062254006758107733544483152472759177036545889456107352599697421714242378466337942817899283646504261850099492624504348879204888814534661780768896858524574379632444887149134854743743929147551233603429664072514965975040000000000000 : Rat) := by
  rw [ces_terms_cap 544 700 (by decide), primes_eq, entries_eq]
  exact s_0_545
end FM06.LowerSum9_544
namespace FM06.Lower.C9.N544
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 544 = base := by
  unfold coreData; simp only [show 544<NP by decide,ite_true,FM06.LowerSum9_544.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 14546670≤q) (hi : q<14775630) :
    sumDiv q (wList anchor) 0 ≤ 1331227674106 ∨ Ankeny.Checker.checkGen q 544=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1331227674106) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N544
namespace FM06.LowerSum9_545
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 545 = (933351589378407138934170870963279187651401429715866884545081659049843766313920632467217225702228931019778866533527870698044470239343247750209981396159734674196747971150487829521675408036978986895216631184451769440134897427272508083241883/197450041687743179713898858334158137314346715535299007380687919346092568053571259290884132589132419076744157272851951143064470112809394096931776022581128503353611618670439237840426308026342749723232622006263397125283261585840000000000000 : Rat) := by
  rw [ces_terms_cap 545 700 (by decide), primes_eq, entries_eq]
  exact s_0_546
end FM06.LowerSum9_545
namespace FM06.Lower.C9.N545
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 545 = base := by
  unfold coreData; simp only [show 545<NP by decide,ite_true,FM06.LowerSum9_545.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 14775630≤q) (hi : q<15008190) :
    sumDiv q (wList anchor) 0 ≤ 1333164751209 ∨ Ankeny.Checker.checkGen q 545=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1333164751209) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q14804790.fallback
    · exact Q14804790.fallback
    · exact Q14804790.fallback
    · exact Q14804790.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N545
namespace FM06.LowerSum9_546
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 546 = (14939323483418318244719687651683605495580079562517163604378885949566558517774531197145670310696294417991505145927983185805654693790414905062538899769905966308449891314655960359640939167788332156856293546379122038453686724879503023464734253/3159200667003890875422381733346530197029547448564784118091006709537481088857140148654146121426118705227906516365631218289031521804950305550908416361298056053657785898727027805446820928421483995571721952100214354004532185373440000000000000 : Rat) := by
  rw [ces_terms_cap 546 700 (by decide), primes_eq, entries_eq]
  exact s_0_547
end FM06.LowerSum9_546
namespace FM06.Lower.C9.N546
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 546 = base := by
  unfold coreData; simp only [show 546<NP by decide,ite_true,FM06.LowerSum9_546.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 15008190≤q) (hi : q<15229539) :
    sumDiv q (wList anchor) 0 ≤ 1335233615889 ∨ Ankeny.Checker.checkGen q 546=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1335233615889) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N546
namespace FM06.LowerSum9_547
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 547 = (2043728846128273317931982230209675671213306603786595855687157847503011064788100038042234442789229306488562975795248651603206786283014988986615360193556107212457909751793013709824724003285600487390195882179395459118362399500650257784405146129/432020691212782077214010702035138004443790613591234228148945167529250538901213915328454482105021732939916216113000069101025060606826954284086725937407509165337702221650921052394852761961637936394432976949704312910119776349817920000000000000 : Rat) := by
  rw [ces_terms_cap 547 700 (by decide), primes_eq, entries_eq]
  exact s_0_548
end FM06.LowerSum9_547
namespace FM06.Lower.C9.N547
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 547 = base := by
  unfold coreData; simp only [show 547<NP by decide,ite_true,FM06.LowerSum9_547.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 15229539≤q) (hi : q<15454152) :
    sumDiv q (wList anchor) 0 ≤ 1337356216864 ∨ Ankeny.Checker.checkGen q 547=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1337356216864) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N547
namespace FM06.LowerSum9_548
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 548 = (32712183328491449432373064534925756676854205170270313628085010244571136212372871273690053102341956397534488067963050893513925025862630291323005922387539167545564975690795794055722330576263638106236634745567378435517731286699523774416787551939/6912331059404513235424171232562208071100649817459747650383122680468008622419422645255271713680347727038659457808001105616400969709231268545387614998520146645403235546414736838317644191386206982310927631195269006561916421597086720000000000000 : Rat) := by
  rw [ces_terms_cap 548 700 (by decide), primes_eq, entries_eq]
  exact s_0_549
end FM06.LowerSum9_548
namespace FM06.Lower.C9.N548
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 548 = base := by
  unfold coreData; simp only [show 548<NP by decide,ite_true,FM06.LowerSum9_548.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 15454152≤q) (hi : q<15697390) :
    sumDiv q (wList anchor) 0 ≤ 1339287985440 ∨ Ankeny.Checker.checkGen q 548=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1339287985440) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N548
namespace FM06.LowerSum9_549
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 549 = (4090582437775951844112060621922483570895571373013655921540793658174775147936069076279294707849601393740868797433398811580144816665868764954270687277490864596199359564986278300702570545270804166392613233221260862277669801865434198686631447633/864041382425564154428021404070276008887581227182468456297890335058501077802427830656908964210043465879832432226000138202050121213653908568173451874815018330675404443301842104789705523923275872788865953899408625820239552699635840000000000000 : Rat) := by
  rw [ces_terms_cap 549 700 (by decide), primes_eq, entries_eq]
  exact s_0_550
end FM06.LowerSum9_549
namespace FM06.Lower.C9.N549
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 549 = base := by
  unfold coreData; simp only [show 549<NP by decide,ite_true,FM06.LowerSum9_549.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 15697390≤q) (hi : q<15928903) :
    sumDiv q (wList anchor) 0 ≤ 1341312572391 ∨ Ankeny.Checker.checkGen q 549=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1341312572391) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q15825810.fallback
    · exact Q15825810.fallback
    · exact Q15825810.fallback
    · exact Q15825810.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N549
namespace FM06.LowerSum9_550
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 550 = (16368545154009678827036273761661619116209631370221656133294314435802038413718270280050159648788642306155356414010202973885782868563881665193914974161007537089132334309348521318941402285332972832159126181858756392348486176795122702620882779587/3456165529702256617712085616281104035550324908729873825191561340234004311209711322627635856840173863519329728904000552808200484854615634272693807499260073322701617773207368419158822095693103491155463815597634503280958210798543360000000000000 : Rat) := by
  rw [ces_terms_cap 550 700 (by decide), primes_eq, entries_eq]
  exact s_0_551
end FM06.LowerSum9_550
namespace FM06.Lower.C9.N550
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 550 = base := by
  unfold coreData; simp only [show 550<NP by decide,ite_true,FM06.LowerSum9_550.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 15928903≤q) (hi : q<16179614) :
    sumDiv q (wList anchor) 0 ≤ 1343276353960 ∨ Ankeny.Checker.checkGen q 550=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1343276353960) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N550
namespace FM06.LowerSum9_551
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 551 = (1023421124779339435125886571243875579190553513169899426374791629540657444444474775016543152816445312626581689683244042768190011118650411056457355072111882049091625922819136377324489291793510000677956004978532574639470497910406246888285889127/216010345606391038607005351017569002221895306795617114074472583764625269450606957664227241052510866469958108056500034550512530303413477142043362968703754582668851110825460526197426380980818968197216488474852156455059888174908960000000000000 : Rat) := by
  rw [ces_terms_cap 551 700 (by decide), primes_eq, entries_eq]
  exact s_0_552
end FM06.LowerSum9_551
namespace FM06.Lower.C9.N551
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 551 = base := by
  unfold coreData; simp only [show 551<NP by decide,ite_true,FM06.LowerSum9_551.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 16179614≤q) (hi : q<16418239) :
    sumDiv q (wList anchor) 0 ≤ 1345293871304 ∨ Ankeny.Checker.checkGen q 551=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1345293871304) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N551
namespace FM06.LowerSum9_552
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 552 = (65523633604376735980215083009116838394003929641954752264698935307027180673187902746841312055259496259756828440502516858344534045897892260078281513354511296308411336239169028112808869101232125175842035360573698117764321897963517816614284553003/13824662118809026470848342465124416142201299634919495300766245360936017244838845290510543427360695454077318915616002211232801939418462537090775229997040293290806471092829473676635288382772413964621855262390538013123832843194173440000000000000 : Rat) := by
  rw [ces_terms_cap 552 700 (by decide), primes_eq, entries_eq]
  exact s_0_553
end FM06.LowerSum9_552
namespace FM06.Lower.C9.N552
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 552 = base := by
  unfold coreData; simp only [show 552<NP by decide,ite_true,FM06.LowerSum9_552.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 16418239≤q) (hi : q<16676654) :
    sumDiv q (wList anchor) 0 ≤ 1347211174558 ∨ Ankeny.Checker.checkGen q 552=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1347211174558) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q16546530.fallback
    · exact Q16546530.fallback
    · exact Q16546530.fallback
    · exact Q16546530.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N552
namespace FM06.LowerSum9_553
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 553 = (4096764122402044606903050134914213512930002174083941357204675921658709690586515163463995339973706641761727157925504146409913317651806618403199663368041033289479997588805219465028277701396239775115525144497105561700443460334443691147565161883/864041382425564154428021404070276008887581227182468456297890335058501077802427830656908964210043465879832432226000138202050121213653908568173451874815018330675404443301842104789705523923275872788865953899408625820239552699635840000000000000 : Rat) := by
  rw [ces_terms_cap 553 700 (by decide), primes_eq, entries_eq]
  exact s_0_554
end FM06.LowerSum9_553
namespace FM06.Lower.C9.N553
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 553 = base := by
  unfold coreData; simp only [show 553<NP by decide,ite_true,FM06.LowerSum9_553.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 16676654≤q) (hi : q<16777216) :
    sumDiv q (wList anchor) 0 ≤ 1350519170109 ∨ Ankeny.Checker.checkGen q 553=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1350519170109) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C9.N553
namespace FM06.Lower.C9
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem push {p : Nat × Nat} {xs : BlockList} (h : blockOK 1024 p.1 p.2 = true) (ht : accepted 1024 xs) : accepted 1024 (p::xs) := by
  intro z hz; rcases List.mem_cons.mp hz with rfl|hm; exact h; exact ht z hm
theorem join {xs ys : BlockList} (a : accepted 1024 xs) (b : accepted 1024 ys) : accepted 1024 (xs++ys) := by
  intro z hz; exact (List.mem_append.mp hz).elim (a z) (b z)
def part0 : BlockList := N508.blocks
theorem partOK0 : accepted 1024 part0 := N508.all_blocks
def part1 : BlockList := N509.blocks
theorem partOK1 : accepted 1024 part1 := N509.all_blocks
def part2 : BlockList := N510.blocks
theorem partOK2 : accepted 1024 part2 := N510.all_blocks
def part3 : BlockList := N511.blocks
theorem partOK3 : accepted 1024 part3 := N511.all_blocks
def part4 : BlockList := N512.blocks
theorem partOK4 : accepted 1024 part4 := N512.all_blocks
def part5 : BlockList := N513.blocks
theorem partOK5 : accepted 1024 part5 := N513.all_blocks
def part6 : BlockList := N514.blocks
theorem partOK6 : accepted 1024 part6 := N514.all_blocks
def part7 : BlockList := N515.blocks
theorem partOK7 : accepted 1024 part7 := N515.all_blocks
def part8 : BlockList := N516.blocks
theorem partOK8 : accepted 1024 part8 := N516.all_blocks
def part9 : BlockList := N517.blocks
theorem partOK9 : accepted 1024 part9 := N517.all_blocks
def part10 : BlockList := N518.blocks
theorem partOK10 : accepted 1024 part10 := N518.all_blocks
def part11 : BlockList := N519.blocks
theorem partOK11 : accepted 1024 part11 := N519.all_blocks
def part12 : BlockList := N520.blocks
theorem partOK12 : accepted 1024 part12 := N520.all_blocks
def part13 : BlockList := N521.blocks
theorem partOK13 : accepted 1024 part13 := N521.all_blocks
def part14 : BlockList := N522.blocks
theorem partOK14 : accepted 1024 part14 := N522.all_blocks
def part15 : BlockList := N523.blocks
theorem partOK15 : accepted 1024 part15 := N523.all_blocks
def part16 : BlockList := N524.blocks
theorem partOK16 : accepted 1024 part16 := N524.all_blocks
def part17 : BlockList := N525.blocks
theorem partOK17 : accepted 1024 part17 := N525.all_blocks
def part18 : BlockList := N526.blocks
theorem partOK18 : accepted 1024 part18 := N526.all_blocks
def part19 : BlockList := N527.blocks
theorem partOK19 : accepted 1024 part19 := N527.all_blocks
def part20 : BlockList := N528.blocks
theorem partOK20 : accepted 1024 part20 := N528.all_blocks
def part21 : BlockList := N529.blocks
theorem partOK21 : accepted 1024 part21 := N529.all_blocks
def part22 : BlockList := N530.blocks
theorem partOK22 : accepted 1024 part22 := N530.all_blocks
def part23 : BlockList := N531.blocks
theorem partOK23 : accepted 1024 part23 := N531.all_blocks
def part24 : BlockList := N532.blocks
theorem partOK24 : accepted 1024 part24 := N532.all_blocks
def part25 : BlockList := N533.blocks
theorem partOK25 : accepted 1024 part25 := N533.all_blocks
def part26 : BlockList := N534.blocks
theorem partOK26 : accepted 1024 part26 := N534.all_blocks
def part27 : BlockList := N535.blocks
theorem partOK27 : accepted 1024 part27 := N535.all_blocks
def part28 : BlockList := N536.blocks
theorem partOK28 : accepted 1024 part28 := N536.all_blocks
def part29 : BlockList := N537.blocks
theorem partOK29 : accepted 1024 part29 := N537.all_blocks
def part30 : BlockList := N538.blocks
theorem partOK30 : accepted 1024 part30 := N538.all_blocks
def part31 : BlockList := N539.blocks
theorem partOK31 : accepted 1024 part31 := N539.all_blocks
def part32 : BlockList := N540.blocks
theorem partOK32 : accepted 1024 part32 := N540.all_blocks
def part33 : BlockList := N541.blocks
theorem partOK33 : accepted 1024 part33 := N541.all_blocks
def part34 : BlockList := N542.blocks
theorem partOK34 : accepted 1024 part34 := N542.all_blocks
def part35 : BlockList := N543.blocks
theorem partOK35 : accepted 1024 part35 := N543.all_blocks
def part36 : BlockList := N544.blocks
theorem partOK36 : accepted 1024 part36 := N544.all_blocks
def part37 : BlockList := N545.blocks
theorem partOK37 : accepted 1024 part37 := N545.all_blocks
def part38 : BlockList := N546.blocks
theorem partOK38 : accepted 1024 part38 := N546.all_blocks
def part39 : BlockList := N547.blocks
theorem partOK39 : accepted 1024 part39 := N547.all_blocks
def part40 : BlockList := N548.blocks
theorem partOK40 : accepted 1024 part40 := N548.all_blocks
def part41 : BlockList := N549.blocks
theorem partOK41 : accepted 1024 part41 := N549.all_blocks
def part42 : BlockList := N550.blocks
theorem partOK42 : accepted 1024 part42 := N550.all_blocks
def part43 : BlockList := N551.blocks
theorem partOK43 : accepted 1024 part43 := N551.all_blocks
def part44 : BlockList := N552.blocks
theorem partOK44 : accepted 1024 part44 := N552.all_blocks
def part45 : BlockList := N553.blocks
theorem partOK45 : accepted 1024 part45 := N553.all_blocks
def schedule : BlockList := (((((part0 ++ part1) ++ (part2 ++ (part3 ++ part4))) ++ ((part5 ++ (part6 ++ part7)) ++ (part8 ++ (part9 ++ part10)))) ++ (((part11 ++ (part12 ++ part13)) ++ (part14 ++ (part15 ++ part16))) ++ ((part17 ++ (part18 ++ part19)) ++ (part20 ++ (part21 ++ part22))))) ++ ((((part23 ++ part24) ++ (part25 ++ (part26 ++ part27))) ++ ((part28 ++ (part29 ++ part30)) ++ (part31 ++ (part32 ++ part33)))) ++ (((part34 ++ (part35 ++ part36)) ++ (part37 ++ (part38 ++ part39))) ++ ((part40 ++ (part41 ++ part42)) ++ (part43 ++ (part44 ++ part45))))))
theorem all_blocks : accepted 1024 schedule := (join (join (join (join (join partOK0 partOK1) (join partOK2 (join partOK3 partOK4))) (join (join partOK5 (join partOK6 partOK7)) (join partOK8 (join partOK9 partOK10)))) (join (join (join partOK11 (join partOK12 partOK13)) (join partOK14 (join partOK15 partOK16))) (join (join partOK17 (join partOK18 partOK19)) (join partOK20 (join partOK21 partOK22))))) (join (join (join (join partOK23 partOK24) (join partOK25 (join partOK26 partOK27))) (join (join partOK28 (join partOK29 partOK30)) (join partOK31 (join partOK32 partOK33)))) (join (join (join partOK34 (join partOK35 partOK36)) (join partOK37 (join partOK38 partOK39))) (join (join partOK40 (join partOK41 partOK42)) (join partOK43 (join partOK44 partOK45))))))
theorem row_count : schedule.length = 711 := by decide +kernel
theorem closed : checkChunk 1024 10 8388608 16777216 = true :=
  chunk_of_linked _ _ _ _ schedule (by decide) (by decide) (by decide +kernel) all_blocks (by rw [row_count]; decide)
theorem sound : ∀ q : Nat, 8388608 ≤ q → q < 16777216 → LLS.Good2 q := checkChunk_sound closed
#check closed
#check sound
#print axioms all_blocks
#print axioms row_count
#print axioms closed
#print axioms sound
end FM06.Lower.C9
namespace FM06.LowerSum8_490
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 490 = (137276839617899892531640882206497552253112528930574164124093107541694136531048687422441532606057142668101320179301727188995596590394783691313865000829580977123047367636980359911635532275938796363975120089706879890629243/29708100857599635069852618047552698618798968459307966442606732171941909237187591656121883637006386846402044261090300116650017396965565514863064905425807032143117380169295171432849109923247511482069160624640000000000000 : Rat) := by
  rw [ces_terms_cap 490 700 (by decide), primes_eq, entries_eq]
  exact s_0_491
end FM06.LowerSum8_490
namespace FM06.Lower.C8.N490
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 490 = base := by
  unfold coreData; simp only [show 490<NP by decide,ite_true,FM06.LowerSum8_490.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 6291456≤q) (hi : q<6384246) :
    sumDiv q (wList anchor) 0 ≤ 1221539991194 ∨ Ankeny.Checker.checkGen q 490=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1221539991194) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q6366360.fallback
    · exact Q6322470.fallback
    · exact Q6364050.fallback
    · exact Q6366360.fallback
    · exact Q6366360.fallback
    · exact Q6322470.fallback
    · exact Q6364050.fallback
    · exact Q6322470.fallback
    · exact Q6364050.fallback
    · exact Q6322470.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C8.N490
namespace FM06.LowerSum8_491
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 491 = (2107268391085345381024549950519380705396407577882484919874992755294000611945249497716162832259356818372231112326057305783807666138293709897469286703161357842454022398306045229418981319600313159575805773016228406261583309/455833672533794400603051108167136719432196672297506610103747046763233669858097109473620152055316748174481366631104292414848704434690395868680152142627226649445957301972622786672778530384829004302998683334320000000000000 : Rat) := by
  rw [ces_terms_cap 491 700 (by decide), primes_eq, entries_eq]
  exact s_0_492
end FM06.LowerSum8_491
namespace FM06.Lower.C8.N491
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 491 = base := by
  unfold coreData; simp only [show 491<NP by decide,ite_true,FM06.LowerSum8_491.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 6384246≤q) (hi : q<6484726) :
    sumDiv q (wList anchor) 0 ≤ 1223639467020 ∨ Ankeny.Checker.checkGen q 491=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1223639467020) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q6456450.fallback
    · exact Q6440280.fallback
    · exact Q6440280.fallback
    · exact Q6456450.fallback
    · exact Q6404580.fallback
    · exact Q6456450.fallback
    · exact Q6404580.fallback
    · exact Q6440280.fallback
    · exact Q6404580.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C8.N491
namespace FM06.LowerSum8_492
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 492 = (134925004714577048858174347388975709924406435244386822466827780127513117240246190720684509386006027875469767170830202059041615109710544169341183108379807011981501677252786975540015627773863102032528075403789192252650628651/29173355042162841638595270922696750043660587027040423046639810992846954870918215006311689731540271883166807464390674714550317083820185335595529737128142505564541267326247858347057825944629056275391915733396480000000000000 : Rat) := by
  rw [ces_terms_cap 492 700 (by decide), primes_eq, entries_eq]
  exact s_0_493
end FM06.LowerSum8_492
namespace FM06.Lower.C8.N492
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 492 = base := by
  unfold coreData; simp only [show 492<NP by decide,ite_true,FM06.LowerSum8_492.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 6484726≤q) (hi : q<6593219) :
    sumDiv q (wList anchor) 0 ≤ 1225556023853 ∨ Ankeny.Checker.checkGen q 492=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1225556023853) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q6516510.fallback
    · exact Q6516510.fallback
    · exact Q6516510.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C8.N492
namespace FM06.LowerSum8_493
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 493 = (16873073711378783677263717085606257423742195880602795939454047490647624780586899455608736408446222811595654265304993420169010437937483246149505403977075961193844434729303554422442522500598643933442572410260295065477744597/3646669380270355204824408865337093755457573378380052880829976374105869358864776875788961216442533985395850933048834339318789635477523166949441217141017813195567658415780982293382228243078632034423989466674560000000000000 : Rat) := by
  rw [ces_terms_cap 493 700 (by decide), primes_eq, entries_eq]
  exact s_0_494
end FM06.LowerSum8_493
namespace FM06.Lower.C8.N493
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 493 = base := by
  unfold coreData; simp only [show 493<NP by decide,ite_true,FM06.LowerSum8_493.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 6593219≤q) (hi : q<6696987) :
    sumDiv q (wList anchor) 0 ≤ 1227653649435 ∨ Ankeny.Checker.checkGen q 493=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1227653649435) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q6636630.fallback
    · exact Q6666660.fallback
    · exact Q6666660.fallback
    · exact Q6666660.fallback
    · exact Q6636630.fallback
    · exact Q6666660.fallback
    · exact Q6636630.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C8.N493
namespace FM06.LowerSum8_494
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 494 = (67521966716380503651856701878427236108978213528296090806411193100700415573955806752292443493834858120582384004734138345389351923555951532703883134866710659921200481716978993237387579574880017355254249062215511020429494013/14586677521081420819297635461348375021830293513520211523319905496423477435459107503155844865770135941583403732195337357275158541910092667797764868564071252782270633663123929173528912972314528137695957866698240000000000000 : Rat) := by
  rw [ces_terms_cap 494 700 (by decide), primes_eq, entries_eq]
  exact s_0_495
end FM06.LowerSum8_494
namespace FM06.Lower.C8.N494
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 494 = base := by
  unfold coreData; simp only [show 494<NP by decide,ite_true,FM06.LowerSum8_494.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 6696987≤q) (hi : q<6802391) :
    sumDiv q (wList anchor) 0 ≤ 1229747253705 ∨ Ankeny.Checker.checkGen q 494=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1229747253705) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q6715170.fallback
    · exact Q6715170.fallback
    · exact Q6715170.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C8.N494
namespace FM06.LowerSum8_495
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 495 = (8443939837612367726381406909866305463649208254900965687911837659579518818118932157778915650114365767340597269064616580977624019409233119420356535506443519325223447133886019191283402588081043260162233656675662378551067611/1823334690135177602412204432668546877728786689190026440414988187052934679432388437894480608221266992697925466524417169659394817738761583474720608570508906597783829207890491146691114121539316017211994733337280000000000000 : Rat) := by
  rw [ces_terms_cap 495 700 (by decide), primes_eq, entries_eq]
  exact s_0_496
end FM06.LowerSum8_495
namespace FM06.Lower.C8.N495
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 495 = base := by
  unfold coreData; simp only [show 495<NP by decide,ite_true,FM06.LowerSum8_495.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 6802391≤q) (hi : q<6909451) :
    sumDiv q (wList anchor) 0 ≤ 1231836847522 ∨ Ankeny.Checker.checkGen q 495=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1231836847522) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q6846840.fallback
    · exact Q6906900.fallback
    · exact Q6832980.fallback
    · exact Q6832980.fallback
    · exact Q6846840.fallback
    · exact Q6832980.fallback
    · exact Q6846840.fallback
    · exact Q6906900.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C8.N495
namespace FM06.LowerSum8_496
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 496 = (540647612193515864337476322551582010230104707997377086933784272131028770096254421838331368757279951060803752784727402882587780378782036268604927299788348500882204247293381440898307809477598936241762766518335219258585248979/116693420168651366554381083690787000174642348108161692186559243971387819483672860025246758926161087532667229857562698858201268335280741342382118948512570022258165069304991433388231303778516225101567662933585920000000000000 : Rat) := by
  rw [ces_terms_cap 496 700 (by decide), primes_eq, entries_eq]
  exact s_0_497
end FM06.LowerSum8_496
namespace FM06.Lower.C8.N496
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 496 = base := by
  unfold coreData; simp only [show 496<NP by decide,ite_true,FM06.LowerSum8_496.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 6909451≤q) (hi : q<7025052) :
    sumDiv q (wList anchor) 0 ≤ 1233829530849 ∨ Ankeny.Checker.checkGen q 496=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1233829530849) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q6966960.fallback
    · exact Q6966960.fallback
    · exact Q6966960.fallback
    · exact Q6966960.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C8.N496
namespace FM06.LowerSum8_497
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 497 = (16902566476383798280370569735073239251751568964923005359989121032350439120817191631362466675779590288164436700105792905819664813937831662174245022418631226147640078477963109996935560425765259951577534088449670105131963347/3646669380270355204824408865337093755457573378380052880829976374105869358864776875788961216442533985395850933048834339318789635477523166949441217141017813195567658415780982293382228243078632034423989466674560000000000000 : Rat) := by
  rw [ces_terms_cap 497 700 (by decide), primes_eq, entries_eq]
  exact s_0_498
end FM06.LowerSum8_497
namespace FM06.Lower.C8.N497
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 497 = base := by
  unfold coreData; simp only [show 497<NP by decide,ite_true,FM06.LowerSum8_497.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 7025052≤q) (hi : q<7135618) :
    sumDiv q (wList anchor) 0 ≤ 1235818085398 ∨ Ankeny.Checker.checkGen q 497=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1235818085398) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q7057050.fallback
    · exact Q7066290.fallback
    · exact Q7057050.fallback
    · exact Q7054320.fallback
    · exact Q7057050.fallback
    · exact Q7066290.fallback
    · exact Q7066290.fallback
    · exact Q7054320.fallback
    · exact Q7054320.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C8.N497
namespace FM06.LowerSum8_498
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 498 = (67639462558441763802871191302114688013449289776498975745827550908637675097191525647230165943671273132473830616400669909274186579783800080625085776204016361663293752401991317293415068404079396627475871509114668160587150263/14586677521081420819297635461348375021830293513520211523319905496423477435459107503155844865770135941583403732195337357275158541910092667797764868564071252782270633663123929173528912972314528137695957866698240000000000000 : Rat) := by
  rw [ces_terms_cap 498 700 (by decide), primes_eq, entries_eq]
  exact s_0_499
end FM06.LowerSum8_498
namespace FM06.Lower.C8.N498
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 498 = base := by
  unfold coreData; simp only [show 498<NP by decide,ite_true,FM06.LowerSum8_498.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 7135618≤q) (hi : q<7247925) :
    sumDiv q (wList anchor) 0 ≤ 1237895553033 ∨ Ankeny.Checker.checkGen q 498=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1237895553033) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q7147140.fallback
    · exact Q7225680.fallback
    · exact Q7225680.fallback
    · exact Q7147140.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C8.N498
namespace FM06.LowerSum8_499
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 499 = (2110412659572312860392688368973789351807085844695377824199116755793153214038636411343291345527922659192064695882796933304224761459765970993761645533185088664695756336137043084395844625252608891076864390952516582433903658007/454922005188726811801845005950802445993332278952911596883539552669707202518380915254672911751206114678132403897842083830019007025821015076942791838341972196147065387368677541099432973324059346294392685967651360000000000000 : Rat) := by
  rw [ces_terms_cap 499 700 (by decide), primes_eq, entries_eq]
  exact s_0_500
end FM06.LowerSum8_499
namespace FM06.Lower.C8.N499
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 499 = base := by
  unfold coreData; simp only [show 499<NP by decide,ite_true,FM06.LowerSum8_499.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 7247925≤q) (hi : q<7361998) :
    sumDiv q (wList anchor) 0 ≤ 1239969053182 ∨ Ankeny.Checker.checkGen q 499=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1239969053182) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q7304220.fallback
    · exact Q7304220.fallback
    · exact Q7304220.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C8.N499
namespace FM06.LowerSum8_500
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 500 = (13512494595664038207964655719692765627044467853032659213645368633236230556361906780320624201725307140102604991731239198687307245796791681410030311601794374908146734823792354709578027596132958638235928196147323106759145973357/2911500833207851595531808038085135654357326585298634220054653137086126096117637857629906635207719133940047384946189336512121644965254496492433867765388622055341218479159536263036371029273979816284113190192968704000000000000 : Rat) := by
  rw [ces_terms_cap 500 700 (by decide), primes_eq, entries_eq]
  exact s_0_501
end FM06.LowerSum8_500
namespace FM06.Lower.C8.N500
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 500 = base := by
  unfold coreData; simp only [show 500<NP by decide,ite_true,FM06.LowerSum8_500.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 7361998≤q) (hi : q<7477867) :
    sumDiv q (wList anchor) 0 ≤ 1242082062401 ∨ Ankeny.Checker.checkGen q 500=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1242082062401) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q7417410.fallback
    · exact Q7447440.fallback
    · exact Q7387380.fallback
    · exact Q7461300.fallback
    · exact Q7387380.fallback
    · exact Q7472010.fallback
    · exact Q7387380.fallback
    · exact Q7417410.fallback
    · exact Q7447440.fallback
    · exact Q7461300.fallback
    · exact Q7472010.fallback
    · exact Q7417410.fallback
    · exact Q7461300.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C8.N500
namespace FM06.LowerSum8_501
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 501 = (8448953001564246328610985709254081777836026072122630481890056589240539486038070779758843513781603462708117738223476687234200408681241362829781836860047998688341276682516334724615092566025732140335396802895915854663462139653/1819688020754907247207380023803209783973329115811646387534158210678828810073523661018691647004824458712529615591368335320076028103284060307771167353367888784588261549474710164397731893296237385177570743870605440000000000000 : Rat) := by
  rw [ces_terms_cap 501 700 (by decide), primes_eq, entries_eq]
  exact s_0_502
end FM06.LowerSum8_501
namespace FM06.Lower.C8.N501
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 501 = base := by
  unfold coreData; simp only [show 501<NP by decide,ite_true,FM06.LowerSum8_501.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 7477867≤q) (hi : q<7602978) :
    sumDiv q (wList anchor) 0 ≤ 1244060610159 ∨ Ankeny.Checker.checkGen q 501=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1244060610159) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q7597590.fallback
    · exact Q7597590.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C8.N501
namespace FM06.LowerSum8_502
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 502 = (33810329453564644472344643571861360023428700559316093534578956211415924431450605995762279982231140943039600906644712279034942591132322271831130901659022729298184100425866586034431785875428159602927012232714495741119967707237/7278752083019628988829520095212839135893316463246585550136632842715315240294094644074766588019297834850118462365473341280304112413136241231084669413471555138353046197898840657590927573184949540710282975482421760000000000000 : Rat) := by
  rw [ces_terms_cap 502 700 (by decide), primes_eq, entries_eq]
  exact s_0_503
end FM06.LowerSum8_502
namespace FM06.Lower.C8.N502
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 502 = base := by
  unfold coreData; simp only [show 502<NP by decide,ite_true,FM06.LowerSum8_502.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 7602978≤q) (hi : q<7722640) :
    sumDiv q (wList anchor) 0 ≤ 1246128375495 ∨ Ankeny.Checker.checkGen q 502=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1246128375495) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q7657650.fallback
    · exact Q7657650.fallback
    · exact Q7657650.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C8.N502
namespace FM06.LowerSum8_503
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 503 = (2126733619530519175962200848100453197592377389127450802876199828927943374894514322138575837567716520943086420358930480866718092812455483725946578024765328855492614794475914698805108439576788129013323136080242293917358681275167/457651537219859172672656075986507260669292272626629066464840789985725445733491200746200949221713351366201198321229136332999121067975941167404448589372024029323947779692889606346029571164003702372159042083457268160000000000000 : Rat) := by
  rw [ces_terms_cap 503 700 (by decide), primes_eq, entries_eq]
  exact s_0_504
end FM06.LowerSum8_503
namespace FM06.Lower.C8.N503
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 503 = base := by
  unfold coreData; simp only [show 503<NP by decide,ite_true,FM06.LowerSum8_503.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 7722640≤q) (hi : q<7844186) :
    sumDiv q (wList anchor) 0 ≤ 1248192200545 ∨ Ankeny.Checker.checkGen q 503=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1248192200545) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q7837830.fallback
    · exact Q7777770.fallback
    · exact Q7777770.fallback
    · exact Q7777770.fallback
    · exact Q7837830.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C8.N503
namespace FM06.LowerSum8_504
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 504 = (34042406330036532757377893288475390669560098551601769456934935834912683963835744061782369789070342298372759440073617033211409902673836686169055599023590535465554662762864629547357721021807388625560146916018636667196591637342797/7322424595517746762762497215784116170708676362026065063437452639771607131735859211939215187547413621859219173139666181327985937087615058678471177429952384469183164475086233701536473138624059237954544673335316290560000000000000 : Rat) := by
  rw [ces_terms_cap 504 700 (by decide), primes_eq, entries_eq]
  exact s_0_505
end FM06.LowerSum8_504
namespace FM06.Lower.C8.N504
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 504 = base := by
  unfold coreData; simp only [show 504<NP by decide,ite_true,FM06.LowerSum8_504.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 7844186≤q) (hi : q<7967645) :
    sumDiv q (wList anchor) 0 ≤ 1250258207875 ∨ Ankeny.Checker.checkGen q 504=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1250258207875) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q7936110.fallback
    · exact Q7936110.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C8.N504
namespace FM06.LowerSum8_505
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 505 = (1064281770463812295253287376811308568112198398039409625683339053117567893217535813719391733084029856201100371568411723976593686320580794964850865338642815168333820309345630265331254335907664410412463087386942808111835501456621/228825768609929586336328037993253630334646136313314533232420394992862722866745600373100474610856675683100599160614568166499560533987970583702224294686012014661973889846444803173014785582001851186079521041728634080000000000000 : Rat) := by
  rw [ces_terms_cap 505 700 (by decide), primes_eq, entries_eq]
  exact s_0_506
end FM06.LowerSum8_505
namespace FM06.Lower.C8.N505
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 505 = base := by
  unfold coreData; simp only [show 505<NP by decide,ite_true,FM06.LowerSum8_505.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 7967645≤q) (hi : q<8093046) :
    sumDiv q (wList anchor) 0 ≤ 1252226724902 ∨ Ankeny.Checker.checkGen q 505=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1252226724902) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q7987980.fallback
    · exact Q7987980.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C8.N505
namespace FM06.LowerSum8_506
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 506 = (8517892307832016241535469269342834003916977546752187399105884652156028454060050638474518991889521953576923543129428821237627149670730041222715388259410156307267550575873022175710399575862050334608939198948912390270474911984793/1830606148879436690690624303946029042677169090506516265859363159942901782933964802984803796886853405464804793284916545331996484271903764669617794357488096117295791118771558425384118284656014809488636168333829072640000000000000 : Rat) := by
  rw [ces_terms_cap 506 700 (by decide), primes_eq, entries_eq]
  exact s_0_507
end FM06.LowerSum8_506
namespace FM06.Lower.C8.N506
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 506 = base := by
  unfold coreData; simp only [show 506<NP by decide,ite_true,FM06.LowerSum8_506.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 8093046≤q) (hi : q<8220423) :
    sumDiv q (wList anchor) 0 ≤ 1254284764788 ∨ Ankeny.Checker.checkGen q 506=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1254284764788) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q8168160.fallback
    · exact Q8207430.fallback
    · exact Q8128890.fallback
    · exact Q8128890.fallback
    · exact Q8168160.fallback
    · exact Q8207430.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C8.N506
namespace FM06.LowerSum8_507
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 507 = (2130379025075048700005233677641647631553599481870808067127448468139510111888523944137017070085165482232446313861241914313136184778911434940527848594874805178937932511354611523609791347980981617632098420262845362022635692822417/457651537219859172672656075986507260669292272626629066464840789985725445733491200746200949221713351366201198321229136332999121067975941167404448589372024029323947779692889606346029571164003702372159042083457268160000000000000 : Rat) := by
  rw [ces_terms_cap 507 700 (by decide), primes_eq, entries_eq]
  exact s_0_508
end FM06.LowerSum8_507
namespace FM06.Lower.C8.N507
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 507 = base := by
  unfold coreData; simp only [show 507<NP by decide,ite_true,FM06.LowerSum8_507.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 8220423≤q) (hi : q<8349805) :
    sumDiv q (wList anchor) 0 ≤ 1256338871155 ∨ Ankeny.Checker.checkGen q 507=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1256338871155) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q8288280.fallback
    · exact Q8288280.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C8.N507
namespace FM06.LowerSum8_508
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 508 = (17050251251737784681119213961523814124407121495320435812288792727491742582934911395085175694367453100097948567707504806723783573739666847480657352132089254780688479034104547712015163472538047133085306920936815428688779781981961/3661212297758873381381248607892058085354338181013032531718726319885803565867929605969607593773706810929609586569833090663992968543807529339235588714976192234591582237543116850768236569312029618977272336667658145280000000000000 : Rat) := by
  rw [ces_terms_cap 508 700 (by decide), primes_eq, entries_eq]
  exact s_0_509
end FM06.LowerSum8_508
namespace FM06.Lower.C8.N508
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 508 = base := by
  unfold coreData; simp only [show 508<NP by decide,ite_true,FM06.LowerSum8_508.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 8349805≤q) (hi : q<8388608) :
    sumDiv q (wList anchor) 0 ≤ 1259888960446 ∨ Ankeny.Checker.checkGen q 508=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1259888960446) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q8378370.fallback
    · exact Q8378370.fallback
    · exact Q8378370.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C8.N508
namespace FM06.Lower.C8
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem push {p : Nat × Nat} {xs : BlockList} (h : blockOK 1024 p.1 p.2 = true) (ht : accepted 1024 xs) : accepted 1024 (p::xs) := by
  intro z hz; rcases List.mem_cons.mp hz with rfl|hm; exact h; exact ht z hm
theorem join {xs ys : BlockList} (a : accepted 1024 xs) (b : accepted 1024 ys) : accepted 1024 (xs++ys) := by
  intro z hz; exact (List.mem_append.mp hz).elim (a z) (b z)
def part0 : BlockList := N490.blocks
theorem partOK0 : accepted 1024 part0 := N490.all_blocks
def part1 : BlockList := N491.blocks
theorem partOK1 : accepted 1024 part1 := N491.all_blocks
def part2 : BlockList := N492.blocks
theorem partOK2 : accepted 1024 part2 := N492.all_blocks
def part3 : BlockList := N493.blocks
theorem partOK3 : accepted 1024 part3 := N493.all_blocks
def part4 : BlockList := N494.blocks
theorem partOK4 : accepted 1024 part4 := N494.all_blocks
def part5 : BlockList := N495.blocks
theorem partOK5 : accepted 1024 part5 := N495.all_blocks
def part6 : BlockList := N496.blocks
theorem partOK6 : accepted 1024 part6 := N496.all_blocks
def part7 : BlockList := N497.blocks
theorem partOK7 : accepted 1024 part7 := N497.all_blocks
def part8 : BlockList := N498.blocks
theorem partOK8 : accepted 1024 part8 := N498.all_blocks
def part9 : BlockList := N499.blocks
theorem partOK9 : accepted 1024 part9 := N499.all_blocks
def part10 : BlockList := N500.blocks
theorem partOK10 : accepted 1024 part10 := N500.all_blocks
def part11 : BlockList := N501.blocks
theorem partOK11 : accepted 1024 part11 := N501.all_blocks
def part12 : BlockList := N502.blocks
theorem partOK12 : accepted 1024 part12 := N502.all_blocks
def part13 : BlockList := N503.blocks
theorem partOK13 : accepted 1024 part13 := N503.all_blocks
def part14 : BlockList := N504.blocks
theorem partOK14 : accepted 1024 part14 := N504.all_blocks
def part15 : BlockList := N505.blocks
theorem partOK15 : accepted 1024 part15 := N505.all_blocks
def part16 : BlockList := N506.blocks
theorem partOK16 : accepted 1024 part16 := N506.all_blocks
def part17 : BlockList := N507.blocks
theorem partOK17 : accepted 1024 part17 := N507.all_blocks
def part18 : BlockList := N508.blocks
theorem partOK18 : accepted 1024 part18 := N508.all_blocks
def schedule : BlockList := ((((part0 ++ part1) ++ (part2 ++ part3)) ++ ((part4 ++ part5) ++ (part6 ++ (part7 ++ part8)))) ++ (((part9 ++ part10) ++ (part11 ++ (part12 ++ part13))) ++ ((part14 ++ part15) ++ (part16 ++ (part17 ++ part18)))))
theorem all_blocks : accepted 1024 schedule := (join (join (join (join partOK0 partOK1) (join partOK2 partOK3)) (join (join partOK4 partOK5) (join partOK6 (join partOK7 partOK8)))) (join (join (join partOK9 partOK10) (join partOK11 (join partOK12 partOK13))) (join (join partOK14 partOK15) (join partOK16 (join partOK17 partOK18)))))
theorem row_count : schedule.length = 295 := by decide +kernel
theorem closed : checkChunk 1024 10 6291456 8388608 = true :=
  chunk_of_linked _ _ _ _ schedule (by decide) (by decide) (by decide +kernel) all_blocks (by rw [row_count]; decide)
theorem sound : ∀ q : Nat, 6291456 ≤ q → q < 8388608 → LLS.Good2 q := checkChunk_sound closed
#check closed
#check sound
#print axioms all_blocks
#print axioms row_count
#print axioms closed
#print axioms sound
end FM06.Lower.C8

set_option exponentiation.threshold 4096
namespace FM06.LowerCampaign
theorem contiguous_good (q : Nat) (hlo : 6291456 ≤ q) (hhi : q < 2^2500) : LLS.Good2 q := by
  rcases lt_or_ge q 8388608 with h | h
  · exact FM06.Lower.C8.sound q hlo h
  rcases lt_or_ge q 16777216 with h | h
  · exact FM06.Lower.C9.sound q (by omega) h
  rcases lt_or_ge q 33554432 with h | h
  · exact FM06.Lower.C10.sound q (by omega) h
  rcases lt_or_ge q (2^26) with h | h
  · exact FM06.C11.chunk11_sound q (by omega) h
  rcases lt_or_ge q (2^27) with h | h
  · exact LLS.Check.checkChunk_sound W03Uniform.Chunk12.chunk12_ok q (by omega) h
  rcases lt_or_ge q (2^100) with h | h
  · exact LLS.Check.checkChunk_sound FM06.C13.chunk13 q (by omega) h
  exact FM06.Dyadic.whole q h hhi
#check contiguous_good
#print axioms contiguous_good
end FM06.LowerCampaign
