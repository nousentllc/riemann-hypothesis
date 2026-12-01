import LowerUnified
import NumericFamily4_03
import SeedProof4_02
namespace FM06.LowerSum4_390
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 390 = (65619078656385489304831679108818065772396901841744824368513345905800332711960311588817325464803667928790243797715081184349843399906089622210684173106762716963050270664097288131/14936930415221317530183586839594593220467862028502932613236855485617153285919173899849763046566700913227074103275158251254885471585091944889336713170270901332922880000000000000 : Rat) := by
  rw [ces_terms_cap 390 700 (by decide), primes_eq, entries_eq]
  exact s_0_391
end FM06.LowerSum4_390
namespace FM06.Lower.C4.N390
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 390 = base := by
  unfold coreData; simp only [show 390<NP by decide,ite_true,FM06.LowerSum4_390.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1161699≤q) (hi : q<1182281) :
    sumDiv q (wList anchor) 0 ≤ 1013197414960 ∨ Ankeny.Checker.checkGen q 390=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1013197414960) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1171170.fallback
    · exact Q1178100.fallback
    · exact Q1168860.fallback
    · exact Q1180410.fallback
    · exact Q1166550.fallback
    · exact Q1173900.fallback
    · exact Q1165710.fallback
    · exact Q1162980.fallback
    · exact Q1170960.fallback
    · exact Q1181040.fallback
    · exact Q1166550.fallback
    · exact Q1166880.fallback
    · exact Q1172490.fallback
    · exact Q1180410.fallback
    · exact Q1173900.fallback
    · exact Q1165710.fallback
    · exact Q1162980.fallback
    · exact Q1170960.fallback
    · exact Q1181040.fallback
    · exact Q1173900.fallback
    · exact Q1170960.fallback
    · exact Q1181040.fallback
    · exact Q1172490.fallback
    · exact Q1166880.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N390
namespace FM06.LowerSum4_391
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 391 = (8207182346551632907661959910419440653020980540059166794494422057859634253730630276836638862484925518092962404428166201499345969743398507316317356036010393026581896643543603307/1867116301902664691272948354949324152558482753562866576654606935702144160739896737481220380820837614153384262909394781406860683948136493111167089146283862666615360000000000000 : Rat) := by
  rw [ces_terms_cap 391 700 (by decide), primes_eq, entries_eq]
  exact s_0_392
end FM06.LowerSum4_391
namespace FM06.Lower.C4.N391
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 391 = base := by
  unfold coreData; simp only [show 391<NP by decide,ite_true,FM06.LowerSum4_391.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1182281≤q) (hi : q<1203227) :
    sumDiv q (wList anchor) 0 ≤ 1015350183581 ∨ Ankeny.Checker.checkGen q 391=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1015350183581) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1201200.fallback
    · exact Q1185030.fallback
    · exact Q1196580.fallback
    · exact Q1191960.fallback
    · exact Q1194270.fallback
    · exact Q1189650.fallback
    · exact Q1193010.fallback
    · exact Q1193010.fallback
    · exact Q1187550.fallback
    · exact Q1184820.fallback
    · exact Q1195740.fallback
    · exact Q1188810.fallback
    · exact Q1193010.fallback
    · exact Q1195740.fallback
    · exact Q1189650.fallback
    · exact Q1184040.fallback
    · exact Q1191960.fallback
    · exact Q1194270.fallback
    · exact Q1193010.fallback
    · exact Q1195740.fallback
    · exact Q1188810.fallback
    · exact Q1193010.fallback
    · exact Q1196580.fallback
    · exact Q1191960.fallback
    · exact Q1194270.fallback
    · exact Q1193010.fallback
    · exact Q1193010.fallback
    · exact Q1187550.fallback
    · exact Q1188810.fallback
    · exact Q1193010.fallback
    · exact Q1184040.fallback
    · exact Q1193010.fallback
    · exact Q1193010.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N391
