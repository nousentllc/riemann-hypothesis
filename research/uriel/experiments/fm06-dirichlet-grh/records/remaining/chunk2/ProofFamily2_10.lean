import LowerUnified
import NumericFamily2_10
import RemainingLift2_10
namespace FM06.LowerSum2_331
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 331 = (1485623735780745762497340699440920123291770324755816356948314253672291539003590037013392713696389150240743060363452776238710635816278089601492775499/351158586276506496753891772195593292480090668366321544812011869935491405442460196585518573576822966065615599373641078713182756322115520000000000000 : Rat) := by
  rw [ces_terms_cap 331 700 (by decide), primes_eq, entries_eq]
  exact s_0_332
end FM06.LowerSum2_331
namespace FM06.Lower.C2.N331
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 331 = base := by
  unfold coreData; simp only [show 331<NP by decide,ite_true,FM06.LowerSum2_331.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 386733≤q) (hi : q<394346) :
    sumDiv q (wList anchor) 0 ≤ 886493497384 ∨ Ankeny.Checker.checkGen q 331=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=886493497384) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q390390.fallback
    · exact Q392700.fallback
    · exact Q388080.fallback
    · exact Q390390.fallback
    · exact Q392700.fallback
    · exact Q387660.fallback
    · exact Q387660.fallback
    · exact Q390390.fallback
    · exact Q393120.fallback
    · exact Q389130.fallback
    · exact Q389130.fallback
    · exact Q392700.fallback
    · exact Q387030.fallback
    · exact Q387030.fallback
    · exact Q391020.fallback
    · exact Q391230.fallback
    · exact Q387660.fallback
    · exact Q387030.fallback
    · exact Q389130.fallback
    · exact Q390390.fallback
    · exact Q387090.fallback
    · exact Q388740.fallback
    · exact Q387090.fallback
    · exact Q392370.fallback
    · exact Q388740.fallback
    · exact Q392370.fallback
    · exact Q391170.fallback
    · exact Q392730.fallback
    · exact Q392730.fallback
    · exact Q391170.fallback
    · exact Q387660.fallback
    · exact Q387090.fallback
    · exact Q391170.fallback
    · exact Q389130.fallback
    · exact Q388740.fallback
    · exact Q392730.fallback
    · exact Q387030.fallback
    · exact Q392370.fallback
    · exact Q390390.fallback
    · exact Q392700.fallback
    · exact Q393162.fallback
    · exact Q393162.fallback
    · exact Q389298.fallback
    · exact Q389298.fallback
    · exact Q387660.fallback
    · exact Q393414.fallback
    · exact Q393414.fallback
    · exact Q389130.fallback
    · exact Q393414.fallback
    · exact Q387030.fallback
    · exact Q389298.fallback
    · exact Q393162.fallback
    · exact Q387090.fallback
    · exact Q388740.fallback
    · exact Q393162.fallback
    · exact Q392370.fallback
    · exact Q391170.fallback
    · exact Q392730.fallback
    · exact Q389298.fallback
    · exact Q393414.fallback
    · exact Q390390.fallback
    · exact Q392700.fallback
    · exact Q387090.fallback
    · exact Q390390.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N331
namespace FM06.LowerSum2_332
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 332 = (23786748799136784526247641860473210745636508489346938573979825572344345307292469692219819511616856285307246036479651184007590176714063198420874624859/5618537380424103948062268355129492679681450693861144716992189918967862487079363145368297177229167457049849589978257259410924101153848320000000000000 : Rat) := by
  rw [ces_terms_cap 332 700 (by decide), primes_eq, entries_eq]
  exact s_0_333
end FM06.LowerSum2_332
namespace FM06.Lower.C2.N332
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 332 = base := by
  unfold coreData; simp only [show 332<NP by decide,ite_true,FM06.LowerSum2_332.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 394346≤q) (hi : q<402110) :
    sumDiv q (wList anchor) 0 ≤ 888625254237 ∨ Ankeny.Checker.checkGen q 332=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=888625254237) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q395010.fallback
    · exact Q401940.fallback
    · exact Q397320.fallback
    · exact Q399630.fallback
    · exact Q395010.fallback
    · exact Q397320.fallback
    · exact Q399630.fallback
    · exact Q401940.fallback
    · exact Q395850.fallback
    · exact Q398580.fallback
    · exact Q395850.fallback
    · exact Q398580.fallback
    · exact Q401310.fallback
    · exact Q396270.fallback
    · exact Q396270.fallback
    · exact Q399840.fallback
    · exact Q395010.fallback
    · exact Q399000.fallback
    · exact Q396060.fallback
    · exact Q400890.fallback
    · exact Q396060.fallback
    · exact Q400890.fallback
    · exact Q397110.fallback
    · exact Q396270.fallback
    · exact Q396060.fallback
    · exact Q397320.fallback
    · exact Q397110.fallback
    · exact Q398580.fallback
    · exact Q400890.fallback
    · exact Q399630.fallback
    · exact Q394680.fallback
    · exact Q398970.fallback
    · exact Q394680.fallback
    · exact Q398970.fallback
    · exact Q398310.fallback
    · exact Q394680.fallback
    · exact Q401940.fallback
    · exact Q398970.fallback
    · exact Q397320.fallback
    · exact Q398310.fallback
    · exact Q399630.fallback
    · exact Q394680.fallback
    · exact Q395850.fallback
    · exact Q398970.fallback
    · exact Q398580.fallback
    · exact Q397290.fallback
    · exact Q396270.fallback
    · exact Q397290.fallback
    · exact Q398310.fallback
    · exact Q397290.fallback
    · exact Q396060.fallback
    · exact Q400890.fallback
    · exact Q397110.fallback
    · exact Q395010.fallback
    · exact Q401940.fallback
    · exact Q397320.fallback
    · exact Q399630.fallback
    · exact Q399126.fallback
    · exact Q395850.fallback
    · exact Q399126.fallback
    · exact Q398580.fallback
    · exact Q396270.fallback
    · exact Q399126.fallback
    · exact Q396060.fallback
    · exact Q400890.fallback
    · exact Q397110.fallback
    · exact Q394680.fallback
    · exact Q398970.fallback
    · exact Q398310.fallback
    · exact Q399126.fallback
    · exact Q397290.fallback
    · exact Q395010.fallback
    · exact Q401940.fallback
    · exact Q397320.fallback
    · exact Q395850.fallback
    · exact Q396270.fallback
    · exact Q394680.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N332
