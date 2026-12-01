import LowerUnified
import NumericFamily4_10
import NumericFamily4_11
import NumericFamily4_12
import NumericFamily4_13
import SeedProof4_06
import SeedProof4_07
import SeedProof4_08
namespace FM06.LowerSum4_404
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 404 = (21060065707744511501316192807452732609682121260404486579814114123998412903891089437095024465810486731164653484270965254555472055884968372144625122302658248891603420508168460051843289/4755829022623976173705272948205880913837644462703162726458935365487587903316949454668765455448558170566021032038190736250048004839863764701095473453135233358994647454720000000000000 : Rat) := by
  rw [ces_terms_cap 404 700 (by decide), primes_eq, entries_eq]
  exact s_0_405
end FM06.LowerSum4_404
namespace FM06.Lower.C4.N404
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 404 = base := by
  unfold coreData; simp only [show 404<NP by decide,ite_true,FM06.LowerSum4_404.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1488416≤q) (hi : q<1514788) :
    sumDiv q (wList anchor) 0 ≤ 1042853651299 ∨ Ankeny.Checker.checkGen q 404=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1042853651299) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1501500.fallback
    · exact Q1492260.fallback
    · exact Q1492260.fallback
    · exact Q1503810.fallback
    · exact Q1489950.fallback
    · exact Q1504230.fallback
    · exact Q1506960.fallback
    · exact Q1504230.fallback
    · exact Q1492260.fallback
    · exact Q1504230.fallback
    · exact Q1492260.fallback
    · exact Q1504230.fallback
    · exact Q1504230.fallback
    · exact Q1492260.fallback
    · exact Q1504230.fallback
    · exact Q1504230.fallback
    · exact Q1504230.fallback
    · exact Q1492260.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N404
namespace FM06.LowerSum4_405
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 405 = (877991774568491478532325970909690095108177387177648562823089194178945866565381115135529803587403469960099470594547622629431118018247140632078760998348583697655723927071562098552961/198159542609332340571053039508578371409901852612631780269122306895316162638206227277865227310356590440250876334924614010418666868327656862545644727213968056624776977280000000000000 : Rat) := by
  rw [ces_terms_cap 405 700 (by decide), primes_eq, entries_eq]
  exact s_0_406
end FM06.LowerSum4_405
namespace FM06.Lower.C4.N405
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 405 = base := by
  unfold coreData; simp only [show 405<NP by decide,ite_true,FM06.LowerSum4_405.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1514788≤q) (hi : q<1541629) :
    sumDiv q (wList anchor) 0 ≤ 1044980911103 ∨ Ankeny.Checker.checkGen q 405=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1044980911103) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1531530.fallback
    · exact Q1531530.fallback
    · exact Q1536150.fallback
    · exact Q1540770.fallback
    · exact Q1540770.fallback
    · exact Q1538460.fallback
    · exact Q1515360.fallback
    · exact Q1519980.fallback
    · exact Q1531530.fallback
    · exact Q1523340.fallback
    · exact Q1540770.fallback
    · exact Q1531530.fallback
    · exact Q1540770.fallback
    · exact Q1531530.fallback
    · exact Q1540770.fallback
    · exact Q1519980.fallback
    · exact Q1540770.fallback
    · exact Q1531530.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N405
namespace FM06.LowerSum4_406
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 406 = (363508304386049418045552700028599943714599601559795969213349406690306982880032645899792317714951877723535489243780186048740029883522897551434625632649164877281276170246777192752033/81997052114206485753539188762170360583407663150054529766533368370475653505464645770151128542216520182172776414451564418104275945514892494846473680226469540672321507840000000000000 : Rat) := by
  rw [ces_terms_cap 406 700 (by decide), primes_eq, entries_eq]
  exact s_0_407
end FM06.LowerSum4_406
namespace FM06.Lower.C4.N406
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 406 = base := by
  unfold coreData; simp only [show 406<NP by decide,ite_true,FM06.LowerSum4_406.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1541629≤q) (hi : q<1568944) :
    sumDiv q (wList anchor) 0 ≤ 1047069625259 ∨ Ankeny.Checker.checkGen q 406=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1047069625259) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1561560.fallback
    · exact Q1556100.fallback
    · exact Q1560090.fallback
    · exact Q1560090.fallback
    · exact Q1560090.fallback
    · exact Q1560090.fallback
    · exact Q1560090.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N406
namespace FM06.LowerSum4_407
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 407 = (82402747375610855161040593551373956011318514201602876760514019215173370726183517469472409630622426916226394994299646327869605922307203778971126112285941679967995104641494885134319/18577457119624906928536222453929222319678298682434229400230216271435890247331833807299865060345930353773519656399182563476750018905717830863654193176309505308572841620000000000000 : Rat) := by
  rw [ces_terms_cap 407 700 (by decide), primes_eq, entries_eq]
  exact s_0_408
end FM06.LowerSum4_407
namespace FM06.Lower.C4.N407
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 407 = base := by
  unfold coreData; simp only [show 407<NP by decide,ite_true,FM06.LowerSum4_407.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1568944≤q) (hi : q<1596745) :
    sumDiv q (wList anchor) 0 ≤ 1049186365943 ∨ Ankeny.Checker.checkGen q 407=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1049186365943) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1591590.fallback
    · exact Q1570800.fallback
    · exact Q1580040.fallback
    · exact Q1593900.fallback
    · exact Q1575420.fallback
    · exact Q1589280.fallback
    · exact Q1591590.fallback
    · exact Q1577940.fallback
    · exact Q1569750.fallback
    · exact Q1583400.fallback
    · exact Q1591590.fallback
    · exact Q1591590.fallback
    · exact Q1591590.fallback
    · exact Q1583400.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N407
namespace FM06.LowerSum4_408
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 408 = (42213336065865689930105921893804112621917675714984011705034321330349700257578516464265828975078122519005428400880400388779655572631701768313414604828289884844270591316873337298554203/9511658045247952347410545896411761827675288925406325452917870730975175806633898909337530910897116341132042064076381472500096009679727529402190946906270466717989294909440000000000000 : Rat) := by
  rw [ces_terms_cap 408 700 (by decide), primes_eq, entries_eq]
  exact s_0_409
end FM06.LowerSum4_408
namespace FM06.Lower.C4.N408
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 408 = base := by
  unfold coreData; simp only [show 408<NP by decide,ite_true,FM06.LowerSum4_408.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1596745≤q) (hi : q<1625038) :
    sumDiv q (wList anchor) 0 ≤ 1051264506750 ∨ Ankeny.Checker.checkGen q 408=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1051264506750) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1621620.fallback
    · exact Q1610070.fallback
    · exact Q1623930.fallback
    · exact Q1607760.fallback
    · exact Q1623930.fallback
    · exact Q1610070.fallback
    · exact Q1624350.fallback
    · exact Q1607970.fallback
    · exact Q1607970.fallback
    · exact Q1610070.fallback
    · exact Q1607970.fallback
    · exact Q1623930.fallback
    · exact Q1610070.fallback
    · exact Q1623930.fallback
    · exact Q1607970.fallback
    · exact Q1610070.fallback
    · exact Q1607970.fallback
    · exact Q1610070.fallback
    · exact Q1623930.fallback
    · exact Q1610070.fallback
    · exact Q1607970.fallback
    · exact Q1607970.fallback
    · exact Q1623930.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N408
namespace FM06.LowerSum4_409
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 409 = (1079666757539194408818009326170915340626389132502508730027815801589416732798690208155148614699757760312344280039141826053588686672087768166664198359830679687154631914309710818236893697/243141758781650781880682079477025661719949573155699194390213070560552931557079040869940633909807536470187825262952501390783704247438034970343506080291538805478601351122560000000000000 : Rat) := by
  rw [ces_terms_cap 409 700 (by decide), primes_eq, entries_eq]
  exact s_0_410
end FM06.LowerSum4_409
namespace FM06.Lower.C4.N409
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 409 = base := by
  unfold coreData; simp only [show 409<NP by decide,ite_true,FM06.LowerSum4_409.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1625038≤q) (hi : q<1653832) :
    sumDiv q (wList anchor) 0 ≤ 1053337349218 ∨ Ankeny.Checker.checkGen q 409=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1053337349218) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1651650.fallback
    · exact Q1649340.fallback
    · exact Q1647030.fallback
    · exact Q1647030.fallback
    · exact Q1632540.fallback
    · exact Q1627920.fallback
    · exact Q1647030.fallback
    · exact Q1647030.fallback
    · exact Q1647030.fallback
    · exact Q1647030.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N409
namespace FM06.LowerSum4_410
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 410 = (4321043845081114713308595790716842726676501435339102911221764560938763862407896672080716313663491423803734651264717241061813887483741461021385125101971226379107407615461794471044169363/972567035126603127522728317908102646879798292622796777560852282242211726228316163479762535639230145880751301051810005563134816989752139881374024321166155221914405404490240000000000000 : Rat) := by
  rw [ces_terms_cap 410 700 (by decide), primes_eq, entries_eq]
  exact s_0_411
end FM06.LowerSum4_410
namespace FM06.Lower.C4.N410
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 410 = base := by
  unfold coreData; simp only [show 410<NP by decide,ite_true,FM06.LowerSum4_410.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1653832≤q) (hi : q<1683137) :
    sumDiv q (wList anchor) 0 ≤ 1055446687996 ∨ Ankeny.Checker.checkGen q 410=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1055446687996) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1681680.fallback
    · exact Q1667820.fallback
    · exact Q1674750.fallback
    · exact Q1670760.fallback
    · exact Q1659840.fallback
    · exact Q1662570.fallback
    · exact Q1677390.fallback
    · exact Q1677390.fallback
    · exact Q1677390.fallback
    · exact Q1677390.fallback
    · exact Q1677390.fallback
    · exact Q1677390.fallback
    · exact Q1677390.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N410
namespace FM06.LowerSum4_411
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 411 = (540426136749510952581139078702005334127116349210450153551198384601429620534007935086485475533837977995154249359194680732060917378689905509997923986293617294003374827514593846599957661/121570879390825390940341039738512830859974786577849597195106535280276465778539520434970316954903768235093912631476250695391852123719017485171753040145769402739300675561280000000000000 : Rat) := by
  rw [ces_terms_cap 411 700 (by decide), primes_eq, entries_eq]
  exact s_0_412
end FM06.LowerSum4_411
namespace FM06.Lower.C4.N411
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 411 = base := by
  unfold coreData; simp only [show 411<NP by decide,ite_true,FM06.LowerSum4_411.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1683137≤q) (hi : q<1712961) :
    sumDiv q (wList anchor) 0 ≤ 1057517304408 ∨ Ankeny.Checker.checkGen q 411=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1057517304408) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1711710.fallback
    · exact Q1688610.fallback
    · exact Q1711710.fallback
    · exact Q1700160.fallback
    · exact Q1709400.fallback
    · exact Q1688610.fallback
    · exact Q1711710.fallback
    · exact Q1695330.fallback
    · exact Q1695750.fallback
    · exact Q1688610.fallback
    · exact Q1711710.fallback
    · exact Q1688610.fallback
    · exact Q1711710.fallback
    · exact Q1688610.fallback
    · exact Q1711710.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N411
