import LowerUnified
import NumericFamily4_06
import NumericFamily4_07
import NumericFamily4_08
import NumericFamily4_09
import SeedProof4_04
import SeedProof4_05
import SeedProof4_06
namespace FM06.LowerSum4_396
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 396 = (131692903536006779124130754225034514746079819113272903436718629624237206493403340593314411690656210416301732327087954344735002678420345565665707073361897768913843476823417348537/29873860830442635060367173679189186440935724057005865226473710971234306571838347799699526093133401826454148206550316502509770943170183889778673426340541802665845760000000000000 : Rat) := by
  rw [ces_terms_cap 396 700 (by decide), primes_eq, entries_eq]
  exact s_0_397
end FM06.LowerSum4_396
namespace FM06.Lower.C4.N396
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 396 = base := by
  unfold coreData; simp only [show 396<NP by decide,ite_true,FM06.LowerSum4_396.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1292054≤q) (hi : q<1314946) :
    sumDiv q (wList anchor) 0 ≤ 1025979118518 ∨ Ankeny.Checker.checkGen q 396=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1025979118518) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1295910.fallback
    · exact Q1302840.fallback
    · exact Q1312080.fallback
    · exact Q1299480.fallback
    · exact Q1296750.fallback
    · exact Q1313130.fallback
    · exact Q1302210.fallback
    · exact Q1313760.fallback
    · exact Q1312740.fallback
    · exact Q1304160.fallback
    · exact Q1302840.fallback
    · exact Q1312080.fallback
    · exact Q1302210.fallback
    · exact Q1302840.fallback
    · exact Q1304160.fallback
    · exact Q1299480.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N396
namespace FM06.LowerSum4_397
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 397 = (6538955151038127293215036270977449657784659898863156777482158989830443268424687855945625736332336547698583580176459294162761449430301000056270965673664702004124893888260770945883/1482490343710715764870720993829763377131435306328916061863757906947502463627478009560088982371745065637787104750059456437047383054820375530266668782149386957292595840000000000000 : Rat) := by
  rw [ces_terms_cap 397 700 (by decide), primes_eq, entries_eq]
  exact s_0_398
end FM06.LowerSum4_397
namespace FM06.Lower.C4.N397
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 397 = base := by
  unfold coreData; simp only [show 397<NP by decide,ite_true,FM06.LowerSum4_397.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1314946≤q) (hi : q<1339550) :
    sumDiv q (wList anchor) 0 ≤ 1028013470532 ∨ Ankeny.Checker.checkGen q 397=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1028013470532) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1321320.fallback
    · exact Q1335180.fallback
    · exact Q1316700.fallback
    · exact Q1328250.fallback
    · exact Q1325940.fallback
    · exact Q1318590.fallback
    · exact Q1328040.fallback
    · exact Q1328040.fallback
    · exact Q1325940.fallback
    · exact Q1328040.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N397
namespace FM06.LowerSum4_398
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 398 = (26170750161040176794880920630784989473536732440864742579147437526645277221302278220485946873133307534195990326605999246196169961447635111261805897525079119995242981901167526773907/5929961374842863059482883975319053508525741225315664247455031627790009854509912038240355929486980262551148419000237825748189532219281502121066675128597547829170383360000000000000 : Rat) := by
  rw [ces_terms_cap 398 700 (by decide), primes_eq, entries_eq]
  exact s_0_399
end FM06.LowerSum4_398
namespace FM06.Lower.C4.N398
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 398 = base := by
  unfold coreData; simp only [show 398<NP by decide,ite_true,FM06.LowerSum4_398.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1339550≤q) (hi : q<1363284) :
    sumDiv q (wList anchor) 0 ≤ 1030169489406 ∨ Ankeny.Checker.checkGen q 398=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1030169489406) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1351350.fallback
    · exact Q1360590.fallback
    · exact Q1339800.fallback
    · exact Q1360590.fallback
    · exact Q1346730.fallback
    · exact Q1362900.fallback
    · exact Q1349040.fallback
    · exact Q1345890.fallback
    · exact Q1348620.fallback
    · exact Q1345890.fallback
    · exact Q1354080.fallback
    · exact Q1343160.fallback
    · exact Q1356600.fallback
    · exact Q1345890.fallback
    · exact Q1360590.fallback
    · exact Q1349040.fallback
    · exact Q1360590.fallback
    · exact Q1346730.fallback
    · exact Q1349040.fallback
    · exact Q1345890.fallback
    · exact Q1360590.fallback
    · exact Q1346730.fallback
    · exact Q1345890.fallback
    · exact Q1354080.fallback
    · exact Q1343160.fallback
    · exact Q1345890.fallback
    · exact Q1360590.fallback
    · exact Q1345890.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N398
namespace FM06.LowerSum4_399
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 399 = (3273200610382028379417210283143064399866290445969186131065066351929478934178636951210889737380439335675018037173608408784989382085526178093683960194293055367688935494602521005629/741245171855357882435360496914881688565717653164458030931878953473751231813739004780044491185872532818893552375029728218523691527410187765133334391074693478646297920000000000000 : Rat) := by
  rw [ces_terms_cap 399 700 (by decide), primes_eq, entries_eq]
  exact s_0_400
end FM06.LowerSum4_399
namespace FM06.Lower.C4.N399
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 399 = base := by
  unfold coreData; simp only [show 399<NP by decide,ite_true,FM06.LowerSum4_399.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1363284≤q) (hi : q<1387439) :
    sumDiv q (wList anchor) 0 ≤ 1032287189133 ∨ Ankeny.Checker.checkGen q 399=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1032287189133) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1381380.fallback
    · exact Q1374450.fallback
    · exact Q1381380.fallback
    · exact Q1367520.fallback
    · exact Q1381380.fallback
    · exact Q1376550.fallback
    · exact Q1385670.fallback
    · exact Q1385670.fallback
    · exact Q1381380.fallback
    · exact Q1385670.fallback
    · exact Q1385670.fallback
    · exact Q1381380.fallback
    · exact Q1376550.fallback
    · exact Q1385670.fallback
    · exact Q1381380.fallback
    · exact Q1385670.fallback
    · exact Q1381380.fallback
    · exact Q1374450.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N399
namespace FM06.LowerSum4_400
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 400 = (209603082651697576196737280730657946365575573912062334284374069102259463634362231295538264558593366406786219986542567633945931411556806933357593093307707514184389148017556368878411/47439690998742904475863071802552428068205929802525313979640253022320078836079296305922847435895842100409187352001902605985516257754252016968533401028780382633363066880000000000000 : Rat) := by
  rw [ces_terms_cap 400 700 (by decide), primes_eq, entries_eq]
  exact s_0_401
end FM06.LowerSum4_400
namespace FM06.Lower.C4.N400
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 400 = base := by
  unfold coreData; simp only [show 400<NP by decide,ite_true,FM06.LowerSum4_400.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1387439≤q) (hi : q<1412021) :
    sumDiv q (wList anchor) 0 ≤ 1034399487338 ∨ Ankeny.Checker.checkGen q 400=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1034399487338) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1411410.fallback
    · exact Q1404480.fallback
    · exact Q1406790.fallback
    · exact Q1390620.fallback
    · exact Q1411410.fallback
    · exact Q1409100.fallback
    · exact Q1392300.fallback
    · exact Q1400490.fallback
    · exact Q1408680.fallback
    · exact Q1411410.fallback
    · exact Q1395870.fallback
    · exact Q1411410.fallback
    · exact Q1411410.fallback
    · exact Q1408680.fallback
    · exact Q1411410.fallback
    · exact Q1395870.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N400
namespace FM06.LowerSum4_401
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 401 = (2628062979207580758143498212318283268046089571918147824519428778716762401384503495322166603535243570300991105999024680638226758384670283215180027097646829671193958175746097459468333/594478627827997021713159118525735114229705557837895340807366920685948487914618681833595681931069771320752629004773842031256000604982970587636934181641904169874330931840000000000000 : Rat) := by
  rw [ces_terms_cap 401 700 (by decide), primes_eq, entries_eq]
  exact s_0_402
end FM06.LowerSum4_401
namespace FM06.Lower.C4.N401
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 401 = base := by
  unfold coreData; simp only [show 401<NP by decide,ite_true,FM06.LowerSum4_401.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1412021≤q) (hi : q<1437039) :
    sumDiv q (wList anchor) 0 ≤ 1036539479264 ∨ Ankeny.Checker.checkGen q 401=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1036539479264) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1413720.fallback
    · exact Q1434510.fallback
    · exact Q1432200.fallback
    · exact Q1420650.fallback
    · exact Q1425060.fallback
    · exact Q1414140.fallback
    · exact Q1424430.fallback
    · exact Q1420650.fallback
    · exact Q1425060.fallback
    · exact Q1424430.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N401
namespace FM06.LowerSum4_402
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 402 = (10518208383302081588217423890731761783621595224971081683400313909760408947120636218314017749780082664362221784301497642543645767982409518845366336346922052952980189693568415904184707/2377914511311988086852636474102940456918822231351581363229467682743793951658474727334382727724279085283010516019095368125024002419931882350547736726567616679497323727360000000000000 : Rat) := by
  rw [ces_terms_cap 402 700 (by decide), primes_eq, entries_eq]
  exact s_0_403
end FM06.LowerSum4_402
namespace FM06.Lower.C4.N402
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 402 = base := by
  unfold coreData; simp only [show 402<NP by decide,ite_true,FM06.LowerSum4_402.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1437039≤q) (hi : q<1462501) :
    sumDiv q (wList anchor) 0 ≤ 1038649580687 ∨ Ankeny.Checker.checkGen q 402=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1038649580687) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1441440.fallback
    · exact Q1452990.fallback
    · exact Q1448370.fallback
    · exact Q1452990.fallback
    · exact Q1438710.fallback
    · exact Q1452360.fallback
    · exact Q1444170.fallback
    · exact Q1438710.fallback
    · exact Q1455090.fallback
    · exact Q1438710.fallback
    · exact Q1452990.fallback
    · exact Q1458600.fallback
    · exact Q1452990.fallback
    · exact Q1438710.fallback
    · exact Q1452990.fallback
    · exact Q1452990.fallback
    · exact Q1452990.fallback
    · exact Q1438710.fallback
    · exact Q1455090.fallback
    · exact Q1452990.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N402
namespace FM06.LowerSum4_403
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 403 = (1315516911143273592079602256696591225833075337320111837135449324561315726322657541261698213012610352166388517542173857587275272025076339601279705632226990006700050744333829423690229/297239313913998510856579559262867557114852778918947670403683460342974243957309340916797840965534885660376314502386921015628000302491485293818467090820952084937165465920000000000000 : Rat) := by
  rw [ces_terms_cap 403 700 (by decide), primes_eq, entries_eq]
  exact s_0_404
end FM06.LowerSum4_403
namespace FM06.Lower.C4.N403
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 403 = base := by
  unfold coreData; simp only [show 403<NP by decide,ite_true,FM06.LowerSum4_403.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1462501≤q) (hi : q<1488416) :
    sumDiv q (wList anchor) 0 ≤ 1040754293746 ∨ Ankeny.Checker.checkGen q 403=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1040754293746) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1471470.fallback
    · exact Q1487640.fallback
    · exact Q1473780.fallback
    · exact Q1469160.fallback
    · exact Q1485120.fallback
    · exact Q1477980.fallback
    · exact Q1468320.fallback
    · exact Q1477980.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N403
