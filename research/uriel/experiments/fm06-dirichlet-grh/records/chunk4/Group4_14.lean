import LowerUnified
import NumericFamily4_14
import NumericFamily4_15
import NumericFamily4_16
import NumericFamily4_17
import SeedProof4_08
import SeedProof4_09
namespace FM06.LowerSum4_412
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 412 = (8651525722240422289888574307526609511080347203489747651222121879388873791477662842600168924798480871536908430910340542032470382591897182596982751660478759756952212346585599039384524951/1945134070253206255045456635816205293759596585245593555121704564484423452456632326959525071278460291761502602103620011126269633979504279762748048642332310443828810808980480000000000000 : Rat) := by
  rw [ces_terms_cap 412 700 (by decide), primes_eq, entries_eq]
  exact s_0_413
end FM06.LowerSum4_412
namespace FM06.Lower.C4.N412
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 412 = base := by
  unfold coreData; simp only [show 412<NP by decide,ite_true,FM06.LowerSum4_412.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1712961≤q) (hi : q<1743313) :
    sumDiv q (wList anchor) 0 ≤ 1059616216481 ∨ Ankeny.Checker.checkGen q 412=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1059616216481) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1741740.fallback
    · exact Q1727880.fallback
    · exact Q1741740.fallback
    · exact Q1718640.fallback
    · exact Q1717170.fallback
    · exact Q1741740.fallback
    · exact Q1717170.fallback
    · exact Q1717170.fallback
    · exact Q1741740.fallback
    · exact Q1717170.fallback
    · exact Q1741740.fallback
    · exact Q1717170.fallback
    · exact Q1717170.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N412
namespace FM06.LowerSum4_413
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 413 = (1082026307464081096457207823201434370432896181376401893115722715338205453857735472510233264807333442751294855715513434061962167849109703337217747952290457238003156812303439610536176447/243141758781650781880682079477025661719949573155699194390213070560552931557079040869940633909807536470187825262952501390783704247438034970343506080291538805478601351122560000000000000 : Rat) := by
  rw [ces_terms_cap 413 700 (by decide), primes_eq, entries_eq]
  exact s_0_414
end FM06.LowerSum4_413
namespace FM06.Lower.C4.N413
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 413 = base := by
  unfold coreData; simp only [show 413<NP by decide,ite_true,FM06.LowerSum4_413.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1743313≤q) (hi : q<1772474) :
    sumDiv q (wList anchor) 0 ≤ 1061850017015 ∨ Ankeny.Checker.checkGen q 413=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1061850017015) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1771770.fallback
    · exact Q1767150.fallback
    · exact Q1755600.fallback
    · exact Q1753290.fallback
    · exact Q1771770.fallback
    · exact Q1763580.fallback
    · exact Q1763580.fallback
    · exact Q1758120.fallback
    · exact Q1771770.fallback
    · exact Q1763580.fallback
    · exact Q1771770.fallback
    · exact Q1763580.fallback
    · exact Q1771770.fallback
    · exact Q1763580.fallback
    · exact Q1763580.fallback
    · exact Q1763580.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N413
namespace FM06.LowerSum4_414
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 414 = (4330436282801441910573836571273085991854438307605661446141523537012857049520675013522164029987784143269746537479531967347908463187264831427992735247123300010701145807859736886710905413/972567035126603127522728317908102646879798292622796777560852282242211726228316163479762535639230145880751301051810005563134816989752139881374024321166155221914405404490240000000000000 : Rat) := by
  rw [ces_terms_cap 414 700 (by decide), primes_eq, entries_eq]
  exact s_0_415
end FM06.LowerSum4_414
namespace FM06.Lower.C4.N414
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 414 = base := by
  unfold coreData; simp only [show 414<NP by decide,ite_true,FM06.LowerSum4_414.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1772474≤q) (hi : q<1803882) :
    sumDiv q (wList anchor) 0 ≤ 1063905084409 ∨ Ankeny.Checker.checkGen q 414=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1063905084409) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1801800.fallback
    · exact Q1799490.fallback
    · exact Q1790250.fallback
    · exact Q1799490.fallback
    · exact Q1799490.fallback
    · exact Q1799490.fallback
    · exact Q1799490.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N414
namespace FM06.LowerSum4_415
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 415 = (135398628179889452606011246768474820881048977941541547438102979134633300243233427003723378265675483674865288508360261738983938722313708622687821172246555500879467897212543667589673659/30392719847706347735085259934628207714993696644462399298776633820069116444634880108742579238725942058773478157869062673847963030929754371292938260036442350684825168890320000000000000 : Rat) := by
  rw [ces_terms_cap 415 700 (by decide), primes_eq, entries_eq]
  exact s_0_416
end FM06.LowerSum4_415
namespace FM06.Lower.C4.N415
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 415 = base := by
  unfold coreData; simp only [show 415<NP by decide,ite_true,FM06.LowerSum4_415.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1803882≤q) (hi : q<1835847) :
    sumDiv q (wList anchor) 0 ≤ 1065988627870 ∨ Ankeny.Checker.checkGen q 415=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1065988627870) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1831830.fallback
    · exact Q1806420.fallback
    · exact Q1806420.fallback
    · exact Q1808730.fallback
    · exact Q1831830.fallback
    · exact Q1809990.fallback
    · exact Q1815450.fallback
    · exact Q1820910.fallback
    · exact Q1820910.fallback
    · exact Q1831830.fallback
    · exact Q1806420.fallback
    · exact Q1820910.fallback
    · exact Q1831830.fallback
    · exact Q1806420.fallback
    · exact Q1820910.fallback
    · exact Q1820910.fallback
    · exact Q1831830.fallback
    · exact Q1806420.fallback
    · exact Q1820910.fallback
    · exact Q1820910.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N415
namespace FM06.LowerSum4_416
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 416 = (69361036283771804239926552833216678537420130568407679278977860826636062921489244831566039166207623503490269087135473742514588796350940800284597613175364149958784345596585720772439136233/15561072562025650040363653086529642350076772681964748440973636515875387619653058615676200570227682334092020816828960089010157071836034238101984389138658483550630486471843840000000000000 : Rat) := by
  rw [ces_terms_cap 416 700 (by decide), primes_eq, entries_eq]
  exact s_0_417
end FM06.LowerSum4_416
namespace FM06.Lower.C4.N416
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 416 = base := by
  unfold coreData; simp only [show 416<NP by decide,ite_true,FM06.LowerSum4_416.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1835847≤q) (hi : q<1868378) :
    sumDiv q (wList anchor) 0 ≤ 1068033329105 ∨ Ankeny.Checker.checkGen q 416=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1068033329105) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1861860.fallback
    · exact Q1845690.fallback
    · exact Q1843380.fallback
    · exact Q1859550.fallback
    · exact Q1861860.fallback
    · exact Q1845690.fallback
    · exact Q1856400.fallback
    · exact Q1867320.fallback
    · exact Q1861860.fallback
    · exact Q1845690.fallback
    · exact Q1861860.fallback
    · exact Q1845690.fallback
    · exact Q1861860.fallback
    · exact Q1845690.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N416
namespace FM06.LowerSum4_417
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 417 = (1084340590244125833254407308298514186238319162166383436767890407720110938061930947621095667430830934639857890371714843355546709339282296825842212660482421310657945021606641231760173197/243141758781650781880682079477025661719949573155699194390213070560552931557079040869940633909807536470187825262952501390783704247438034970343506080291538805478601351122560000000000000 : Rat) := by
  rw [ces_terms_cap 417 700 (by decide), primes_eq, entries_eq]
  exact s_0_418
end FM06.LowerSum4_417
namespace FM06.Lower.C4.N417
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 417 = base := by
  unfold coreData; simp only [show 417<NP by decide,ite_true,FM06.LowerSum4_417.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1868378≤q) (hi : q<1901486) :
    sumDiv q (wList anchor) 0 ≤ 1070106613556 ∨ Ankeny.Checker.checkGen q 417=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1070106613556) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1891890.fallback
    · exact Q1884960.fallback
    · exact Q1887270.fallback
    · exact Q1875720.fallback
    · exact Q1887270.fallback
    · exact Q1883700.fallback
    · exact Q1887270.fallback
    · exact Q1874730.fallback
    · exact Q1874730.fallback
    · exact Q1874730.fallback
    · exact Q1887270.fallback
    · exact Q1874730.fallback
    · exact Q1887270.fallback
    · exact Q1874730.fallback
    · exact Q1874730.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N417
namespace FM06.LowerSum4_418
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 418 = (4339648960948174328944048820144042304588778301934104028239851719286489123004500659433631885712568868104829966541910048154843334092634644506244218882320310032120841164039536863800287663/972567035126603127522728317908102646879798292622796777560852282242211726228316163479762535639230145880751301051810005563134816989752139881374024321166155221914405404490240000000000000 : Rat) := by
  rw [ces_terms_cap 418 700 (by decide), primes_eq, entries_eq]
  exact s_0_419
end FM06.LowerSum4_418
namespace FM06.Lower.C4.N418
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 418 = base := by
  unfold coreData; simp only [show 418<NP by decide,ite_true,FM06.LowerSum4_418.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1901486≤q) (hi : q<1933293) :
    sumDiv q (wList anchor) 0 ≤ 1072315402637 ∨ Ankeny.Checker.checkGen q 418=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1072315402637) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1921920.fallback
    · exact Q1924230.fallback
    · exact Q1931160.fallback
    · exact Q1912680.fallback
    · exact Q1902810.fallback
    · exact Q1919190.fallback
    · exact Q1919190.fallback
    · exact Q1902810.fallback
    · exact Q1902810.fallback
    · exact Q1919190.fallback
    · exact Q1902810.fallback
    · exact Q1919190.fallback
    · exact Q1919190.fallback
    · exact Q1902810.fallback
    · exact Q1919190.fallback
    · exact Q1919190.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N418
namespace FM06.LowerSum4_419
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 419 = (227408303353183981141109177924812212998837787240422924384959354655794982768057716331816085397635196844544361361127055192549639515439961462714419533491887555084446364637146905445133949209/50938198464755838804002895650436876130329435576118981224749638282435839161208059062252562804104678890504349392588549041369186039838268326286964523821077379747766983060176320000000000000 : Rat) := by
  rw [ces_terms_cap 419 700 (by decide), primes_eq, entries_eq]
  exact s_0_420
end FM06.LowerSum4_419
namespace FM06.Lower.C4.N419
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 419 = base := by
  unfold coreData; simp only [show 419<NP by decide,ite_true,FM06.LowerSum4_419.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1933293≤q) (hi : q<1967550) :
    sumDiv q (wList anchor) 0 ≤ 1074378628706 ∨ Ankeny.Checker.checkGen q 419=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1074378628706) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1951950.fallback
    · exact Q1963500.fallback
    · exact Q1965810.fallback
    · exact Q1965810.fallback
    · exact Q1949220.fallback
    · exact Q1946490.fallback
    · exact Q1946490.fallback
    · exact Q1967070.fallback
    · exact Q1967070.fallback
    · exact Q1967070.fallback
    · exact Q1946490.fallback
    · exact Q1965810.fallback
    · exact Q1965810.fallback
    · exact Q1946490.fallback
    · exact Q1967070.fallback
    · exact Q1946490.fallback
    · exact Q1939938.fallback
    · exact Q1939938.fallback
    · exact Q1939938.fallback
    · exact Q1965810.fallback
    · exact Q1939938.fallback
    · exact Q1946490.fallback
    · exact Q1967070.fallback
    · exact Q1939938.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N419
