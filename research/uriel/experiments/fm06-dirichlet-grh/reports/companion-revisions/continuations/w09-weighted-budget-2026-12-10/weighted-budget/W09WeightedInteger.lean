import W09IntegerCertificate

/-! Candidate integer gate; imports the existing literal cell rows. Not compiled. -/
namespace FM06.W09.WeightedInteger
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open FM06.W09.IntegerCertificate

def weightNum (p : Nat) : Nat :=
  if 31 ≤ p then 3304964 else
  if 29 ≤ p then 3244444 else
  if 23 ≤ p then 3025641 else
  if 19 ≤ p then 2838095 else
  if 17 ≤ p then 2727272 else
  if 13 ≤ p then 2476190 else
  if 11 ≤ p then 2315789 else
  if 7 ≤ p then 1878787 else
  if 5 ≤ p then 1555555 else
  if 3 ≤ p then 1066666 else
  if 2 ≤ p then 666666 else
  0

def weightedUpper (c : Cell) (lambda budget : Nat) : Nat :=
  lambda * budget + (c.rows.map (fun row => row.2 - lambda * weightNum row.1)).sum

def ValidWeighted (c : Cell) (lambda budget expected : Nat) : Prop :=
  weightedUpper c lambda budget = expected ∧ expected < c.lhsEven ∧ expected < c.lhsOdd

theorem weightedCell01 : ValidWeighted cell01 1079919 17095056 54047736391066 := by
  unfold ValidWeighted
  decide

theorem weightedCell02 : ValidWeighted cell02 1126939 18363960 59609038699321 := by
  unfold ValidWeighted
  decide

theorem weightedCell03 : ValidWeighted cell03 1190231 19707838 66979425579665 := by
  unfold ValidWeighted
  decide

theorem weightedCell04 : ValidWeighted cell04 1247675 21470537 75076471633141 := by
  unfold ValidWeighted
  decide

theorem weightedCell05 : ValidWeighted cell05 1340490 23473547 87617278202547 := by
  unfold ValidWeighted
  decide

theorem weightedCell06 : ValidWeighted cell06 1562893 26021831 115197278939205 := by
  unfold ValidWeighted
  decide

theorem weightedCell07 : ValidWeighted cell07 1525540 29160644 118184807950174 := by
  unfold ValidWeighted
  decide

theorem weightedCell08 : ValidWeighted cell08 1659235 32986112 143136214750818 := by
  unfold ValidWeighted
  decide

theorem weightedCell09 : ValidWeighted cell09 1796110 37509994 172773831066878 := by
  unfold ValidWeighted
  decide

theorem weightedCell10 : ValidWeighted cell10 1940192 43158585 209957012696796 := by
  unfold ValidWeighted
  decide

theorem weightedCell11 : ValidWeighted cell11 2114241 50053759 261349973594818 := by
  unfold ValidWeighted
  decide

theorem weightedCell12 : ValidWeighted cell12 2793015 58045759 402102215662389 := by
  unfold ValidWeighted
  decide

end FM06.W09.WeightedInteger
