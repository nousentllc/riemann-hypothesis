import PrimeTable
namespace FM06.Dyadic
open LLS.Check
set_option maxRecDepth 60000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 4096
abbrev Window (i j : Nat) := ∀ q : Nat, 2^i ≤ q → q < 2^j → LLS.Good2 q

theorem join {i j k : Nat} (h : Window i j) (t : Window j k) : Window i k := by
  intro q hl hu
  rcases lt_or_ge q (2^j) with before | after
  · exact h q hl before
  · exact t q after hu

theorem window {i j t : Nat}
    (h : ∀ j, blockOK 64 (2^i) (2^j) = true ↔ j ≤ t) (hl : 3 ≤ 2^i) (hu : j ≤ t) :
    Window i j := blockOK_sound 64 (2^i) (2^j) (by decide) hl ((h j).2 hu)

private theorem data100 (j : Nat) : point 100 j = witness 100 j 9609 13547 :=
  point_witness (i := 100) (x := 9609) (e := 13547) (by decide +kernel) (by decide +kernel)
    (certify_bit (by decide +kernel) (by decide +kernel) (by decide +kernel)) j
theorem threshold100 (j : Nat) : blockOK 64 (2^100) (2^j) = true ↔ j ≤ 121 := by
  apply boundary
  · simp only [fixed, data100, static_tab, slope_tab]
    decide +kernel
  · rw [data100, margin_tab]
    decide +kernel
  · rw [data100, margin_tab]
    decide +kernel
private theorem w100 : Window 100 121 := window threshold100 (by decide +kernel) (by decide)
private theorem data121 (j : Nat) : point 121 j = witness 121 j 14068 14110 :=
  point_witness (i := 121) (x := 14068) (e := 14110) (by decide +kernel) (by decide +kernel)
    (certify_bit (by decide +kernel) (by decide +kernel) (by decide +kernel)) j
theorem threshold121 (j : Nat) : blockOK 64 (2^121) (2^j) = true ↔ j ≤ 148 := by
  apply boundary
  · simp only [fixed, data121, static_tab, slope_tab]
    decide +kernel
  · rw [data121, margin_tab]
    decide +kernel
  · rw [data121, margin_tab]
    decide +kernel
private theorem w121 : Window 121 148 := window threshold121 (by decide +kernel) (by decide)
private theorem data148 (j : Nat) : point 148 j = witness 148 j 21047 14705 :=
  point_witness (i := 148) (x := 21047) (e := 14705) (by decide +kernel) (by decide +kernel)
    (certify_bit (by decide +kernel) (by decide +kernel) (by decide +kernel)) j
theorem threshold148 (j : Nat) : blockOK 64 (2^148) (2^j) = true ↔ j ≤ 184 := by
  apply boundary
  · simp only [fixed, data148, static_tab, slope_tab]
    decide +kernel
  · rw [data148, margin_tab]
    decide +kernel
  · rw [data148, margin_tab]
    decide +kernel
private theorem w148 : Window 148 184 := window threshold148 (by decide +kernel) (by decide)
private theorem data184 (j : Nat) : point 184 j = witness 184 j 32532 15349 :=
  point_witness (i := 184) (x := 32532) (e := 15349) (by decide +kernel) (by decide +kernel)
    (certify_bit (by decide +kernel) (by decide +kernel) (by decide +kernel)) j
theorem threshold184 (j : Nat) : blockOK 64 (2^184) (2^j) = true ↔ j ≤ 232 := by
  apply boundary
  · simp only [fixed, data184, static_tab, slope_tab]
    decide +kernel
  · rw [data184, margin_tab]
    decide +kernel
  · rw [data184, margin_tab]
    decide +kernel
private theorem w184 : Window 184 232 := window threshold184 (by decide +kernel) (by decide)
private theorem data232 (j : Nat) : point 232 j = witness 232 j 51719 16034 :=
  point_witness (i := 232) (x := 51719) (e := 16034) (by decide +kernel) (by decide +kernel)
    (certify_bit (by decide +kernel) (by decide +kernel) (by decide +kernel)) j
theorem threshold232 (j : Nat) : blockOK 64 (2^232) (2^j) = true ↔ j ≤ 296 := by
  apply boundary
  · simp only [fixed, data232, static_tab, slope_tab]
    decide +kernel
  · rw [data232, margin_tab]
    decide +kernel
  · rw [data232, margin_tab]
    decide +kernel
private theorem w232 : Window 232 296 := window threshold232 (by decide +kernel) (by decide)
private theorem data296 (j : Nat) : point 296 j = witness 296 j 84190 16754 :=
  point_witness (i := 296) (x := 84190) (e := 16754) (by decide +kernel) (by decide +kernel)
    (certify_bit (by decide +kernel) (by decide +kernel) (by decide +kernel)) j
theorem threshold296 (j : Nat) : blockOK 64 (2^296) (2^j) = true ↔ j ≤ 382 := by
  apply boundary
  · simp only [fixed, data296, static_tab, slope_tab]
    decide +kernel
  · rw [data296, margin_tab]
    decide +kernel
  · rw [data296, margin_tab]
    decide +kernel
private theorem w296 : Window 296 382 := window threshold296 (by decide +kernel) (by decide)
private theorem data382 (j : Nat) : point 382 j = witness 382 j 140219 17507 :=
  point_witness (i := 382) (x := 140219) (e := 17507) (by decide +kernel) (by decide +kernel)
    (certify_bit (by decide +kernel) (by decide +kernel) (by decide +kernel)) j
theorem threshold382 (j : Nat) : blockOK 64 (2^382) (2^j) = true ↔ j ≤ 498 := by
  apply boundary
  · simp only [fixed, data382, static_tab, slope_tab]
    decide +kernel
  · rw [data382, margin_tab]
    decide +kernel
  · rw [data382, margin_tab]
    decide +kernel
private theorem w382 : Window 382 498 := window threshold382 (by decide +kernel) (by decide)
private theorem data498 (j : Nat) : point 498 j = witness 498 j 238308 18291 :=
  point_witness (i := 498) (x := 238308) (e := 18291) (by decide +kernel) (by decide +kernel)
    (certify_bit (by decide +kernel) (by decide +kernel) (by decide +kernel)) j
theorem threshold498 (j : Nat) : blockOK 64 (2^498) (2^j) = true ↔ j ≤ 654 := by
  apply boundary
  · simp only [fixed, data498, static_tab, slope_tab]
    decide +kernel
  · rw [data498, margin_tab]
    decide +kernel
  · rw [data498, margin_tab]
    decide +kernel
private theorem w498 : Window 498 654 := window threshold498 (by decide +kernel) (by decide)
private theorem data654 (j : Nat) : point 654 j = witness 654 j 410994 19096 :=
  point_witness (i := 654) (x := 410994) (e := 19096) (by decide +kernel) (by decide +kernel)
    (certify_bit (by decide +kernel) (by decide +kernel) (by decide +kernel)) j
theorem threshold654 (j : Nat) : blockOK 64 (2^654) (2^j) = true ↔ j ≤ 865 := by
  apply boundary
  · simp only [fixed, data654, static_tab, slope_tab]
    decide +kernel
  · rw [data654, margin_tab]
    decide +kernel
  · rw [data654, margin_tab]
    decide +kernel
private theorem w654 : Window 654 865 := window threshold654 (by decide +kernel) (by decide)
private theorem data865 (j : Nat) : point 865 j = witness 865 j 718973 19922 :=
  point_witness (i := 865) (x := 718973) (e := 19922) (by decide +kernel) (by decide +kernel)
    (certify_bit (by decide +kernel) (by decide +kernel) (by decide +kernel)) j
theorem threshold865 (j : Nat) : blockOK 64 (2^865) (2^j) = true ↔ j ≤ 1151 := by
  apply boundary
  · simp only [fixed, data865, static_tab, slope_tab]
    decide +kernel
  · rw [data865, margin_tab]
    decide +kernel
  · rw [data865, margin_tab]
    decide +kernel
private theorem w865 : Window 865 1151 := window threshold865 (by decide +kernel) (by decide)
private theorem data1151 (j : Nat) : point 1151 j = witness 1151 j 1273009 20766 :=
  point_witness (i := 1151) (x := 1273009) (e := 20766) (by decide +kernel) (by decide +kernel)
    (certify_bit (by decide +kernel) (by decide +kernel) (by decide +kernel)) j
theorem threshold1151 (j : Nat) : blockOK 64 (2^1151) (2^j) = true ↔ j ≤ 1538 := by
  apply boundary
  · simp only [fixed, data1151, static_tab, slope_tab]
    decide +kernel
  · rw [data1151, margin_tab]
    decide +kernel
  · rw [data1151, margin_tab]
    decide +kernel
private theorem w1151 : Window 1151 1538 := window threshold1151 (by decide +kernel) (by decide)
private theorem data1538 (j : Nat) : point 1538 j = witness 1538 j 2272969 21622 :=
  point_witness (i := 1538) (x := 2272969) (e := 21622) (by decide +kernel) (by decide +kernel)
    (certify_bit (by decide +kernel) (by decide +kernel) (by decide +kernel)) j
theorem threshold1538 (j : Nat) : blockOK 64 (2^1538) (2^j) = true ↔ j ≤ 2063 := by
  apply boundary
  · simp only [fixed, data1538, static_tab, slope_tab]
    decide +kernel
  · rw [data1538, margin_tab]
    decide +kernel
  · rw [data1538, margin_tab]
    decide +kernel
private theorem w1538 : Window 1538 2063 := window threshold1538 (by decide +kernel) (by decide)
private theorem data2063 (j : Nat) : point 2063 j = witness 2063 j 4089586 22490 :=
  point_witness (i := 2063) (x := 4089586) (e := 22490) (by decide +kernel) (by decide +kernel)
    (certify_bit (by decide +kernel) (by decide +kernel) (by decide +kernel)) j
theorem threshold2063 (j : Nat) : blockOK 64 (2^2063) (2^j) = true ↔ j ≤ 2776 := by
  apply boundary
  · simp only [fixed, data2063, static_tab, slope_tab]
    decide +kernel
  · rw [data2063, margin_tab]
    decide +kernel
  · rw [data2063, margin_tab]
    decide +kernel
private theorem w2063 : Window 2063 2776 := window threshold2063 (by decide +kernel) (by decide)
theorem extended : Window 100 2776 := join (join (join (join (join (join (join (join (join (join (join (join (w100) w121) w148) w184) w232) w296) w382) w498) w654) w865) w1151) w1538) w2063
theorem whole : Window 100 2500 := by
  intro q lo hi
  exact extended q lo (Nat.lt_of_lt_of_le hi (by decide +kernel : 2^2500 ≤ 2^2776))
#check whole
#print axioms whole
#print axioms extended
#print axioms threshold100
#print axioms threshold121
#print axioms threshold148
#print axioms threshold184
#print axioms threshold232
#print axioms threshold296
#print axioms threshold382
#print axioms threshold498
#print axioms threshold654
#print axioms threshold865
#print axioms threshold1151
#print axioms threshold1538
#print axioms threshold2063
end FM06.Dyadic
