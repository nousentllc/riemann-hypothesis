import W09Elementary

/-! Elementary endpoint and coverage gate for the retrospective 27-cell study.
The analytic exclusion of generation failure remains an explicit obligation. -/
namespace FM06.W09.TwentySeven
open FM06.W09
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem floorEndpoint (L : ℝ) (y : ℕ) (_hL : 0 ≤ L)
    (hlo : (y : ℝ)*((1098612289 : ℝ)/1000000000)^2 < 2*L^2)
    (hhi : 2*L^2 < ((y : ℝ)+1)*((1098612288 : ℝ)/1000000000)^2) :
    (y : ℝ) < sharpConstant*L^2 ∧ sharpConstant*L^2 < (y : ℝ)+1 := by
  have hl := log3Bounds.1
  have hu := log3Bounds.2
  have h3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hsq0 := sq_pos_of_pos h3
  have hslo := mul_le_mul hl hl (by norm_num : (0 : ℝ) ≤ 1098612288/1000000000) h3.le
  have hshi := mul_le_mul hu hu h3.le (by norm_num : (0 : ℝ) ≤ 1098612289/1000000000)
  have h1 := mul_le_mul_of_nonneg_left hshi (by positivity : 0 ≤ (y : ℝ))
  have h2 := mul_le_mul_of_nonneg_left hslo (by positivity : 0 ≤ (y : ℝ)+1)
  unfold sharpConstant
  rw [div_mul_eq_mul_div]
  constructor
  · apply (lt_div_iff₀ hsq0).2
    nlinarith only [h1,hlo]
  · apply (div_lt_iff₀ hsq0).2
    nlinarith only [h2,hhi]


theorem middleStarts27 : (10.03897 : ℝ) < Real.log (22902 : ℝ) := by
  linarith [log22902Bounds.1]

theorem cell1Endpoint :
    (167 : ℝ) < sharpConstant * (10.03897 : ℝ)^2 ∧
    sharpConstant * (10.03897 : ℝ)^2 < (167 : ℝ) + 1 := by
  exact floorEndpoint (10.03897 : ℝ) 167 (by norm_num) (by norm_num) (by norm_num)

theorem cell2Endpoint :
    (171 : ℝ) < sharpConstant * (10.17 : ℝ)^2 ∧
    sharpConstant * (10.17 : ℝ)^2 < (171 : ℝ) + 1 := by
  exact floorEndpoint (10.17 : ℝ) 171 (by norm_num) (by norm_num) (by norm_num)

theorem cell3Endpoint :
    (175 : ℝ) < sharpConstant * (10.30 : ℝ)^2 ∧
    sharpConstant * (10.30 : ℝ)^2 < (175 : ℝ) + 1 := by
  exact floorEndpoint (10.30 : ℝ) 175 (by norm_num) (by norm_num) (by norm_num)

theorem cell4Endpoint :
    (179 : ℝ) < sharpConstant * (10.40 : ℝ)^2 ∧
    sharpConstant * (10.40 : ℝ)^2 < (179 : ℝ) + 1 := by
  exact floorEndpoint (10.40 : ℝ) 179 (by norm_num) (by norm_num) (by norm_num)

theorem cell5Endpoint :
    (183 : ℝ) < sharpConstant * (10.52 : ℝ)^2 ∧
    sharpConstant * (10.52 : ℝ)^2 < (183 : ℝ) + 1 := by
  exact floorEndpoint (10.52 : ℝ) 183 (by norm_num) (by norm_num) (by norm_num)

theorem cell6Endpoint :
    (188 : ℝ) < sharpConstant * (10.67 : ℝ)^2 ∧
    sharpConstant * (10.67 : ℝ)^2 < (188 : ℝ) + 1 := by
  exact floorEndpoint (10.67 : ℝ) 188 (by norm_num) (by norm_num) (by norm_num)

theorem cell7Endpoint :
    (195 : ℝ) < sharpConstant * (10.86 : ℝ)^2 ∧
    sharpConstant * (10.86 : ℝ)^2 < (195 : ℝ) + 1 := by
  exact floorEndpoint (10.86 : ℝ) 195 (by norm_num) (by norm_num) (by norm_num)

theorem cell8Endpoint :
    (203 : ℝ) < sharpConstant * (11.08 : ℝ)^2 ∧
    sharpConstant * (11.08 : ℝ)^2 < (203 : ℝ) + 1 := by
  exact floorEndpoint (11.08 : ℝ) 203 (by norm_num) (by norm_num) (by norm_num)

theorem cell9Endpoint :
    (214 : ℝ) < sharpConstant * (11.38 : ℝ)^2 ∧
    sharpConstant * (11.38 : ℝ)^2 < (214 : ℝ) + 1 := by
  exact floorEndpoint (11.38 : ℝ) 214 (by norm_num) (by norm_num) (by norm_num)

theorem cell10Endpoint :
    (229 : ℝ) < sharpConstant * (11.78 : ℝ)^2 ∧
    sharpConstant * (11.78 : ℝ)^2 < (229 : ℝ) + 1 := by
  exact floorEndpoint (11.78 : ℝ) 229 (by norm_num) (by norm_num) (by norm_num)

theorem cell11Endpoint :
    (250 : ℝ) < sharpConstant * (12.30 : ℝ)^2 ∧
    sharpConstant * (12.30 : ℝ)^2 < (250 : ℝ) + 1 := by
  exact floorEndpoint (12.30 : ℝ) 250 (by norm_num) (by norm_num) (by norm_num)

theorem cell12Endpoint :
    (280 : ℝ) < sharpConstant * (13 : ℝ)^2 ∧
    sharpConstant * (13 : ℝ)^2 < (280 : ℝ) + 1 := by
  exact floorEndpoint (13 : ℝ) 280 (by norm_num) (by norm_num) (by norm_num)

theorem cell13Endpoint :
    (306 : ℝ) < sharpConstant * (13.6 : ℝ)^2 ∧
    sharpConstant * (13.6 : ℝ)^2 < (306 : ℝ) + 1 := by
  exact floorEndpoint (13.6 : ℝ) 306 (by norm_num) (by norm_num) (by norm_num)

theorem cell14Endpoint :
    (341 : ℝ) < sharpConstant * (14.35 : ℝ)^2 ∧
    sharpConstant * (14.35 : ℝ)^2 < (341 : ℝ) + 1 := by
  exact floorEndpoint (14.35 : ℝ) 341 (by norm_num) (by norm_num) (by norm_num)

theorem cell15Endpoint :
    (382 : ℝ) < sharpConstant * (15.2 : ℝ)^2 ∧
    sharpConstant * (15.2 : ℝ)^2 < (382 : ℝ) + 1 := by
  exact floorEndpoint (15.2 : ℝ) 382 (by norm_num) (by norm_num) (by norm_num)

theorem cell16Endpoint :
    (430 : ℝ) < sharpConstant * (16.11809565095832 : ℝ)^2 ∧
    sharpConstant * (16.11809565095832 : ℝ)^2 < (430 : ℝ) + 1 := by
  exact floorEndpoint (16.11809565095832 : ℝ) 430 (by norm_num) (by norm_num) (by norm_num)

theorem cell17Endpoint :
    (484 : ℝ) < sharpConstant * (17.095055336743457 : ℝ)^2 ∧
    sharpConstant * (17.095055336743457 : ℝ)^2 < (484 : ℝ) + 1 := by
  exact floorEndpoint (17.095055336743457 : ℝ) 484 (by norm_num) (by norm_num) (by norm_num)

theorem cell18Endpoint :
    (558 : ℝ) < sharpConstant * (18.3639593609273 : ℝ)^2 ∧
    sharpConstant * (18.3639593609273 : ℝ)^2 < (558 : ℝ) + 1 := by
  exact floorEndpoint (18.3639593609273 : ℝ) 558 (by norm_num) (by norm_num) (by norm_num)

theorem cell19Endpoint :
    (643 : ℝ) < sharpConstant * (19.70783787010705 : ℝ)^2 ∧
    sharpConstant * (19.70783787010705 : ℝ)^2 < (643 : ℝ) + 1 := by
  exact floorEndpoint (19.70783787010705 : ℝ) 643 (by norm_num) (by norm_num) (by norm_num)

theorem cell20Endpoint :
    (763 : ℝ) < sharpConstant * (21.47053685576734 : ℝ)^2 ∧
    sharpConstant * (21.47053685576734 : ℝ)^2 < (763 : ℝ) + 1 := by
  exact floorEndpoint (21.47053685576734 : ℝ) 763 (by norm_num) (by norm_num) (by norm_num)

theorem cell21Endpoint :
    (913 : ℝ) < sharpConstant * (23.473546180345075 : ℝ)^2 ∧
    sharpConstant * (23.473546180345075 : ℝ)^2 < (913 : ℝ) + 1 := by
  exact floorEndpoint (23.473546180345075 : ℝ) 913 (by norm_num) (by norm_num) (by norm_num)

theorem cell22Endpoint :
    (1122 : ℝ) < sharpConstant * (26.021830899046545 : ℝ)^2 ∧
    sharpConstant * (26.021830899046545 : ℝ)^2 < (1122 : ℝ) + 1 := by
  exact floorEndpoint (26.021830899046545 : ℝ) 1122 (by norm_num) (by norm_num) (by norm_num)

theorem cell23Endpoint :
    (1409 : ℝ) < sharpConstant * (29.160643441257857 : ℝ)^2 ∧
    sharpConstant * (29.160643441257857 : ℝ)^2 < (1409 : ℝ) + 1 := by
  exact floorEndpoint (29.160643441257857 : ℝ) 1409 (by norm_num) (by norm_num) (by norm_num)

theorem cell24Endpoint :
    (1803 : ℝ) < sharpConstant * (32.98611183922858 : ℝ)^2 ∧
    sharpConstant * (32.98611183922858 : ℝ)^2 < (1803 : ℝ) + 1 := by
  exact floorEndpoint (32.98611183922858 : ℝ) 1803 (by norm_num) (by norm_num) (by norm_num)

theorem cell25Endpoint :
    (2331 : ℝ) < sharpConstant * (37.50999337381991 : ℝ)^2 ∧
    sharpConstant * (37.50999337381991 : ℝ)^2 < (2331 : ℝ) + 1 := by
  exact floorEndpoint (37.50999337381991 : ℝ) 2331 (by norm_num) (by norm_num) (by norm_num)

theorem cell26Endpoint :
    (3086 : ℝ) < sharpConstant * (43.15858408894152 : ℝ)^2 ∧
    sharpConstant * (43.15858408894152 : ℝ)^2 < (3086 : ℝ) + 1 := by
  exact floorEndpoint (43.15858408894152 : ℝ) 3086 (by norm_num) (by norm_num) (by norm_num)

theorem cell27Endpoint :
    (4151 : ℝ) < sharpConstant * (50.05375811833818 : ℝ)^2 ∧
    sharpConstant * (50.05375811833818 : ℝ)^2 < (4151 : ℝ) + 1 := by
  exact floorEndpoint (50.05375811833818 : ℝ) 4151 (by norm_num) (by norm_num) (by norm_num)

theorem middleCellCover27 (L : ℝ) (hlo : 10.03897 ≤ L) (hhi : L ≤ 58) :
    (10.03897 ≤ L ∧ L ≤ 10.17) ∨
    (10.17 ≤ L ∧ L ≤ 10.30) ∨
    (10.30 ≤ L ∧ L ≤ 10.40) ∨
    (10.40 ≤ L ∧ L ≤ 10.52) ∨
    (10.52 ≤ L ∧ L ≤ 10.67) ∨
    (10.67 ≤ L ∧ L ≤ 10.86) ∨
    (10.86 ≤ L ∧ L ≤ 11.08) ∨
    (11.08 ≤ L ∧ L ≤ 11.38) ∨
    (11.38 ≤ L ∧ L ≤ 11.78) ∨
    (11.78 ≤ L ∧ L ≤ 12.30) ∨
    (12.30 ≤ L ∧ L ≤ 13) ∨
    (13 ≤ L ∧ L ≤ 13.6) ∨
    (13.6 ≤ L ∧ L ≤ 14.35) ∨
    (14.35 ≤ L ∧ L ≤ 15.2) ∨
    (15.2 ≤ L ∧ L ≤ 16.11809565095832) ∨
    (16.11809565095832 ≤ L ∧ L ≤ 17.095055336743457) ∨
    (17.095055336743457 ≤ L ∧ L ≤ 18.3639593609273) ∨
    (18.3639593609273 ≤ L ∧ L ≤ 19.70783787010705) ∨
    (19.70783787010705 ≤ L ∧ L ≤ 21.47053685576734) ∨
    (21.47053685576734 ≤ L ∧ L ≤ 23.473546180345075) ∨
    (23.473546180345075 ≤ L ∧ L ≤ 26.021830899046545) ∨
    (26.021830899046545 ≤ L ∧ L ≤ 29.160643441257857) ∨
    (29.160643441257857 ≤ L ∧ L ≤ 32.98611183922858) ∨
    (32.98611183922858 ≤ L ∧ L ≤ 37.50999337381991) ∨
    (37.50999337381991 ≤ L ∧ L ≤ 43.15858408894152) ∨
    (43.15858408894152 ≤ L ∧ L ≤ 50.05375811833818) ∨
    (50.05375811833818 ≤ L ∧ L ≤ 58.04575811833818) := by
  by_cases h0 : L ≤ 10.17
  · exact Or.inl ⟨by linarith,h0⟩
  · apply Or.inr
    by_cases h1 : L ≤ 10.30
    · exact Or.inl ⟨by linarith,h1⟩
    · apply Or.inr
      by_cases h2 : L ≤ 10.40
      · exact Or.inl ⟨by linarith,h2⟩
      · apply Or.inr
        by_cases h3 : L ≤ 10.52
        · exact Or.inl ⟨by linarith,h3⟩
        · apply Or.inr
          by_cases h4 : L ≤ 10.67
          · exact Or.inl ⟨by linarith,h4⟩
          · apply Or.inr
            by_cases h5 : L ≤ 10.86
            · exact Or.inl ⟨by linarith,h5⟩
            · apply Or.inr
              by_cases h6 : L ≤ 11.08
              · exact Or.inl ⟨by linarith,h6⟩
              · apply Or.inr
                by_cases h7 : L ≤ 11.38
                · exact Or.inl ⟨by linarith,h7⟩
                · apply Or.inr
                  by_cases h8 : L ≤ 11.78
                  · exact Or.inl ⟨by linarith,h8⟩
                  · apply Or.inr
                    by_cases h9 : L ≤ 12.30
                    · exact Or.inl ⟨by linarith,h9⟩
                    · apply Or.inr
                      by_cases h10 : L ≤ 13
                      · exact Or.inl ⟨by linarith,h10⟩
                      · apply Or.inr
                        by_cases h11 : L ≤ 13.6
                        · exact Or.inl ⟨by linarith,h11⟩
                        · apply Or.inr
                          by_cases h12 : L ≤ 14.35
                          · exact Or.inl ⟨by linarith,h12⟩
                          · apply Or.inr
                            by_cases h13 : L ≤ 15.2
                            · exact Or.inl ⟨by linarith,h13⟩
                            · apply Or.inr
                              by_cases h14 : L ≤ 16.11809565095832
                              · exact Or.inl ⟨by linarith,h14⟩
                              · apply Or.inr
                                by_cases h15 : L ≤ 17.095055336743457
                                · exact Or.inl ⟨by linarith,h15⟩
                                · apply Or.inr
                                  by_cases h16 : L ≤ 18.3639593609273
                                  · exact Or.inl ⟨by linarith,h16⟩
                                  · apply Or.inr
                                    by_cases h17 : L ≤ 19.70783787010705
                                    · exact Or.inl ⟨by linarith,h17⟩
                                    · apply Or.inr
                                      by_cases h18 : L ≤ 21.47053685576734
                                      · exact Or.inl ⟨by linarith,h18⟩
                                      · apply Or.inr
                                        by_cases h19 : L ≤ 23.473546180345075
                                        · exact Or.inl ⟨by linarith,h19⟩
                                        · apply Or.inr
                                          by_cases h20 : L ≤ 26.021830899046545
                                          · exact Or.inl ⟨by linarith,h20⟩
                                          · apply Or.inr
                                            by_cases h21 : L ≤ 29.160643441257857
                                            · exact Or.inl ⟨by linarith,h21⟩
                                            · apply Or.inr
                                              by_cases h22 : L ≤ 32.98611183922858
                                              · exact Or.inl ⟨by linarith,h22⟩
                                              · apply Or.inr
                                                by_cases h23 : L ≤ 37.50999337381991
                                                · exact Or.inl ⟨by linarith,h23⟩
                                                · apply Or.inr
                                                  by_cases h24 : L ≤ 43.15858408894152
                                                  · exact Or.inl ⟨by linarith,h24⟩
                                                  · apply Or.inr
                                                    by_cases h25 : L ≤ 50.05375811833818
                                                    · exact Or.inl ⟨by linarith,h25⟩
                                                    · apply Or.inr
                                                      exact ⟨by linarith,by linarith⟩

#check @floorEndpoint
#check @middleStarts27
#check @cell1Endpoint
#check @cell2Endpoint
#check @cell3Endpoint
#check @cell4Endpoint
#check @cell5Endpoint
#check @cell6Endpoint
#check @cell7Endpoint
#check @cell8Endpoint
#check @cell9Endpoint
#check @cell10Endpoint
#check @cell11Endpoint
#check @cell12Endpoint
#check @cell13Endpoint
#check @cell14Endpoint
#check @cell15Endpoint
#check @cell16Endpoint
#check @cell17Endpoint
#check @cell18Endpoint
#check @cell19Endpoint
#check @cell20Endpoint
#check @cell21Endpoint
#check @cell22Endpoint
#check @cell23Endpoint
#check @cell24Endpoint
#check @cell25Endpoint
#check @cell26Endpoint
#check @cell27Endpoint
#check @middleCellCover27
#print axioms FM06.W09.TwentySeven.floorEndpoint
#print axioms FM06.W09.TwentySeven.middleStarts27
#print axioms FM06.W09.TwentySeven.cell1Endpoint
#print axioms FM06.W09.TwentySeven.cell2Endpoint
#print axioms FM06.W09.TwentySeven.cell3Endpoint
#print axioms FM06.W09.TwentySeven.cell4Endpoint
#print axioms FM06.W09.TwentySeven.cell5Endpoint
#print axioms FM06.W09.TwentySeven.cell6Endpoint
#print axioms FM06.W09.TwentySeven.cell7Endpoint
#print axioms FM06.W09.TwentySeven.cell8Endpoint
#print axioms FM06.W09.TwentySeven.cell9Endpoint
#print axioms FM06.W09.TwentySeven.cell10Endpoint
#print axioms FM06.W09.TwentySeven.cell11Endpoint
#print axioms FM06.W09.TwentySeven.cell12Endpoint
#print axioms FM06.W09.TwentySeven.cell13Endpoint
#print axioms FM06.W09.TwentySeven.cell14Endpoint
#print axioms FM06.W09.TwentySeven.cell15Endpoint
#print axioms FM06.W09.TwentySeven.cell16Endpoint
#print axioms FM06.W09.TwentySeven.cell17Endpoint
#print axioms FM06.W09.TwentySeven.cell18Endpoint
#print axioms FM06.W09.TwentySeven.cell19Endpoint
#print axioms FM06.W09.TwentySeven.cell20Endpoint
#print axioms FM06.W09.TwentySeven.cell21Endpoint
#print axioms FM06.W09.TwentySeven.cell22Endpoint
#print axioms FM06.W09.TwentySeven.cell23Endpoint
#print axioms FM06.W09.TwentySeven.cell24Endpoint
#print axioms FM06.W09.TwentySeven.cell25Endpoint
#print axioms FM06.W09.TwentySeven.cell26Endpoint
#print axioms FM06.W09.TwentySeven.cell27Endpoint
#print axioms FM06.W09.TwentySeven.middleCellCover27
end FM06.W09.TwentySeven
