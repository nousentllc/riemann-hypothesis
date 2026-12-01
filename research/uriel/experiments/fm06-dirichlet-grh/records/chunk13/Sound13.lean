import CesBound13
import PrimeTable
import Row13
namespace FM06.C13
open LLS.Check FM06.Dyadic
private theorem bits {n e : Nat} (h : bitOK n e = true) : (n^MP).log2 = e := by
  simp only [bitOK,Bool.and_eq_true,decide_eq_true_eq] at h
  exact certify_bit (pow_ne_zero _ (Nat.ne_of_gt h.1.1)) h.1.2 h.2

private def actualPc (r : Row) : Rat := if r.x < NP then cesLo r.x else lowerBit r.kx-2
private theorem pc_le (r : Row) (h : 700 ≤ r.x) : pcLow r.x r.kx ≤ actualPc r := by
  unfold pcLow actualPc
  split
  · split
    · exact lower700.trans (ces_mono (by decide) h)
    · exact lower705.trans (ces_mono (by decide) (by omega))
  · exact le_rfl

private theorem data_eq (a : Nat) (r : Row) (ka : bitOK a r.ka = true)
    (kb : bitOK r.b r.kb = true) (kx : bitOK r.x r.kx = true)
    (hf : (2*(witness r).La*(witness r).La).floor.toNat = r.x) :
    mkBD 1024 a r.b = {witness r with Pc := actualPc r} := by
  change (2*lowerBit r.ka*lowerBit r.ka).floor.toNat = r.x at hf
  have la : logLo a 1024 = lowerBit r.ka := by
    unfold logLo lowerBit; rw [show (a^1024).log2 = r.ka from bits ka]; rfl
  have lb : logHi r.b 1024 = upperBit r.kb := by
    unfold logHi upperBit; rw [show (r.b^1024).log2 = r.kb from bits kb]; rfl
  have xl : logLo r.x MP = lowerBit r.kx := by unfold logLo lowerBit; rw [bits kx]
  have xu : logHi r.x MP = upperBit r.kx := by unfold logHi upperBit; rw [bits kx]
  unfold mkBD
  simp only [la,lb,hf,xl,xu]
  rfl

private theorem pc_shift (d : BD) (v : Rat) : margin {d with Pc := v} =
    margin d + 2 * K1 d.x d.s1 d.s2 d.l1 * (v-d.Pc) := by
  unfold margin Bq baseLo wOf
  dsimp only
  ring

def UniformBlock (a b : Nat) : Prop :=
  unifOK (mkBD 1024 a b) = true ∧ blockOK 1024 a b = true

theorem valid_sound {a : Nat} {r : Row} (ok : valid a r = true) : UniformBlock a r.b := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ka,kb⟩,kx⟩,hf⟩,h700⟩,ha⟩,hx⟩,hs⟩,hk⟩,ht⟩,hm⟩ := ok
  let d := witness r
  let real := {d with Pc := actualPc r}
  have hd : mkBD 1024 a r.b = real := data_eq a r ka kb kx hf
  have hb : d.Pc ≤ actualPc r := pc_le r h700
  have side : sideOK real = true := by
    unfold sideOK at hs ⊢
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hs ⊢
    exact ⟨⟨⟨hs.1.1.1,hs.1.1.2.trans hb⟩,hs.1.2⟩,hs.2⟩
  have small : static real = true := by
    change static d = true
    rw [static_tab]
    exact ht
  have margin_pos : 0 < margin real := by
    change 0 < margin {d with Pc := actualPc r}
    rw [pc_shift]
    have m : 0 < margin d := by rw [margin_tab]; exact hm
    exact add_pos_of_pos_of_nonneg m (mul_nonneg (mul_nonneg (by decide) hk) (sub_nonneg.mpr hb))
  have unif : unifOK real = true := by
    rw [test_eq]
    change (static real && decide (0 < margin real)) = true
    simp only [small,margin_pos,decide_true,Bool.true_and]
  exact ⟨hd ▸ unif, W03Uniform.via_uniform hd ha hx (by change ¬ r.x < 64; omega) side unif⟩
end FM06.C13
