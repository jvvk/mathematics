import LeanProofs.NgonHalfDisc.Convolution
noncomputable section
open MeasureTheory Real Set
namespace Ngon.Quad
set_option maxHeartbeats 1500000 in
theorem rad_tight : 0.69507478053874238 < rad ∧ rad < 0.69507478053874239 := by
  have h₁ := Real.exp_bound' (by norm_num : 0 ≤ (0.69507478053874238:ℝ)^2 / 2) (by norm_num)
    (by norm_num : 0 < 15)
  have h₂ := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (0.69507478053874239:ℝ)^2 / 2) 15
  norm_num [Finset.sum_range_succ,Nat.factorial] at h₁ h₂
  have hp := pi_pos
  have hl : (0.69507478053874238:ℝ)^2 / 2 < L := by
    rw [L,← exp_lt_exp,exp_log (by positivity),lt_div_iff₀ hp]
    nlinarith [pi_lt_d20,exp_pos ((0.69507478053874238:ℝ)^2 / 2)]
  have hu : L < (0.69507478053874239:ℝ)^2 / 2 := by
    rw [L,← exp_lt_exp,exp_log (by positivity),div_lt_iff₀ hp]
    nlinarith [pi_gt_d20,exp_pos ((0.69507478053874239:ℝ)^2 / 2)]
  constructor <;> nlinarith [rad_sq,rad_pos]

set_option maxHeartbeats 4500000 in
theorem p4_tight : 0.126493723960228 < p 4 ∧ p 4 < 0.126493723960231 := by
  obtain ⟨hl,hu⟩ := good_interval
  have hp := pi_pos
  have h₁ := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 3/π)
  have h₂ := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 3/π)
  rw [Qsum_eval] at h₁
  rw [mul_add,Qsum_eval] at h₂
  have he : 3/π * (eps*3*oddProd 10*basis 10) = 3/1000000000*12/(21*23)*rad^23 := by
    norm_num [eps,oddProd,basis]; field_simp; ring
  rw [he] at h₂
  obtain ⟨a,b⟩ := rad_tight
  have h (n : ℕ) := pow_le_pow_left₀ (by norm_num) a.le n
  have j (n : ℕ) := pow_le_pow_left₀ rad_pos.le b.le n
  have eq : p 4 = (3/π * volume.real good) / π^2 := by rw [p4_domain]; ring
  rw [eq,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor
  · apply lt_of_lt_of_le _ h₁
    unfold Qsum
    linarith only [h 3,j 5,h 7,h 9,j 11,j 13,h 15,h 17,j 19,j 21,h 23,j 25,j 27,h 29,h 31,j 33,j 35,h 37,h 39,j 41,h 43,h 45,j 47,j 49,h 51,h 53,j 55,j 57,pow_le_pow_left₀ hp.le pi_lt_d20.le 2]
  · apply lt_of_le_of_lt h₂
    unfold Qsum
    linarith only [j 3,h 5,j 7,j 9,h 11,h 13,j 15,j 17,h 19,h 21,j 23,h 25,h 27,j 29,j 31,h 33,h 35,j 37,j 39,h 41,j 43,j 45,h 47,h 49,j 51,j 53,h 55,h 57,pow_le_pow_left₀ (by norm_num) pi_gt_d20.le 2]
end Ngon.Quad
