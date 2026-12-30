import LeanProofs.NgonHalfDisc.Margins
import Mathlib.Analysis.Complex.ExponentialBounds
noncomputable section
open Real
namespace Ngon.Envelope

-- The analytic and rational tests from check.py lines 12–23.
theorem analytic_checks :
    3 < π ∧ π < 22/7 ∧ π^2 < 10 ∧ 3*√3/2 < π ∧ 1-π^2/200 > 3*π/10 ∧ exp 1 < 11/4 := by
  have h : π^2 < 10 := by nlinarith [pi_pos,pi_lt_d6]
  have hs : √3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨?_,?_,h,?_,?_,?_⟩ <;> linarith [pi_gt_d6,pi_lt_d6,exp_one_lt_d9]

theorem rational_checks :
    (12:ℝ)/10-(2/5)^2 > 1 ∧ (7:ℝ)/5*(2/5) < (3/4)^2 ∧
    (16:ℝ)/17 > (7/10+1/4)^2 ∧
    ((1:ℝ)+1/16-0.866)^2 < (1/16)/(1+1/16) ∧
    ((1:ℝ)+2/5-0.866)^2 < (2/5)/(1+2/5) ∧
    ((26:ℝ)/25)^2*0.866 < 1 ∧
    (1:ℝ)+200/49+27/80*25^2*0.866^24 < 12 ∧
    (12:ℝ)*26/2^25 < 1/100000 := by
  norm_num
end Ngon.Envelope
