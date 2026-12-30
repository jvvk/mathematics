import LeanProofs.NgonHalfDisc.Fraction
noncomputable section
open Real Set
namespace Ngon.Envelope

def roundoff : ℝ := 1/2^53
def hornerStep (j e : ℝ) := (2.5*e + 2/10^14)/(j*(j-1))+10*roundoff
def hornerError := ([20,18,16,14,12,10,8,6,4,2] : List ℝ).foldl
  (fun e j => hornerStep j e) 0
def areaError : ℝ := 32*(1/10^12+110*roundoff)
def tangentError : ℝ := areaError+32*(3/10^12+4*(12/10^14)+400*roundoff)

/-- Rational checks of the budgets in check.py, conditional on the local error estimates. -/
theorem margins :
    (81*3+70*3)*roundoff < 6/10^14 ∧
    hornerError < 3/10^14 ∧
    (hornerError+1/10^16)*4 + 2/10^15*4 + 10*roundoff < 2/10^13 ∧
    (10:ℝ)*(6/10^14) + 2/10^13 < 1/10^12 ∧
    tangentError+400*roundoff < 1/10^9 ∧
    (32:ℝ)*(1/10^14)+80*4*roundoff+1/10^12 < 1/10^10 := by
  norm_num [hornerError,List.foldl,hornerStep,tangentError,areaError,roundoff]

theorem taylor_margins :
    (1.571:ℝ)^22 / (22:ℕ).factorial < 1/10^16 ∧
    (1.571:ℝ)^23 / (23:ℕ).factorial < 1/10^16 := by
  norm_num [Nat.factorial]

theorem pi_rounding :
    |π-884279719003555/281474976710656| < 3/10^16 := by
  rw [abs_lt]
  constructor <;> linarith [pi_lt_d20,pi_gt_d20]

theorem recurrence_stability {a b x x' y y' e : ℝ} (ha : a ≤ 0) (hb : 0 < b)
    (hx : |x-x'| ≤ e) (hy : |y-y'| ≤ e) :
    |(b*x-a*y)/(b-a) - (b*x'-a*y')/(b-a)| ≤ e := by
  have hp : 0 < b-a := by linarith
  rw [← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have h₁ := mul_le_mul_of_nonneg_left hx hb.le
  have h₂ := mul_le_mul_of_nonneg_left hy (neg_nonneg.mpr ha)
  rw [show b*x-a*y-(b*x'-a*y') = b*(x-x')+(-a)*(y-y') by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos hb,abs_of_nonneg (neg_nonneg.mpr ha)]
  linarith

lemma V_single (a : ℝ) : V a (0 : Vec 0) = if 0 < a then 1 else 0 := by
  split
  next h => exact fraction_one _ h (by simp)
  next h => exact fraction_zero _ (le_of_not_gt h) (by simp)

theorem test_fractions :
    V (-1) (join 1 (join (-1) (join 1 (0 : Vec 0)))) = 1/2 ∧
    V (-1) (join 2 (join 0 (0 : Vec 0))) = 2/3 ∧
    V (-1) (join 1 (join 1 (join 1 (0 : Vec 0)))) = 7/8 ∧
    V 0 (0 : Vec 2) = 0 := by
  have h : (-1:ℝ) ≤ 0 := by norm_num
  have h₁ : V 1 (join 1 (0 : Vec 0)) = 1 := fraction_one _ zero_lt_one
    (by simp [join])
  have h₂ : V 1 (join 1 (join 1 (0 : Vec 0))) = 1 := fraction_one _ zero_lt_one
    (by simp [join,Fin.forall_fin_succ])
  have h₃ : V (-1) (join (-1) (join 1 (0 : Vec 0))) = 1/4 := by
    have he : V (-1) (join (-1) (join 1 (0 : Vec 0))) =
        V (-1) (join 1 (join (-1) (0 : Vec 0))) := by
      rw [swap_V (-1) 1,V,V,← (exchange_law (1 : Fin 2)).measureReal_preimage
        (measurable_pos _ _).nullMeasurableSet]
      congr 1; ext y
      simp only [mem_preimage,pos,mem_ofPred_eq,slack_exchange]
      simp [Fin.sum_univ_two,join,exchange]
      constructor <;> intro <;> linarith
    rw [he,fraction_recurrence h zero_lt_one,swap_V 1 (-1),
      fraction_recurrence h zero_lt_one,fraction_zero (join (-1) (0 : Vec 0)) h (by simp [join])]
    norm_num [V_single]
  rw [fraction_recurrence h zero_lt_one,swap_V 1 (-1),fraction_recurrence h zero_lt_one,
    h₃,h₁,fraction_recurrence h zero_lt_one,fraction_recurrence h (by norm_num : (0:ℝ)<2),
    drop_zero,drop_zero,fraction_recurrence h zero_lt_one,h₂,
    fraction_recurrence h zero_lt_one,h₁,fraction_recurrence h zero_lt_one,
    fraction_zero _ (le_refl 0) (by simp)]
  norm_num [V_single]
end Ngon.Envelope
