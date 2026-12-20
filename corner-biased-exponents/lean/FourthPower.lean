import OneHeight
open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
lemma square_discount (i : ℕ) : ((i:ℝ)+1)^2*(1/2:ℝ)^i ≤ 4 := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    by_cases t : i<2
    · interval_cases i <;> norm_num
    have u : (2:ℝ) ≤ i := by exact_mod_cast le_of_not_gt t
    have f : ((i:ℝ)+1+1)^2 ≤ 2*((i:ℝ)+1)^2 := by nlinarith
    rw [pow_succ (1/2:ℝ)]; push_cast
    linarith only [ih,mul_le_mul_of_nonneg_right f (show 0 ≤ (1/2:ℝ)^i by positivity)]
lemma quartic_shift {L h M i : ℕ} (v : 0<M) (g : L^2 < 2*M*h^2*(i+1)) :
    ((L:ℝ)+h)^4 ≤ (6*(M:ℝ))^2*(h:ℝ)^4*((i:ℝ)+1)^2 := by
  have a : (1:ℝ) ≤ M := by exact_mod_cast v
  have b : (L:ℝ)^2 ≤ 2*M*(h:ℝ)^2*((i:ℝ)+1) := by exact_mod_cast g.le
  have w : (h:ℝ)^2 ≤ M*(h:ℝ)^2*((i:ℝ)+1) := by
    nlinarith only [mul_le_mul_of_nonneg_right a (sq_nonneg (h:ℝ)),
      show 0 ≤ (M:ℝ)*h^2*i by positivity]
  have y : ((L:ℝ)+h)^2 ≤ 6*M*(h:ℝ)^2*((i:ℝ)+1) := by
    linarith only [sq_nonneg ((L:ℝ)-h),b,w]
  exact (show ((L:ℝ)+h)^4 = (((L:ℝ)+h)^2)^2 by ring).trans_le
    ((pow_le_pow_left₀ (sq_nonneg _) y 2).trans_eq (by ring))
def quarticCost (M : ℕ) := (6*(M:ℝ))^2*2048*4
lemma fourth_bound {p q : Bias} {M j L h : ℕ} (v : WideEnough p q M) (a : Bounds)
    (u : 0<h) (r : 2*M*h^2*j ≤ L^2) :
    (law p q).real (beyond (some a) (16*L^2) {h}) * ((L:ℝ)+h)^4 ≤ quarticCost M * (1/2:ℝ)^j := by
  let i := L^2/(2*M*h^2)
  have m := v.1
  have e : M*h^2*(j+i) ≤ L^2 := by
    have z : 2*M*h^2*i ≤ L^2 := Nat.mul_div_le _ _
    linarith only [r,z]
  have g := one_height v a u e
  rw [pow_add] at g
  apply le_trans (mul_le_mul_of_nonneg_left (quartic_shift m (Nat.lt_mul_div_succ (L^2) (by positivity)))
    measureReal_nonneg)
  change _ * ((6*(M:ℝ))^2*(h:ℝ)^4*((i:ℝ)+1)^2) ≤ _
  unfold quarticCost
  linarith only [mul_le_mul_of_nonneg_right g (show 0 ≤ (6*(M:ℝ))^2*((i:ℝ)+1)^2 by positivity),
    mul_le_mul_of_nonneg_left (square_discount i) (show 0 ≤ (6*(M:ℝ))^2*2048*(1/2:ℝ)^j by positivity)]
end Corner.Duration
