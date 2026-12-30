import LeanProofs.NgonHalfDisc.Transform

/-! Polynomial enclosures for the transformed quadrilateral density. -/
noncomputable section
open MeasureTheory Real Set
namespace Ngon.Quad

theorem radius_interval : 0.69507 < rad ∧ rad < 0.69508 := by
  have h₁ := Real.exp_bound' (by norm_num : 0 ≤ (0.69507:ℝ)^2 / 2) (by norm_num)
    (by norm_num : 0 < 7)
  have h₂ := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (0.69508:ℝ)^2 / 2) 7
  norm_num [Finset.sum_range_succ,Nat.factorial] at h₁ h₂
  have hp := pi_pos
  have hl : (0.69507:ℝ)^2 / 2 < L := by
    rw [L,← exp_lt_exp,exp_log (by positivity),lt_div_iff₀ hp]
    nlinarith [pi_lt_d6,exp_pos ((0.69507:ℝ)^2 / 2)]
  have hu : L < (0.69508:ℝ)^2 / 2 := by
    rw [L,← exp_lt_exp,exp_log (by positivity),div_lt_iff₀ hp]
    nlinarith [pi_gt_d6,exp_pos ((0.69508:ℝ)^2 / 2)]
  constructor <;> nlinarith [rad_sq,rad_pos]

def lo (t : ℝ) := 1 - t / 4
def hi (t : ℝ) := 1 - t / 4 + t^2 / 32

lemma exp_hi {t : ℝ} (h : 0 ≤ t) (hu : t ≤ 1 / 2) :
    lo t ^ 2 * (exp t - 1) ≤ t := by
  have he := Real.exp_bound' h (by linarith) (by norm_num : 0 < 4)
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  unfold lo
  linarith [mul_le_mul_of_nonneg_left he (sq_nonneg (1-t/4)),
    pow_nonneg h 3,pow_nonneg h 5,mul_le_mul_of_nonneg_right hu (pow_nonneg h 5)]

lemma exp_lo {t : ℝ} (h : 0 ≤ t) (hu : t ≤ 1 / 2) :
    t ≤ hi t ^ 2 * (exp t - 1) := by
  have he := Real.sum_le_exp_of_nonneg h 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  unfold hi
  linarith [mul_le_mul_of_nonneg_left he (sq_nonneg (1-t/4+t^2/32)),
    pow_nonneg h 3,pow_nonneg h 5,pow_nonneg h 7,mul_le_mul_of_nonneg_right hu (pow_nonneg h 3),
    mul_le_mul_of_nonneg_right hu (pow_nonneg h 5)]

lemma D_interval {x : ℝ} (hx : x ≠ 0) (hu : x^2 ≤ 1 / 2) :
    lo (x^2) ≤ D x ∧ D x ≤ hi (x^2) := by
  have hp := sub_pos.mpr (Real.one_lt_exp_iff.mpr (sq_pos_of_ne_zero hx))
  constructor
  · apply le_of_sq_le_sq _ (D_nonneg x)
    apply le_of_mul_le_mul_right _ hp
    rw [D_sq hx]; exact exp_hi (sq_nonneg x) hu
  · apply le_of_sq_le_sq _ (by unfold hi; nlinarith [sq_nonneg (x^2)])
    apply le_of_mul_le_mul_right _ hp
    rw [D_sq hx]; exact exp_lo (sq_nonneg x) hu

lemma combine {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b ≤ 1 / 2)
    (hu : lo a ≤ u ∧ u ≤ hi a) (hv : lo b ≤ v ∧ v ≤ hi b) :
    lo (a+b) ≤ u*v ∧ u*v ≤ hi (a+b) := by
  have la : 0 ≤ lo a := by unfold lo; linarith
  have lb : 0 ≤ lo b := by unfold lo; linarith
  have hab := mul_nonneg ha hb
  constructor
  · exact le_trans (by unfold lo; linarith)
      (mul_le_mul hu.1 hv.1 lb (la.trans hu.1))
  · apply (mul_le_mul hu.2 hv.2 (lb.trans hv.1) (la.trans (hu.1.trans hu.2))).trans
    have h' : 0 ≤ 8*a + 8*b - a*b := by nlinarith
    unfold hi; linarith [mul_nonneg hab h']

theorem J_interval {y : Vec 3} (hy : y ∈ ball) (hz : y ∈ nz) :
    lo (size y) ≤ J y ∧ J y ≤ hi (size y) := by
  have h : size y ≤ 1/2 :=
    (show size y < rad^2 from hy).le.trans (by nlinarith [rad_pos,radius_interval.2])
  rw [size,Fin.sum_univ_three] at h
  rw [J,Fin.prod_univ_three,size,Fin.sum_univ_three]
  have h₀ := sq_nonneg (y 0)
  have h₁ := sq_nonneg (y 1)
  have h₂ := sq_nonneg (y 2)
  exact combine (add_nonneg h₀ h₁) h₂ h
    (combine h₀ h₁ (by linarith) (D_interval (hz 0) (by linarith))
      (D_interval (hz 1) (by linarith))) (D_interval (hz 2) (by linarith))
end Ngon.Quad
