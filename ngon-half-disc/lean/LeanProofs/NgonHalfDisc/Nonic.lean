import LeanProofs.NgonHalfDisc.Numeric
noncomputable section
open MeasureTheory Real Set
namespace Ngon.Quad
def P (t : ℝ) := 1-t/4+t^2/96+t^3/384-t^4/10240-19*t^5/368640
  +79*t^6/61931520+55*t^7/49545216-2339*t^8/118908518400-11813*t^9/475634073600
def eps : ℝ := 1/1000000000

lemma P_pos {t : ℝ} (h : 0 ≤ t) (hu : t ≤ 1/2) : 0 ≤ P t := by
  unfold P
  linarith [pow_nonneg h 2,pow_nonneg h 3,pow_le_pow_left₀ h hu 4,pow_le_pow_left₀ h hu 5,
    pow_nonneg h 6,pow_nonneg h 7,pow_le_pow_left₀ h hu 8,pow_le_pow_left₀ h hu 9]

set_option maxHeartbeats 3000000 in
lemma P_bounds {t : ℝ} (h : 0 ≤ t) (hu : t ≤ 1/2) :
    P t ^ 2 * (exp t - 1) ≤ t ∧ t ≤ (P t + eps*t^10)^2*(exp t - 1) := by
  have h₁ := Real.exp_bound' h (by linarith) (by norm_num : 0 < 14)
  have h₂ := Real.sum_le_exp_of_nonneg h 14
  norm_num [Finset.sum_range_succ,Nat.factorial] at h₁ h₂
  have H (d : ℕ) : t^(d+1) ≤ t^d/2 := by
    rw [pow_succ]; linarith [mul_le_mul_of_nonneg_left hu (pow_nonneg h d)]
  have h₃ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (P t))
  have h₄ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (P t + eps*t^10))
  unfold P eps at *
  constructor <;> linarith only [h₃,h₄,H 11,H 12,H 13,H 14,H 15,H 16,H 17,H 18,H 19,H 20,H 21,H 22,H 23,H 24,H 25,H 26,H 27,H 28,H 29,H 30,H 31,H 32,H 33,pow_nonneg h 34]

lemma D_refined {x : ℝ} (hx : x ≠ 0) (hu : x^2 ≤ 1 / 2) :
    0 ≤ P (x^2) ∧ P (x^2) ≤ D x ∧ D x ≤ 1 ∧ D x - P (x^2) ≤ eps*(x^2)^10 := by
  have hp := sub_pos.mpr (Real.one_lt_exp_iff.mpr (sq_pos_of_ne_zero hx))
  have h := P_pos (sq_nonneg x) hu
  have he := P_bounds (sq_nonneg x) hu
  refine ⟨h,?_,?_,?_⟩
  · apply le_of_sq_le_sq _ (D_nonneg x)
    apply le_of_mul_le_mul_right _ hp
    rw [D_sq hx]; exact he.1
  · apply le_of_sq_le_sq _ zero_le_one
    apply le_of_mul_le_mul_right _ hp
    rw [D_sq hx]; linarith [Real.add_one_le_exp (x^2)]
  · rw [sub_le_iff_le_add']
    apply le_of_sq_le_sq _ (add_nonneg h (by unfold eps; positivity))
    apply le_of_mul_le_mul_right _ hp
    rw [D_sq hx]; exact he.2

def PJ (x : Vec 3) := P (x 0^2)*P (x 1^2)*P (x 2^2)
def err (x : Vec 3) := eps*((x 0^2)^10+(x 1^2)^10+(x 2^2)^10)
lemma density_error {x : Vec 3} (hx : x ∈ ball) (hz : x ∈ nz) :
    PJ x ≤ J x ∧ J x ≤ PJ x + err x := by
  have hu : size x ≤ 1/2 :=
    (show size x < rad^2 from hx).le.trans (by nlinarith [rad_pos,radius_interval.2])
  have H (i : Fin 3) := D_refined (hz i) (le_trans
    (Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)) hu)
  obtain ⟨a,b,c,d⟩ := H 0
  obtain ⟨e,f,g,h⟩ := H 1
  obtain ⟨i,j,l,m⟩ := H 2
  rw [J,Fin.prod_univ_three,PJ,err]
  constructor
  · exact mul_le_mul (mul_le_mul b f e (D_nonneg _)) j i
      (mul_nonneg (D_nonneg _) (D_nonneg _))
  have ha := mul_le_of_le_one_right (sub_nonneg.mpr b)
    ((mul_le_of_le_one_left (D_nonneg _) g).trans l)
  have hb := mul_le_of_le_one_right (sub_nonneg.mpr f)
    ((mul_le_of_le_one_left (D_nonneg _) (b.trans c)).trans l)
  have hc := mul_le_of_le_one_right (sub_nonneg.mpr j)
    ((mul_le_of_le_one_left e (b.trans c)).trans (f.trans g))
  linarith
end Ngon.Quad
