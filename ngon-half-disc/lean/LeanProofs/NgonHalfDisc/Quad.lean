import LeanProofs.NgonHalfDisc.Integral

/-! Section 5. The cosine product domain and the determinant of its gap map. -/
noncomputable section
open MeasureTheory Real Set
namespace Ngon.Quad

def M : Matrix (Fin 3) (Fin 3) ℝ := !![1,1,1; 1,-1,-1; -1,1,-1]
def Q (y : Vec 3) := M.toLin' y + fun _ => π / 2

lemma Q_eval (y : Vec 3) :
    Q y 0 = π/2 + y 0 + (y 1 + y 2) ∧ Q y 1 = π/2 + y 0 - (y 1 + y 2) ∧
    Q y 2 = π/2 - y 0 + (y 1 - y 2) ∧ slack (Q y) = π/2 - y 0 - (y 1 - y 2) := by
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp [Q,M,slack,turn,Matrix.toLin'_apply,dotProduct,Fin.sum_univ_three] <;> ring

lemma sin_pair (x u : ℝ) :
    sin (π/2 + x + u) + sin (π/2 + x - u) = 2 * cos x * cos u := by
  rw [sin_add_sin,show (π/2+x+u+(π/2+x-u))/2 = π/2+x by ring,
    show (π/2+x+u-(π/2+x-u))/2 = u by ring,sin_add,sin_pi_div_two,cos_pi_div_two]
  ring

theorem product (y : Vec 3) :
    score (Q y) = 4 * (cos (y 0) * cos (y 1) * cos (y 2)) := by
  obtain ⟨a,b,c,d⟩ := Q_eval y
  rw [score,Fin.sum_univ_three,a,b,c,d,add_assoc (_ + _),sin_pair,sub_eq_add_neg (π/2),
    sin_pair,cos_neg,cos_add,cos_sub]
  ring

def good : Set (Vec 3) := {y | (∀ i, |y i| < π / 2) ∧
  π < 4 * (cos (y 0) * cos (y 1) * cos (y 2))}

lemma exp_quarter : 4 < π * exp (1 / 4) := by
  have h := sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1/4 by norm_num) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  nlinarith [pi_gt_d4,exp_pos (1/4)]

lemma cos_exp {x : ℝ} (hx : |x| < π / 2) : cos x ≤ exp (-(x^2) / 3) := by
  have h₀ := abs_nonneg x
  have h := sin_ge_sub_cube (show 0 ≤ |x|/2 by positivity)
  have hl : 5/12 * |x| ≤ sin (|x|/2) := by
    have hu : |x|^2 ≤ 4 := by nlinarith [pi_lt_four]
    linarith [mul_le_mul_of_nonneg_right hu h₀]
  have h₂ := pow_le_pow_left₀ (by positivity) hl 2
  have he := cos_two_mul_eq_one_sub (|x|/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),cos_abs] at he
  rw [mul_pow,sq_abs] at h₂
  linarith [Real.add_one_le_exp (-(x^2)/3),sq_nonneg x]

lemma good_sum {y : Vec 3} (hy : y ∈ good) :
    |y 0| + |y 1| + |y 2| < π/2 := by
  have hc (i) : 0 < cos (y i) :=
    cos_pos_of_mem_Ioo (abs_lt.mp (hy.1 i) |>.imp_left (by intro h; linarith))
  have he : cos (y 0) * cos (y 1) * cos (y 2) ≤
      exp (-(y 0 ^ 2)/3 + -(y 1 ^ 2)/3 + -(y 2 ^ 2)/3) := by
    rw [exp_add, exp_add]
    exact mul_le_mul (mul_le_mul (cos_exp (hy.1 0)) (cos_exp (hy.1 1)) (hc 1).le
      (exp_pos _).le) (cos_exp (hy.1 2)) (hc 2).le (by positivity)
  have ht : π * exp (1/4) < 4 * exp (-(y 0 ^ 2)/3 + -(y 1 ^ 2)/3 + -(y 2 ^ 2)/3) *
      exp (1/4) := mul_lt_mul_of_pos_right (by linarith [hy.2]) (exp_pos _)
  rw [mul_assoc,← exp_add] at ht
  have h := exp_quarter.trans ht
  have h' : 0 < -(y 0 ^ 2)/3 + -(y 1 ^ 2)/3 + -(y 2 ^ 2)/3 + 1/4 :=
    exp_lt_exp.mp (by rw [exp_zero]; linarith)
  have hh : (|y 0| + |y 1| + |y 2|)^2 ≤ 3*(y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) := by
    linarith [sq_nonneg (|y 0|-|y 1|),sq_nonneg (|y 0|-|y 2|),sq_nonneg (|y 1|-|y 2|),
      sq_abs (y 0),sq_abs (y 1),sq_abs (y 2)]
  nlinarith [pi_gt_three]

lemma gap_domain (y : Vec 3) : Q y ∈ win 3 ↔ y ∈ good := by
  obtain ⟨a,b,c,d⟩ := Q_eval y
  have hp := pi_pos
  constructor
  · rintro ⟨hs,hn,ht⟩
    change π < score (Q y) at hs
    rw [product] at hs
    have hd : 0 < slack (Q y) := sub_pos.mpr ht
    have h : ∀ i, |y i| ≤ π/2 := by
      intro i
      rw [abs_le]; fin_cases i <;> norm_num <;> constructor <;>
        linarith [hn 0,hn 1,hn 2]
    refine ⟨fun i => (h i).lt_of_ne ?_,hs⟩
    intro he
    have hz : cos (y i) = 0 := by rw [← cos_abs, he, cos_pi_div_two]
    fin_cases i <;> norm_num at hz <;> rw [hz] at hs <;> nlinarith
  · intro hy
    have h := good_sum hy
    have hl (i) := neg_le_abs (y i)
    have hu (i) := le_abs_self (y i)
    refine ⟨show π < score (Q y) by rw [product]; exact hy.2, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num <;>
        linarith [hl 0,hl 1,hl 2,hu 0,hu 1,hu 2]
    · apply sub_pos.mp
      change 0 < slack (Q y)
      linarith [hl 0,hl 1,hl 2,hu 0,hu 1,hu 2]

theorem p4_domain : p 4 = 3 / π^3 * volume.real good := by
  have hd : LinearMap.det M.toLin' = 4 := by
    rw [LinearMap.det_toLin']; norm_num [M, Matrix.det_fin_three]
  have he : good = M.toLin' ⁻¹' ((fun x : Vec 3 => x + fun _ => π/2) ⁻¹' win 3) := by
    ext y; exact (gap_domain y).symm
  rw [simplex_probability 3,measureReal_def,he,volume.addHaar_preimage_linearMap
    (show LinearMap.det M.toLin' ≠ 0 by rw [hd]; norm_num),hd,measure_preimage_add_right,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  norm_num [turn,Nat.factorial]; ring
end Ngon.Quad
