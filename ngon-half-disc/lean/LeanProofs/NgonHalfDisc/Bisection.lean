import LeanProofs.NgonHalfDisc.Sampling
noncomputable section
open MeasureTheory Real Set
namespace Ngon
variable {k : ℕ} {y : Vec k}

def bisect (y : Vec k) : ℕ → ℝ × ℝ
  | 0 => (1,cap y)
  | j+1 =>
    let a := (bisect y j).1
    let b := (bisect y j).2
    let t := (a+b)/2
    if π < radial y t then (a,t) else (t,b)

theorem bisect_spec (hy : y ∈ simplex k) (j : ℕ) :
    1 ≤ (bisect y j).1 ∧ (bisect y j).1 ≤ R y ∧ R y ≤ (bisect y j).2 ∧
    (bisect y j).2 ≤ cap y ∧ (bisect y j).2-(bisect y j).1 = (cap y-1)/2^j := by
  induction j with
  | zero => simpa [bisect] using (R_spec hy).1
  | succ j ih =>
    rw [bisect,pow_succ,← div_div,← ih.2.2.2.2]
    obtain ⟨ha,hb,hc,hd,_⟩ := ih
    have h := R_iff hy (show 0 ≤ ((bisect y j).1 + (bisect y j).2)/2 by linarith)
    simp only [and_iff_right (show ((bisect y j).1+(bisect y j).2)/2 ≤ cap y by linarith)] at h
    split
    next ht =>
      have hh := not_le.mp (mt h.mp (not_le.mpr ht))
      dsimp only
      constructor
      · exact ha
      exact ⟨hb,hh.le,by linarith,by ring⟩
    next ht =>
      have hh := h.mpr (le_of_not_gt ht)
      exact ⟨by linarith,hh,hc,hd,by ring⟩

theorem explore_error (hy : y ∈ simplex k) (j m : ℕ) :
    0 ≤ R y^m-(bisect y j).1^m ∧
    R y^m-(bisect y j).1^m ≤ (m:ℝ)*R y^m/2^j := by
  obtain ⟨a,b,c,_,e⟩ := bisect_spec hy j
  have hr := R_ge y
  have hp := zero_lt_one.trans_le hr
  have h : 1-1/(2:ℝ)^j ≤ (bisect y j).1/R y := by
    rw [le_div_iff₀ hp]
    linarith [div_le_div_of_nonneg_right
      (show cap y-1 ≤ R y by linarith [(cap_range hy).2]) (by positivity : (0:ℝ) ≤ 2^j),
      show (1:ℝ)/2^j*R y = R y/2^j by ring]
  have ht := one_add_mul_le_pow (show -2 ≤ (bisect y j).1/R y - 1 by
    linarith [div_nonneg (zero_le_one.trans a) hp.le]) m
  rw [add_sub_cancel,div_pow,le_div_iff₀ (pow_pos hp m)] at ht
  refine ⟨sub_nonneg.mpr (pow_le_pow_left₀ (zero_le_one.trans a) b _),?_⟩
  simp only [div_eq_mul_inv] at h ht ⊢
  linarith [mul_le_mul_of_nonneg_right h
    (show 0 ≤ (m:ℝ)*R y^m by positivity)]
end Ngon
