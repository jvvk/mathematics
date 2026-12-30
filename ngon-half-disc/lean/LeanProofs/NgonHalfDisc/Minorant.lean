import LeanProofs.NgonHalfDisc.Cap
import LeanProofs.NgonHalfDisc.Chord
import Mathlib.Analysis.Convex.Integral
noncomputable section
open MeasureTheory Real Set
namespace Ngon
variable {k : ℕ} {y : Vec k}

lemma shift_root (hy : y ∈ simplex k) (he : radial y (R y) = π) :
    0.822*S 3 y - 0.406*S 5 y ≤ R y - 1 := by
  have hr := R_ge y
  have hp := pi_pos
  have h (i : Fin (k+1)) : sin (π*R y*X y i) ≤
      π*R y*X y i - 2*π*(0.822*X y i^3 - 0.406*X y i^5) := by
    have hx := X_nonneg hy i
    have hd : sin (π*R y*X y i) - sin (π*X y i) ≤ π*R y*X y i - π*X y i := by
      rw [sin_sub_sin]
      have hu : _ ≤ |(π*R y*X y i-π*X y i)/2| := (le_abs_self (cos ((π*R y*X y i + π*X y i)/2) *
        sin ((π*R y*X y i - π*X y i)/2))).trans (by
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans
            abs_sin_le_abs)
      rw [abs_of_nonneg (show 0 ≤ (π*R y*X y i - π*X y i)/2 by
        linarith [mul_le_mul_of_nonneg_right hr (mul_nonneg hp.le hx)])] at hu
      linarith
    have h₁ : 0.822 ≤ π^2/12 := by nlinarith [pi_gt_d6]
    have h₂ : π^4/240 ≤ 0.406 := by linarith [pow_le_pow_left₀ hp.le pi_lt_d6.le 4]
    linarith [trig5 (mul_nonneg hp.le hx),
      mul_le_mul_of_nonneg_right h₁ (mul_nonneg hp.le (pow_nonneg hx 3)),
      mul_le_mul_of_nonneg_right h₂ (mul_nonneg hp.le (pow_nonneg hx 5))]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,X_sum,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.mul_sum] at hs
  have hsin := sin_le (mul_nonneg hp.le (sub_nonneg.mpr hr))
  rw [show π*(R y-1) = π*R y-π by ring,sin_sub_pi] at hsin
  unfold radial at he
  apply le_of_mul_le_mul_left _ hp
  unfold S; linarith

lemma minor_scalar {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) :
    0.822*z^2 - 0.406*z^5 ≤ 2/(1+z) - 1 + 1.6*above 0.58 (fun t => t-0.58) z := by
  by_cases h : 0.58 < z
  · rw [above,indicator_of_mem (show z ∈ Ioi 0.58 from h)]
    have h₁ : 0.822*z^2 - 0.406*z^5 ≤ 0.251 + 0.79*(z-0.58) := by
      have ht (n : ℕ) := pow_nonneg (sub_nonneg.mpr h.le) n
      linarith [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr h.le),ht 1,ht 2,ht 3,ht 4,ht 5]
    have h₂ : 0.251 - 0.81*(z-0.58) ≤ 2/(1+z)-1 := by
      rw [le_sub_iff_add_le,le_div_iff₀ (by positivity)]
      linarith [sq_nonneg (z-0.58)]
    linarith
  · rw [above,indicator_of_notMem (show z ∉ Ioi 0.58 from h),mul_zero,add_zero]
    have hh : z ≤ 0.58 := le_of_not_gt h
    have h₂ : 0.26 ≤ 2/(1+z)-1 := by
      rw [le_sub_iff_add_le,le_div_iff₀ (by positivity)]; linarith
    rcases le_total z 0.56 with h'|h'
    · linarith [pow_le_pow_left₀ hz h' 2,pow_nonneg hz 5]
    · linarith [pow_le_pow_left₀ hz hh 2,pow_le_pow_left₀ (by norm_num) h' 5]

lemma shift_min (hy : y ∈ simplex k) :
    0.822*S 3 y - 0.406*S 5 y ≤ R y - 1 + 1.6*pay 0.58 (fun t => t-0.58) y := by
  rw [at_most_one hy (by norm_num)]
  rcases (R_spec hy).2.2 with h|h
  · obtain ⟨i,hi⟩ := Z_attained y
    have h₁ : Z y^5 ≤ S 5 y := by
      rw [← hi]
      exact Finset.single_le_sum (f := fun j => X y j^5)
        (fun j _ => pow_nonneg (X_nonneg hy j) _) (Finset.mem_univ _)
    rw [h,cap]
    linarith [minor_scalar (Z_range hy).1.le (Z_range hy).2,S3_le hy]
  · have h' : 0 ≤ above 0.58 (fun t => t-0.58) (Z y) :=
      indicator_nonneg (fun _ hz => sub_nonneg.mpr (le_of_lt hz)) _
    linarith [shift_root hy h]

def minMean (m : ℝ) (n : ℕ) :=
  1 + (0.822*(6/den m 2) - 0.406*(120/den m 4)) - 1.6*0.42^n

theorem min_moment (k : ℕ) (h : 0 ≤ minMean ((k:ℝ)+1) (k+1)) :
    minMean ((k:ℝ)+1) (k+1) ^ (k+1) ≤ moment k := by
  have hi := int_pay (f := fun t => t-0.58) (by fun_prop) 0.58 k
  have hm := integral_mono_ae (((int_S 3 k).const_mul (0.822:ℝ)).sub
    ((int_S 5 k).const_mul (0.406:ℝ))) ((int_shift k).add (hi.const_mul (1.6:ℝ)))
    (ae_simplex.mono fun _ hy => shift_min hy)
  have hr : Integrable R (law k) := by
    have hi : Integrable (fun y => R y-1+1) (law k) := (int_shift k).add (integrable_const _)
    simpa only [sub_add_cancel] using hi
  simp only [Pi.sub_apply,Pi.add_apply,integral_sub ((int_S 3 k).const_mul _)
    ((int_S 5 k).const_mul _),integral_add (int_shift k) (hi.const_mul _),
    integral_const_mul,integral_sub hr (integrable_const _),integral_const,probReal_univ,
    one_smul,moment_formula k 2,moment_formula k 4,
    excess_mean k (by norm_num : (0:ℝ) ≤ 0.58) (by norm_num)] at hm
  have h₁ : minMean ((k:ℝ)+1) (k+1) ≤ ∫ y, R y ∂law k := by
    unfold minMean
    norm_num [Nat.factorial] at hm ⊢
    linarith
  exact (pow_le_pow_left₀ h h₁ _).trans ((convexOn_pow (𝕜 := ℝ) (k+1)).map_integral_le
    (by fun_prop) isClosed_Ici (Filter.Eventually.of_forall fun y => zero_le_one.trans (R_ge y))
    hr (integrable_R k))
end Ngon
