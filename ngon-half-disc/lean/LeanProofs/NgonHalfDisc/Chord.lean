import LeanProofs.NgonHalfDisc.Refine
noncomputable section
open MeasureTheory Real Set
namespace Ngon
variable {k : ℕ} {y : Vec k}

lemma half_chord {x : ℝ} (h : 0 ≤ x) (hu : x ≤ 1/2) : 2*x ≤ sin (π*x) := by
  have H := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
    (show π/2 ∈ Icc 0 π by constructor <;> linarith [pi_pos])
    (by linarith : 0 ≤ 1-2*x) (by linarith : 0 ≤ 2*x) (by ring)
  simpa only [smul_eq_mul,mul_zero,zero_add,sin_zero,sin_pi_div_two,mul_one,
    show 2*x*(π/2) = π*x by ring] using H

lemma long_chord {x : ℝ} (h : 1/2 ≤ x) (hu : x ≤ 0.62) :
    1.3 - 0.6*x ≤ sin (π*x) := by
  rw [show π*x = π/2 - π*(1/2-x) by ring,sin_pi_div_two_sub]
  apply le_trans _ one_sub_sq_div_two_le_cos
  have hh : π^2 ≤ 10 := by nlinarith [pi_lt_d4,pi_pos]
  linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (1/2-x)),
    mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)]

theorem chord_success {n : ℕ} (x : Vec n) (hx : ∀ i, 0 ≤ x i)
    (hu : ∀ i, x i ≤ 0.62) (he : ∑ i, x i = 2) : π < ∑ i, sin (π*x i) := by
  let v := Finset.univ.filter (fun i => 1/2 < x i)
  have h₁ := Finset.sum_le_sum (s := v) fun i hi =>
    long_chord (Finset.mem_filter.mp hi).2.le (hu i)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at h₁
  have h₂ := Finset.sum_le_sum (s := vᶜ) fun i hi => half_chord (hx i)
    (not_lt.mp (fun h => Finset.mem_compl.mp hi (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,h⟩)))
  rw [← Finset.mul_sum] at h₂
  have h₃ := Finset.sum_le_sum (s := v) fun i _ => hu i
  rw [Finset.sum_const,nsmul_eq_mul] at h₃
  rw [← Finset.sum_add_sum_compl v] at he ⊢
  rcases le_or_gt 4 v.card with h|h
  · linarith [show (4:ℝ) ≤ v.card by exact_mod_cast h,pi_lt_d4,
      Finset.sum_nonneg (s := vᶜ) (fun i _ => hx i)]
  rcases le_or_gt v.card 2 with h'|h'
  · linarith [show (v.card:ℝ) ≤ 2 by exact_mod_cast h',pi_lt_d4]
  have h₄ : (v.card:ℝ) = 3 := by exact_mod_cast (show v.card = 3 by omega)
  rcases le_or_gt 0.2 (∑ i ∈ vᶜ, x i) with hl|hl
  · linarith [pi_lt_d4]
  have h₅ := Finset.sum_le_sum (s := vᶜ) fun i hi =>
    (show 2.8*x i ≤ sin (π*x i) by
      have h₆ := (Finset.single_le_sum (s := vᶜ) (f := x) (fun j _ => hx j) hi).trans hl.le
      have h₇ := mul_nonneg pi_pos.le (hx i)
      apply le_trans _ (sin_ge_sub_cube h₇)
      have ht : π*x i ≤ 0.63 := by nlinarith [hx i,pi_lt_d4]
      linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₇ ht 2) h₇,
        mul_le_mul_of_nonneg_right pi_gt_d4.le (hx i),hx i])
  rw [← Finset.mul_sum] at h₅
  linarith [pi_lt_d4]

theorem tight_radial (hy : y ∈ simplex k) : R y ≤ 1.38 := by
  have hr := R_ge y
  obtain ⟨⟨_,hc⟩,hf,_⟩ := R_spec hy
  have hu := radial_bound hy hr le_rfl
  by_contra! h
  let x := join (2-R y) (fun i => R y * X y i)
  have h₁ (i : Fin (k+2)) : 0 ≤ x i := by
    cases i using Fin.cases with
    | zero => change 0 ≤ 2-R y; linarith
    | succ i => exact mul_nonneg (zero_le_one.trans hr) (X_nonneg hy i)
  have h₂ (i : Fin (k+2)) : x i ≤ 0.62 := by
    cases i using Fin.cases with
    | zero => change 2-R y ≤ 0.62; linarith
    | succ i =>
      have hm := (largest_iff hy (zero_le_one.trans hr)).mpr hc i
      rw [mul_assoc] at hm
      exact (le_of_mul_le_mul_left hm pi_pos).trans (by linarith)
  have h₃ : ∑ i, x i = 2 := by rw [Fin.sum_univ_succ]; simp [x,join,← Finset.mul_sum,X_sum]
  have hh := chord_success x h₁ h₂ h₃
  rw [Fin.sum_univ_succ] at hh
  simp only [x,join,Fin.cons_zero,Fin.cons_succ,
    show π*(2-R y) = 2*π-π*R y by ring,sin_two_pi_sub,← mul_assoc] at hh
  unfold radial at hf; linarith
end Ngon
