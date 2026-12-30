import LeanProofs.NgonHalfDisc.Symmetry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Relative spacings and the endpoint of failure on each ray. -/
noncomputable section
open MeasureTheory Real Set
namespace Ngon
variable {k : ℕ} {y : Vec k} {r : ℝ}

def X (y : Vec k) (i : Fin (k + 1)) := full y i / turn
def Z (y : Vec k) := Finset.univ.sup' Finset.univ_nonempty (X y)
def cap (y : Vec k) := 2 / (1 + Z y)
def radial (y : Vec k) (r : ℝ) :=
  (∑ i, sin (π * r * X y i)) - sin (π * r)

theorem X_sum (y : Vec k) : ∑ i, X y i = 1 := by
  unfold X; rw [← Finset.sum_div,Fin.sum_univ_succ]
  simp [full,join,slack,turn_pos.ne']

theorem X_nonneg (hy : y ∈ simplex k) (i : Fin (k + 1)) : 0 ≤ X y i := by
  apply div_nonneg _ turn_pos.le
  cases i using Fin.cases with
  | zero => exact sub_nonneg.mpr hy.2.le
  | succ j => exact hy.1 j

theorem X_le (y : Vec k) (i : Fin (k + 1)) : X y i ≤ Z y :=
  Finset.le_sup' (X y) (Finset.mem_univ i)

theorem Z_attained (y : Vec k) : ∃ i, X y i = Z y := by
  obtain ⟨i,_,h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (X y)
  exact ⟨i,h.symm⟩

theorem Z_range (hy : y ∈ simplex k) : 0 < Z y ∧ Z y ≤ 1 := by
  constructor
  · have h : 0 < X y 0 := div_pos (sub_pos.mpr hy.2) turn_pos
    exact h.trans_le (X_le _ _)
  · obtain ⟨i,hi⟩ := Z_attained y
    rw [← hi, ← X_sum y]
    exact Finset.single_le_sum (fun j _ => X_nonneg hy j) (Finset.mem_univ i)

theorem cap_range (hy : y ∈ simplex k) : 1 ≤ cap y ∧ cap y < 2 := by
  obtain ⟨h,h'⟩ := Z_range hy
  unfold cap
  rw [le_div_iff₀ (by linarith : 0 < 1 + Z y),div_lt_iff₀ (by linarith : 0 < 1 + Z y)]
  constructor <;> linarith

theorem largest_iff (hy : y ∈ simplex k) (hr : 0 ≤ r) :
    (∀ i, π * r * X y i ≤ π * (2 - r)) ↔ r ≤ cap y := by
  have hz := (Z_range hy).1
  unfold cap; rw [le_div_iff₀ (by linarith : 0 < 1 + Z y)]
  simp_rw [mul_assoc, mul_le_mul_iff_right₀ pi_pos]
  constructor
  · obtain ⟨i,hi⟩ := Z_attained y
    intro h; nlinarith [show r * Z y ≤ 2 - r by rw [← hi]; exact h i]
  · intro h i
    nlinarith [mul_le_mul_of_nonneg_left (X_le y i) hr]

theorem radial_first (hy : y ∈ simplex k) (hr : 0 ≤ r) (h : r ≤ 1) :
    radial y r ≤ π := by
  have l := mul_nonneg pi_pos.le hr
  have u := mul_le_of_le_one_right pi_pos.le h
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    sin_le (mul_nonneg l (X_nonneg hy i))
  rw [← Finset.mul_sum, X_sum, mul_one] at hs
  unfold radial; linarith [sin_nonneg_of_nonneg_of_le_pi l u]

theorem radial_strict (hy : y ∈ simplex k) : StrictMonoOn (radial y) (Icc 1 (cap y)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold radial; fun_prop)
  intro t ht
  rw [interior_Icc] at ht
  have ht0 : 0 < t := lt_trans zero_lt_one ht.1
  have hT : π * (2 - t) ≤ π := by nlinarith [pi_pos, ht.1]
  have he : cos (π * t) = cos (π * (2 - t)) := by
    rw [show π * (2 - t) = 2 * π - π * t by ring, cos_two_pi_sub]
  have hcos : cos (π * t) < ∑ i, cos (π * t * X y i) * X y i := by
    have h (i : Fin (k + 1)) : cos (π * t) < cos (π * t * X y i) := by
      rw [he]
      apply cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg (by positivity) (X_nonneg hy i)) hT
      rw [mul_assoc, mul_lt_mul_iff_right₀ pi_pos]
      have := (lt_div_iff₀ (by linarith [(Z_range hy).1] : 0 < 1 + Z y)).mp ht.2
      nlinarith [mul_le_mul_of_nonneg_left (X_le y i) ht0.le]
    calc
      _ = ∑ i, cos (π * t) * X y i := by rw [← Finset.mul_sum, X_sum, mul_one]
      _ < _ := Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (h i).le
        (X_nonneg hy i)) ⟨0,Finset.mem_univ _,mul_lt_mul_of_pos_right (h 0)
          (div_pos (sub_pos.mpr hy.2) turn_pos)⟩
  have hd : HasDerivAt (fun t : ℝ => π * t) π t := by
    simpa using (hasDerivAt_id' t).const_mul π
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun (i : Fin (k + 1)) _ => (hd.mul_const (X y i)).sin)
  rw [show deriv (radial y) t = _ from (hsum.sub hd.sin).deriv]
  have hpos := mul_lt_mul_of_pos_right hcos pi_pos
  rw [Finset.sum_mul] at hpos
  simp_rw [show ∀ i, cos (π * t * X y i) * (π * X y i) =
    cos (π * t * X y i) * X y i * π by intro; ring]
  exact sub_pos.mpr hpos

def EndPoint (y : Vec k) (t : ℝ) :=
  t ∈ Icc 1 (cap y) ∧ radial y t ≤ π ∧ (t = cap y ∨ radial y t = π)

theorem endpoint_exists (hy : y ∈ simplex k) : ∃ t, EndPoint y t := by
  have h := (cap_range hy).1
  rcases le_or_gt (radial y (cap y)) π with ha|ha
  · exact ⟨cap y, ⟨h,le_rfl⟩,ha,Or.inl rfl⟩
  have hc : Continuous (radial y) := by unfold radial; fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc h hc.continuousOn
    (show π ∈ Icc (radial y 1) (radial y (cap y)) from
      ⟨radial_first hy zero_le_one le_rfl,ha.le⟩)
  exact ⟨t,ht,he.le,Or.inr he⟩

open Classical in
def R (y : Vec k) := if h : y ∈ simplex k then (endpoint_exists h).choose else 1

theorem R_spec (hy : y ∈ simplex k) : EndPoint y (R y) := by
  rw [R,dite_eq_left hy]; exact (endpoint_exists hy).choose_spec

theorem R_iff (hy : y ∈ simplex k) (hr : 0 ≤ r) :
    r ≤ R y ↔ r ≤ cap y ∧ radial y r ≤ π := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := R_spec hy
  constructor
  · intro h; refine ⟨h.trans h₂, ?_⟩
    rcases le_or_gt r 1 with h'|h'
    · exact radial_first hy hr h'
    exact ((radial_strict hy).monotoneOn ⟨h'.le,h.trans h₂⟩ ⟨h₁,h₂⟩ h).trans h₃
  · rintro ⟨h,h'⟩
    rcases h₄ with e|e
    · exact h.trans_eq e.symm
    by_contra! hn
    exact (e ▸ (radial_strict hy ⟨h₁,h₂⟩ ⟨h₁.trans hn.le,h⟩ hn) : π < radial y r).not_ge h'

theorem R_ge (y : Vec k) : 1 ≤ R y := by
  by_cases h : y ∈ simplex k
  · exact (R_spec h).1.1
  · simp [R,h]

theorem measurable_R : Measurable (R (k := k)) := by
  apply measurable_of_Ici
  intro r
  rcases le_or_gt r 1 with hr|hr
  · rw [show (R (k := k)) ⁻¹' Ici r = univ by
      exact eq_univ_of_forall (fun y => hr.trans (R_ge y))]
    exact MeasurableSet.univ
  have he : R ⁻¹' Ici r = simplex k ∩ {y | (∀ i, π * r * X y i ≤ π * (2 - r)) ∧
      radial y r ≤ π} := by
    ext y
    by_cases hy : y ∈ simplex k
    · simp only [mem_preimage,mem_Ici,mem_inter_iff,hy,true_and,mem_ofPred_eq,
        largest_iff hy (by linarith : 0 ≤ r),R_iff hy (by linarith : 0 ≤ r)]
    · simp [R,hy,hr.not_ge]
  rw [he]
  refine measurable_simplex.inter ?_
  have hc (i : Fin (k + 1)) : Continuous (fun y : Vec k => X y i) :=
    (continuous_full i).div_const _
  simp only [ofPred_and,ofPred_forall]
  exact (MeasurableSet.iInter fun i => measurableSet_le
    (measurable_const.mul (hc i).measurable) measurable_const).inter
    (measurableSet_le (by unfold radial; fun_prop) measurable_const)
end Ngon
