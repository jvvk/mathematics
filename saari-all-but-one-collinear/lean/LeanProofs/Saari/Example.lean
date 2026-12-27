import LeanProofs.Saari.AllButOne
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases

/-!
# The hypotheses of the main theorem can be met

Five bodies at -2, -1, 0, 1, 2 on a line that turns with unit angular speed. The middle mass is
353/192 and the other four are 21/16.
-/

open Finset

namespace Saari.Example

/-- Places on the turning line. -/
def x : Fin 5 → ℝ := ![-2, -1, 0, 1, 2]

/-- The masses. -/
noncomputable def m : Fin 5 → ℝ := ![21 / 16, 21 / 16, 353 / 192, 21 / 16, 21 / 16]

/-- The motion. -/
noncomputable def q (t : ℝ) (i : Fin 5) : ℂ := Complex.exp (Complex.I * t) * (x i : ℂ)

noncomputable def v (t : ℝ) (i : Fin 5) : ℂ := Complex.I * q t i

noncomputable def a (t : ℝ) (i : Fin 5) : ℂ := -q t i

lemma norm_rot (t : ℝ) : ‖Complex.exp (Complex.I * t)‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I t

lemma x_injective : Function.Injective x := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [x] at h)

lemma hasDerivAt_q (t : ℝ) (i : Fin 5) : HasDerivAt (fun r => q r i) (v t i) t := by
  have h1 : HasDerivAt (fun r : ℝ => Complex.I * (r : ℂ)) (Complex.I * 1) t :=
    (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
  have h2 := (h1.cexp).mul_const (x i : ℂ)
  have e : v t i = Complex.exp (Complex.I * (t : ℂ)) * (Complex.I * 1) * (x i : ℂ) := by
    simp only [v, q]; ring
  rw [e]; exact h2

lemma central (i : Fin 5) :
    -x i = ∑ j ∈ univ.erase i, m j * (x j - x i) / |x j - x i| ^ 3 := by
  rw [Finset.sum_erase _ (by simp)]
  fin_cases i <;> simp [Fin.sum_univ_five, x, m] <;> norm_num [abs_of_pos, abs_of_neg]

lemma solution : Solution m Set.univ q v a where
  positive i := by fin_cases i <;> norm_num [m]
  domain := isOpen_univ
  interval := convex_univ
  position t _ i := hasDerivAt_q t i
  velocity t _ i := by
    have h := (hasDerivAt_q t i).const_mul Complex.I
    have e : a t i = Complex.I * v t i := by
      simp only [a, v]; rw [← mul_assoc, Complex.I_mul_I]; ring
    rw [e]; exact h
  centered t _ := by
    simp [Fin.sum_univ_five, q, x, m]
  regular t _ i j h := by
    have h' := mul_left_cancel₀ (Complex.exp_ne_zero _) h
    exact x_injective (by exact_mod_cast h')
  equation t _ i := by
    have hd : ∀ j, ‖q t j - q t i‖ = |x j - x i| := by
      intro j
      simp only [q]
      rw [← mul_sub, norm_mul, norm_rot, one_mul, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
    have hc : ((-x i : ℝ) : ℂ) = _ := congrArg (fun r : ℝ => (r : ℂ)) (central i)
    push_cast at hc
    simp only [hd]
    simp only [a, q]
    rw [show -(Complex.exp (Complex.I * t) * (x i : ℂ))
      = Complex.exp (Complex.I * t) * (-(x i : ℂ)) by ring, hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

lemma inertia_const (t r : ℝ) : inertia m (q t) = inertia m (q r) := by
  simp only [inertia, q, norm_mul, norm_rot]

lemma collinear_range (t : ℝ) : Collinear ℝ (Set.range (q t)) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨0, Complex.exp (Complex.I * t), ?_⟩
  rintro _ ⟨i, rfl⟩
  exact ⟨x i, by simp [q, mul_comm]⟩

/-- All hypotheses of `allButOneOnALine` hold together for this motion. -/
theorem hypotheses_hold :
    5 ≤ Fintype.card (Fin 5) ∧ Solution m Set.univ q v a ∧
    (∀ t ∈ Set.univ, ∀ r ∈ Set.univ, inertia m (q t) = inertia m (q r)) ∧
    (∀ t ∈ Set.univ, Collinear ℝ (q t '' {i | i ≠ (0 : Fin 5)})) ∧
    (∃ t ∈ (Set.univ : Set ℝ), Collinear ℝ (Set.range (q t))) :=
  ⟨by simp, solution, fun t _ r _ => inertia_const t r,
    fun t _ => (collinear_range t).subset (Set.image_subset_range _ _),
    ⟨0, trivial, collinear_range 0⟩⟩

end Saari.Example
