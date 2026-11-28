import Mathlib

/-!
# The swap identity behind Lemma `lem:swap` (abstract form)

Let `s` be a finite set with maps `σ b` (`b ∈ T`), each an involution of `s`, and integer functions `J`, `w b`
with `J (σ b ω) = J ω + w b ω` and `w b' (σ b ω) = w b' ω` for `b' ≠ b`. Then averaging over each involution in
turn gives
  `∑ e^{iθJ} = ∑ e^{iθJ} ∏_{b ∈ T} (1 + e^{iθ w_b}) / 2`,
and so `‖∑ e^{iθJ}‖ ≤ ∑ ∏_{b ∈ T} |cos (θ w_b / 2)|`. (Commutation of the involutions is not needed.)
-/

open Finset Complex

namespace Staircase.Swap

variable {Ω ι : Type*} [DecidableEq ι]

/-- The factor `(1 + e^{iθw})/2`. -/
noncomputable def g (θ : ℝ) (w : ℤ) : ℂ := (1 + Complex.exp ((θ * w : ℝ) * I)) / 2

lemma g_eq (θ : ℝ) (w : ℤ) :
    g θ w = Complex.exp ((θ * w / 2 : ℝ) * I) * (Real.cos (θ * w / 2) : ℂ) := by
  unfold g
  rw [Complex.ofReal_cos, Complex.cos]
  have h1 : Complex.exp ((θ * w / 2 : ℝ) * I) * Complex.exp (((θ * w / 2 : ℝ) : ℂ) * I) =
      Complex.exp ((θ * w : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : Complex.exp ((θ * w / 2 : ℝ) * I) * Complex.exp (-((θ * w / 2 : ℝ) : ℂ) * I) = 1 := by
    rw [← Complex.exp_add]; ring_nf; simp
  linear_combination (-(1 : ℂ) / 2) * h1 - (1 / 2 : ℂ) * h2

lemma norm_g (θ : ℝ) (w : ℤ) : ‖g θ w‖ = |Real.cos (θ * w / 2)| := by
  rw [g_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- The averaged identity. -/
theorem swap_identity (s : Finset Ω) (J : Ω → ℤ) (σ : ι → Ω → Ω) (w : ι → Ω → ℤ) (θ : ℝ) (T : Finset ι)
    (hσ : ∀ b ∈ T, ∀ ω ∈ s, σ b ω ∈ s ∧ σ b (σ b ω) = ω)
    (hJ : ∀ b ∈ T, ∀ ω ∈ s, J (σ b ω) = J ω + w b ω)
    (hw : ∀ b ∈ T, ∀ b' ∈ T, b' ≠ b → ∀ ω ∈ s, w b' (σ b ω) = w b' ω) :
    ∑ ω ∈ s, Complex.exp ((θ * J ω : ℝ) * I) =
      ∑ ω ∈ s, Complex.exp ((θ * J ω : ℝ) * I) * ∏ b ∈ T, g θ (w b ω) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert b T hb ih =>
    have ih' := ih (fun b' h => hσ b' (mem_insert_of_mem h)) (fun b' h => hJ b' (mem_insert_of_mem h))
      (fun b₁ h₁ b₂ h₂ hne => hw b₁ (mem_insert_of_mem h₁) b₂ (mem_insert_of_mem h₂) hne)
    set F : Ω → ℂ := fun ω => Complex.exp ((θ * J ω : ℝ) * I) * ∏ b' ∈ T, g θ (w b' ω) with hF
    -- summing F over s equals summing F ∘ σ b
    have hperm : ∑ ω ∈ s, F ω = ∑ ω ∈ s, F (σ b ω) := by
      refine Finset.sum_nbij' (σ b) (σ b) (fun ω h => (hσ b (mem_insert_self b T) ω h).1)
        (fun ω h => (hσ b (mem_insert_self b T) ω h).1) (fun ω h => (hσ b (mem_insert_self b T) ω h).2)
        (fun ω h => (hσ b (mem_insert_self b T) ω h).2) (fun ω h => ?_)
      rw [(hσ b (mem_insert_self b T) ω h).2]
    have hshift : ∀ ω ∈ s, F (σ b ω) =
        Complex.exp ((θ * w b ω : ℝ) * I) * F ω := by
      intro ω h
      simp only [hF]
      rw [hJ b (mem_insert_self b T) ω h]
      have hprod : ∏ b' ∈ T, g θ (w b' (σ b ω)) = ∏ b' ∈ T, g θ (w b' ω) := by
        refine prod_congr rfl fun b' hb' => ?_
        rw [hw b (mem_insert_self b T) b' (mem_insert_of_mem hb') (fun h' => hb (h' ▸ hb')) ω h]
      rw [hprod, ← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast; ring
    rw [ih']
    change ∑ ω ∈ s, F ω = _
    have h2 : ∑ ω ∈ s, F ω = ∑ ω ∈ s, F ω * g θ (w b ω) := by
      have : ∑ ω ∈ s, F ω * g θ (w b ω) = (∑ ω ∈ s, F ω + ∑ ω ∈ s, F (σ b ω)) / 2 := by
        rw [← sum_add_distrib, sum_div]
        refine sum_congr rfl fun ω h => ?_
        rw [hshift ω h]; unfold g; ring
      rw [this, ← hperm]; ring
    rw [h2]
    refine sum_congr rfl fun ω _ => ?_
    simp only [hF, prod_insert hb]
    ring

/-- The swap bound: `‖∑ e^{iθJ}‖ ≤ ∑ ∏_{b ∈ T} |cos (θ w_b / 2)|`. -/
theorem swap_bound (s : Finset Ω) (J : Ω → ℤ) (σ : ι → Ω → Ω) (w : ι → Ω → ℤ) (θ : ℝ) (T : Finset ι)
    (hσ : ∀ b ∈ T, ∀ ω ∈ s, σ b ω ∈ s ∧ σ b (σ b ω) = ω)
    (hJ : ∀ b ∈ T, ∀ ω ∈ s, J (σ b ω) = J ω + w b ω)
    (hw : ∀ b ∈ T, ∀ b' ∈ T, b' ≠ b → ∀ ω ∈ s, w b' (σ b ω) = w b' ω) :
    ‖∑ ω ∈ s, Complex.exp ((θ * J ω : ℝ) * I)‖ ≤
      ∑ ω ∈ s, ∏ b ∈ T, |Real.cos (θ * w b ω / 2)| := by
  rw [swap_identity s J σ w θ T hσ hJ hw]
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun ω _ => ?_))
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_prod]
  exact prod_congr rfl fun b _ => norm_g θ (w b ω)

end Staircase.Swap
