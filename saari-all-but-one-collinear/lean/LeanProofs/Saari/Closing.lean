import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The closing contradiction in imaginary time

In imaginary time the positions become two real lists `Z = α (u + p E)` and `W = β (u + q E)` with
`u ⟂ E` unit vectors. The conserved determinant is `-C`. If `C > 0`, the slopes of `p` and `q` have
opposite signs and a product bounded away from zero, so `p - q` is unbounded.
-/

open Set

namespace Saari

/-- Two bounded real functions cannot have `p' q' ≤ -c < 0` on the whole line. -/
theorem not_bounded_of_mul_deriv_neg {p q p' q' : ℝ → ℝ} {c b : ℝ} (hc : 0 < c)
    (hp : ∀ s, HasDerivAt p (p' s) s) (hq : ∀ s, HasDerivAt q (q' s) s)
    (h : ∀ s, p' s * q' s ≤ -c) (hb : ∀ s, |p s - q s| ≤ b) : False := by
  have hd (s) : HasDerivAt (fun s ↦ p s - q s) (p' s - q' s) s := (hp s).sub (hq s)
  have hsq (s) : (2 * √c) ^ 2 ≤ (p' s - q' s) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc.le]; nlinarith [h s, sq_nonneg (p' s + q' s)]
  have hs : 0 < √c := Real.sqrt_pos.2 hc
  have hne (s) : p' s - q' s ≠ 0 := by
    intro h0; have := hsq s; rw [h0] at this; nlinarith [sq_nonneg √c, mul_pos hs hs]
  have key (f f' : ℝ → ℝ) (hf : ∀ s, HasDerivAt f (f' s) s) (hl : ∀ s, 2 * √c ≤ f' s)
      (hbf : ∀ s, |f s| ≤ b) : False := by
    have hb0 : 0 ≤ b := (abs_nonneg _).trans (hbf 0)
    have hx : 0 ≤ (b + 1) / √c := by positivity
    have := mul_sub_le_image_sub_of_le_deriv (f := f) (fun s ↦ (hf s).differentiableAt)
      (fun s ↦ by rw [(hf s).deriv]; exact hl s) hx
    have e : 2 * √c * ((b + 1) / √c - 0) = 2 * (b + 1) := by field_simp; ring
    rw [e] at this
    have h1 := abs_le.1 (hbf ((b + 1) / √c)); have h2 := abs_le.1 (hbf 0)
    linarith [h1.2, h2.1]
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (s := univ) (m := 0) convex_univ
    (fun s _ ↦ (hd s).hasDerivWithinAt) (fun s _ ↦ hne s) with hn | hn
  · refine key (fun s ↦ -(p s - q s)) (fun s ↦ -(p' s - q' s)) (fun s ↦ (hd s).neg) (fun s ↦ ?_)
      (fun s ↦ by rw [abs_neg]; exact hb s)
    have := hn s (mem_univ s)
    exact abs_le_of_sq_le_sq' (by rw [neg_sq]; exact hsq s) (by linarith) |>.2
  · refine key _ _ hd (fun s ↦ ?_) hb
    have := hn s (mem_univ s)
    exact abs_le_of_sq_le_sq' (hsq s) (by linarith) |>.2

open scoped RealInnerProductSpace in
/-- The determinant identity (3): with `Z = α (u + p E)`, `W = β (u + q E)`, `|u| = |E| = 1` and
`u`, `u'` perpendicular to `E`, `u' ⟂ u`. -/
theorem determinant_identity {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u du E Z W dZ dW : V} {α β a b p q p' q' : ℝ}
    (hu : ⟪u, u⟫ = 1) (hE : ⟪E, E⟫ = 1) (huE : ⟪u, E⟫ = 0) (hduE : ⟪du, E⟫ = 0) (hud : ⟪u, du⟫ = 0)
    (hZ : Z = α • (u + p • E)) (hW : W = β • (u + q • E))
    (hdZ : dZ = a • (u + p • E) + α • (du + p' • E))
    (hdW : dW = b • (u + q • E) + β • (du + q' • E)) :
    ⟪Z, W⟫ * ⟪dZ, dW⟫ - ⟪dZ, W⟫ * ⟪Z, dW⟫ =
      (α * β) ^ 2 * ((1 + p * q) * ⟪du, du⟫ + p' * q') := by
  have h1 : ⟪E, u⟫ = 0 := by rw [real_inner_comm, huE]
  have h2 : ⟪E, du⟫ = 0 := by rw [real_inner_comm, hduE]
  have h3 : ⟪du, u⟫ = 0 := by rw [real_inner_comm, hud]
  subst hZ hW hdZ hdW
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hu, hE, huE, hduE,
    hud, h1, h2, h3, RCLike.conj_to_real]
  ring

end Saari
