import Mathlib

/-!
# Rectangles: the vertex formula, the alternating sum of squared radii, a Jacobian

Section 2 of "Inscribed rectangles at the quadratic variation threshold and on distorted spirals".

* `vertices`: with `A = 1/(1+ik)`, `B = ik/(1+ik)`, the points `x, z = Ay+Bx, y, w = By+Ax` have
  `z + w = x + y` and `z - w = ((1-ik)/(1+ik)) (y - x)` (Lemma 2.1);
* `ratio_eq_exp`: for `k = tan(θ/2)`, `|θ| < π`, that ratio is `exp(-iθ)`, so the diagonals have equal
  length and meet at angle `θ`;
* `alt_sq`: equal diagonals with a common midpoint give `|w₁|²-|w₂|²+|w₃|²-|w₄|² = 0` (Lemma 2.2);
* `jac_det`: the Jacobian in the proof of Lemma 2.3 is `16 sin θ`, nonzero for `0 < θ < π`.
-/

namespace InscribedRect

open Complex

/-- `A = 1/(1+ik)`. -/
noncomputable def cA (k : ℝ) : ℂ := 1 / (1 + I * k)

/-- `B = ik/(1+ik)`. -/
noncomputable def cB (k : ℝ) : ℂ := I * k / (1 + I * k)

lemma one_add_Ik_ne_zero (k : ℝ) : (1 + I * (k : ℂ)) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

lemma cA_add_cB (k : ℝ) : cA k + cB k = 1 := by
  unfold cA cB
  rw [← add_div, div_self (one_add_Ik_ne_zero k)]

lemma cA_sub_cB (k : ℝ) : cA k - cB k = (1 - I * k) / (1 + I * k) := by
  unfold cA cB
  rw [← sub_div]

/-- Lemma 2.1: the vertex formula. -/
theorem vertices (k : ℝ) (x y : ℂ) :
    (cA k * y + cB k * x) + (cB k * y + cA k * x) = x + y ∧
    (cA k * y + cB k * x) - (cB k * y + cA k * x) = ((1 - I * k) / (1 + I * k)) * (y - x) := by
  constructor
  · linear_combination (x + y) * cA_add_cB k
  · linear_combination (y - x) * cA_sub_cB k

/-- The diagonal ratio is `exp(-iθ)` when `k = tan(θ/2)` and `|θ| < π`. -/
theorem ratio_eq_exp (θ : ℝ) (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    (1 - I * (Real.tan (θ / 2) : ℂ)) / (1 + I * (Real.tan (θ / 2) : ℂ)) = exp (-(θ : ℂ) * I) := by
  have hc : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hc0 : (Real.cos (θ / 2) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hp : exp (((θ / 2 : ℝ) : ℂ) * I) = (Real.cos (θ / 2) : ℂ) + (Real.sin (θ / 2) : ℂ) * I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hm : exp (((-(θ / 2) : ℝ) : ℂ) * I) =
      (Real.cos (θ / 2) : ℂ) - (Real.sin (θ / 2) : ℂ) * I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hsplit : exp (-(θ : ℂ) * I) =
      exp (((-(θ / 2) : ℝ) : ℂ) * I) / exp (((θ / 2 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_sub]; congr 1; push_cast; ring
  have hden : (Real.cos (θ / 2) : ℂ) + (Real.sin (θ / 2) : ℂ) * I ≠ 0 := by
    rw [← hp]; exact Complex.exp_ne_zero _
  rw [hsplit, hp, hm, div_eq_div_iff (one_add_Ik_ne_zero _) hden, Real.tan_eq_sin_div_cos,
    Complex.ofReal_div]
  field_simp

/-- Lemma 2.2: the alternating sum of squared radii of a rectangle vanishes. -/
theorem alt_sq (w₁ w₂ w₃ w₄ : ℂ) (hs : w₁ + w₃ = w₂ + w₄) (hd : ‖w₁ - w₃‖ = ‖w₂ - w₄‖) :
    ‖w₁‖ ^ 2 - ‖w₂‖ ^ 2 + ‖w₃‖ ^ 2 - ‖w₄‖ ^ 2 = 0 := by
  have h1 := parallelogram_law_with_norm ℝ w₁ w₃
  have h2 := parallelogram_law_with_norm ℝ w₂ w₄
  rw [hs, hd] at h1
  simp only [sq]
  linarith

/-- The Jacobian of `(Re m, Im m, h) ↦ (|w₁|², |w₂|², |w₃|²)` at `(0, 0, 1)` (proof of Lemma 2.3). -/
theorem jac_det (θ : ℝ) :
    Matrix.det !![2 * (1 : ℝ), 0, 2; 2 * Real.cos θ, 2 * Real.sin θ, 2; -2, 0, 2] =
      16 * Real.sin θ := by
  rw [Matrix.det_fin_three]
  simp
  ring

theorem jac_det_ne_zero (θ : ℝ) (h : θ ∈ Set.Ioo 0 Real.pi) :
    Matrix.det !![2 * (1 : ℝ), 0, 2; 2 * Real.cos θ, 2 * Real.sin θ, 2; -2, 0, 2] ≠ 0 := by
  rw [jac_det]
  have := Real.sin_pos_of_pos_of_lt_pi h.1 h.2
  positivity

/-- The rows of that Jacobian: the partial derivatives of `|m + h u|²` at `m = 0, h = 1`. -/
theorem sqradius_partials (ux uy mx my h : ℝ) :
    HasDerivAt (fun s => (s + h * ux) ^ 2 + (my + h * uy) ^ 2) (2 * (mx + h * ux)) mx ∧
    HasDerivAt (fun s => (mx + h * ux) ^ 2 + (s + h * uy) ^ 2) (2 * (my + h * uy)) my ∧
    HasDerivAt (fun s => (mx + s * ux) ^ 2 + (my + s * uy) ^ 2)
      (2 * ((mx + h * ux) * ux + (my + h * uy) * uy)) h := by
  refine ⟨?_, ?_, ?_⟩
  · have := ((hasDerivAt_id mx).add_const (h * ux)).pow 2
    simpa using this.add_const ((my + h * uy) ^ 2)
  · have := ((hasDerivAt_id my).add_const (h * uy)).pow 2
    simpa using (this.const_add ((mx + h * ux) ^ 2))
  · have h1 := (((hasDerivAt_id h).mul_const ux).const_add mx).pow 2
    have h2 := (((hasDerivAt_id h).mul_const uy).const_add my).pow 2
    convert h1.add h2 using 1
    · ext s
      simp only [Pi.add_apply, Pi.pow_apply, id]
    · simp only [id]
      push_cast
      ring

end InscribedRect
