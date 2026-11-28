/-
Staircase unimodality, T8 (Fable route 14), Lemma B: the three-lines transfer of a characteristic-function bound
from the imaginary axis (untilted law) to the line Re z = s (tilted law), with a Gaussian multiplier.
Abstract form: no combinatorics; f is any entire function bounded on the strip 0 ≤ Re z ≤ 2s.
-/
import Mathlib.Analysis.Complex.Hadamard

open Complex Complex.HadamardThreeLines

namespace Staircase

/-- Modulus of the Gaussian multiplier `exp (a (z - iθ₀)^2)`. -/
lemma norm_gauss (a θ₀ : ℝ) (z : ℂ) :
    ‖Complex.exp (a * (z - θ₀ * I) ^ 2)‖ = Real.exp (a * (z.re ^ 2 - (z.im - θ₀) ^ 2)) := by
  rw [Complex.norm_exp]
  congr 1
  have : (a * (z - θ₀ * I) ^ 2 : ℂ).re = a * ((z - θ₀ * I) ^ 2).re := by
    simp [Complex.mul_re]
  rw [this]
  simp [sq, Complex.mul_re, Complex.sub_re, Complex.sub_im]

/-- **Lemma B (abstract three-lines transfer).** If `f` is entire and bounded on `0 ≤ Re z ≤ 2s`, and on the line
`Re z = 0` the damped modulus `‖f(iy)‖ exp(-a (y-θ₀)^2)` is at most `A₀`, while `‖f‖ ≤ A₁` on `Re z = 2s`, then
`‖f(s + iθ₀)‖ ≤ √A₀ · √(A₁ e^{4as²}) · e^{-as²}`. -/
theorem three_lines_transfer (f : ℂ → ℂ) (hf : Differentiable ℂ f) {s θ₀ a A₀ A₁ : ℝ}
    (hs : 0 < s) (ha : 0 ≤ a)
    (hB : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 (2 * s)))
    (h0 : ∀ y : ℝ, ‖f (y * I)‖ * Real.exp (-a * (y - θ₀) ^ 2) ≤ A₀)
    (h1 : ∀ y : ℝ, ‖f (2 * s + y * I)‖ ≤ A₁) :
    ‖f (s + θ₀ * I)‖ ≤ Real.sqrt A₀ * Real.sqrt (A₁ * Real.exp (4 * a * s ^ 2)) * Real.exp (-a * s ^ 2) := by
  set G : ℂ → ℂ := fun z => Complex.exp (a * (z - θ₀ * I) ^ 2)
  set F : ℂ → ℂ := fun z => f z * G z
  have hG : Differentiable ℂ G := by
    intro z; fun_prop
  have hF : Differentiable ℂ F := hf.mul hG
  have hA₀ : 0 ≤ A₀ := le_trans (by positivity) (h0 0)
  have hA₁ : 0 ≤ A₁ := le_trans (norm_nonneg _) (h1 0)
  -- bound on the strip for G
  have hGs : ∀ z ∈ verticalClosedStrip 0 (2 * s), ‖G z‖ ≤ Real.exp (a * (2 * s) ^ 2) := by
    intro z hz
    simp only [verticalClosedStrip, Set.mem_preimage, Set.mem_Icc] at hz
    rw [norm_gauss]
    apply Real.exp_le_exp.mpr
    have h1' : z.re ^ 2 ≤ (2 * s) ^ 2 := by nlinarith [hz.1, hz.2]
    nlinarith [sq_nonneg (z.im - θ₀)]
  have hFB : BddAbove ((norm ∘ F) '' verticalClosedStrip 0 (2 * s)) := by
    obtain ⟨M, hM⟩ := hB
    refine ⟨max M 0 * Real.exp (a * (2 * s) ^ 2), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hfz : ‖f z‖ ≤ max M 0 := le_trans (hM ⟨z, hz, rfl⟩) (le_max_left _ _)
    simp only [Function.comp, F, norm_mul]
    exact mul_le_mul hfz (hGs z hz) (norm_nonneg _) (le_max_right _ _)
  have hleft : ∀ z ∈ re ⁻¹' {(0 : ℝ)}, ‖F z‖ ≤ A₀ := by
    intro z hz
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
    have hz' : z = (z.im : ℂ) * I := by
      apply Complex.ext <;> simp [hz]
    simp only [F, G, norm_mul]
    rw [norm_gauss, hz]
    have := h0 z.im
    rw [← hz'] at this
    convert this using 2
    ring_nf
  have hright : ∀ z ∈ re ⁻¹' {2 * s}, ‖F z‖ ≤ A₁ * Real.exp (4 * a * s ^ 2) := by
    intro z hz
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
    have hz' : z = 2 * s + (z.im : ℂ) * I := by
      apply Complex.ext <;> simp [hz]
    simp only [F, G, norm_mul]
    rw [norm_gauss, hz]
    have hf1 := h1 z.im
    rw [← hz'] at hf1
    apply mul_le_mul hf1 _ (by positivity) hA₁
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (z.im - θ₀), ha]
  have hmem : (s + θ₀ * I : ℂ) ∈ verticalClosedStrip 0 (2 * s) := by
    simp only [verticalClosedStrip, Set.mem_preimage, Set.mem_Icc]
    simp; constructor <;> linarith
  have key := norm_le_interp_of_mem_verticalClosedStrip' (f := F) (a := A₀)
    (b := A₁ * Real.exp (4 * a * s ^ 2)) (by linarith : (0 : ℝ) < 2 * s) hmem
    hF.diffContOnCl hFB hleft hright
  have hre : (s + θ₀ * I : ℂ).re = s := by simp
  rw [hre] at key
  have hhalf : (s - 0) / (2 * s - 0) = (1 / 2 : ℝ) := by field_simp; ring
  rw [hhalf] at key
  norm_num at key
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at key
  -- ‖F z‖ = ‖f z‖ e^{a s²}
  have hGz : ‖G (s + θ₀ * I)‖ = Real.exp (a * s ^ 2) := by
    rw [norm_gauss]; simp
  have hFz : ‖F (s + θ₀ * I)‖ = ‖f (s + θ₀ * I)‖ * Real.exp (a * s ^ 2) := by
    simp only [F, norm_mul, hGz]
  rw [hFz] at key
  have hpos : 0 < Real.exp (a * s ^ 2) := Real.exp_pos _
  calc ‖f (s + θ₀ * I)‖ = ‖f (s + θ₀ * I)‖ * Real.exp (a * s ^ 2) * Real.exp (-a * s ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.sqrt A₀ * Real.sqrt (A₁ * Real.exp (4 * a * s ^ 2)) * Real.exp (-a * s ^ 2) := by
        exact mul_le_mul_of_nonneg_right key (Real.exp_pos _).le

end Staircase

namespace Staircase

open Finset

/-- An exponential polynomial with nonnegative coefficients, `f(z) = ∑_{j ≤ N} b_j e^{jz}` (for the staircase:
`b_j` = number of Dyck paths of semilength `n` and area `j`, so `f(z) = B_n(e^z)`). -/
noncomputable def expPoly (N : ℕ) (b : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑ j ∈ range (N + 1), (b j : ℂ) * Complex.exp (z * j)

lemma expPoly_differentiable (N : ℕ) (b : ℕ → ℝ) : Differentiable ℂ (expPoly N b) := by
  unfold expPoly; fun_prop

/-- `‖f(x + iy)‖ ≤ f(x)` for nonnegative coefficients. -/
lemma norm_expPoly_le (N : ℕ) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (z : ℂ) :
    ‖expPoly N b z‖ ≤ ∑ j ∈ range (N + 1), b j * Real.exp (z.re * j) := by
  unfold expPoly
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine sum_congr rfl fun j _ => ?_
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (hb j)]
  congr 2
  simp [Complex.mul_re]

lemma realExpPoly_mono (N : ℕ) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) {x y : ℝ} (hxy : x ≤ y) :
    ∑ j ∈ range (N + 1), b j * Real.exp (x * j) ≤ ∑ j ∈ range (N + 1), b j * Real.exp (y * j) := by
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hb j)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg j))

lemma expPoly_bddAbove_strip (N : ℕ) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) {σ : ℝ} :
    BddAbove ((norm ∘ expPoly N b) '' Complex.HadamardThreeLines.verticalClosedStrip 0 σ) := by
  refine ⟨∑ j ∈ range (N + 1), b j * Real.exp (σ * j), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  simp only [Complex.HadamardThreeLines.verticalClosedStrip, Set.mem_preimage, Set.mem_Icc] at hz
  exact (norm_expPoly_le N b hb z).trans (realExpPoly_mono N b hb hz.2)

/-- **Lemma B (route 14), concrete form.** Let `f = expPoly N b` with `b ≥ 0`, write `f₀ = f(0)` and `F₂ = f(2s)`.
Assume the untilted characteristic-function bound only where it is used: for `y ∈ [θ₀/2, 3θ₀/2]`,
`‖f(iy)‖ ≤ C₁ f₀ e^{-K}` with `K = c₁ n (θ₀/2)^{2/3}` (this is Theorem 1, since such `y` are at distance `≥ θ₀/2`
from `2πℤ` when `θ₀ ≤ π`). Then for `θ₀ ≥ 4s > 0`:
`‖f(s + iθ₀)‖ ≤ √(C₁ f₀ F₂) e^{-K/4}`. Here `K` is any nonnegative real. -/
theorem lemmaB (N : ℕ) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) {s θ₀ C₁ K : ℝ}
    (hs : 0 < s) (hθ : 4 * s ≤ θ₀) (hC : 1 ≤ C₁) (hK : 0 ≤ K)
    (hI1 : ∀ y : ℝ, θ₀ / 2 ≤ y → y ≤ 3 * θ₀ / 2 →
      ‖expPoly N b (y * I)‖ ≤ C₁ * (∑ j ∈ range (N + 1), b j) * Real.exp (-K)) :
    ‖expPoly N b (s + θ₀ * I)‖ ≤
      Real.sqrt (C₁ * (∑ j ∈ range (N + 1), b j) *
        (∑ j ∈ range (N + 1), b j * Real.exp (2 * s * j))) * Real.exp (-K / 4) := by
  set f₀ := ∑ j ∈ range (N + 1), b j
  set F₂ := ∑ j ∈ range (N + 1), b j * Real.exp (2 * s * j)
  have hθpos : 0 < θ₀ := by linarith
  have hf₀ : 0 ≤ f₀ := sum_nonneg fun j _ => hb j
  have hF₂ : 0 ≤ F₂ := sum_nonneg fun j _ => mul_nonneg (hb j) (Real.exp_pos _).le
  set a := 4 * K / θ₀ ^ 2 with ha_def
  have ha : 0 ≤ a := by positivity
  have haθ : a * (θ₀ / 2) ^ 2 = K := by rw [ha_def]; field_simp; ring
  -- left boundary
  have h0 : ∀ y : ℝ, ‖expPoly N b (y * I)‖ * Real.exp (-a * (y - θ₀) ^ 2) ≤ C₁ * f₀ * Real.exp (-K) := by
    intro y
    have hnorm : ‖expPoly N b (y * I)‖ ≤ f₀ := by
      refine (norm_expPoly_le N b hb _).trans (le_of_eq ?_)
      simp [f₀]
    by_cases hy : |y - θ₀| ≤ θ₀ / 2
    · have hy1 : θ₀ / 2 ≤ y := by linarith [(abs_le.mp hy).1]
      have hy2 : y ≤ 3 * θ₀ / 2 := by linarith [(abs_le.mp hy).2]
      have he : Real.exp (-a * (y - θ₀) ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (y - θ₀)]
      calc ‖expPoly N b (y * I)‖ * Real.exp (-a * (y - θ₀) ^ 2) ≤ ‖expPoly N b (y * I)‖ * 1 :=
            mul_le_mul_of_nonneg_left he (norm_nonneg _)
        _ ≤ C₁ * f₀ * Real.exp (-K) := by rw [mul_one]; exact hI1 y hy1 hy2
    · push Not at hy
      have hsq : (θ₀ / 2) ^ 2 ≤ (y - θ₀) ^ 2 := by
        have := sq_le_sq' (by linarith [abs_nonneg (y - θ₀)] : -(|y - θ₀|) ≤ θ₀ / 2) hy.le
        nlinarith [sq_abs (y - θ₀), abs_nonneg (y - θ₀)]
      have he : Real.exp (-a * (y - θ₀) ^ 2) ≤ Real.exp (-K) := by
        apply Real.exp_le_exp.mpr; rw [← haθ]; nlinarith
      calc ‖expPoly N b (y * I)‖ * Real.exp (-a * (y - θ₀) ^ 2) ≤ f₀ * Real.exp (-K) :=
            mul_le_mul hnorm he (Real.exp_pos _).le hf₀
        _ ≤ C₁ * f₀ * Real.exp (-K) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le; nlinarith
  -- right boundary
  have h1 : ∀ y : ℝ, ‖expPoly N b (2 * s + y * I)‖ ≤ F₂ := by
    intro y
    refine (norm_expPoly_le N b hb _).trans (le_of_eq ?_)
    simp [F₂]
  have key := three_lines_transfer (expPoly N b) (expPoly_differentiable N b) hs ha
    (expPoly_bddAbove_strip N b hb) h0 h1
  -- exponent bookkeeping: √(e^{-K}) √(e^{4as²}) e^{-as²} = e^{-K/2 + as²} ≤ e^{-K/4}
  have has : a * s ^ 2 ≤ K / 4 := by
    rw [ha_def]
    have : s ^ 2 ≤ θ₀ ^ 2 / 16 := by nlinarith
    calc 4 * K / θ₀ ^ 2 * s ^ 2 ≤ 4 * K / θ₀ ^ 2 * (θ₀ ^ 2 / 16) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = K / 4 := by field_simp; ring
  have hsplit : Real.sqrt (C₁ * f₀ * Real.exp (-K)) * Real.sqrt (F₂ * Real.exp (4 * a * s ^ 2)) *
      Real.exp (-a * s ^ 2) = Real.sqrt (C₁ * f₀ * F₂) * Real.exp (-K / 2 + a * s ^ 2) := by
    have e1 : Real.sqrt (Real.exp (-K)) = Real.exp (-K / 2) := by
      rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]; ring_nf
    have e2 : Real.sqrt (Real.exp (4 * a * s ^ 2)) = Real.exp (2 * a * s ^ 2) := by
      rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]; ring_nf
    have hc : 0 ≤ C₁ * f₀ := mul_nonneg (by linarith) hf₀
    rw [Real.sqrt_mul hc, Real.sqrt_mul hF₂, e1, e2, Real.sqrt_mul hc]
    have : Real.exp (-K / 2) * Real.exp (2 * a * s ^ 2) * Real.exp (-a * s ^ 2) =
        Real.exp (-K / 2 + a * s ^ 2) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    calc Real.sqrt (C₁ * f₀) * Real.exp (-K / 2) * (Real.sqrt F₂ * Real.exp (2 * a * s ^ 2)) *
          Real.exp (-a * s ^ 2)
        = Real.sqrt (C₁ * f₀) * Real.sqrt F₂ *
            (Real.exp (-K / 2) * Real.exp (2 * a * s ^ 2) * Real.exp (-a * s ^ 2)) := by ring
      _ = _ := by rw [this]
  rw [hsplit] at key
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  exact Real.exp_le_exp.mpr (by linarith)

end Staircase
