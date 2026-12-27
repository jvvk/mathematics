import LeanProofs.Saari.Conservation

/-!
# Higher derivatives of a motion

The accelerations of a solution have two further derivatives, given by explicit pair sums. Their
values are computed at an instant when all bodies are on the real axis.
-/

open Finset Complex Filter Topology
open scoped ComplexConjugate

namespace Saari

variable {B : Type*} [Fintype B] [DecidableEq B] {m : B → ℝ} {s : Set ℝ} {q v a : ℝ → B → ℂ}

local notation "⟪" x ", " y "⟫" => inner ℝ (x : ℂ) (y : ℂ)

/-- The attraction along the gap `d`. -/
noncomputable def pull (d : ℂ) : ℂ := (‖d‖⁻¹ ^ 3) • d

/-- Its first derivative along a curve. -/
noncomputable def pull₁ (d d₁ : ℂ) : ℂ := (‖d‖⁻¹ ^ 3) • d₁ - (3 * ⟪d, d₁⟫ * ‖d‖⁻¹ ^ 5) • d

/-- Its second derivative along a curve. -/
noncomputable def pull₂ (d d₁ d₂ : ℂ) : ℂ :=
  (‖d‖⁻¹ ^ 3) • d₂ - (6 * ⟪d, d₁⟫ * ‖d‖⁻¹ ^ 5) • d₁
    - (3 * (⟪d₁, d₁⟫ + ⟪d, d₂⟫) * ‖d‖⁻¹ ^ 5 - 15 * ⟪d, d₁⟫ ^ 2 * ‖d‖⁻¹ ^ 7) • d

/-- The third derivative of the positions. -/
noncomputable def jerk (m : B → ℝ) (p u : B → ℂ) (i : B) : ℂ :=
  ∑ j, m j • pull₁ (p j - p i) (u j - u i)

/-- The fourth derivative of the positions. -/
noncomputable def snap (m : B → ℝ) (p u f : B → ℂ) (i : B) : ℂ :=
  ∑ j, m j • pull₂ (p j - p i) (u j - u i) (f j - f i)

lemma hasDerivAt_inv_norm {d : ℝ → ℂ} {d₁ : ℂ} {t : ℝ} (h : HasDerivAt d d₁ t) (h0 : d t ≠ 0) :
    HasDerivAt (fun r ↦ ‖d r‖⁻¹) (-⟪d t, d₁⟫ * ‖d t‖⁻¹ ^ 3) t := by
  have hn : ‖d t‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have h3 : HasDerivAt (fun r ↦ ‖d r‖) (2 * ⟪d t, d₁⟫ / (2 * ‖d t‖)) t := by
    have := h.norm_sq.sqrt (pow_ne_zero 2 hn)
    simpa only [Real.sqrt_sq (norm_nonneg _)] using this
  exact (h3.inv hn).congr_deriv (by field_simp)

lemma hasDerivAt_pull {d : ℝ → ℂ} {d₁ : ℂ} {t : ℝ} (h : HasDerivAt d d₁ t) (h0 : d t ≠ 0) :
    HasDerivAt (fun r ↦ pull (d r)) (pull₁ (d t) d₁) t := by
  refine (((hasDerivAt_inv_norm h h0).pow 3).smul h).congr_deriv ?_
  rw [pull₁, sub_eq_add_neg, ← neg_smul]
  congr 2
  push_cast; ring

lemma hasDerivAt_pull₁ {d d₁ : ℝ → ℂ} {d₂ : ℂ} {t : ℝ} (h : HasDerivAt d (d₁ t) t)
    (h1 : HasDerivAt d₁ d₂ t) (h0 : d t ≠ 0) :
    HasDerivAt (fun r ↦ pull₁ (d r) (d₁ r)) (pull₂ (d t) (d₁ t) d₂) t := by
  have hn := hasDerivAt_inv_norm h h0
  have hg : HasDerivAt (fun r ↦ ⟪d r, d₁ r⟫) (⟪d t, d₂⟫ + ⟪d₁ t, d₁ t⟫) t := h.inner ℝ h1
  refine (((hn.pow 3).smul h1).sub ((((hg.const_mul 3).mul (hn.pow 5))).smul h)).congr_deriv ?_
  simp only [pull₂, Pi.pow_apply, Pi.mul_apply]
  push_cast
  module

lemma Solution.gap_ne (h : Solution m s q v a) {t : ℝ} (ht : t ∈ s) {i j : B} (hij : j ≠ i) :
    q t j - q t i ≠ 0 := sub_ne_zero.2 fun e ↦ hij (h.regular t ht e)

lemma Solution.force_eq (h : Solution m s q v a) {t : ℝ} (ht : t ∈ s) (i : B) :
    a t i = ∑ j, m j • pull (q t j - q t i) := by
  rw [newton_apply (h.equation t ht) i]
  exact sum_congr rfl fun j _ ↦ by rw [pull, smul_smul]

lemma Solution.hasDerivAt_force (h : Solution m s q v a) {t : ℝ} (ht : t ∈ s) (i : B) :
    HasDerivAt (fun r ↦ a r i) (jerk m (q t) (v t) i) t := by
  have key : HasDerivAt (fun r ↦ ∑ j, m j • pull (q r j - q r i)) (jerk m (q t) (v t) i) t := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    refine HasDerivAt.const_smul (m j) ?_
    rcases eq_or_ne j i with rfl | hij
    · simpa [pull, pull₁] using hasDerivAt_const t (0 : ℂ)
    exact hasDerivAt_pull ((h.position t ht j).sub (h.position t ht i)) (h.gap_ne ht hij)
  refine key.congr_of_eventuallyEq ?_
  filter_upwards [h.domain.mem_nhds ht] with r hr using h.force_eq hr i

lemma Solution.hasDerivAt_jerk (h : Solution m s q v a) {t : ℝ} (ht : t ∈ s) (i : B) :
    HasDerivAt (fun r ↦ jerk m (q r) (v r) i) (snap m (q t) (v t) (a t) i) t := by
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  refine HasDerivAt.const_smul (m j) ?_
  rcases eq_or_ne j i with rfl | hij
  · simpa [pull₁, pull₂] using hasDerivAt_const t (0 : ℂ)
  exact hasDerivAt_pull₁ (d := fun r ↦ q r j - q r i) (d₁ := fun r ↦ v r j - v r i)
    ((h.position t ht j).sub (h.position t ht i))
    ((h.velocity t ht j).sub (h.velocity t ht i)) (h.gap_ne ht hij)

/-- The kernel `|x| ^ (-3)`. -/
noncomputable def ker (x : ℝ) : ℝ := |x|⁻¹ ^ 3

lemma pull_real (x : ℝ) : pull (x : ℂ) = ((x * ker x : ℝ) : ℂ) := by
  rw [pull, Complex.norm_real, Real.norm_eq_abs, Complex.real_smul, ker]; push_cast; ring

lemma ker_five {x : ℝ} (hx : x ≠ 0) : |x|⁻¹ ^ 5 = ker x / x ^ 2 := by
  have : |x| ≠ 0 := abs_ne_zero.2 hx
  rw [ker, ← sq_abs x]; field_simp

lemma ker_seven {x : ℝ} (hx : x ≠ 0) : |x|⁻¹ ^ 7 = ker x / x ^ 4 := by
  have : |x| ≠ 0 := abs_ne_zero.2 hx
  have e : x ^ 4 = |x| ^ 4 := by rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, ← sq_abs x]; ring
  rw [ker, e]; field_simp

lemma inner_real_left (x : ℝ) (z : ℂ) : ⟪(x : ℂ), z⟫ = x * z.re := by
  simp [Complex.inner, mul_comm]

lemma inner_self_re_im (z : ℂ) : ⟪z, z⟫ = z.re ^ 2 + z.im ^ 2 := by
  rw [real_inner_self_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

lemma pull₁_real {x : ℝ} (d₁ : ℂ) (hx : x ≠ 0 ∨ d₁ = 0) :
    (pull₁ x d₁).re = -2 * d₁.re * ker x ∧ (pull₁ x d₁).im = d₁.im * ker x := by
  rcases hx with hx | rfl
  · rw [pull₁, Complex.norm_real, Real.norm_eq_abs, ker_five hx, inner_real_left,
      show |x|⁻¹ ^ 3 = ker x from rfl]
    simp only [Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      Complex.ofReal_re, Complex.ofReal_im]
    constructor
    · field_simp; ring
    · ring
  · simp [pull₁]

lemma pull₂_real {x : ℝ} (d₁ : ℂ) (f : ℝ) (hx : x ≠ 0 ∨ (d₁ = 0 ∧ f = 0)) :
    (pull₂ x d₁ f).re = (-2 * f + (6 * d₁.re ^ 2 - 3 * d₁.im ^ 2) / x) * ker x ∧
      (pull₂ x d₁ f).im = -6 * d₁.re * d₁.im / x * ker x := by
  rcases hx with hx | ⟨rfl, rfl⟩
  · rw [pull₂, Complex.norm_real, Real.norm_eq_abs, ker_five hx, ker_seven hx, inner_real_left,
      inner_real_left, inner_self_re_im, show |x|⁻¹ ^ 3 = ker x from rfl]
    simp only [Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      Complex.ofReal_re, Complex.ofReal_im]
    constructor
    · field_simp; ring
    · field_simp; ring
  · simp [pull₂]

/-- Four derivatives of the vanishing area of two curves. -/
lemma area_derivatives {s : Set ℝ} (hs : IsOpen s) {f g : ℕ → ℝ → ℂ}
    (hf : ∀ n < 4, ∀ t ∈ s, HasDerivAt (f n) (f (n + 1) t) t)
    (hg : ∀ n < 4, ∀ t ∈ s, HasDerivAt (g n) (g (n + 1) t) t)
    (h : ∀ t ∈ s, (conj (f 0 t) * g 0 t).im = 0) {t : ℝ} (ht : t ∈ s) :
    (conj (f 1 t) * g 0 t + conj (f 0 t) * g 1 t).im = 0 ∧
    (conj (f 2 t) * g 0 t + 2 * (conj (f 1 t) * g 1 t) + conj (f 0 t) * g 2 t).im = 0 ∧
    (conj (f 3 t) * g 0 t + 3 * (conj (f 2 t) * g 1 t) + 3 * (conj (f 1 t) * g 2 t)
      + conj (f 0 t) * g 3 t).im = 0 ∧
    (conj (f 4 t) * g 0 t + 4 * (conj (f 3 t) * g 1 t) + 6 * (conj (f 2 t) * g 2 t)
      + 4 * (conj (f 1 t) * g 3 t) + conj (f 0 t) * g 4 t).im = 0 := by
  have hp : ∀ k < 4, ∀ l < 4, ∀ t ∈ s, HasDerivAt (fun r ↦ conj (f k r) * g l r)
      (conj (f (k + 1) t) * g l t + conj (f k t) * g (l + 1) t) t := fun k hk l hl t ht ↦
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hf k hk t ht)).mul
      (hg l hl t ht)
  have him : ∀ {F : ℝ → ℂ} {F' : ℂ} {t : ℝ}, t ∈ s → HasDerivAt F F' t →
      (∀ r ∈ s, (F r).im = 0) → F'.im = 0 := fun {F F' t} ht hF h0 ↦ by
    have h1 : HasDerivAt (fun r ↦ (F r).im) F'.im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hF
    refine h1.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [hs.mem_nhds ht] with r hr using h0 r hr
  have w1 : ∀ t ∈ s, (conj (f 1 t) * g 0 t + conj (f 0 t) * g 1 t).im = 0 := fun t ht ↦
    him ht (hp 0 (by norm_num) 0 (by norm_num) t ht) h
  have w2 : ∀ t ∈ s, (conj (f 2 t) * g 0 t + 2 * (conj (f 1 t) * g 1 t)
      + conj (f 0 t) * g 2 t).im = 0 := fun t ht ↦ by
    have := him ht ((hp 1 (by norm_num) 0 (by norm_num) t ht).add
      (hp 0 (by norm_num) 1 (by norm_num) t ht)) w1
    rw [← this]; congr 1; norm_num; ring
  have w3 : ∀ t ∈ s, (conj (f 3 t) * g 0 t + 3 * (conj (f 2 t) * g 1 t)
      + 3 * (conj (f 1 t) * g 2 t) + conj (f 0 t) * g 3 t).im = 0 := fun t ht ↦ by
    have := him ht (((hp 2 (by norm_num) 0 (by norm_num) t ht).add
      ((hp 1 (by norm_num) 1 (by norm_num) t ht).const_mul 2)).add
      (hp 0 (by norm_num) 2 (by norm_num) t ht)) w2
    rw [← this]; congr 1; norm_num; ring
  refine ⟨w1 t ht, w2 t ht, w3 t ht, ?_⟩
  have := him ht ((((hp 3 (by norm_num) 0 (by norm_num) t ht).add
    ((hp 2 (by norm_num) 1 (by norm_num) t ht).const_mul 3)).add
    ((hp 1 (by norm_num) 2 (by norm_num) t ht).const_mul 3)).add
    (hp 0 (by norm_num) 3 (by norm_num) t ht)) w3
  rw [← this]; congr 1; norm_num; ring

end Saari
