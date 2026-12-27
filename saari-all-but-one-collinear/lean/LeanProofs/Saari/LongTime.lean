import LeanProofs.Saari.Closing
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# No long motion in imaginary time

The abstract form of the last step of the proof. Two curves `Z`, `W` in an inner product space have
positively proportional projections off a fixed unit vector `E`, a constant positive product, and a
constant negative determinant `-C`. If the normalised heights over `E` are bounded, then the
time interval cannot be long.
-/

open Set
open scoped RealInnerProductSpace

namespace Saari

/-- Interval version of `not_bounded_of_mul_deriv_neg`. -/
theorem length_le_of_mul_deriv_neg {p q p' q' : ℝ → ℝ} {c b T : ℝ} (hc : 0 < c) (h0 : 0 < T)
    (hp : ∀ s ∈ Ioo (-T) T, HasDerivAt p (p' s) s) (hq : ∀ s ∈ Ioo (-T) T, HasDerivAt q (q' s) s)
    (h : ∀ s ∈ Ioo (-T) T, p' s * q' s ≤ -c) (hb : ∀ s ∈ Ioo (-T) T, |p s - q s| ≤ b) :
    √c * T ≤ b + √c := by
  by_contra hT
  push Not at hT
  have hs : 0 < √c := Real.sqrt_pos.2 hc
  have hd (s) (hs : s ∈ Ioo (-T) T) : HasDerivAt (fun s ↦ p s - q s) (p' s - q' s) s :=
    (hp s hs).sub (hq s hs)
  have hsq (s) (hs : s ∈ Ioo (-T) T) : (2 * √c) ^ 2 ≤ (p' s - q' s) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc.le]; nlinarith [h s hs, sq_nonneg (p' s + q' s)]
  have hne (s) (hs' : s ∈ Ioo (-T) T) : p' s - q' s ≠ 0 := by
    intro h0; have := hsq s hs'; rw [h0] at this; nlinarith [sq_nonneg √c, mul_pos hs hs]
  have key (f f' : ℝ → ℝ) (hf : ∀ s ∈ Ioo (-T) T, HasDerivAt f (f' s) s)
      (hl : ∀ s ∈ Ioo (-T) T, 2 * √c ≤ f' s) (hbf : ∀ s ∈ Ioo (-T) T, |f s| ≤ b) : False := by
    have hT1 : 1 < T := by
      by_contra h1
      have := (abs_nonneg _).trans (hbf 0 ⟨by linarith, h0⟩)
      nlinarith
    set r := T - 1 / 2 with hr
    have hm : ∀ x ∈ Icc (-r) r, x ∈ Ioo (-T) T := fun x hx ↦
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have := (convex_Icc (-r) r).mul_sub_le_image_sub_of_le_deriv (f := f) (C := 2 * √c)
      (fun x hx ↦ (hf x (hm x hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hf x (hm x (interior_subset hx))).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hf x (hm x (interior_subset hx))).deriv]; exact hl x (hm x (interior_subset hx)))
      (-r) ⟨le_rfl, by linarith⟩ r ⟨by linarith, le_rfl⟩ (by linarith)
    have h1 := abs_le.1 (hbf r (hm r ⟨by linarith, le_rfl⟩))
    have h2 := abs_le.1 (hbf (-r) (hm (-r) ⟨le_rfl, by linarith⟩))
    nlinarith [h1.2, h2.1]
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (s := Ioo (-T) T) (m := 0)
    (convex_Ioo _ _) (fun s hs ↦ (hd s hs).hasDerivWithinAt) (fun s hs ↦ hne s hs) with hn | hn
  · refine key (fun s ↦ -(p s - q s)) (fun s ↦ -(p' s - q' s)) (fun s hs ↦ (hd s hs).neg)
      (fun s hs ↦ ?_) (fun s hs ↦ by rw [abs_neg]; exact hb s hs)
    have := hn s hs
    exact abs_le_of_sq_le_sq' (by rw [neg_sq]; exact hsq s hs) (by linarith) |>.2
  · refine key _ _ hd (fun s hs ↦ ?_) hb
    have := hn s hs
    exact abs_le_of_sq_le_sq' (hsq s hs) (by linarith) |>.2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The part of `x` perpendicular to the unit vector `E`. -/
noncomputable def perp (E x : V) : V := x - ⟪x, E⟫ • E

lemma inner_perp_self {E : V} (hE : ⟪E, E⟫ = 1) (x : V) : ⟪perp E x, E⟫ = 0 := by
  rw [perp, inner_sub_left, inner_smul_left, hE]; simp

/-- Normal form of a curve off the axis `E`: `X = n (u + p E)` with `n = ‖perp E X‖`. -/
lemma normal_form {X : ℝ → V} {dX E : V} {s : ℝ} (hE : ⟪E, E⟫ = 1) (h : HasDerivAt X dX s)
    (h0 : perp E (X s) ≠ 0) :
    ∃ (a p' : ℝ) (du : V),
      HasDerivAt (fun r ↦ ‖perp E (X r)‖⁻¹ • perp E (X r)) du s ∧
      HasDerivAt (fun r ↦ ⟪X r, E⟫ / ‖perp E (X r)‖) p' s ∧
      ⟪du, E⟫ = 0 ∧ ⟪‖perp E (X s)‖⁻¹ • perp E (X s), du⟫ = 0 ∧
      X s = ‖perp E (X s)‖ • (‖perp E (X s)‖⁻¹ • perp E (X s)
        + (⟪X s, E⟫ / ‖perp E (X s)‖) • E) ∧
      dX = a • (‖perp E (X s)‖⁻¹ • perp E (X s) + (⟪X s, E⟫ / ‖perp E (X s)‖) • E)
        + ‖perp E (X s)‖ • (du + p' • E) := by
  have h1 : HasDerivAt (fun r ↦ ⟪X r, E⟫) ⟪dX, E⟫ s := by
    simpa using h.inner ℝ (hasDerivAt_const s E)
  have h2 : HasDerivAt (fun r ↦ perp E (X r)) (perp E dX) s := h.sub (h1.smul_const E)
  set Y := perp E (X s) with hY
  have hn : ‖Y‖ ≠ 0 := norm_ne_zero_iff.2 h0
  set a := ⟪Y, perp E dX⟫ / ‖Y‖ with ha
  have h3 : HasDerivAt (fun r ↦ ‖perp E (X r)‖) a s := by
    have := h2.norm_sq.sqrt (pow_ne_zero 2 hn)
    simp only [Real.sqrt_sq (norm_nonneg _), ← hY] at this
    exact this.congr_deriv (by rw [ha]; field_simp)
  have h4 : HasDerivAt (fun r ↦ ‖perp E (X r)‖⁻¹ • perp E (X r))
      (‖Y‖⁻¹ • perp E dX + (-a / ‖Y‖ ^ 2) • Y) s := (h3.inv hn).smul h2
  have h5 : HasDerivAt (fun r ↦ ⟪X r, E⟫ / ‖perp E (X r)‖)
      ((⟪dX, E⟫ * ‖Y‖ - ⟪X s, E⟫ * a) / ‖Y‖ ^ 2) s := h1.div h3 hn
  have hYE : ⟪Y, E⟫ = 0 := inner_perp_self hE _
  have hdE : ⟪perp E dX, E⟫ = 0 := inner_perp_self hE _
  refine ⟨a, _, _, h4, h5, ?_, ?_, ?_, ?_⟩
  · simp only [← hY, inner_add_left, inner_smul_left, hYE, hdE]; simp
  · simp only [← hY, inner_add_right, inner_smul_right, inner_smul_left, real_inner_self_eq_norm_sq,
      RCLike.conj_to_real]
    have : ⟪Y, perp E dX⟫ = a * ‖Y‖ := by rw [ha]; field_simp
    rw [this]; field_simp; ring
  · rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hn, one_smul, mul_div_cancel₀ _ hn, hY, perp]
    abel
  · have e : dX = perp E dX + ⟪dX, E⟫ • E := by rw [perp]; abel
    conv_lhs => rw [e]
    simp only [smul_add, smul_smul]
    have e1 : ‖Y‖ * ‖Y‖⁻¹ = 1 := mul_inv_cancel₀ hn
    have e2 : ‖Y‖ * (-a / ‖Y‖ ^ 2) = -(a * ‖Y‖⁻¹) := by field_simp
    have e3 : ‖Y‖ * ((⟪dX, E⟫ * ‖Y‖ - ⟪X s, E⟫ * a) / ‖Y‖ ^ 2)
        = ⟪dX, E⟫ - a * (⟪X s, E⟫ / ‖Y‖) := by field_simp
    rw [e1, e2, e3, one_smul, sub_smul, neg_smul]; abel

lemma inner_normal {u E : V} (huu : ⟪u, u⟫ = 1) (huE : ⟪u, E⟫ = 0) (hE : ⟪E, E⟫ = 1)
    (α β p q : ℝ) : ⟪α • (u + p • E), β • (u + q • E)⟫ = α * β * (1 + p * q) := by
  have hEu : ⟪E, u⟫ = 0 := by rw [real_inner_comm, huE]
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, huu, huE, hEu, hE,
    RCLike.conj_to_real]
  ring

theorem no_long_motion {Z W dZ dW : ℝ → V} {E : V} {J C L b T : ℝ} (hE : ⟪E, E⟫ = 1) (hT : 0 < T)
    (hZ : ∀ s ∈ Ioo (-T) T, HasDerivAt Z (dZ s) s) (hW : ∀ s ∈ Ioo (-T) T, HasDerivAt W (dW s) s)
    (h0 : ∀ s ∈ Ioo (-T) T, perp E (Z s) ≠ 0)
    (hprop : ∀ s ∈ Ioo (-T) T, ∃ k : ℝ, 0 < k ∧ perp E (W s) = k • perp E (Z s))
    (hJ : 0 < J) (hZW : ∀ s ∈ Ioo (-T) T, ⟪Z s, W s⟫ = J) (hC : 0 < C)
    (hD : ∀ s ∈ Ioo (-T) T, ⟪Z s, W s⟫ * ⟪dZ s, dW s⟫ - ⟪dZ s, W s⟫ * ⟪Z s, dW s⟫ = -C)
    (hL : ∀ s ∈ Ioo (-T) T, ⟪perp E (Z s), perp E (W s)⟫ ≤ L)
    (hbZ : ∀ s ∈ Ioo (-T) T, |⟪Z s, E⟫| ≤ b * ‖perp E (Z s)‖)
    (hbW : ∀ s ∈ Ioo (-T) T, |⟪W s, E⟫| ≤ b * ‖perp E (W s)‖) :
    √(C / L ^ 2) * T ≤ 2 * b + √(C / L ^ 2) := by
  have hW0 : ∀ s ∈ Ioo (-T) T, perp E (W s) ≠ 0 := fun s hs ↦ by
    obtain ⟨k, hk, e⟩ := hprop s hs
    rw [e]; exact smul_ne_zero hk.ne' (h0 s hs)
  have hu : ∀ s ∈ Ioo (-T) T,
      ‖perp E (W s)‖⁻¹ • perp E (W s) = ‖perp E (Z s)‖⁻¹ • perp E (Z s) := fun s hs ↦ by
    obtain ⟨k, hk, e⟩ := hprop s hs
    rw [e, norm_smul, Real.norm_of_nonneg hk.le, smul_smul]
    congr 1; field_simp
  have hL0 : 0 < L := by
    have h00 : (0 : ℝ) ∈ Ioo (-T) T := ⟨by linarith, hT⟩
    obtain ⟨k, hk, e⟩ := hprop 0 h00
    refine lt_of_lt_of_le ?_ (hL 0 h00)
    rw [e, inner_smul_right, real_inner_self_eq_norm_sq]
    have := norm_pos_iff.2 (h0 0 h00)
    positivity
  choose! a p' du hdu hdp hduE hudu hZe hdZe using fun s hs ↦ normal_form hE (hZ s hs) (h0 s hs)
  choose! a₂ q' du₂ hdu₂ hdq hduE₂ hudu₂ hWe hdWe using fun s hs ↦
    normal_form hE (hW s hs) (hW0 s hs)
  refine length_le_of_mul_deriv_neg (c := C / L ^ 2) (by positivity) hT hdp hdq ?_ ?_
  · intro s hs
    have e : du₂ s = du s := by
      refine (hdu₂ s hs).unique ((hdu s hs).congr_of_eventuallyEq ?_)
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr using hu r hr
    have h2 := hWe s hs
    have h3 := hdWe s hs
    rw [hu s hs] at h2 h3
    rw [e] at h3
    have hα : 0 < ‖perp E (Z s)‖ := norm_pos_iff.2 (h0 s hs)
    have hβ : 0 < ‖perp E (W s)‖ := norm_pos_iff.2 (hW0 s hs)
    have huu : ⟪‖perp E (Z s)‖⁻¹ • perp E (Z s), ‖perp E (Z s)‖⁻¹ • perp E (Z s)⟫ = 1 := by
      rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
      field_simp
    have huE : ⟪‖perp E (Z s)‖⁻¹ • perp E (Z s), E⟫ = 0 := by
      rw [inner_smul_left, inner_perp_self hE]; simp
    have hdet := determinant_identity huu hE huE (hduE s hs) (hudu s hs) (hZe s hs) h2
      (hdZe s hs) h3
    rw [hD s hs] at hdet
    have hin : ⟪perp E (Z s), perp E (W s)⟫ = ‖perp E (Z s)‖ * ‖perp E (W s)‖ := by
      obtain ⟨k, hk, e⟩ := hprop s hs
      rw [e, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg hk.le]
      ring
    have hαβL := hL s hs
    rw [hin] at hαβL
    set α := ‖perp E (Z s)‖
    set β := ‖perp E (W s)‖
    set p := ⟪Z s, E⟫ / α
    set q := ⟪W s, E⟫ / β
    have hpq : α * β * (1 + p * q) = J := by
      rw [← hZW s hs]
      exact ((congrArg₂ (fun x y ↦ ⟪x, y⟫) (hZe s hs) h2).trans
        (inner_normal huu huE hE _ _ _ _)).symm
    have hαβ : 0 < α * β := mul_pos hα hβ
    have h1pq : 0 < 1 + p * q := by
      by_contra h; push Not at h; nlinarith
    have hd2 : 0 ≤ ⟪du s, du s⟫ := real_inner_self_nonneg
    have hk : p' s * q' s ≤ -(C / (α * β) ^ 2) := by
      have : (α * β) ^ 2 * (p' s * q' s) ≤ -C := by
        have := mul_nonneg (sq_nonneg (α * β)) (mul_nonneg h1pq.le hd2)
        nlinarith
      rw [← neg_div, le_div_iff₀ (by positivity)]; linarith
    refine hk.trans (neg_le_neg ?_)
    gcongr
  · intro s hs
    have hα : 0 < ‖perp E (Z s)‖ := norm_pos_iff.2 (h0 s hs)
    have hβ : 0 < ‖perp E (W s)‖ := norm_pos_iff.2 (hW0 s hs)
    have h1 : |⟪Z s, E⟫ / ‖perp E (Z s)‖| ≤ b := by
      rw [abs_div, abs_of_pos hα, div_le_iff₀ hα]; exact hbZ s hs
    have h2 : |⟪W s, E⟫ / ‖perp E (W s)‖| ≤ b := by
      rw [abs_div, abs_of_pos hβ, div_le_iff₀ hβ]; exact hbW s hs
    calc _ ≤ _ := abs_sub _ _
      _ ≤ 2 * b := by linarith

end Saari
