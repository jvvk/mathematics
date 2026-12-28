import Mathlib

/-!
# The individual reproduction number with testing and tracing: closed form and monotonicity

`b = β p` is the reportable infection rate, `γ` the recovery rate, `δ` the diagnosis rate.
-/

namespace TestTrace

noncomputable section

/-- `D = √((b+γ+δ)² - 4bγ)`. -/
def disc (b γ δ : ℝ) : ℝ := √((b + γ + δ) ^ 2 - 4 * b * γ)

/-- `R_ind = 2β / (βp + γ + δ + D)`. -/
def rInd (β γ δ p : ℝ) : ℝ := 2 * β / (β * p + γ + δ + disc (β * p) γ δ)

/-- The probability that a component is ever diagnosed. -/
def uu (b γ δ : ℝ) : ℝ := 2 * δ / (γ + δ - b + disc b γ δ)

variable {b γ δ : ℝ}

lemma disc_arg : (b + γ + δ) ^ 2 - 4 * b * γ = (γ + δ - b) ^ 2 + 4 * b * δ := by ring

lemma disc_sq (hb : 0 ≤ b) (hδ : 0 < δ) :
    disc b γ δ ^ 2 = (b + γ + δ) ^ 2 - 4 * b * γ := by
  unfold disc
  rw [Real.sq_sqrt]
  rw [disc_arg]; positivity

lemma disc_nonneg : 0 ≤ disc b γ δ := Real.sqrt_nonneg _

lemma disc_pos (hb : 0 ≤ b) (hγ : 0 ≤ γ) (hδ : 0 < δ) : 0 < disc b γ δ := by
  unfold disc
  apply Real.sqrt_pos.2
  rw [disc_arg]
  rcases hb.eq_or_lt with rfl | hb
  · nlinarith
  · positivity

lemma disc_le (hb : 0 ≤ b) (hγ : 0 ≤ γ) (hδ : 0 < δ) : disc b γ δ ≤ b + γ + δ := by
  have := disc_sq (γ := γ) hb hδ
  exact abs_le_of_sq_le_sq' (by nlinarith [mul_nonneg hb hγ]) (by positivity) |>.2

/-- `|γ+δ-b| ≤ D`, and the sum used below is positive. -/
lemma c_add_disc_pos (hb : 0 ≤ b) (hγ : 0 ≤ γ) (hδ : 0 < δ) : 0 < γ + δ - b + disc b γ δ := by
  have h1 := disc_sq (γ := γ) hb hδ
  have h2 := disc_pos hb hγ hδ
  by_contra h
  push Not at h
  rcases hb.eq_or_lt with rfl | hb
  · linarith
  · nlinarith [mul_pos hb hδ]

lemma disc_sub_c_nonneg (hb : 0 ≤ b) (hγ : 0 ≤ γ) (hδ : 0 < δ) :
    0 ≤ disc b γ δ - (γ + δ - b) := by
  have h1 := disc_sq (γ := γ) hb hδ
  have h2 := disc_pos hb hγ hδ
  by_contra h
  push Not at h
  nlinarith [mul_nonneg hb hδ.le]

lemma uu_pos (hb : 0 ≤ b) (hγ : 0 ≤ γ) (hδ : 0 < δ) : 0 < uu b γ δ :=
  div_pos (by positivity) (c_add_disc_pos hb hγ hδ)

/-- `u` is a root of `b u² + (γ+δ-b) u - δ`. -/
lemma uu_root (hb : 0 ≤ b) (hγ : 0 ≤ γ) (hδ : 0 < δ) :
    b * uu b γ δ ^ 2 + (γ + δ - b) * uu b γ δ - δ = 0 := by
  have h1 := disc_sq (γ := γ) hb hδ
  have h2 := (c_add_disc_pos hb hγ hδ).ne'
  unfold uu
  field_simp
  linear_combination (-δ) * h1

lemma uu_le_one (hb : 0 ≤ b) (hγ : 0 ≤ γ) (hδ : 0 < δ) : uu b γ δ ≤ 1 := by
  have h := uu_root hb hγ hδ
  have h0 := uu_pos hb hγ hδ
  by_contra h1
  push Not at h1
  nlinarith [mul_nonneg hb h0.le, mul_nonneg hγ h0.le, mul_pos hδ (sub_pos.2 h1),
    mul_nonneg (mul_nonneg hb h0.le) (sub_pos.2 h1).le]

/-- Uniqueness of the root in `(0,1]`. -/
lemma uu_unique (hb : 0 ≤ b) (hγ : 0 ≤ γ) (hδ : 0 < δ) {x : ℝ} (hx : 0 < x)
    (h : b * x ^ 2 + (γ + δ - b) * x - δ = 0) : x = uu b γ δ := by
  have h' := uu_root hb hγ hδ
  have h0 := uu_pos hb hγ hδ
  have : (x - uu b γ δ) * (b * x * uu b γ δ + δ) = 0 := by
    linear_combination uu b γ δ * h - x * h'
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · have : 0 ≤ b * x * uu b γ δ := by positivity
    linarith

/-- `γ+δ+bu = (b+γ+δ+D)/2`. -/
lemma half_sum (hb : 0 ≤ b) (hγ : 0 ≤ γ) (hδ : 0 < δ) :
    γ + δ + b * uu b γ δ = (b + γ + δ + disc b γ δ) / 2 := by
  have h1 := disc_sq (γ := γ) hb hδ
  have h2 := (c_add_disc_pos hb hγ hδ).ne'
  unfold uu
  field_simp
  linear_combination (-1 : ℝ) * h1

/-- `R_ind = β / (γ + δ + βp u)`. -/
theorem rInd_eq {β p : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hp : 0 ≤ p) :
    rInd β γ δ p = β / (γ + δ + β * p * uu (β * p) γ δ) := by
  have hb : 0 ≤ β * p := by positivity
  rw [half_sum hb hγ hδ, rInd]
  field_simp

/-- comparison of the two quadratics -/
lemma uu_mono {b' γ' δ' : ℝ} (hb : 0 ≤ b) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hb' : 0 ≤ b') (hγ' : 0 ≤ γ') (hδ' : 0 < δ')
    (h : b' * uu b γ δ ^ 2 + (γ' + δ' - b') * uu b γ δ - δ' ≤ 0) :
    uu b γ δ ≤ uu b' γ' δ' := by
  have h' := uu_root hb' hγ' hδ'
  have h0 := uu_pos hb hγ hδ
  have h0' := uu_pos hb' hγ' hδ'
  by_contra hlt
  push Not at hlt
  have : (uu b γ δ - uu b' γ' δ') * (b' * uu b γ δ * uu b' γ' δ' + δ') ≤ 0 := by
    have : (uu b γ δ - uu b' γ' δ') * (b' * uu b γ δ * uu b' γ' δ' + δ')
      = uu b' γ' δ' * (b' * uu b γ δ ^ 2 + (γ' + δ' - b') * uu b γ δ - δ') := by
      linear_combination (- uu b γ δ) * h'
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos h0'.le h
  have h3 : 0 < (uu b γ δ - uu b' γ' δ') * (b' * uu b γ δ * uu b' γ' δ' + δ') :=
    mul_pos (sub_pos.2 hlt) (by positivity)
  linarith

/-- **Monotone in the tracing probability.** -/
theorem rInd_strictAnti_p {β : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ) :
    StrictAntiOn (rInd β γ δ) (Set.Ici 0) := by
  intro p hp q hq hpq
  simp only [Set.mem_Ici] at hp hq
  have hb : 0 ≤ β * p := by positivity
  have hb' : 0 ≤ β * q := by positivity
  have hbb : β * p < β * q := by gcongr
  rw [rInd_eq hβ hγ hδ hp, rInd_eq hβ hγ hδ hq]
  have h0 := uu_pos hb hγ hδ
  have h1 := uu_le_one hb hγ hδ
  have hu : uu (β * p) γ δ ≤ uu (β * q) γ δ := by
    apply uu_mono hb hγ hδ hb' hγ hδ
    have := uu_root hb hγ hδ
    nlinarith [mul_nonneg (mul_nonneg h0.le (sub_nonneg.2 h1)) (sub_pos.2 hbb).le]
  have : β * p * uu (β * p) γ δ < β * q * uu (β * q) γ δ :=
    mul_lt_mul hbb hu h0 hb'
  apply div_lt_div_of_pos_left hβ (by positivity) (by linarith)

/-- **Monotone in the testing rate.** -/
theorem rInd_strictAnti_δ {β p : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ) (hp : 0 ≤ p) :
    StrictAntiOn (fun δ ↦ rInd β γ δ p) (Set.Ioi 0) := by
  intro d hd d' hd' hdd
  simp only [Set.mem_Ioi] at hd hd'
  have hb : 0 ≤ β * p := by positivity
  simp only
  rw [rInd_eq hβ hγ hd hp, rInd_eq hβ hγ hd' hp]
  have h0 := uu_pos hb hγ hd
  have h1 := uu_le_one hb hγ hd
  have hu : uu (β * p) γ d ≤ uu (β * p) γ d' := by
    apply uu_mono hb hγ hd hb hγ hd'
    have := uu_root hb hγ hd
    nlinarith [mul_nonneg (sub_pos.2 hdd).le (sub_nonneg.2 h1)]
  have : β * p * uu (β * p) γ d ≤ β * p * uu (β * p) γ d' := by gcongr
  apply div_lt_div_of_pos_left hβ (by positivity) (by linarith)

/-- **Monotone in the testing fraction** `θ = δ/(γ+δ)` at a fixed total removal rate `s = γ+δ`. -/
theorem rInd_strictAnti_fraction {β p s : ℝ} (hβ : 0 < β) (hs : 0 < s) (hp : 0 < p) :
    StrictAntiOn (fun θ ↦ rInd β ((1 - θ) * s) (θ * s) p) (Set.Ioc 0 1) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioc] at hx hy
  have hb : 0 < β * p := by positivity
  have hg : 0 ≤ (1 - x) * s := mul_nonneg (by linarith) hs.le
  have hg' : 0 ≤ (1 - y) * s := mul_nonneg (by linarith) hs.le
  have hd : 0 < x * s := mul_pos hx.1 hs
  have hd' : 0 < y * s := mul_pos hy.1 hs
  simp only
  rw [rInd_eq hβ hg hd hp.le, rInd_eq hβ hg' hd' hp.le]
  have h0 := uu_pos hb.le hg hd
  have hr := uu_root hb.le hg hd
  have hr' := uu_root hb.le hg' hd'
  have hsxy : x * s < y * s := by gcongr
  have hu : uu (β * p) ((1 - x) * s) (x * s) ≤ uu (β * p) ((1 - y) * s) (y * s) := by
    apply uu_mono hb.le hg hd hb.le hg' hd'
    nlinarith
  have hne : uu (β * p) ((1 - x) * s) (x * s) ≠ uu (β * p) ((1 - y) * s) (y * s) := by
    intro h
    rw [← h] at hr'
    nlinarith
  have := mul_lt_mul_of_pos_left (lt_of_le_of_ne hu hne) hb
  apply div_lt_div_of_pos_left hβ
  · have : (1 - y) * s + y * s = s := by ring
    have h2 : 0 ≤ β * p * uu (β * p) ((1 - x) * s) (x * s) := by positivity
    nlinarith
  · nlinarith

/-- The critical tracing probability. -/
def pCrit (β γ δ : ℝ) : ℝ := (β - γ - δ) / (β - γ)

/-- At `p_c` the individual reproduction number is one. -/
theorem rInd_pCrit {β : ℝ} (hγ : 0 ≤ γ) (hδ : 0 < δ) (h : γ + δ ≤ β) :
    rInd β γ δ (pCrit β γ δ) = 1 := by
  have h1 : 0 < β - γ := by linarith
  have hβ : 0 < β := by linarith
  have hp : 0 ≤ pCrit β γ δ := div_nonneg (by linarith) h1.le
  have hb : 0 ≤ β * pCrit β γ δ := by positivity
  rw [rInd_eq hβ hγ hδ hp, ← uu_unique hb hγ hδ (x := (β - γ) / β) (by positivity)]
  · unfold pCrit; field_simp; ring_nf; field_simp
  · unfold pCrit; field_simp; ring

end

end TestTrace
