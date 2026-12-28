import LeanProofs.TestTrace.Growth

/-!
# More tracing makes `g` and `h` smaller
-/

open Real MeasureTheory Set Filter Topology

namespace TestTrace

noncomputable section

variable {b₁ b₂ γ δ : ℝ}

/-- If `d(0) = 0` and `d' ≥ φ d` on `t ≥ 0` with `φ` continuous, then `d ≥ 0`. -/
lemma nonneg_of_deriv_ge {d d' φ : ℝ → ℝ} (h0 : d 0 = 0) (hφ : ContinuousOn φ (Ici 0))
    (hφm : Measurable φ) (hd : ∀ t, 0 ≤ t → HasDerivAt d (d' t) t)
    (hge : ∀ t, 0 ≤ t → φ t * d t ≤ d' t) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ d t := by
  let Φ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, φ s
  have hsub : ∀ {t : ℝ}, 0 ≤ t → uIcc 0 t ⊆ Ici 0 := fun ht ↦ by
    rw [uIcc_of_le ht]; exact Icc_subset_Ici_self
  have hi : IntervalIntegrable φ volume 0 t := (hφ.mono (hsub ht)).intervalIntegrable
  have hΦc : ContinuousOn Φ (Icc 0 t) := by
    have := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    rwa [uIcc_of_le ht] at this
  have hΦ : ∀ s ∈ Ioo 0 t, HasDerivAt Φ (φ s) s := by
    intro s hs
    exact intervalIntegral.integral_hasDerivAt_right
      ((hφ.mono (hsub hs.1.le)).intervalIntegrable)
      hφm.stronglyMeasurable.stronglyMeasurableAtFilter
      (hφ.continuousAt (Ici_mem_nhds hs.1))
  have hmono : MonotoneOn (fun s ↦ exp (-Φ s) * d s) (Icc 0 t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (f' := fun s ↦ exp (-Φ s) * -φ s * d s + exp (-Φ s) * d' s)
    · exact (hΦc.neg.rexp).mul fun s hs ↦ (hd s hs.1).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact ((hΦ s hs).neg.exp.mul (hd s hs.1.le)).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have := mul_nonneg (exp_pos (-Φ s)).le (sub_nonneg.2 (hge s hs.1.le))
      linarith
  have h := hmono (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
  simp only [h0, mul_zero] at h
  exact nonneg_of_mul_nonneg_right h (exp_pos _)

variable (hb₁ : 0 ≤ b₁) (hbb : b₁ ≤ b₂) (hγ : 0 ≤ γ) (hδ : 0 < δ)
include hb₁ hbb hγ hδ

lemma gC_anti {t : ℝ} (ht : 0 ≤ t) : gC b₂ γ δ t ≤ gC b₁ γ δ t := by
  have hb₂ := hb₁.trans hbb
  have c1 := continuousOn_gC hb₁ hγ hδ
  have c2 := continuousOn_gC hb₂ hγ hδ
  have m1 := measurable_gC b₁ γ δ
  have m2 := measurable_gC b₂ γ δ
  have hm : Measurable fun t ↦ b₁ * (gC b₁ γ δ t + gC b₂ γ δ t) - (b₁ + γ + δ) :=
    ((m1.add m2).const_mul b₁).sub_const _
  have := nonneg_of_deriv_ge (d := fun t ↦ gC b₁ γ δ t - gC b₂ γ δ t)
    (d' := fun t ↦ (b₁ * gC b₁ γ δ t ^ 2 - (b₁ + γ + δ) * gC b₁ γ δ t + γ)
      - (b₂ * gC b₂ γ δ t ^ 2 - (b₂ + γ + δ) * gC b₂ γ δ t + γ))
    (φ := fun t ↦ b₁ * (gC b₁ γ δ t + gC b₂ γ δ t) - (b₁ + γ + δ))
    (by simp only [gC_zero hb₁ hγ hδ, gC_zero hb₂ hγ hδ, sub_self])
    ((continuousOn_const.mul (c1.add c2)).sub continuousOn_const) hm
    (fun t ht ↦ (hasDerivAt_gC hb₁ hγ hδ ht).sub (hasDerivAt_gC hb₂ hγ hδ ht))
    (fun t ht ↦ ?_) ht
  · linarith
  · have h1 := gC_nonneg hb₂ hγ hδ ht
    have h2 := gC_le_one hb₂ hγ hδ ht
    have := mul_nonneg (sub_nonneg.2 hbb) (mul_nonneg h1 (sub_nonneg.2 h2))
    linarith

lemma hC_anti {t : ℝ} (ht : 0 ≤ t) : hC b₂ γ δ t ≤ hC b₁ γ δ t := by
  have hb₂ := hb₁.trans hbb
  rw [← surv_eq hb₁ hγ hδ ht, ← surv_eq hb₂ hγ hδ ht, surv, surv, exp_le_exp]
  have hsub : uIcc 0 t ⊆ Ici 0 := by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self
  have e : ∀ b, 0 ≤ b → ∫ s in (0 : ℝ)..t, (1 - noDiag b γ δ s)
      = ∫ s in (0 : ℝ)..t, (1 - gC b γ δ s) := fun b hb ↦ by
    apply intervalIntegral.integral_congr
    intro s hs
    simp only [noDiag_eq hb hγ hδ (hsub hs)]
  have i : ∀ b, 0 ≤ b → IntervalIntegrable (fun s ↦ 1 - gC b γ δ s) volume 0 t := fun b hb ↦
    (continuousOn_const.sub ((continuousOn_gC hb hγ hδ).mono hsub)).intervalIntegrable
  rw [e _ hb₁, e _ hb₂]
  have h1 : ∫ s in (0 : ℝ)..t, (1 - gC b₁ γ δ s) ≤ ∫ s in (0 : ℝ)..t, (1 - gC b₂ γ δ s) := by
    apply intervalIntegral.integral_mono_on ht (i _ hb₁) (i _ hb₂)
    intro s hs
    linarith [gC_anti hb₁ hbb hγ hδ hs.1]
  have h2 : 0 ≤ ∫ s in (0 : ℝ)..t, (1 - gC b₁ γ δ s) :=
    intervalIntegral.integral_nonneg ht fun s hs ↦ by linarith [gC_le_one hb₁ hγ hδ hs.1]
  have := mul_le_mul hbb h1 h2 hb₂
  linarith

end

end TestTrace
