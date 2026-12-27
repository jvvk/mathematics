import LeanProofs.Saari.AnalyticODE
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Identities pass from real time to imaginary time

`yr` solves `y' = F y` and `yi` solves `y' = i F y` with the same value at zero. An analytic
identity that holds along `yr` near time zero holds along `yi` as long as it stays in the region
where `F` is analytic.
-/

open Set Metric Filter Topology Complex

namespace Saari

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem identity_transfer {F : E → E} {J : E → ℂ} {yr yi : ℝ → E} {T : ℝ} (hT : 0 < T)
    (hJ : Differentiable ℂ J) (hr : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), HasDerivAt yr (F (yr t)) t)
    (h0 : yr 0 = yi 0)
    (hi : ∀ t ∈ Ioo (-T) T, HasDerivAt yi (I • F (yi t)) t ∧ AnalyticAt ℂ F (yi t))
    (hz : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), J (yr t) = 0) : ∀ t ∈ Ioo (-T) T, J (yi t) = 0 := by
  have h0T : (0 : ℝ) ∈ Ioo (-T) T := ⟨by linarith, hT⟩
  have hFI : ∀ t ∈ Ioo (-T) T, AnalyticAt ℂ (fun x ↦ I • F x) (yi t) := fun t ht ↦
    (hi t ht).2.const_smul
  have hyi : ∀ t ∈ Ioo (-T) T, ∀ᶠ r in 𝓝 t, HasDerivAt yi (I • F (yi r)) r := fun t ht ↦ by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr using (hi r hr).1
  -- the common holomorphic solution
  have hF0 : AnalyticAt ℂ F (yr 0) := h0 ▸ (hi 0 h0T).2
  obtain ⟨ρ, hρ, Y, hY0, hY, hYr⟩ := exists_holomorphic_extension hF0 hr
  have hJY : ∀ z ∈ ball (0 : ℂ) ρ, J (Y z) = 0 := by
    have han : AnalyticOnNhd ℂ (fun z ↦ J (Y z)) (ball 0 ρ) :=
      DifferentiableOn.analyticOnNhd (fun z hz ↦ ((hJ _).comp z
        (hY z hz).differentiableAt).differentiableWithinAt) isOpen_ball
    refine han.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball 0 ρ).isPreconnected (mem_ball_self hρ) ?_
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, J (Y (t : ℂ)) = 0 := by
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [hYr, hz] with t h1 h2
      rw [sub_zero] at h1; rw [← h1, h2]
    have ht : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := Complex.continuous_ofReal.tendsto (0 : ℝ)
        rw [Complex.ofReal_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simpa using ht
    exact ht.frequently hev.frequently
  -- near zero, `yi s = Y (i s)`
  have hnear : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), J (yi t) = 0 := by
    obtain ⟨K, s, hs, hL⟩ := ((hFI 0 h0T).contDiffAt (n := 1)).exists_lipschitzOnWith
    have hc : ContinuousAt (fun t : ℝ ↦ (t : ℂ) * I) 0 := by fun_prop
    have hin : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (t : ℂ) * I ∈ ball (0 : ℂ) ρ :=
      hc.eventually_mem (by simpa using ball_mem_nhds (0 : ℂ) hρ)
    have hdx : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), HasDerivAt (fun t : ℝ ↦ Y ((t : ℂ) * I))
        (I • F (Y ((t : ℂ) * I))) t := by
      filter_upwards [hin] with t ht
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * I) I t := by
        have h2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
        simpa using h2.mul_const I
      exact (hY _ ht).scomp t h1
    have hcx := hdx.self_of_nhds.continuousAt
    have hs' : s ∈ 𝓝 (Y (((0 : ℝ) : ℂ) * I)) := by simpa [hY0, h0] using hs
    have := ODE_solution_unique_of_eventually (v := fun _ x ↦ I • F x) (s := fun _ ↦ s) (K := K)
      (Eventually.of_forall fun _ ↦ hL)
      ((hyi 0 h0T).and ((hi 0 h0T).1.continuousAt.eventually hs))
      (hdx.and (hcx.eventually hs')) (by simp [hY0, h0])
    filter_upwards [this, hin] with t h1 h2
    rw [h1]; exact hJY _ h2
  -- `J ∘ yi` is real analytic
  have han : AnalyticOnNhd ℝ (fun t ↦ J (yi t)) (Ioo (-T) T) := by
    intro t ht
    obtain ⟨r, hr, x, hx0, hx, hxe⟩ := exists_holomorphic_extension
      (F := fun x ↦ I • F x) (hFI t ht) (hyi t ht)
    have h1 : AnalyticAt ℂ (fun z ↦ J (x z)) 0 :=
      (DifferentiableOn.analyticOnNhd (s := ball 0 r) (fun z hz ↦ ((hJ _).comp z
        (hx z hz).differentiableAt).differentiableWithinAt) isOpen_ball) 0 (mem_ball_self hr)
    have h2 : AnalyticAt ℝ (fun u : ℝ ↦ ((u - t : ℝ) : ℂ)) t :=
      (Complex.ofRealCLM.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
    have h3 : AnalyticAt ℝ (fun z ↦ J (x z)) (((t - t : ℝ)) : ℂ) := by
      simpa using h1.restrictScalars (𝕜 := ℝ)
    refine (AnalyticAt.comp (g := fun z ↦ J (x z)) (f := fun u : ℝ ↦ ((u - t : ℝ) : ℂ)) h3 h2).congr ?_
    filter_upwards [hxe] with u hu
    simp only [Function.comp, hu]
  exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo h0T hnear

end Saari
