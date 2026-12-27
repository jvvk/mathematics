import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Holomorphic solutions of holomorphic differential equations

If `F` is holomorphic, bounded and Lipschitz on a ball about `x₀`, then `x' = F x`, `x 0 = x₀` has a
holomorphic solution on a complex disc. The proof is Picard iteration on the disc: holomorphic
functions on a disc have primitives, and the iterates converge uniformly.
-/

open Metric Filter Topology Set

namespace Saari

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- One Picard step: `y' = F ∘ x`, `y 0 = x₀`, and `y` stays in the closed ball. -/
private lemma step {F : E → E} {x₀ : E} {r C ρ : ℝ} (hρ : 0 < ρ) (hC : C * ρ ≤ r / 2) (_hr : 0 < r)
    (hC0 : 0 ≤ C) (hF : DifferentiableOn ℂ F (ball x₀ r)) (hb : ∀ x ∈ ball x₀ r, ‖F x‖ ≤ C)
    {x : ℂ → E} (hx : DifferentiableOn ℂ x (ball 0 ρ)) (hm : ∀ z ∈ ball (0 : ℂ) ρ, x z ∈ ball x₀ r) :
    ∃ y : ℂ → E, y 0 = x₀ ∧ (∀ z ∈ ball (0 : ℂ) ρ, HasDerivAt y (F (x z)) z) ∧
      ∀ z ∈ ball (0 : ℂ) ρ, y z ∈ closedBall x₀ (r / 2) := by
  have hd : DifferentiableOn ℂ (fun z ↦ F (x z)) (ball 0 ρ) := hF.comp hx hm
  obtain ⟨y, hy0, hy⟩ := hd.isExactOn_ball.with_val_at 0 x₀
  refine ⟨y, hy0, hy, fun z hz ↦ ?_⟩
  have h := (convex_ball (0 : ℂ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ)
    (fun w hw ↦ (hy w hw).hasDerivWithinAt) (fun w hw ↦ hb _ (hm w hw)) (mem_ball_self hρ) hz
  rw [hy0, sub_zero] at h
  rw [mem_closedBall, dist_eq_norm]
  refine h.trans (le_trans ?_ hC)
  exact mul_le_mul_of_nonneg_left (by simpa using (mem_ball.1 hz).le) hC0

/-- Local holomorphic solution of a holomorphic autonomous equation. -/
theorem exists_holomorphic_solution {F : E → E} {x₀ : E} {r C K : ℝ} (hr : 0 < r) (hC : 0 < C)
    (hK : 0 < K) (hF : DifferentiableOn ℂ F (ball x₀ r)) (hb : ∀ x ∈ ball x₀ r, ‖F x‖ ≤ C)
    (hL : ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r, ‖F x - F y‖ ≤ K * ‖x - y‖) :
    ∃ ρ > 0, ∃ x : ℂ → E, x 0 = x₀ ∧
      ∀ z ∈ ball (0 : ℂ) ρ, HasDerivAt x (F (x z)) z ∧ x z ∈ ball x₀ r := by
  set ρ := min (r / (2 * C)) (1 / (2 * K)) with hρd
  have hρ : 0 < ρ := by positivity
  have h1 : C * ρ ≤ r / 2 := by
    calc C * ρ ≤ C * (r / (2 * C)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le
      _ = r / 2 := by field_simp
  have h2 : K * ρ ≤ 1 / 2 := by
    calc K * ρ ≤ K * (1 / (2 * K)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
      _ = 1 / 2 := by field_simp
  have hsub : closedBall x₀ (r / 2) ⊆ ball x₀ r := closedBall_subset_ball (by linarith)
  let S := {x : ℂ → E // DifferentiableOn ℂ x (ball 0 ρ) ∧ ∀ z ∈ ball (0 : ℂ) ρ, x z ∈ ball x₀ r}
  have hstep (x : S) : ∃ y : S, y.1 0 = x₀ ∧ (∀ z ∈ ball (0 : ℂ) ρ, HasDerivAt y.1 (F (x.1 z)) z) ∧
      ∀ z ∈ ball (0 : ℂ) ρ, y.1 z ∈ closedBall x₀ (r / 2) := by
    obtain ⟨y, h0, hd, hm⟩ := step hρ h1 hr hC.le hF hb x.2.1 x.2.2
    exact ⟨⟨y, fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt,
      fun z hz ↦ hsub (hm z hz)⟩, h0, hd, hm⟩
  choose T hT0 hTd hTm using hstep
  let x : ℕ → S := fun n ↦ T^[n + 1] ⟨fun _ ↦ x₀, differentiableOn_const _, fun _ _ ↦ mem_ball_self hr⟩
  have hx (n : ℕ) : x (n + 1) = T (x n) := Function.iterate_succ_apply' T (n + 1) _
  have hxm (n : ℕ) (z) (hz : z ∈ ball (0 : ℂ) ρ) : (x n).1 z ∈ closedBall x₀ (r / 2) := by
    simp only [x, Function.iterate_succ_apply']; exact hTm _ z hz
  have hx0 (n : ℕ) : (x n).1 0 = x₀ := by
    simp only [x, Function.iterate_succ_apply']; exact hT0 _
  have hgeo (n : ℕ) : ∀ z ∈ ball (0 : ℂ) ρ, ‖(x (n + 1)).1 z - (x n).1 z‖ ≤ r * (1 / 2) ^ n := by
    induction n with
    | zero =>
      intro z hz
      have a := hxm 1 z hz; have b := hxm 0 z hz
      rw [mem_closedBall, dist_eq_norm] at a b
      calc _ = ‖((x 1).1 z - x₀) - ((x 0).1 z - x₀)‖ := by simp
        _ ≤ _ := (norm_sub_le _ _).trans (by simp; linarith)
    | succ n ih =>
      intro z hz
      have hd (w) (hw : w ∈ ball (0 : ℂ) ρ) :
          HasDerivWithinAt (fun u ↦ (x (n + 2)).1 u - (x (n + 1)).1 u)
            (F ((x (n + 1)).1 w) - F ((x n).1 w)) (ball 0 ρ) w := by
        rw [hx (n + 1), hx n]
        have := ((hTd (T (x n)) w hw).sub (hTd (x n) w hw)).hasDerivWithinAt (s := ball 0 ρ)
        exact this
      have h := (convex_ball (0 : ℂ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ)
        hd (C := K * (r * (1 / 2) ^ n)) (fun w hw ↦ (hL _ ((x (n + 1)).2.2 w hw) _ ((x n).2.2 w hw)).trans
          (mul_le_mul_of_nonneg_left (ih w hw) hK.le)) (mem_ball_self hρ) hz
      simp only [hx0, sub_self, sub_zero] at h
      have hz' : ‖z‖ ≤ ρ := by simpa using (mem_ball.1 hz).le
      calc _ ≤ K * (r * (1 / 2) ^ n) * ‖z‖ := h
        _ ≤ K * (r * (1 / 2) ^ n) * ρ := by gcongr
        _ = (K * ρ) * (r * (1 / 2) ^ n) := by ring
        _ ≤ 1 / 2 * (r * (1 / 2) ^ n) := by gcongr
        _ = _ := by ring
  have hdist (z) (hz : z ∈ ball (0 : ℂ) ρ) (n : ℕ) :
      dist ((x n).1 z) ((x (n + 1)).1 z) ≤ r * (1 / 2) ^ n := by
    rw [dist_comm, dist_eq_norm]; exact hgeo n z hz
  have hlim (z) (hz : z ∈ ball (0 : ℂ) ρ) : ∃ l, Tendsto (fun n ↦ (x n).1 z) atTop (𝓝 l) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ (by norm_num) (hdist z hz))
  choose! g hg using hlim
  have hrate (z) (hz : z ∈ ball (0 : ℂ) ρ) (n : ℕ) : dist ((x n).1 z) (g z) ≤ r * (1 / 2) ^ n / (1 - 1 / 2) :=
    dist_le_of_le_geometric_of_tendsto _ _ (by norm_num) (hdist z hz) (hg z hz) n
  have hgm (z) (hz : z ∈ ball (0 : ℂ) ρ) : g z ∈ ball x₀ r :=
    hsub (isClosed_closedBall.mem_of_tendsto (hg z hz) (Eventually.of_forall fun n ↦ hxm n z hz))
  have hunif : TendstoUniformlyOn (fun n z ↦ F ((x n).1 z)) (fun z ↦ F (g z)) atTop (ball 0 ρ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have ht : Tendsto (fun n : ℕ ↦ K * (r * (1 / 2) ^ n / (1 - 1 / 2))) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
      simpa using ((this.const_mul r).div_const (1 - 1 / 2)).const_mul K
    filter_upwards [ht.eventually_lt_const hε] with n hn z hz
    rw [dist_comm, dist_eq_norm]
    refine lt_of_le_of_lt ((hL _ ((x n).2.2 z hz) _ (hgm z hz)).trans ?_) hn
    rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hrate z hz n) hK.le
  refine ⟨ρ, hρ, g, ?_, fun z hz ↦ ⟨?_, hgm z hz⟩⟩
  · have := hg 0 (mem_ball_self hρ)
    simp only [hx0] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  · refine hasDerivAt_of_tendstoLocallyUniformlyOn (f := fun n ↦ (x (n + 1)).1) isOpen_ball
      hunif.tendstoLocallyUniformlyOn (Eventually.of_forall fun n w hw ↦ ?_)
      (fun w hw ↦ (hg w hw).comp (tendsto_add_atTop_nat 1)) hz
    rw [hx n]; exact hTd (x n) w hw

/-- The same for a field that is analytic at the starting point. -/
theorem _root_.AnalyticAt.exists_holomorphic_solution {F : E → E} {x₀ : E} (hF : AnalyticAt ℂ F x₀) :
    ∃ ρ > 0, ∃ x : ℂ → E, x 0 = x₀ ∧ ∀ z ∈ ball (0 : ℂ) ρ, HasDerivAt x (F (x z)) z := by
  obtain ⟨K, t, ht, hL⟩ := (hF.contDiffAt (n := 1)).exists_lipschitzOnWith
  have hb : ∀ᶠ x in 𝓝 x₀, ‖F x‖ < ‖F x₀‖ + 1 :=
    hF.continuousAt.norm.eventually_lt_const (by linarith)
  have hd : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℂ F x :=
    hF.eventually_analyticAt.mono fun x hx ↦ hx.differentiableAt
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (hb.and (hd.and ht))
  obtain ⟨ρ, hρ, x, h0, hx⟩ := Saari.exists_holomorphic_solution (K := K + 1) hr
    (by positivity : 0 < ‖F x₀‖ + 1) (by positivity)
    (fun x hx ↦ (h x hx).2.1.differentiableWithinAt) (fun x hx ↦ (h x hx).1.le)
    (fun x hx y hy ↦ (hL.norm_sub_le (h x hx).2.2 (h y hy).2.2).trans (by gcongr; simp))
  exact ⟨ρ, hρ, x, h0, fun z hz ↦ (hx z hz).1⟩

/-- A real solution of an equation whose field is analytic is, near each time, the restriction of a
holomorphic solution. -/
theorem exists_holomorphic_extension {F : E → E} {y : ℝ → E} {t₀ : ℝ} (hF : AnalyticAt ℂ F (y t₀))
    (hy : ∀ᶠ t in 𝓝 t₀, HasDerivAt y (F (y t)) t) :
    ∃ ρ > 0, ∃ x : ℂ → E, x 0 = y t₀ ∧ (∀ z ∈ ball (0 : ℂ) ρ, HasDerivAt x (F (x z)) z) ∧
      ∀ᶠ t in 𝓝 t₀, y t = x ((t - t₀ : ℝ) : ℂ) := by
  obtain ⟨ρ, hρ, x, h0, hx⟩ := hF.exists_holomorphic_solution
  refine ⟨ρ, hρ, x, h0, hx, ?_⟩
  obtain ⟨K, s, hs, hL⟩ := (hF.contDiffAt (n := 1)).exists_lipschitzOnWith
  have hc : ContinuousAt (fun t : ℝ ↦ ((t - t₀ : ℝ) : ℂ)) t₀ := by fun_prop
  have hin : ∀ᶠ t in 𝓝 t₀, ((t - t₀ : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ :=
    hc.eventually_mem (by rw [sub_self, Complex.ofReal_zero]; exact ball_mem_nhds 0 hρ)
  have hdx : ∀ᶠ t in 𝓝 t₀, HasDerivAt (fun t : ℝ ↦ x ((t - t₀ : ℝ) : ℂ))
      (F (x ((t - t₀ : ℝ) : ℂ))) t := by
    filter_upwards [hin] with t ht
    have h1 : HasDerivAt (fun t : ℝ ↦ ((t - t₀ : ℝ) : ℂ)) 1 t := by
      simpa using ((hasDerivAt_id t).sub_const t₀).ofReal_comp
    have h2 := (hx _ ht).scomp t h1
    rw [one_smul] at h2
    exact h2
  have hcx : ContinuousAt (fun t : ℝ ↦ x ((t - t₀ : ℝ) : ℂ)) t₀ := hdx.self_of_nhds.continuousAt
  refine ODE_solution_unique_of_eventually (v := fun _ ↦ F) (s := fun _ ↦ s) (K := K)
    (Eventually.of_forall fun _ ↦ hL)
    (hy.and (hy.self_of_nhds.continuousAt.eventually hs))
    (hdx.and (hcx.eventually (by simpa [h0] using hs))) (by simp [h0])

end Saari
