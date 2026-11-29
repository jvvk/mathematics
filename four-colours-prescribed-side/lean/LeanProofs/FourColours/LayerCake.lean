import Mathlib

/-!
# Lemma K, step (e): the layer-cake inequality

`f t` is the Haar measure of the sublevel set `{Q < t}` on the compact group. Kneser's theorem gives capped
superadditivity, `min 1 (f t + f (β - t)) ≤ f β`; the mean bound gives `β² ≤ ∫₀^β f`. Conclusion: `2β ≤ f β`
(when `β ≤ 1/2`, using `f β ≤ 1`). This is the only new step in Lemma K that is not a cited theorem.
-/

namespace Erdos189Par

theorem layer_cake {f : ℝ → ℝ} {β : ℝ} (hβ : 0 < β) (hβ2 : β ≤ 1 / 2)
    (hint : IntervalIntegrable f MeasureTheory.volume 0 β)
    (hle1 : f β ≤ 1)
    (hsup : ∀ t ∈ Set.Icc 0 β, min 1 (f t + f (β - t)) ≤ f β)
    (hmean : β ^ 2 ≤ ∫ t in (0 : ℝ)..β, f t) : 2 * β ≤ f β := by
  rcases eq_or_lt_of_le hle1 with h1 | h1
  · rw [h1]; linarith
  -- below the cap, capped superadditivity is plain superadditivity
  have hpair : ∀ t ∈ Set.Icc 0 β, f t + f (β - t) ≤ f β := by
    intro t ht
    have hs := hsup t ht
    rcases le_total (f t + f (β - t)) 1 with hle | hge
    · rwa [min_eq_right hle] at hs
    · rw [min_eq_left hge] at hs; linarith
  -- ∫₀^β f(β - t) = ∫₀^β f
  have hrefl : (∫ t in (0 : ℝ)..β, f (β - t)) = ∫ t in (0 : ℝ)..β, f t := by
    rw [intervalIntegral.integral_comp_sub_left (fun t => f t) β]; simp
  have hint' : IntervalIntegrable (fun t => f (β - t)) MeasureTheory.volume 0 β := by
    have := hint.comp_sub_left β
    simpa using this.symm
  have hsum : (∫ t in (0 : ℝ)..β, (f t + f (β - t))) ≤ ∫ t in (0 : ℝ)..β, f β := by
    apply intervalIntegral.integral_mono_on hβ.le (hint.add hint') intervalIntegrable_const
    intro t ht; exact hpair t ht
  rw [intervalIntegral.integral_add hint hint', hrefl, intervalIntegral.integral_const] at hsum
  simp only [sub_zero, smul_eq_mul] at hsum
  nlinarith
end Erdos189Par
