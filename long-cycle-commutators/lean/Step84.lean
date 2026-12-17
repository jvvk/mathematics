import Orbit84
import Transfer84
import Span84
open Classical Finset
noncomputable section
namespace Long
open Equiv Equiv.Perm
variable {n : ℕ}
theorem av_step {a p : G n → ℚ} {b : G n → ℚ}
    (ha : ClassFn a) (hp : ClassFn p) (hi : ∀ g, p g⁻¹ = p g)
    (hr : ∀ g, Span2 a b (av a g)) (hD : dot a p ≠ 0) (hN : dot p p = dot a p)
    (hd : p 1 ≠ 0) (hE : a 1 - p 1 ≠ 0)
    (ih : ∀ g h, av p g h = fact n / p 1 * p g * p h) (g h : G n) :
    av (fun x => a x - p x) g h =
      fact n / (a 1 - p 1) * (a g - p g) * (a h - p h) := by
  have hfn : fact n ≠ 0 := (fact_pos n).ne'
  have hdual : ∀ g, dot (av a g) p = (fact n / p 1 * p g) * dot a p := by
    intro g
    rw [av_transfer ha hp g]
    have key : ∀ x, a x * av p g⁻¹ x = (fact n / p 1 * p g) * (a x * p x) := by
      intro x; rw [ih, hi]; ring
    calc dot a (av p g⁻¹) = ∑ x, (fact n / p 1 * p g) * (a x * p x) :=
          Finset.sum_congr rfl (fun x _ => key x)
      _ = (fact n / p 1 * p g) * dot a p := by rw [← Finset.mul_sum]; rfl
  have hC : fact n / p 1 * dot a p ≠ 0 := mul_ne_zero (div_ne_zero hfn hd) hD
  have hpS : Span2 a b p := by
    have h1 := span_dual (a := a) (b := b) (p := p) (F := av a) hr
      (fun g h => av_symm ha g h)
    have h2 := span_scale h1 ((fact n / p 1 * dot a p)⁻¹)
    obtain ⟨x, y, hxy⟩ := h2
    refine ⟨x, y, fun i => ?_⟩
    have e : (fact n / p 1 * dot a p)⁻¹ * dot (av a i) p = p i := by
      rw [hdual i]; field_simp
    rw [← e]; exact hxy i
  have hRS : ∀ g, Span2 a b (fun h => av a g h - fact n / p 1 * p g * p h) := by
    intro g
    have := span_sub (hr g) (span_scale hpS (fact n / p 1 * p g))
    obtain ⟨x, y, hxy⟩ := this
    exact ⟨x, y, fun i => by rw [← hxy i]⟩
  have hRP : ∀ g, dot (fun h => av a g h - fact n / p 1 * p g * p h) p = 0 := by
    intro g
    unfold dot
    rw [show (∑ h, (av a g h - fact n / p 1 * p g * p h) * p h)
        = ∑ h, (av a g h * p h - fact n / p 1 * p g * (p h * p h)) from
          Finset.sum_congr rfl (fun h _ => by ring),
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 := hdual g
    have h2 := hN
    unfold dot at h1 h2
    rw [h2, h1]; ring
  have hdet := span_det (a := a) (b := b) (p := p) hD (hRS g) (hRS 1) (hRP g) (hRP 1) h 1
  have c1 : fact n / p 1 * p 1 = fact n := by field_simp
  have r1h : av a 1 h - fact n / p 1 * p 1 * p h = fact n * (a h - p h) := by
    rw [av_one ha h, c1]; ring
  have r11 : av a 1 1 - fact n / p 1 * p 1 * p 1 = fact n * (a 1 - p 1) := by
    rw [av_one ha 1, c1]; ring
  have rg1 : av a g 1 - fact n / p 1 * p g * p 1 = fact n * (a g - p g) := by
    rw [av_symm ha g 1, av_one ha g]
    field_simp
  rw [r1h, r11, rg1] at hdet
  have hsum : av (fun x => a x - p x) g h = av a g h - fact n / p 1 * p g * p h := by
    unfold av
    rw [show (∑ u : G n, (a (g * cg u h) - p (g * cg u h)))
        = ∑ u : G n, a (g * cg u h) - ∑ u : G n, p (g * cg u h) from
          Finset.sum_sub_distrib _ _]
    have := ih g h
    unfold av at this
    rw [this]
  rw [hsum]
  have hne : fact n * (a 1 - p 1) ≠ 0 := mul_ne_zero hfn hE
  apply mul_right_cancel₀ hne
  rw [hdet]
  field_simp

end Long
