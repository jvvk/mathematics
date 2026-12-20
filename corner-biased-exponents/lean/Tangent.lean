import Mathlib
open Set MeasureTheory Filter
open scoped NNReal Topology
namespace Corner
variable {f g : ℝ → ℝ} {K : ℝ≥0}
lemma regular_pair (hf : LipschitzWith K f) (hg : LipschitzWith K g)
    (a b : ℝ) (h : f a ≠ f b) :
    ∃ x, HasDerivAt f (deriv f x) x ∧ HasDerivAt g (deriv g x) x ∧ deriv f x ≠ 0 := by
  by_contra e
  have z : ∀ᵐ x ∂volume, deriv f x = 0 := by
    filter_upwards [hf.ae_differentiableAt_real, hg.ae_differentiableAt_real] with x u v
    by_contra k
    exact e ⟨x,u.hasDerivAt,v.hasDerivAt,k⟩
  have ac : AbsolutelyContinuousOnInterval f a b :=
    hf.lipschitzOnWith.absolutelyContinuousOnInterval
  have i : (∫ x in a..b, deriv f x) = ∫ _ in a..b, (0:ℝ) :=
    intervalIntegral.integral_congr_ae (z.mono fun x hx _ => hx)
  rw [ac.integral_deriv_eq_sub,intervalIntegral.integral_zero] at i
  exact h (sub_eq_zero.mp i).symm
def Straight (f g : ℝ → ℝ) : Prop := ∃ x s v : ℝ, |v| ≤ 1 ∧
  HasDerivAt (fun r => f (x+s*r)) 1 0 ∧ HasDerivAt (fun r => g (x+s*r)) v 0
lemma straighten {x u v : ℝ} (hx : HasDerivAt f u x) (hy : HasDerivAt g v x)
    (hu : u ≠ 0) (hv : |v| ≤ |u|) : Straight f g := by
  have k : HasDerivAt (fun r : ℝ => x+u⁻¹*r) (u⁻¹) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (u⁻¹)).const_add x)
  have a : HasDerivAt f u (x+u⁻¹*0) := by simpa using hx
  have b : HasDerivAt g v (x+u⁻¹*0) := by simpa using hy
  refine ⟨x,u⁻¹,v*u⁻¹,?_,?_,?_⟩
  · rw [←div_eq_mul_inv,abs_div]; exact (div_le_one (abs_pos.mpr hu)).mpr hv
  · simpa [Function.comp_def,mul_inv_cancel₀ hu] using a.comp 0 k
  · exact b.comp 0 k
theorem tangent (hf : LipschitzWith K f) (hg : LipschitzWith K g)
    (a b : ℝ) (h : f a ≠ f b) : Straight f g ∨ Straight g f := by
  obtain ⟨x,u,v,k⟩ := regular_pair hf hg a b h
  rcases le_total |deriv g x| |deriv f x| with m|m
  · exact .inl (straighten u v k m)
  · exact .inr (straighten v u (abs_pos.mp ((abs_pos.mpr k).trans_le m)) m)
#print axioms tangent
end Corner
