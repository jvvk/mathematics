import OriginDecay
open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
lemma origin_lower (p q : Bias) : LowerMass p q none gamma := by
  obtain ⟨c,_,hc,_,g⟩ := sharp_diameter p q
  refine ⟨c/(16:ℝ)^gamma,by positivity,?_⟩
  have t : Tendsto (fun L : ℕ => 16*L^2) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop n] with L u
    exact (u.trans (Nat.le_self_pow (by decide) _)).trans (Nat.le_mul_of_pos_left _ (by decide))
  filter_upwards [eventually_ge_atTop 1,t.eventually g] with L b z
  have x := (z trivial).1
  rw [Real.rpow_neg (by positivity),←div_eq_mul_inv,div_le_iff₀ (by positivity),
    Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (by positivity)] at x
  rw [origin_tail,div_le_iff₀ (by positivity)]
  linarith only [x]
lemma merge_scale {s : ℝ} {f : ℕ → ℝ} (d : Down f s) (u : Up f s) :
    Scale f (-(s+1)) Odd := by
  obtain ⟨c,x,i⟩ := d
  obtain ⟨C,y,j⟩ := u
  refine ⟨c,C,x,y,?_⟩
  filter_upwards [i,j] with n b e a
  exact ⟨b a,e a⟩
theorem occupied_law (p q : Bias) : Scale (occupied p q) (delta-5/2) Odd := by
  have v := origin_upper p q
  have h : 0<gamma := half_pos alpha_bounds.1
  rw [←origin_eq,show delta-5/2 = -(gamma+1) by unfold delta gamma; ring]
  exact merge_scale (down_of_bulk v (origin_lower p q) h) (up_of_decay v h)
#print axioms occupied_law
end Corner.Duration
