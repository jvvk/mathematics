import PhaseError
open Finset Filter
noncomputable section
namespace Corner.Mesh
variable {W : Phase → ℕ → ℝ} {w : ℕ → ℝ} {p q : Bias}
def Balance (p q : Bias) (W : Phase → ℕ → ℝ) :=
  ∀ h : ℕ, 4 ≤ h → ∀ a, (h:ℝ)*W a h = normalized p q a W h
theorem scalar_recurrence (s : SplitMass W w) (b : Balance p q W) : Rec w := by
  obtain ⟨M,hM,good⟩ := uniform
  refine ⟨s.nonneg,s.bound,4*(8192*M+68),by linarith,?_⟩
  filter_upwards [eventually_ge_atTop 4] with h hh
  have e : (∑ a, (normalized p q a W h - phaseFactor p q a h/15*massSum w h)) =
      (h:ℝ)*w h - 4/15*massSum w h := by
    simp_rw [←b h hh]
    rw [sum_sub_distrib,←mul_sum,←sum_mul,←sum_div,s.total,factor_sum]
  have t := (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (s:=univ) fun a _ => normalized_bound s good hM p q a hh)
  rw [e,sum_const,nsmul_eq_mul,show (univ : Finset Phase).card = 4 by decide,
    Nat.cast_ofNat] at t
  have h0 : 0 < h := by omega
  rw [defect,show (h:ℝ)^2*w h-4/15*h*massSum w h =
    h*((h:ℝ)*w h - 4/15*massSum w h) by ring,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (h:ℝ))]
  refine (mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (h:ℝ))).trans_eq ?_
  change _ = _ * allowance w h
  unfold mesh; field_simp
theorem scalar_height (s : SplitMass W (pop p q)) (b : Balance p q W)
    (geometric : ¬surfaceOrder (pop p q)) :
    Scale (pop p q) (-(1+alpha)) (fun _ => True) :=
  height_exponent (scalar_recurrence s b) geometric
#print axioms scalar_recurrence
#print axioms scalar_height
end Corner.Mesh
