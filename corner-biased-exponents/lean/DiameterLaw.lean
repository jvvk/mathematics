import SquareLower
open Set MeasureTheory Filter
noncomputable section
namespace Corner
open Bands
theorem sharp_diameter (p q : Bias) : Scale (tailProb p q) (-gamma) (fun _ => True) := by
  obtain ⟨b,h,e⟩ := square_lower p q
  obtain ⟨N,d⟩ := eventually_atTop.mp e
  obtain ⟨C,c,y⟩ := diameter_upper p q
  refine ⟨b/4,C,by positivity,c,?_⟩
  filter_upwards [eventually_ge_atTop (N*N),eventually_ge_atTop 1] with n r u _
  have v : 0 < n := by omega
  have g : 0 < (n:ℝ)^gamma := by positivity
  rw [Real.rpow_neg (by positivity),←div_eq_mul_inv,←div_eq_mul_inv,div_le_iff₀ g,le_div_iff₀ g]
  refine ⟨?_,y n⟩
  let R := n.sqrt+1
  have a : N ≤ R := by have := Nat.le_sqrt.mpr r; unfold R; omega
  have z : n ≤ R^2 := by unfold R; rw [sq]; exact (Nat.lt_succ_sqrt n).le
  have m : R^2 ≤ 4*n := by
    have l : 1 ≤ n.sqrt := Nat.le_sqrt.mpr u
    unfold R; nlinarith [Nat.sqrt_le n]
  have t : tailProb p q (R^2) ≤ tailProb p q n := by
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro w ⟨x,y,hx,hy,f⟩
    exact ⟨x,y,hx,hy,by omega⟩
  have w := gamma_bound (by decide : 1 ≤ 4) m
  rw [gamma_square,Nat.cast_ofNat] at w
  linarith [(d R a).trans (mul_le_mul t w (by positivity)
    (show 0 ≤ tailProb p q n from measureReal_nonneg))]
theorem diameter_law (p q : Bias) :
    law p q allFinite = 1 ∧ Scale (tailProb p q) (-(5-Real.sqrt 17)/4) (fun _ => True) := by
  rw [neg_div,←gamma_value]
  exact ⟨finite_loops p q,sharp_diameter p q⟩
#print axioms sharp_diameter
#print axioms diameter_law
end Corner

