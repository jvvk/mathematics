import TallLoop
open Set MeasureTheory Filter
noncomputable section
namespace Corner.Bands
def heightBand (T : ℕ) := ⋃ i ∈ Finset.Ico T (2*T), atHeight origin i
lemma height_lower (p q : Bias) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℕ in atTop, c ≤ (law p q).real (heightBand T) * (T:ℝ)^alpha := by
  obtain ⟨a,A,b,_,u⟩ := sharp_height p q
  obtain ⟨N,m⟩ := eventually_atTop.mp u
  refine ⟨a/(4*2^(1+alpha)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with T e h
  have t : 0 < (T:ℝ) := by exact_mod_cast h
  have l : ∑ _i ∈ Finset.Ico T (2*T), a*(2*(T:ℝ))^(-(1+alpha)) ≤
      ∑ i ∈ Finset.Ico T (2*T), pop p q i := by
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨x,y⟩ := Finset.mem_Ico.mp hi
    apply le_trans _ (m i (by omega) trivial).1
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (by exact_mod_cast (by omega : 0 < i)) (by exact_mod_cast y.le)
      (by linarith [alpha_bounds])) b.le
  rw [Finset.sum_const,Nat.card_Ico,show 2*T-T=T by omega,nsmul_eq_mul] at l
  rw [heightBand,mass_heights]
  apply le_trans _ (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right l
    (by norm_num : (0:ℝ) ≤ 4)) (by positivity : 0 ≤ (T:ℝ)^alpha))
  rw [Real.rpow_neg (by positivity),Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_add t,Real.rpow_one]
  apply le_of_eq; field_simp
lemma choose_height {c C : ℝ} (x : 0 < c) (_y : 0 < C) :
    ∃ L : ℕ, 4 ≤ L ∧ 8*C*(L:ℝ)^alpha ≤ c*L := by
  obtain ⟨j,h⟩ := exists_nat_gt (8*C/c)
  let k := j+2
  refine ⟨k^2,by exact Nat.pow_le_pow_left (by unfold k; omega : 2 ≤ k) 2,?_⟩
  rw [Nat.cast_pow,←Real.rpow_natCast_mul (by positivity)]
  have e : (8*C:ℝ) ≤ c*k := by
    have a := (div_lt_iff₀ x).mp h
    unfold k; push_cast; nlinarith
  have g : (1:ℝ) ≤ k := by exact_mod_cast (by unfold k; omega : 1 ≤ k)
  have a := Real.rpow_le_rpow_of_exponent_le g
    (by norm_num; linarith [alpha_bounds] : (↑(2:ℕ):ℝ)*alpha ≤ 1)
  rw [Real.rpow_one] at a
  exact (mul_le_mul e a (by positivity) (by positivity)).trans_eq (by ring)
#print axioms height_lower
end Corner.Bands

