import LeanProofs.NgonHalfDisc.Weighted
noncomputable section
open MeasureTheory Real Set
namespace Ngon

lemma sum_rest (k a : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (∫ y, ∑ i, X y i ^ 3 * restS j a i y ∂law k) =
    (3 * beta 2 (k+j*a)) * ∫ y, ∑ i, restS j a i y ∂law k := by
  have hi (i : Fin (k+1)) :
      Integrable (fun y => X y i ^ 3 * restS j a i y) (law k) := by
    apply (rest_int hj a i).bdd_mul (c := 1)
      (((continuous_full i).div_const turn).pow 3).aestronglyMeasurable
    filter_upwards [ae_simplex] with y hy
    obtain ⟨hl,hu⟩ := X_unit hy i
    change ‖X y i ^ 3‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hl _)]
    exact pow_le_one₀ hl hu
  rw [integral_finsetSum _ (fun i _ => hi i),integral_finsetSum _ (fun i _ => rest_int hj a i),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simpa [show (2:ℝ)+1 = 3 by norm_num] using rest_moment hj a 2 i

theorem mixed_three (k : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (∫ y, S 3 y * S j y ∂law k) = (∫ y, S (j+3) y ∂law k) +
    3 * beta 2 (k+j) * ((k:ℝ) * ∫ y, S j y ∂law k) := by
  have h := sum_rest k 1 hj
  have e (y : Vec k) : ∑ i, X y i ^ 3 * restS j 1 i y = S 3 y * S j y - S (j+3) y := by
    simp only [restS,pow_one,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    simp only [S,pow_add,mul_comm (X y _ ^ 3) (X y _ ^ j)]
  have d (y : Vec k) : ∑ i, restS j 1 i y = (k:ℝ) * S j y := by
    simp [restS,Finset.sum_sub_distrib,S]
    ring
  have hi : Integrable (fun y => S 3 y * S j y) (law k) := by
    apply (int_S j k).bdd_mul (c := 1) (continuous_S 3).aestronglyMeasurable
    filter_upwards [ae_simplex] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (S_nonneg hy _)]
    exact S_unit hy (by norm_num)
  simp_rw [e,d,mul_one] at h
  rw [integral_sub hi (int_S _ _), integral_const_mul] at h
  linarith

lemma beta_two (k : ℕ) : 3*beta 2 k = 6 / (((k:ℝ)+1)*(k+2)*(k+3)) := by
  have h := beta_formula k 2
  norm_num [den,Nat.factorial] at h
  field_simp at h ⊢
  linarith

theorem moment_square (k : ℕ) :
    (∫ y, S 3 y ^ 2 ∂law k) = (720 + 36*(k:ℝ))/den ((k:ℝ)+1) 5 := by
  simp_rw [sq]
  rw [mixed_three k (by norm_num : 1 ≤ 3),moment_formula k 5,moment_three,beta_two]
  norm_num [den,Nat.factorial]
  field_simp
  ring

lemma moment_cube_aux (k : ℕ) :
    (∫ y, S 3 y ^ 3 ∂law k) = 2*(∫ y, S 3 y * S 6 y ∂law k) -
    (∫ y, S 9 y ∂law k) + 3 * beta 2 (k+6) *
    (((k:ℝ)-1)*(∫ y, S 3 y ^ 2 ∂law k) + ∫ y, S 6 y ∂law k) := by
  have h := sum_rest k 2 (by norm_num : 1 ≤ 3)
  have e (y : Vec k) : ∑ i, X y i ^ 3 * restS 3 2 i y =
      S 3 y ^ 3 - 2*(S 3 y * S 6 y) + S 9 y := by
    have hh (i : Fin (k+1)) : X y i ^ 3 * restS 3 2 i y =
        X y i ^ 3 * S 3 y ^ 2 - 2*S 3 y * X y i ^ 6 + X y i ^ 9 := by
      unfold restS; ring
    simp_rw [hh]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum]
    unfold S; ring
  have d (y : Vec k) : ∑ i, restS 3 2 i y = ((k:ℝ)-1)* S 3 y ^ 2 + S 6 y := by
    have hh (i : Fin (k+1)) : restS 3 2 i y =
        S 3 y ^ 2 - 2*S 3 y * X y i ^ 3 + X y i ^ 6 := by unfold restS; ring
    simp_rw [hh]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,← Finset.mul_sum]
    simp [S]; ring
  have hi : Integrable (fun y => S 3 y * S 6 y) (law k) := by
    apply (int_S 6 k).bdd_mul (c := 1) (continuous_S 3).aestronglyMeasurable
    filter_upwards [ae_simplex] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (S_nonneg hy _)]
    exact S_unit hy (by norm_num)
  have hu := int_S_pow (by norm_num : 1 ≤ 3) 3 k
  have hv := int_S_pow (by norm_num : 1 ≤ 3) 2 k
  simp_rw [e,d] at h
  have hw : Integrable (fun y => S 3 y ^ 3 - 2 * (S 3 y * S 6 y)) (law k) := hu.sub (hi.const_mul _)
  rw [integral_add hw (int_S 9 k), integral_sub hu (hi.const_mul _),
    integral_const_mul,integral_add (hv.const_mul _) (int_S 6 k),integral_const_mul] at h
  change _ = 3 * beta 2 (k+6) * _ at h
  linarith

set_option maxHeartbeats 1000000 in
theorem moment_cube (k : ℕ) :
    (∫ y, S 3 y ^ 3 ∂law k) =
    (362880 + 12960*(k:ℝ) + 216*k*((k:ℝ)-1))/den ((k:ℝ)+1) 8 := by
  rw [moment_cube_aux,mixed_three k (by norm_num : 1 ≤ 6),moment_formula k 8,
    moment_square,moment_formula k 5,beta_two]
  norm_num [den,Nat.factorial]
  field_simp
  ring
end Ngon
