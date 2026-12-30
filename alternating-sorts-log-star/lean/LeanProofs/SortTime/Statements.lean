import LeanProofs.SortTime.Limit

/-! The convergence-time estimates for uniformly sampled square matrices.
The definitions in the statement contract are imported from LeanProofs.SortTime.Definitions. -/

namespace SortTime

open Finset

/-- Main theorem (stronger form): `E |T(A_n) - 2 log* n| = O(1)`. -/
theorem mean_abs_dev_bounded :
    ∃ C : ℝ, ∀ n : ℕ,
      (∑ A : Mat n n, |(T A : ℝ) - 2 * logStar n|) / 2 ^ (n * n) ≤ C := by
  exact mean_abs_dev_of_detection detection_rate

/-- Corollary: `μ_n = 2 log* n + O(1)`. -/
theorem mu_eq_two_logStar_add_O_one :
    ∃ C : ℝ, ∀ n : ℕ, |mu n - 2 * logStar n| ≤ C := by
  obtain ⟨C, hC⟩ := mean_abs_dev_bounded
  refine ⟨C, fun n => ?_⟩
  have hpos : (0 : ℝ) < 2 ^ (n * n) := by positivity
  have hcard : (Fintype.card (Mat n n) : ℝ) = 2 ^ (n * n) := by
    simp [Mat, Fintype.card_bool, Fintype.card_fin, ← pow_mul]
  have key : mu n - 2 * logStar n =
      (∑ A : Mat n n, ((T A : ℝ) - 2 * logStar n)) / 2 ^ (n * n) := by
    rw [mu, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    field_simp
  rw [key, abs_div, abs_of_pos hpos]
  calc |∑ A : Mat n n, ((T A : ℝ) - 2 * logStar n)| / 2 ^ (n * n)
      ≤ (∑ A : Mat n n, |(T A : ℝ) - 2 * logStar n|) / 2 ^ (n * n) := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ C := hC n

end SortTime
