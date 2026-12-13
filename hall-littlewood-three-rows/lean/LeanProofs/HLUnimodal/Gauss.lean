import LeanProofs.HLUnimodal.Circle

/-!
**Corollary 7.3.** For `k ≤ N` the Gaussian polynomial `[N, k]_q` is log-concave at `q = 1 + t`.
Its coefficients are nonnegative and `[N, k] ∏_{i<k} (1 - q^{i+1}) = ∏_{i<k} (1 - q^{N-i})`, so
every root is a root of unity; then Theorem 7.2.
This file proves the inequalities (`LCIneq`); `Report.lean` adds nonnegativity and states the result
in the paper's form.
-/

open Polynomial Finset

namespace HLUnimodal

lemma gauss_zero_succ (k : ℕ) : gauss 0 (k + 1) = 0 := by rw [gauss]
lemma gauss_succ_succ (n k : ℕ) : gauss (n + 1) (k + 1) = gauss n k + X ^ (k + 1) *
    gauss n (k + 1) := by
  rw [gauss]
lemma gauss_n_zero (n : ℕ) : gauss n 0 = 1 := by cases n <;> rw [gauss]

lemma gauss_coeff_nonneg : ∀ (n k i : ℕ), 0 ≤ (gauss n k).coeff i := by
  intro n
  induction n with
  | zero => intro k i; rcases k with _ | k <;>
      simp [gauss_n_zero, gauss_zero_succ, coeff_one]; split_ifs <;> norm_num
  | succ n ih =>
    intro k i
    rcases k with _ | k
    · rw [gauss_n_zero, coeff_one]; split_ifs <;> norm_num
    · rw [gauss_succ_succ, coeff_add, coeff_X_pow_mul']
      apply add_nonneg (ih k i)
      split_ifs
      · exact ih (k + 1) _
      · exact le_rfl

lemma gauss_coeff_zero : ∀ (n k : ℕ), k ≤ n → (gauss n k).coeff 0 = 1 := by
  intro n
  induction n with
  | zero => intro k hk; rw [Nat.le_zero.mp hk, gauss_n_zero]; simp
  | succ n ih =>
    intro k hk
    rcases k with _ | k
    · rw [gauss_n_zero]; simp
    · rw [gauss_succ_succ, coeff_add, coeff_X_pow_mul', ih k (by omega),
        ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero]

/-- `[n, k] ∏_{i<k} (1 - q^{i+1}) = ∏_{i<k} (1 - q^{n-i})`. -/
theorem gauss_mul_prod : ∀ (n k : ℕ),
    gauss n k * ∏ i ∈ range k, (1 - X ^ (i + 1)) = ∏ i ∈ range k, (1 - X ^ (n - i) : ℝ[X]) := by
  intro n
  induction n with
  | zero =>
    intro k
    rcases k with _ | k
    · simp [gauss_n_zero]
    · rw [gauss_zero_succ, zero_mul, prod_range_succ']; simp
  | succ n ih =>
    intro k
    rcases k with _ | k
    · simp [gauss_n_zero]
    · have e1 : gauss n k * ∏ i ∈ range (k + 1), (1 - X ^ (i + 1) : ℝ[X])
          = (gauss n k * ∏ i ∈ range k, (1 - X ^ (i + 1))) * (1 - X ^ (k + 1)) := by
        rw [prod_range_succ]; ring
      have e2 : X ^ (k + 1) * gauss n (k + 1) * ∏ i ∈ range (k + 1), (1 - X ^ (i + 1) : ℝ[X])
          = X ^ (k + 1) * (gauss n (k + 1) * ∏ i ∈ range (k + 1), (1 - X ^ (i + 1))) := by ring
      rw [gauss_succ_succ, add_mul, e1, e2, ih k, ih (k + 1)]
      rw [prod_range_succ' (fun i ↦ (1 - X ^ (n + 1 - i) : ℝ[X])) k,
          prod_range_succ (fun i ↦ (1 - X ^ (n - i) : ℝ[X])) k]
      simp only [Nat.sub_zero, show ∀ i, n + 1 - (i + 1) = n - i from fun i ↦ by omega]
      rcases le_or_gt k n with hk | hk
      · have : X ^ (k + 1) * X ^ (n - k) = (X ^ (n + 1) : ℝ[X]) := by
          rw [← pow_add]; congr 1; omega
        linear_combination (-(∏ i ∈ range k, (1 - X ^ (n - i) : ℝ[X]))) * this
      · -- the factor i = n of ∏_{i<k} (1 - X^{n-i}) is 1 - X^0 = 0
        have hz : ∏ i ∈ range k, (1 - X ^ (n - i) : ℝ[X]) = 0 :=
          prod_eq_zero (mem_range.mpr hk) (by simp)
        rw [hz]; ring

theorem gauss_roots (N k : ℕ) (hk : k ≤ N) (z : ℂ) (hz : aeval z (gauss N k) = 0) : ‖z‖ = 1 := by
  have h := congrArg (aeval z) (gauss_mul_prod N k)
  rw [map_mul, hz, zero_mul, map_prod] at h
  obtain ⟨i, hi, hi0⟩ := prod_eq_zero_iff.mp h.symm
  simp only [map_sub, map_one, map_pow, aeval_X, sub_eq_zero] at hi0
  have hm : N - i ≠ 0 := by simp at hi; omega
  have := congrArg norm hi0
  rw [norm_one, norm_pow] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) hm).mp this.symm

/-- `[N, k] ≠ 0` for `k ≤ N` (its constant term is `1`). -/
lemma gauss_ne_zero (N k : ℕ) (hk : k ≤ N) : gauss N k ≠ 0 := by
  intro h; have := gauss_coeff_zero N k hk; rw [h, coeff_zero] at this; exact zero_ne_one this

/-- **Corollary 7.3**, the inequalities: `[N, k]` at `q = 1 + t` satisfies `LCIneq`
(`Report.gauss_logConcave` adds nonnegativity). -/
theorem gauss_lcIneq (N k : ℕ) (hk : k ≤ N) : LCIneq ((gauss N k).comp (1 + X)) :=
  (circle_lcIneq _ (gauss_ne_zero N k hk) (gauss_coeff_nonneg N k) (gauss_roots N k hk)).2

/-- The definition is the Gaussian polynomial: `[4, 2] = 1 + q + 2q^2 + q^3 + q^4` (Example 7.6). -/
example : gauss 4 2 = 1 + X + 2 * X ^ 2 + X ^ 3 + X ^ 4 := by
  simp only [gauss_succ_succ, gauss_n_zero, gauss_zero_succ]; ring

end HLUnimodal
