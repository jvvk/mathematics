import LeanProofs.HLUnimodal.Newton
import LeanProofs.HLUnimodal.Trinomial

/-!
Theorem 7.2: `∏ (A + u_i B) = Σ_{i+j=n} E_j B^j A^i`, and the coefficients of `X^{2j} (1 + X/2)^N`.
-/

open Polynomial Finset

namespace HLUnimodal

lemma E_cons_eq (a : ℝ) (u : List ℝ) (j : ℕ) :
    E (a :: u) j = E u j + a * (if j = 0 then 0 else E u (j - 1)) := by
  rcases j with _ | j
  · simp [E_cons_zero]
  · simp [E_cons_succ]

theorem prod_add_smul (A B : ℝ[X]) (u : List ℝ) :
    (u.map fun a ↦ A + C a * B).prod
      = ∑ p ∈ antidiagonal u.length, C (E u p.2) * B ^ p.2 * A ^ p.1 := by
  induction u with
  | nil => simp [E_nil]
  | cons a u ih =>
    set n := u.length with hn
    rw [List.map_cons, List.prod_cons, ih, List.length_cons]
    simp only [E_cons_eq, map_add, map_mul, add_mul, sum_add_distrib]
    have h1 : ∑ p ∈ antidiagonal (n + 1), C (E u p.2) * B ^ p.2 * A ^ p.1
        = A * ∑ p ∈ antidiagonal n, C (E u p.2) * B ^ p.2 * A ^ p.1 := by
      rw [Nat.sum_antidiagonal_succ, E_eq_zero u (n + 1) (by omega), mul_sum]
      simp only [map_zero, zero_mul, zero_add]
      apply sum_congr rfl; intro p _; ring
    have h2 : ∑ p ∈ antidiagonal (n + 1),
          C a * C (if p.2 = 0 then 0 else E u (p.2 - 1)) * B ^ p.2 * A ^ p.1
        = C a * B * ∑ p ∈ antidiagonal n, C (E u p.2) * B ^ p.2 * A ^ p.1 := by
      rw [Nat.sum_antidiagonal_succ', mul_sum]
      simp only [↓reduceIte, map_zero, mul_zero, zero_mul, zero_add, Nat.add_sub_cancel,
        Nat.succ_ne_zero]
      apply sum_congr rfl; intro p _; ring
    rw [h1, h2]

/-- `(1 + c X)^N` has coefficients `C(N, i) c^i`. -/
lemma coeff_one_add_C_mul_X_pow (c : ℝ) (N i : ℕ) :
    ((1 + C c * X) ^ N).coeff i = (N.choose i : ℝ) * c ^ i := by
  have : (1 + C c * X) ^ N = ((X + 1) ^ N).comp (C c * X) := by
    rw [pow_comp, add_comp, X_comp, one_comp, add_comm]
  rw [this, coeff_comp_C_mul_X, coeff_X_add_one_pow]; ring

/-- The coefficient of `t^k` in `t^{2j} (1 + t/2)^N`. -/
lemma coeff_term (j N k : ℕ) :
    (X ^ (2 * j) * (1 + C (1 / 2 : ℝ) * X) ^ N).coeff k
      = if 2 * j ≤ k then (N.choose (k - 2 * j) : ℝ) * (1 / 2) ^ (k - 2 * j) else 0 := by
  rw [coeff_X_pow_mul']
  split_ifs <;> simp [coeff_one_add_C_mul_X_pow]

end HLUnimodal
