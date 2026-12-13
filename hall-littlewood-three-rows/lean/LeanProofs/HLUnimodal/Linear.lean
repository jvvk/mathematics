import LeanProofs.HLUnimodal.Expansion

/-!
Theorem 7.2, two small facts.
* A log-concave coefficient sequence without internal zeros stays log-concave after multiplying by
  `1 + c t`, `c ≥ 0` (the case of (P1) the proof needs; proved, not cited).
* With all `u_i = v`, `E_j = C(n, j) v^j`.
-/

open Polynomial Finset

namespace HLUnimodal

lemma coeff_one_add_C_mul_X_mul (c : ℝ) (f : ℝ[X]) (k : ℕ) :
    ((1 + C c * X) * f).coeff (k + 1) = f.coeff (k + 1) + c * f.coeff k := by
  rw [add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul]

lemma coeff_one_add_C_mul_X_mul_zero (c : ℝ) (f : ℝ[X]) :
    ((1 + C c * X) * f).coeff 0 = f.coeff 0 := by
  rw [add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul]; simp

theorem logConcave_linear_mul (c : ℝ) (hc : 0 ≤ c) (f : ℝ[X]) (hf : ULC f.coeff) :
    LCIneq ((1 + C c * X) * f) := by
  intro k
  rcases k with _ | k
  · rw [coeff_one_add_C_mul_X_mul_zero, coeff_one_add_C_mul_X_mul, coeff_one_add_C_mul_X_mul]
    have l := hf.lc 0
    have h0 := hf.nonneg 0; have h1 := hf.nonneg 1
    nlinarith [mul_nonneg hc (mul_nonneg h0 h1), mul_nonneg (sq_nonneg c) (sq_nonneg (f.coeff 0))]
  · rw [coeff_one_add_C_mul_X_mul, coeff_one_add_C_mul_X_mul, show k + 1 + 2 = k + 2 + 1 by ring,
      coeff_one_add_C_mul_X_mul, show k + 1 + 1 = k + 2 by ring]
    have l0 := hf.lc k
    have l1 := hf.lc (k + 1)
    have st := hf.strong k
    simp only [show k + 1 + 2 = k + 3 by ring, show k + 1 + 1 = k + 2 by ring] at l1 st
    nlinarith [mul_le_mul_of_nonneg_left l0 (sq_nonneg c), mul_le_mul_of_nonneg_left st hc]

lemma E_replicate (v : ℝ) (n j : ℕ) : E (List.replicate n v) j = (n.choose j : ℝ) * v ^ j := by
  induction n generalizing j with
  | zero => rcases j with _ | j <;> simp [E_nil]
  | succ n ih =>
    rw [List.replicate_succ]
    rcases j with _ | j
    · rw [E_cons_zero, ih]; simp
    · rw [E_cons_succ, ih, ih, Nat.choose_succ_succ', Nat.cast_add]; ring

lemma A_pos_all (γ : ℝ) (hγ : 0 < γ) (m : ℕ) (hm : 1 ≤ m) (j : ℕ) (hj : j ≤ 2 * m) :
    0 < A γ m j := by
  rcases le_or_gt j m with h | h
  · rcases j with _ | j
    · rw [A_zero]; exact one_pos
    · exact (A_pos γ hγ m hm j h).2
  · obtain ⟨j', rfl⟩ : ∃ j', j = 2 * m - j' := ⟨2 * m - j, by omega⟩
    rw [A_sym γ hγ.ne' m j' (by omega)]
    have : j' + 1 ≤ m := by omega
    exact mul_pos (pow_pos hγ _) (A_pos γ hγ m hm j' this).1

lemma A_eq_zero (γ : ℝ) (m j : ℕ) (hj : 2 * m < j) : A γ m j = 0 :=
  coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_pow_le_of_le m (natDegree_tri_le γ)) (by omega))

theorem tri_pow_ULC (m : ℕ) (hm : 1 ≤ m) (γ : ℝ) (hγ : 0 < γ) (hγm : γ ≤ (m + 1) / 2) :
    ULC (tri γ ^ m).coeff := by
  refine ⟨A_zero γ m, fun j ↦ ?_, trinomial_lcIneq m hm γ hγ hγm, fun j hj ↦ ?_⟩
  · rcases le_or_gt j (2 * m) with h | h
    · exact (A_pos_all γ hγ m hm j h).le
    · exact (A_eq_zero γ m j h).ge
  · have : j + 1 ≤ 2 * m := by
      by_contra hc
      have := A_eq_zero γ m (j + 1) (by omega)
      simp only [A] at this; linarith
    exact A_pos_all γ hγ m hm j (by omega)

end HLUnimodal
