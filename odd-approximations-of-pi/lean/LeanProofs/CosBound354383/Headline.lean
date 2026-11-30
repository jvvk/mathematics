import LeanProofs.CosBound354383.UpperBound
import LeanProofs.CosBound354383.LowerBound

/-!
# MO 354383: headline consequences

* `exists_sin_gt`: for odd `j` and `ρ < 1` some `n ≥ 1` has `|sin(nj/2)| > ρ` (Kronecker density of
  `ℤ (j/2) + ℤ π`, from the irrationality of `π`).
* `fails_of_small_sin`: if an odd `j ≥ 3` has `2 j (j² - 4) |sin(j/2)| < 1`, the question's
  inequality fails for some `n`.
* `fails_of_approx`: the draft's form. If an odd `q ≥ 3` and an integer `p` satisfy
  `|q/(2π) - p| < 1/Q` with `Q ≥ 2π q (q² - 4)`, the inequality fails for some `n`. For a convergent
  `p_r/q_r` of `1/(2π)` the hypothesis `|q_r/(2π) - p_r| < 1/q_{r+1}` is the standard
  continued-fraction estimate, cited, not formalised.
-/

open Real Finset

namespace CosBound354383

noncomputable section

/-- Density: for odd `j` and `ρ < 1`, some `n ≥ 1` has `ρ < |sin(n j/2)|`. -/
theorem exists_sin_gt (j : ℕ) (hj : j ≠ 0) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) :
    ∃ n : ℕ, 1 ≤ n ∧ ρ < |sin (n * j / 2)| := by
  have hirr : Irrational ((j / 2 : ℝ) / π) := by
    have := irrational_pi.inv.ratCast_mul (q := (j : ℚ) / 2) (by positivity)
    convert this using 1
    push_cast; ring
  have hd := dense_addSubgroupClosure_pair_iff.2 hirr
  have hU : IsOpen {x : ℝ | ρ < |sin x|} := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨y, hy, hyU⟩ := hd.exists_mem_open hU ⟨π / 2, by simp [sin_pi_div_two, hρ]⟩
  obtain ⟨m, l, rfl⟩ := AddSubgroup.mem_closure_pair.1 hy
  simp only [zsmul_eq_mul, Set.mem_ofPred_eq] at hyU
  have hsin : |sin (m * (j / 2 : ℝ) + l * π)| = |sin (m * (j / 2 : ℝ))| := by
    rw [sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hsin] at hyU
  have hm : m ≠ 0 := by rintro rfl; simp at hyU; linarith
  refine ⟨m.natAbs, by omega, ?_⟩
  have key : |sin ((m.natAbs : ℝ) * j / 2)| = |sin (m * (j / 2 : ℝ))| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    rcases abs_cases (m : ℝ) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · rw [mul_div_assoc]
    · rw [show -(m : ℝ) * j / 2 = -(m * (j / 2)) by ring, sin_neg, abs_neg]
  rw [key]; exact hyU

/-- If an odd `j ≥ 3` has `2 j (j² - 4) |sin(j/2)| < 1`, the question's inequality fails at some
`n`. -/
theorem fails_of_small_sin (j : ℕ) (hj : 3 ≤ j) (hodd : Odd j)
    (h : 2 * j * ((j : ℝ) ^ 2 - 4) * |sin ((j : ℝ) / 2)| < 1) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ x : ℕ → ℝ, (∀ k ∈ Icc 1 n, 0 < x k) ∧
      (2 + n / 4) * ∑ k ∈ Icc 1 n, x k ^ 2 < ‖Z n x‖ ^ 2 := by
  have hj' : (3 : ℝ) ≤ j := by exact_mod_cast hj
  have hA : 0 < (j : ℝ) * (j ^ 2 - 4) := by nlinarith
  have hs : 0 < |sin ((j : ℝ) / 2)| := abs_pos.2 (sin_half_ne_zero j (by omega))
  have h4 : (0 : ℝ) ≤ 2 * j * ((j : ℝ) ^ 2 - 4) := by nlinarith
  obtain ⟨n, hn, hgt⟩ := exists_sin_gt j (by omega)
    (2 * j * ((j : ℝ) ^ 2 - 4) * |sin ((j : ℝ) / 2)|) (mul_nonneg h4 (abs_nonneg _)) h
  refine ⟨n, hn, ?_⟩
  by_contra hcon
  push Not at hcon
  have hD : ∀ θ, D n θ ≤ 2 := (question_iff n).1 fun x hx => hcon x hx
  have hlb := lower_bound n j hj hodd 2 hD
  rw [div_le_iff₀ (mul_pos hA hs)] at hlb
  linarith

/-- The draft's form: an odd `q ≥ 3` with `|q/(2π) - p| < 1/Q` and `Q ≥ 2π q (q² - 4)` makes the
inequality fail for some `n`. -/
theorem fails_of_approx (q : ℕ) (p : ℤ) (Q : ℝ) (hq : 3 ≤ q) (hodd : Odd q) (hQ0 : 0 < Q)
    (happrox : |(q : ℝ) / (2 * π) - p| < 1 / Q) (hQ : 2 * π * q * ((q : ℝ) ^ 2 - 4) ≤ Q) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ x : ℕ → ℝ, (∀ k ∈ Icc 1 n, 0 < x k) ∧
      (2 + n / 4) * ∑ k ∈ Icc 1 n, x k ^ 2 < ‖Z n x‖ ^ 2 := by
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hA : 0 < (q : ℝ) * (q ^ 2 - 4) := by nlinarith
  refine fails_of_small_sin q hq hodd ?_
  have hsin : |sin ((q : ℝ) / 2)| ≤ π * |(q : ℝ) / (2 * π) - p| := by
    have : sin ((q : ℝ) / 2) = (-1) ^ p * sin ((q : ℝ) / 2 - p * π) := by
      rw [sin_sub_int_mul_pi, ← mul_assoc, ← mul_zpow, show ((-1 : ℝ) * -1) = 1 by norm_num,
        one_zpow, one_mul]
    rw [this, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    refine abs_sin_le_abs.trans (le_of_eq ?_)
    rw [show (q : ℝ) / 2 - p * π = π * ((q : ℝ) / (2 * π) - p) by field_simp, abs_mul,
      abs_of_pos pi_pos]
  have h1 : π * |(q : ℝ) / (2 * π) - p| < π / Q := by
    rw [show π / Q = π * (1 / Q) by ring]; exact mul_lt_mul_of_pos_left happrox pi_pos
  have hB : 0 < 2 * q * ((q : ℝ) ^ 2 - 4) := by nlinarith
  have h2 : π / Q ≤ 1 / (2 * q * ((q : ℝ) ^ 2 - 4)) := by
    rw [div_le_div_iff₀ hQ0 hB]; nlinarith [pi_pos]
  have h3 : |sin ((q : ℝ) / 2)| < 1 / (2 * q * ((q : ℝ) ^ 2 - 4)) := by linarith
  rw [lt_div_iff₀ hB] at h3
  linarith

end

end CosBound354383
