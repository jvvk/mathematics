import Mathlib
import LeanProofs.Staircase.LargeFreq

/-!
# Theorem `thm:cf` (CF10)

For every `n ≥ 1` and `|θ| ≤ π`, the area `J` of a uniform Dyck path of semilength `n` satisfies
  `|E e^{iθJ}| ≤ C₁ exp(-c₁ n |θ|^{2/3})`,  `C₁ = 2^{25}`, `c₁ = 2^{-(E+13)}`, `E = 337 + 48 · 2^{24}`,
in the counting form `‖∑_{DL n} e^{iθJ}‖ ≤ C₁ exp(-c₁ n |θ|^{2/3}) · #DL n`. Here `DL n` is the set of Dyck words
of length `2n` and `J = n² - W` their area (`ListSwap.J`).
-/

open Finset Complex Staircase.ListSwap Staircase.Useful

namespace Staircase.CFBound

/-- Conjugation: the bound at `-θ` is the bound at `θ`. -/
lemma norm_neg (n : ℕ) (θ : ℝ) :
    ‖∑ l ∈ QCompare.DL n, Complex.exp ((-θ * J n l : ℝ) * I)‖ =
      ‖∑ l ∈ QCompare.DL n, Complex.exp ((θ * J n l : ℝ) * I)‖ := by
  rw [← Complex.norm_conj, map_sum]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1; push_cast; ring

lemma norm_le_card (n : ℕ) (θ : ℝ) :
    ‖∑ l ∈ QCompare.DL n, Complex.exp ((θ * J n l : ℝ) * I)‖ ≤ (QCompare.DL n).card := by
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  rw [sum_congr rfl (fun l _ => Complex.norm_exp_ofReal_mul_I (θ * J n l))]
  simp

lemma c1_small : (2 : ℝ) ^ (-((E : ℤ) + 13)) * 4 ≤ 2 ^ (-(96 : ℤ)) := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
  apply zpow_le_zpow_right₀ (by norm_num)
  unfold E rU; push_cast

/-- **Theorem `thm:cf`.** -/
theorem cf_bound (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) (hθ : |θ| ≤ Real.pi) :
    ‖∑ l ∈ QCompare.DL n, Complex.exp ((θ * J n l : ℝ) * I)‖ ≤
      2 ^ 25 * Real.exp (-((2 : ℝ) ^ (-((E : ℤ) + 13)) * n * |θ| ^ ((2 : ℝ) / 3))) * (QCompare.DL n).card := by
  -- reduce to `θ ≥ 0`
  wlog hpos : 0 ≤ θ generalizing θ
  · have h := this (-θ) (by rwa [abs_neg]) (by linarith)
    rw [norm_neg, abs_neg] at h
    exact h
  rw [abs_of_nonneg hpos] at hθ ⊢
  obtain ⟨c₁, hc₁⟩ : ∃ c : ℝ, c = (2 : ℝ) ^ (-((E : ℤ) + 13)) := ⟨_, rfl⟩
  rw [← hc₁]
  have hc0 : 0 < c₁ := by rw [hc₁]; positivity
  have hc4 : c₁ * 4 ≤ 2 ^ (-(96 : ℤ)) := by rw [hc₁]; exact c1_small
  have hDL : (0 : ℝ) ≤ (QCompare.DL n).card := Nat.cast_nonneg _
  have hθp : 0 ≤ θ ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hpos _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- the trivial range
  by_cases htriv : (n : ℝ) * θ ^ ((2 : ℝ) / 3) < 2 ^ 12
  · refine (norm_le_card n θ).trans ?_
    have h12 : c₁ * n * θ ^ ((2 : ℝ) / 3) ≤ 1 := by
      have : c₁ * 2 ^ 12 ≤ 1 := by
        have h96 : (2 : ℝ) ^ (-(96 : ℤ)) * 2 ^ 12 ≤ 4 := by norm_num
        nlinarith
      nlinarith
    have he : Real.exp (-1) ≤ Real.exp (-(c₁ * n * θ ^ ((2 : ℝ) / 3))) := Real.exp_le_exp.2 (by linarith)
    have he1 : (1 : ℝ) ≤ 2 ^ 25 * Real.exp (-1) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos 1), one_mul]
      have := Real.exp_one_lt_d9; linarith
    nlinarith
  push_neg at htriv
  have hθ0 : 0 < θ := by
    rcases hpos.lt_or_eq with h | h
    · exact h
    · subst h; rw [Real.zero_rpow (by norm_num), mul_zero] at htriv; linarith [show (0 : ℝ) < 2 ^ 12 by positivity]
  by_cases hsmall : θ < (2 : ℝ) ^ (-(44 : ℤ))
  · -- small frequencies
    have h := SmallFreq.small_freq n θ hθ0 hsmall htriv
    rw [← hc₁] at h
    refine h.trans ?_
    have h34 : (34 : ℝ) ≤ 2 ^ 25 := by norm_num
    have he := (Real.exp_pos (-(c₁ * n * θ ^ ((2 : ℝ) / 3)))).le
    have hp := mul_nonneg he hDL
    nlinarith
  · -- large frequencies
    push_neg at hsmall
    have hθ4 : θ ^ ((2 : ℝ) / 3) ≤ 4 := by
      have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
      calc θ ^ ((2 : ℝ) / 3) ≤ 4 ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow hpos (by linarith) (by norm_num)
        _ ≤ 4 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := Real.rpow_one 4
    have hn8 : 8 ≤ n := by
      have : (2 : ℝ) ^ 12 ≤ n * 4 := le_trans htriv (by nlinarith)
      have : (8 : ℝ) ≤ n := by nlinarith
      exact_mod_cast this
    have h := LargeFreq.large_freq n hn8 θ hsmall hθ
    refine h.trans ?_
    have hk : c₁ * n * θ ^ ((2 : ℝ) / 3) ≤ (2 : ℝ) ^ (-(96 : ℤ)) * n := by
      have h1 : c₁ * θ ^ ((2 : ℝ) / 3) ≤ (2 : ℝ) ^ (-(96 : ℤ)) :=
        (mul_le_mul_of_nonneg_left hθ4 hc0.le).trans hc4
      have h2 := mul_le_mul_of_nonneg_left h1 hn0
      calc c₁ * n * θ ^ ((2 : ℝ) / 3) = n * (c₁ * θ ^ ((2 : ℝ) / 3)) := by ring
        _ ≤ n * (2 : ℝ) ^ (-(96 : ℤ)) := h2
        _ = (2 : ℝ) ^ (-(96 : ℤ)) * n := by ring
    have hk2 : (2 : ℝ) ^ (-(96 : ℤ)) * n ≤ n / 128 := by
      have : (2 : ℝ) ^ (-(96 : ℤ)) ≤ 1 / 128 := by norm_num
      nlinarith
    have e1 : Real.exp (-((2 : ℝ) ^ (-(96 : ℤ)) * n)) ≤ Real.exp (-(c₁ * n * θ ^ ((2 : ℝ) / 3))) :=
      Real.exp_le_exp.2 (by linarith)
    have e2 : Real.exp (-(n / 128 : ℝ)) ≤ Real.exp (-(c₁ * n * θ ^ ((2 : ℝ) / 3))) :=
      Real.exp_le_exp.2 (by linarith)
    have he := (Real.exp_pos (-(c₁ * n * θ ^ ((2 : ℝ) / 3)))).le
    have : (Real.exp (-((2 : ℝ) ^ (-(96 : ℤ)) * n)) + 2 ^ 19 * Real.exp (-(n / 128))) ≤
        2 ^ 25 * Real.exp (-(c₁ * n * θ ^ ((2 : ℝ) / 3))) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hDL

end Staircase.CFBound
