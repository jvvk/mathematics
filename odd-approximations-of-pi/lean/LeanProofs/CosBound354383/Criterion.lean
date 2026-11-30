import LeanProofs.CosBound354383.Headline

/-!
# MO 354383: the Fourier-side halves of the boundedness criterion

The draft's exact criterion is `sup_n E_n < ∞ ⇔ ∑_{odd q_r} q_{r+1}/q_r³ < ∞`. Its translation into
continued fractions (the odd-only range lemma) and its necessity proof (Riesz products) are not
formalised. What is formalised are the two statements on the Fourier side that it rests on:

* `bounded_of_summable`: if `∑_m |coeff m| / |sin(m/2)| < ∞` (equivalently
  `∑_{odd j} 1/(j³ |sin(j/2)|) < ∞`), then `E_n` is bounded by that sum for every `n`;
* `coeff_bound_of_bounded`: if `E_n ≤ C` for every `n`, then `1/(j (j² - 4) |sin(j/2)|) ≤ C` for
  every odd `j ≥ 3` (Codex's bound together with the density of `n j/2` modulo `π`).
-/

open Real Finset

namespace CosBound354383

noncomputable section

/-- Sufficiency on the Fourier side: summable `|coeff m| / |sin(m/2)|` bounds every `D_n`. -/
theorem bounded_of_summable (h : Summable fun m : ℕ => |coeff m| / |sin ((m : ℝ) / 2)|)
    (n : ℕ) (θ : ℝ) : D n θ ≤ ∑' m : ℕ, |coeff m| / |sin ((m : ℝ) / 2)| := by
  have hk : ∀ k ∈ Icc 1 n, HasSum (fun m : ℕ => coeff m * cos (m * ((k : ℝ) + θ)))
      (f (k + θ) - 1 / 4) := fun k _ => hasSum_f _
  refine hasSum_le (fun m => ?_) (hasSum_sum hk) h.hasSum
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [coeff_zero]
  rw [← mul_sum, div_eq_mul_one_div]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_sum_cos_le_inv n m hm.ne' θ) (abs_nonneg _)

/-- Necessity on the Fourier side: if `E_n ≤ C` for all `n`, then for every odd `j ≥ 3`,
`1/(j (j² - 4) |sin(j/2)|) ≤ C`. -/
theorem coeff_bound_of_bounded (C : ℝ) (hC : ∀ n θ, D n θ ≤ C) (j : ℕ) (hj : 3 ≤ j)
    (hodd : Odd j) : 1 / (j * ((j : ℝ) ^ 2 - 4) * |sin ((j : ℝ) / 2)|) ≤ C := by
  have hj' : (3 : ℝ) ≤ j := by exact_mod_cast hj
  have hA : 0 < (j : ℝ) * (j ^ 2 - 4) := by nlinarith
  have hs : 0 < |sin ((j : ℝ) / 2)| := abs_pos.2 (sin_half_ne_zero j (by omega))
  have hC0 : 0 ≤ C := by simpa [D] using hC 0 0
  have hP : 0 < (j : ℝ) * (j ^ 2 - 4) * |sin ((j : ℝ) / 2)| := mul_pos hA hs
  by_contra hcon
  push Not at hcon
  rw [lt_div_iff₀ hP] at hcon
  obtain ⟨n, -, hn⟩ := exists_sin_gt j (by omega)
    (C * ((j : ℝ) * (j ^ 2 - 4) * |sin ((j : ℝ) / 2)|)) (by positivity) hcon
  have := lower_bound n j hj hodd C (hC n)
  rw [div_le_iff₀ hP] at this
  linarith

end

end CosBound354383
