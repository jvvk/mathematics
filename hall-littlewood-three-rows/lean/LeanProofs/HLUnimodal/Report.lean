import LeanProofs.HLUnimodal.Gauss

/-!
# Section 7 of the paper: the three formalised statements

`LogConcave` is the paper's notion (nonnegative coefficients with `c_r^2 ≥ c_{r-1} c_{r+1}`,
`Defs.lean`). The proofs in the other files establish the inequalities (`LCIneq`); this file adds
the nonnegativity and states each result as the paper does.

* Lemma 7.4: `trinomial_logConcave`.
* Theorem 7.2: `circle_logConcave`.
* Corollary 7.3: `gauss_logConcave`.
-/

open Polynomial

namespace HLUnimodal

/-- **Lemma 7.4.** For an integer `m ≥ 1` and `0 < γ ≤ (m+1)/2`, `(1 + t + γ t^2)^m` is
log-concave. -/
theorem trinomial_logConcave (m : ℕ) (hm : 1 ≤ m) (γ : ℝ) (hγ : 0 < γ)
    (hγm : γ ≤ (m + 1) / 2) : LogConcave ((1 + X + C γ * X ^ 2) ^ m) := by
  refine ⟨fun j ↦ ?_, trinomial_lcIneq m hm γ hγ hγm⟩
  change 0 ≤ A γ m j
  rcases le_or_gt j (2 * m) with h | h
  · exact (A_pos_all γ hγ m hm j h).le
  · rw [A_eq_zero γ m j h]

/-- **Theorem 7.2.** Let `W ≠ 0` be a real polynomial with nonnegative coefficients whose complex
roots all have modulus `1`. Then `W(1+t)` has positive coefficients in degrees `0, …, deg W` and is
log-concave. -/
theorem circle_logConcave (W : ℝ[X]) (hW : W ≠ 0) (hpos : ∀ i, 0 ≤ W.coeff i)
    (hroots : ∀ z : ℂ, aeval z W = 0 → ‖z‖ = 1) :
    (∀ s ≤ W.natDegree, 0 < (W.comp (1 + X)).coeff s) ∧ LogConcave (W.comp (1 + X)) := by
  obtain ⟨h1, h2⟩ := circle_lcIneq W hW hpos hroots
  refine ⟨h1, fun s ↦ ?_, h2⟩
  rcases le_or_gt s W.natDegree with h | h
  · exact (h1 s h).le
  · have hd : (W.comp (1 + X)).natDegree ≤ W.natDegree := by
      have h1X : (1 + X : ℝ[X]).natDegree = 1 := by
        rw [add_comm, ← C_1, natDegree_X_add_C]
      have := natDegree_comp_le (p := W) (q := (1 + X : ℝ[X]))
      rwa [h1X, mul_one] at this
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt h)]

/-- **Corollary 7.3.** For `k ≤ N` the Gaussian polynomial `[N, k]_q` is log-concave at
`q = 1 + t`. -/
theorem gauss_logConcave (N k : ℕ) (hk : k ≤ N) : LogConcave ((gauss N k).comp (1 + X)) :=
  (circle_logConcave _ (gauss_ne_zero N k hk) (gauss_coeff_nonneg N k) (gauss_roots N k hk)).2

/-- `LogConcave` includes nonnegativity: `1 - t + t^2` satisfies the inequalities but is not
log-concave. -/
example : LCIneq (1 - X + X ^ 2 : ℝ[X]) ∧ ¬ LogConcave (1 - X + X ^ 2 : ℝ[X]) := by
  refine ⟨fun r ↦ ?_, fun h ↦ ?_⟩
  · rcases r with _ | _ | r <;> simp [coeff_one, coeff_X, coeff_X_pow]
  · have := h.1 1
    simp [coeff_one, coeff_X, coeff_X_pow] at this
    norm_num at this

#print axioms HLUnimodal.trinomial_logConcave
#print axioms HLUnimodal.circle_logConcave
#print axioms HLUnimodal.gauss_logConcave

end HLUnimodal
