import Mathlib

/-!
# The summation step at the end of the proof of Theorem 1.6

If the durations `τ n > 0` satisfy `limsup τ (n+1) / τ n ≤ 1`, stated as: for every `ε > 0` eventually
`τ (n+1) ≤ e^ε τ n`, then `∑ (τ n + 1) e^{-c n}` converges for every `c > 0`. In the paper this bounds
`∑ r(j)^p` by `Λ^p ∑ (τ_n + 1) e^{-p n β / 2}`.
-/

namespace InscribedRect

theorem summable_of_ratio (τ : ℕ → ℝ) (hpos : ∀ n, 0 < τ n)
    (hratio : ∀ ε > 0, ∃ N, ∀ n ≥ N, τ (n + 1) ≤ Real.exp ε * τ n) (c : ℝ) (hc : 0 < c) :
    Summable (fun n : ℕ => (τ n + 1) * Real.exp (-c * n)) := by
  obtain ⟨N, hN⟩ := hratio (c / 2) (by linarith)
  have hb : ∀ k : ℕ, τ (N + k) ≤ τ N * Real.exp (c / 2 * k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc τ (N + (k + 1)) = τ ((N + k) + 1) := by rw [Nat.add_assoc]
        _ ≤ Real.exp (c / 2) * τ (N + k) := hN _ (by omega)
        _ ≤ Real.exp (c / 2) * (τ N * Real.exp (c / 2 * k)) := by gcongr
        _ = τ N * Real.exp (c / 2 * ((k + 1 : ℕ) : ℝ)) := by
          push_cast
          rw [mul_add, mul_one, Real.exp_add]
          ring
  rw [← summable_nat_add_iff N]
  have hgeom : Summable (fun k : ℕ => (τ N + 1) * Real.exp (-(c / 2)) ^ k) := by
    apply Summable.mul_left
    apply summable_geometric_of_lt_one (Real.exp_pos _).le
    rw [show (1 : ℝ) = Real.exp 0 from Real.exp_zero.symm]
    exact Real.exp_lt_exp.mpr (by linarith)
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hgeom
  · have := hpos (k + N)
    positivity
  · have hτ := hb k
    rw [Nat.add_comm] at hτ
    have e1 : Real.exp (-(c / 2)) ^ k = Real.exp (-(c / 2) * k) := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [e1]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hE1 : 1 ≤ Real.exp (c / 2 * k) := Real.one_le_exp (by positivity)
    have hdecomp : Real.exp (-c * ((k + N : ℕ) : ℝ)) =
        Real.exp (-(c / 2) * k) * Real.exp (-(c / 2) * k) * Real.exp (-c * N) := by
      rw [← Real.exp_add, ← Real.exp_add]; push_cast; ring_nf
    have hEN : Real.exp (-c * N) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith
    have hprod : Real.exp (c / 2 * k) * Real.exp (-(c / 2) * k) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    rw [hdecomp]
    have hpos1 : 0 < Real.exp (-(c / 2) * k) := Real.exp_pos _
    have hpos2 : 0 < Real.exp (-c * N) := Real.exp_pos _
    have hτN : 0 < τ N := hpos N
    calc (τ (k + N) + 1) * (Real.exp (-(c / 2) * k) * Real.exp (-(c / 2) * k) * Real.exp (-c * N))
        ≤ (τ N * Real.exp (c / 2 * k) + Real.exp (c / 2 * k)) *
            (Real.exp (-(c / 2) * k) * Real.exp (-(c / 2) * k) * 1) := by
          gcongr
      _ = (τ N + 1) * Real.exp (-(c / 2) * k) := by
          have : (τ N * Real.exp (c / 2 * k) + Real.exp (c / 2 * k)) * (Real.exp (-(c / 2) * k) *
              Real.exp (-(c / 2) * k) * 1) =
              (τ N + 1) * (Real.exp (c / 2 * k) * Real.exp (-(c / 2) * k)) * Real.exp (-(c / 2) * k) := by
            ring
          rw [this, hprod, mul_one]

end InscribedRect
