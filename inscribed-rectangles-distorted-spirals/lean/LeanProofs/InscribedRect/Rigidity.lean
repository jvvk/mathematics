import Mathlib

/-!
# The second-order identity of Section 8

With `L(y)` vertical and nearby lines spanned by `(P, 1)`, put `p = P(y + kJx)`, `q = P(y - k⁻¹Jx)`, let
`(u, v)` span `L(x)` and write `X = α(u, v)`, `Y = β(0, 1)`, where `J(a, b) = (-b, a)`.

* `membership_iff`: `Y + kJX ∈ span (p, 1)` and `Y - k⁻¹JX ∈ span (q, 1)` are the two linear equations of the
  proof of Proposition 8.5;
* `det_identity`: a nonzero solution `(α, β)` forces `(p + k²q) v + (1 + k²) p q u = 0`, equation (13);
* `scalar_of_trace`: `M A M⁻¹ = c A` with `tr A ≠ 0` forces `c = 1`;
* `commutes_J`: a real `2 × 2` matrix commuting with `a I + b J`, `b ≠ 0`, commutes with `J`, so it is
  `a' I + b' J`.
-/

namespace InscribedRect

/-- A vector `(s₁, s₂)` lies on the line spanned by `(p, 1)` iff `s₁ = p s₂`. -/
def OnLine (p s₁ s₂ : ℝ) : Prop := s₁ = p * s₂

theorem membership_iff (k p q u v α β : ℝ) :
    (OnLine p (0 * β + k * (-(α * v))) (β + k * (α * u)) ↔ -k * (v + p * u) * α - p * β = 0) ∧
    (OnLine q (0 * β - k⁻¹ * (-(α * v))) (β - k⁻¹ * (α * u)) ↔
      k⁻¹ * (v + q * u) * α - q * β = 0) := by
  unfold OnLine
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩ <;> linear_combination h

/-- Equation (13): the determinant of the two equations vanishes. -/
theorem det_identity (k p q u v α β : ℝ) (hk : k ≠ 0) (hne : (α, β) ≠ (0, 0))
    (h1 : -k * (v + p * u) * α - p * β = 0) (h2 : k⁻¹ * (v + q * u) * α - q * β = 0) :
    (p + k ^ 2 * q) * v + (1 + k ^ 2) * p * q * u = 0 := by
  have hdet : (-k * (v + p * u)) * (-q) - (-p) * (k⁻¹ * (v + q * u)) = 0 := by
    by_contra hd
    apply hne
    have hα : α = 0 := by
      have e : ((-k * (v + p * u)) * (-q) - (-p) * (k⁻¹ * (v + q * u))) * α = 0 := by
        linear_combination (-q) * h1 - (-p) * h2
      rcases mul_eq_zero.mp e with h | h
      · exact absurd h hd
      · exact h
    have hβ : β = 0 := by
      have e : ((-k * (v + p * u)) * (-q) - (-p) * (k⁻¹ * (v + q * u))) * β = 0 := by
        linear_combination (-k * (v + p * u)) * h2 - (k⁻¹ * (v + q * u)) * h1
      rcases mul_eq_zero.mp e with h | h
      · exact absurd h hd
      · exact h
    simp [hα, hβ]
  have hkk : k * k⁻¹ = 1 := mul_inv_cancel₀ hk
  linear_combination k * hdet - p * (v + q * u) * hkk

/-- If `M A M⁻¹ = c A` and `tr A ≠ 0` then `c = 1` (traces are similarity invariant). -/
theorem scalar_of_trace (M A : Matrix (Fin 2) (Fin 2) ℝ) (hM : IsUnit M.det) (c : ℝ)
    (h : M * A * M⁻¹ = c • A) (htr : A.trace ≠ 0) : c = 1 := by
  have ht : (M * A * M⁻¹).trace = A.trace := by
    rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ hM, Matrix.one_mul]
  rw [h, Matrix.trace_smul, smul_eq_mul] at ht
  have : (c - 1) * A.trace = 0 := by linarith
  rcases mul_eq_zero.mp this with h' | h'
  · linarith
  · exact absurd h' htr

/-- Multiplication by `J` on `ℝ²`. -/
def matJ : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- A matrix commuting with `a I + b J`, `b ≠ 0`, commutes with `J` and has the form `a' I + b' J`. -/
theorem commutes_J (M : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) (hb : b ≠ 0)
    (h : M * (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • matJ) =
      (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • matJ) * M) :
    M 1 1 = M 0 0 ∧ M 1 0 = -M 0 1 := by
  have e := congrArg (fun N => N 0 0) h
  have f := congrArg (fun N => N 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two, matJ, Matrix.one_apply] at e f
  constructor
  · have : b * (M 1 1 - M 0 0) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hb
    · linarith
  · have : b * (M 1 0 + M 0 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hb
    · linarith

end InscribedRect
