import LeanProofs.ArrowCompanion.Fix

/-!
# The two arrow patterns of Theorem 2, on the literal definition

An occurrence of `(ν; b→c)` in `π` is a triple of values `X₁ < X₂ < X₃` with `X_{ν₁}` left of `X_{ν₂}` and
`θ⁻¹(π)(X_b) = X_c` (Berman-Tenner; Zhou-Yu, arXiv 2609.29392, Section 1). Positions `a, b, c` below hold
`X₁, X₂, X₃`.

* `(12; 3→3)`: `X₁` left of `X₂`, and `X₃` is a fixed point of `θ⁻¹(π)`.
* `(23; 1→1)`: `X₂` left of `X₃`, and `X₁` is a fixed point of `θ⁻¹(π)`.
-/

open Finset Arrow32

namespace ArrowCompanion

/-- `p` (length `n`) contains `(12; 3→3)`. -/
def C12 (p : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ a < n, ∃ b < n, ∃ c < n, a < b ∧ p a < p b ∧ p b < p c ∧ Fx p n c

/-- `p` (length `n`) contains `(23; 1→1)`. -/
def C23 (p : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ a < n, ∃ b < n, ∃ c < n, b < c ∧ p a < p b ∧ p b < p c ∧ Fx p n a

instance (p : ℕ → ℕ) (n : ℕ) : Decidable (C12 p n) := by unfold C12; infer_instance
instance (p : ℕ → ℕ) (n : ℕ) : Decidable (C23 p n) := by unfold C23; infer_instance

/-- `θ⁻¹(π)` has no fixed point. -/
def NoFix (p : ℕ → ℕ) (n : ℕ) : Prop := ∀ i < n, ¬ Fx p n i

instance (p : ℕ → ℕ) (n : ℕ) : Decidable (NoFix p n) := by unfold NoFix; infer_instance

/-- The avoiders of `(12; 3→3)` among the permutations of `{0, …, n-1}`. -/
def av12 (n : ℕ) : List (List ℕ) := (List.range n).permutations.filter fun π => ¬ C12 (gd π) π.length

/-- The avoiders of `(23; 1→1)` among the permutations of `{0, …, n-1}`. -/
def av23 (n : ℕ) : List (List ℕ) := (List.range n).permutations.filter fun π => ¬ C23 (gd π) π.length

/-- `123`: `θ⁻¹ = (1)(2)(3)`; `3` is fixed with `1` before `2`, and `1` is fixed with `2` before `3`.
`213`: `θ⁻¹ = (21)(3)`, `3` fixed but `2` before `1`: avoids `(12; 3→3)`; `1` is not fixed. -/
example : C12 (gd [0, 1, 2]) 3 ∧ C23 (gd [0, 1, 2]) 3 ∧ ¬ C12 (gd [1, 0, 2]) 3 ∧
    ¬ C23 (gd [1, 0, 2]) 3 := by decide

end ArrowCompanion
