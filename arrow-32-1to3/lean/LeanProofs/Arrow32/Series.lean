import LeanProofs.Arrow32.Walks

/-!
# From walks to the cubic

`Z w = ∑ walks k w Xᵏ`. The touch lemma becomes `Z (u ++ [b]) = Z u + X Z u Z (reset b)`. With
`E = Z []` (the walks counted by the avoiders, `E = 1 + X Z [C]`), the four relations
`E = 1 + X Z_C`, `Z_C = E + X E Z_N`, `Z_N = E + X E Z_NN`, `Z_NN = Z_N + X Z_N Z_NN`
eliminate to `X³E³ + (1 - X)(1 - 2X)E² - (2 - 3X)E + 1 = 0`.
-/

open PowerSeries

namespace Arrow32

open L

/-- The walk series from `w`. -/
noncomputable def Z (w : List L) : ℤ⟦X⟧ := PowerSeries.mk fun k => (walks k w : ℤ)

lemma coeff_Z (w : List L) (k : ℕ) : coeff k (Z w) = walks k w := by simp [Z]

lemma Z_append (u : List L) (b : L) : Z (u ++ [b]) = Z u + X * Z u * Z (reset b) := by
  ext k
  cases k with
  | zero =>
    simp only [map_add, coeff_Z, walks, mul_assoc, coeff_zero_X_mul, add_zero]
  | succ k =>
    rw [map_add, mul_assoc, coeff_succ_X_mul, coeff_mul, coeff_Z, coeff_Z, walks_append,
      touched, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (Z u) * coeff j (Z (reset b)))]
    simp [coeff_Z]

lemma Z_nil : Z [] = 1 + X * Z [C] := by
  ext k
  cases k with
  | zero => simp [coeff_Z, walks]
  | succ k => simp [coeff_Z, walks, coeff_succ_X_mul]

/-- The cubic. -/
noncomputable def cubic (E : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  X ^ 3 * E ^ 3 + (1 - X) * (1 - 2 * X) * E ^ 2 - (2 - 3 * X) * E + 1

theorem cubic_Z_nil : cubic (Z []) = 0 := by
  have r1 : Z [] = 1 + X * Z [C] := Z_nil
  have r2 : Z [C] = Z [] + X * Z [] * Z [N] := by simpa [reset] using Z_append [] C
  have r3 : Z [N] = Z [] + X * Z [] * Z [N, N] := by simpa [reset] using Z_append [] N
  have r4 : Z [N, N] = Z [N] + X * Z [N] * Z [N, N] := by simpa [reset] using Z_append [N] N
  set E := Z []
  -- multiply r3 by (1 - X Z_N) and use r4: Z_N - X Z_N² = E
  have hA : Z [N] - X * Z [N] ^ 2 = E := by
    linear_combination (1 - X * Z [N]) * r3 + (X * E) * r4
  -- r1, r2: X² E Z_N = (1 - X) E - 1
  have hB : X ^ 2 * E * Z [N] = (1 - X) * E - 1 := by
    linear_combination (-1 : ℤ⟦X⟧) * r1 - X * r2
  have hX : X * cubic E = 0 := by
    unfold cubic
    linear_combination
      (-X * ((1 - X) * E - 1 + X ^ 2 * E * Z [N] - X * E)) * hB + (-X ^ 4 * E ^ 2) * hA
  exact (mul_eq_zero.1 hX).resolve_left X_ne_zero

end Arrow32
