import Mathlib

/-!
# Four colours suffice for horizontal and vertical sides

The colouring `c(x, y) = ⌊2xy⌋ mod 4` has no monochromatic parallelogram of area `1` with a horizontal side, and none
with a vertical side.

Take a horizontal-side parallelogram `(x, y), (x + d, y), (x', y'), (x' + d, y')` with `d (y' − y) = ±1`. The
alternating sum of `t = 2xy` over its corners is `−2dy + 2dy' = ±2`. If the four corners have one colour, the four
floors `⌊t_i⌋` agree mod 4, so their alternating sum `M` is a multiple of 4. But `M` differs from `±2` by the
alternating sum of four fractional parts in `[0, 1)`, which lies in `(−2, 2)`. So `M` lies in `(0, 4)` or `(−4, 0)`,
and no multiple of 4 does. The vertical case is the same with the coordinates exchanged.
-/

namespace Erdos189Par.FourColour

/-- The colouring `⌊2xy⌋ mod 4`. -/
noncomputable def c4 (p : ℝ × ℝ) : ℤ := ⌊2 * p.1 * p.2⌋ % 4

/-- Four reals whose floors agree mod 4 cannot have alternating sum `±2`. -/
theorem no_alt_two (t₁ t₂ t₃ t₄ : ℝ) (h : t₁ - t₂ - t₃ + t₄ = 2 ∨ t₁ - t₂ - t₃ + t₄ = -2)
    (h2 : ⌊t₁⌋ % 4 = ⌊t₂⌋ % 4) (h3 : ⌊t₁⌋ % 4 = ⌊t₃⌋ % 4) (h4 : ⌊t₁⌋ % 4 = ⌊t₄⌋ % 4) : False := by
  have f1 := Int.floor_le t₁; have g1 := Int.lt_floor_add_one t₁
  have f2 := Int.floor_le t₂; have g2 := Int.lt_floor_add_one t₂
  have f3 := Int.floor_le t₃; have g3 := Int.lt_floor_add_one t₃
  have f4 := Int.floor_le t₄; have g4 := Int.lt_floor_add_one t₄
  set M : ℤ := ⌊t₁⌋ - ⌊t₂⌋ - ⌊t₃⌋ + ⌊t₄⌋ with hM
  have hdiv : M % 4 = 0 := by omega
  have hMr : (M : ℝ) = (⌊t₁⌋ : ℝ) - ⌊t₂⌋ - ⌊t₃⌋ + ⌊t₄⌋ := by rw [hM]; push_cast; ring
  rcases h with h | h
  · have lo : (0 : ℝ) < M := by rw [hMr]; linarith
    have hi : (M : ℝ) < 4 := by rw [hMr]; linarith
    have lo' : 0 < M := by exact_mod_cast lo
    have hi' : M < 4 := by exact_mod_cast hi
    omega
  · have lo : (-4 : ℝ) < M := by rw [hMr]; linarith
    have hi : (M : ℝ) < 0 := by rw [hMr]; linarith
    have lo' : -4 < M := by exact_mod_cast lo
    have hi' : M < 0 := by exact_mod_cast hi
    omega

/-- **Horizontal sides.** No parallelogram `(x, y), (x + d, y), (x', y'), (x' + d, y')` with `d (y' − y) = ±1` is
monochromatic for `c4`. -/
theorem no_mono_horizontal (x y x' y' d : ℝ) (harea : d * (y' - y) = 1 ∨ d * (y' - y) = -1) :
    ¬ (c4 (x, y) = c4 (x + d, y) ∧ c4 (x, y) = c4 (x', y') ∧ c4 (x, y) = c4 (x' + d, y')) := by
  rintro ⟨h2, h3, h4⟩
  refine no_alt_two (2 * x * y) (2 * (x + d) * y) (2 * x' * y') (2 * (x' + d) * y') ?_ h2 h3 h4
  rcases harea with h | h
  · left; linear_combination 2 * h
  · right; linear_combination 2 * h

/-- **Vertical sides.** No parallelogram `(x, y), (x, y + d), (x', y'), (x', y' + d)` with `d (x' − x) = ±1` is
monochromatic for `c4`. -/
theorem no_mono_vertical (x y x' y' d : ℝ) (harea : d * (x' - x) = 1 ∨ d * (x' - x) = -1) :
    ¬ (c4 (x, y) = c4 (x, y + d) ∧ c4 (x, y) = c4 (x', y') ∧ c4 (x, y) = c4 (x', y' + d)) := by
  rintro ⟨h2, h3, h4⟩
  refine no_alt_two (2 * x * y) (2 * x * (y + d)) (2 * x' * y') (2 * x' * (y' + d)) ?_ h2 h3 h4
  rcases harea with h | h
  · left; linear_combination 2 * h
  · right; linear_combination 2 * h

end Erdos189Par.FourColour
