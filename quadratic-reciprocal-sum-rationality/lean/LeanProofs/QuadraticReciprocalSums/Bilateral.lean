import LeanProofs.QuadraticReciprocalSums.Basic

/-!
# Quadratic reciprocal sums: the bilateral identity (target 2)

Identity (1) of the report:

  `F d u + F d (1 - u) = (π / (2d)) (cot π(u - d) - cot π(u + d))`,

proved from Mathlib's cotangent series `cot_series_rep'` by partial fractions: subtract the two expansions at
`u - d` and `u + d`, then reindex one half by one step. Valid whenever `d ≠ 0` and `u ± d` are not integers;
in particular for rational `u` and `d ^ 2` rational but not the square of a rational.

We also rewrite the right side through exponentials: with `X = e^{2πi(u-d)}`, `Y = e^{2πi(u+d)}`,

  `B = π · i (Y - X) / (d (X - 1) (Y - 1))`.
-/

open Complex Finset Filter Topology Real

namespace QuadraticReciprocalSums

local notation "ℂ_ℤ" => integerComplement

/-- The right side of identity (1). -/
noncomputable def B (d u : ℂ) : ℂ :=
  π / (2 * d) * (cot (π * (u - d)) - cot (π * (u + d)))

lemma hasSum_cot (x : ℂ) (hx : x ∈ ℂ_ℤ) :
    HasSum (fun n : ℕ => 1 / (x - (n + 1)) + 1 / (x + (n + 1))) (π * cot (π * x) - 1 / x) := by
  rw [cot_series_rep' hx]
  exact (summable_cotTerm hx).hasSum

lemma ne_zero_of_mem {x : ℂ} (hx : x ∈ ℂ_ℤ) (n : ℕ) : (n : ℂ) + x ≠ 0 := by
  have := integerComplement_add_ne_zero hx (n : ℤ)
  push_cast at this
  rwa [add_comm]

lemma sub_ne_zero_of_mem {x : ℂ} (hx : x ∈ ℂ_ℤ) (n : ℕ) : x - (n + 1) ≠ 0 := by
  have := integerComplement_add_ne_zero hx (-((n : ℤ) + 1))
  push_cast at this
  rwa [← sub_eq_add_neg] at this

/-- **Target 2: identity (1).** -/
theorem bilateral (d u : ℂ) (hd : d ≠ 0) (h1 : u - d ∈ ℂ_ℤ) (h2 : u + d ∈ ℂ_ℤ) :
    F d u + F d (1 - u) = B d u := by
  set z₁ := u - d
  set z₂ := u + d
  set g : ℕ → ℂ := fun n => 1 / ((n : ℂ) + z₁) - 1 / ((n : ℂ) + z₂) with hg
  set h : ℕ → ℂ := fun n => 1 / (z₁ - (n + 1)) - 1 / (z₂ - (n + 1)) with hh
  -- the difference of the two cotangent series
  have hA := (hasSum_cot z₁ h1).sub (hasSum_cot z₂ h2)
  have hA' : HasSum (fun n => h n + g (n + 1))
      (π * cot (π * z₁) - 1 / z₁ - (π * cot (π * z₂) - 1 / z₂)) := by
    refine hA.congr_fun fun n => ?_
    simp only [hg, hh]
    push_cast
    ring
  -- `g` is summable: it is `(z₂ - z₁) / ((n + z₁) (n + z₂))`
  have hgs : Summable g := by
    refine ((summable_inv_mul z₁ z₂).mul_left (z₂ - z₁)).congr fun n => ?_
    have a1 := ne_zero_of_mem h1 n
    have a2 := ne_zero_of_mem h2 n
    simp only [hg]
    field_simp
    ring
  obtain ⟨G, hG⟩ := hgs
  have hG1 : HasSum (fun n => g (n + 1)) (G - g 0) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hG
  have hH := hA'.sub hG1
  simp only [add_sub_cancel_right] at hH
  have hsum := (hG.add hH).mul_left (1 / (2 * d))
  have hval : 1 / (2 * d) * (G + (π * cot (π * z₁) - 1 / z₁ - (π * cot (π * z₂) - 1 / z₂) - (G - g 0)))
      = B d u := by
    have a1 : z₁ ≠ 0 := integerComplement.ne_zero h1
    have a2 : z₂ ≠ 0 := integerComplement.ne_zero h2
    simp only [hg, B, Nat.cast_zero, zero_add]
    field_simp
    ring
  rw [hval] at hsum
  rw [F, F, ← (summable_F d u).tsum_add (summable_F d (1 - u))]
  refine (hsum.congr_fun fun n => ?_).tsum_eq
  have a1 := ne_zero_of_mem h1 n
  have a2 := ne_zero_of_mem h2 n
  have a3 := sub_ne_zero_of_mem h1 n
  have a4 := sub_ne_zero_of_mem h2 n
  have e1 : ((n : ℂ) + u) ^ 2 - d ^ 2 = ((n : ℂ) + z₁) * ((n : ℂ) + z₂) := by ring
  have e2 : ((n : ℂ) + (1 - u)) ^ 2 - d ^ 2 = (z₁ - (n + 1)) * (z₂ - (n + 1)) := by ring
  rw [e1, e2]
  simp only [hg, hh]
  field_simp
  ring

/-- Identity (1) for rational `u` and `d ^ 2` rational but not a rational square (real or imaginary `d`). -/
theorem bilateral_rat (u r : ℚ) (d : ℂ) (hd : d ^ 2 = r) (hr : ¬ IsSquare r) :
    F d u + F d (1 - u) = B d u := by
  have hnq : ∀ q : ℚ, d ≠ q := by
    rintro q rfl
    exact hr ⟨q, by exact_mod_cast (by rw [← hd]; ring : (r : ℂ) = q * q)⟩
  have hd0 : d ≠ 0 := fun h => hnq 0 (by simpa using h)
  refine bilateral d u hd0 ?_ ?_
  · rintro ⟨n, hn⟩
    exact hnq (u - n) (by push_cast; linear_combination hn)
  · rintro ⟨n, hn⟩
    exact hnq (n - u) (by push_cast; linear_combination -hn)

/-- The exponential form of `B`: `B d u = π · i (Y - X) / (d (X - 1) (Y - 1))`. -/
theorem B_eq_exp (d u : ℂ) (hX : cexp (2 * π * I * (u - d)) ≠ 1) (hY : cexp (2 * π * I * (u + d)) ≠ 1) :
    B d u = π * (I * (cexp (2 * π * I * (u + d)) - cexp (2 * π * I * (u - d))) /
      (d * (cexp (2 * π * I * (u - d)) - 1) * (cexp (2 * π * I * (u + d)) - 1))) := by
  rw [B, cot_eq_exp_ratio, cot_eq_exp_ratio]
  have e1 : 2 * I * (π * (u - d)) = 2 * π * I * (u - d) := by ring
  have e2 : 2 * I * (π * (u + d)) = 2 * π * I * (u + d) := by ring
  rw [e1, e2]
  set X := cexp (2 * π * I * (u - d))
  set Y := cexp (2 * π * I * (u + d))
  have hX' : X - 1 ≠ 0 := sub_ne_zero.mpr hX
  have hY' : Y - 1 ≠ 0 := sub_ne_zero.mpr hY
  have hX'' : 1 - X ≠ 0 := sub_ne_zero.mpr (Ne.symm hX)
  have hY'' : 1 - Y ≠ 0 := sub_ne_zero.mpr (Ne.symm hY)
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  field_simp
  ring_nf
  simp only [I_sq]
  ring

end QuadraticReciprocalSums
