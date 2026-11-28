/-
Staircase unimodality, Lemma A (route 14): binomial identities behind the sub-Gaussian height tail of Dyck paths.
c_x = C(2n, n + x).  Second difference: c_{x-1} - 2 c_x + c_{x+1} = c_x (4x^2 - 2n - 2) / ((n+1)^2 - x^2),
and the Gaussian decay c_x / c_0 = prod_{i=1}^x (n-i+1)/(n+i) <= exp(-x^2/(2n)).
-/
import Mathlib

namespace Staircase

open Finset

/-- Ratio identities: `C(2n, n+x-1) (n-x+1) = C(2n, n+x) (n+x)` and `C(2n, n+x+1) (n+x+1) = C(2n, n+x) (n-x)`. -/
lemma choose_succ_ratio (n x : ℕ) (hx : x + 1 ≤ n) :
    ((2 * n).choose (n + x + 1) : ℚ) * (n + x + 1) = ((2 * n).choose (n + x)) * (n - x) := by
  have h := Nat.choose_succ_right_eq (2 * n) (n + x)
  have hle : n + x ≤ 2 * n := by omega
  have : ((2 * n - (n + x) : ℕ) : ℚ) = (n : ℚ) - x := by
    rw [Nat.cast_sub hle]; push_cast; ring
  have h' : ((2 * n).choose (n + x + 1) : ℚ) * ((n + x + 1 : ℕ) : ℚ) =
      ((2 * n).choose (n + x) : ℚ) * ((2 * n - (n + x) : ℕ) : ℚ) := by exact_mod_cast h
  rw [this] at h'; push_cast at h'; linarith

/-- **Second-difference identity** (rational form, `1 ≤ x`, `x + 1 ≤ n`):
`(c_{x-1} - 2c_x + c_{x+1}) ((n+1)^2 - x^2) = c_x (4x^2 - 2n - 2)`. -/
theorem second_difference (n x : ℕ) (hx1 : 1 ≤ x) (hx : x + 1 ≤ n) :
    (((2 * n).choose (n + x - 1) : ℚ) - 2 * (2 * n).choose (n + x) + (2 * n).choose (n + x + 1)) *
      ((n + 1 : ℚ) ^ 2 - x ^ 2) = ((2 * n).choose (n + x) : ℚ) * (4 * x ^ 2 - 2 * n - 2) := by
  have hup := choose_succ_ratio n x hx
  -- downward ratio from the upward one at x - 1
  have hdn := choose_succ_ratio n (x - 1) (by omega)
  have e1 : n + (x - 1) + 1 = n + x := by omega
  have e2 : n + (x - 1) = n + x - 1 := by omega
  rw [e1, e2] at hdn
  have hxq : ((x - 1 : ℕ) : ℚ) = (x : ℚ) - 1 := by rw [Nat.cast_sub hx1]; simp
  rw [hxq] at hdn
  -- solve: c_{x+1} = c_x (n-x)/(n+x+1), c_{x-1} = c_x (n+x)/(n-x+1)
  set c := ((2 * n).choose (n + x) : ℚ)
  set cm := ((2 * n).choose (n + x - 1) : ℚ)
  set cp := ((2 * n).choose (n + x + 1) : ℚ)
  have hnx : (0 : ℚ) < n + x + 1 := by positivity
  have hnx' : (0 : ℚ) < (n : ℚ) - x + 1 := by
    have : (x : ℚ) + 1 ≤ n := by exact_mod_cast hx
    linarith
  have hcp : cp = c * (n - x) / (n + x + 1) := by field_simp; linarith
  have hcm : cm = c * (n + x) / (n - x + 1) := by
    field_simp
    have : c * ((n : ℚ) + x) = cm * ((n : ℚ) - (x - 1)) := by linarith
    linarith
  rw [hcp, hcm]
  field_simp
  ring

/-- **Gaussian decay of central binomials**: `C(2n, n+x) ≤ C(2n, n) exp(-x^2/(2n))` for `x ≤ n`, `n ≥ 1`. -/
theorem choose_gauss (n x : ℕ) (hn : 1 ≤ n) (hx : x ≤ n) :
    ((2 * n).choose (n + x) : ℝ) ≤ ((2 * n).choose n : ℝ) * Real.exp (-(x : ℝ) ^ 2 / (2 * n)) := by
  induction x with
  | zero => simp
  | succ k ih =>
    have hk : k + 1 ≤ n := hx
    have ih' := ih (by omega)
    -- c_{k+1} = c_k (n-k)/(n+k+1)
    have hr := choose_succ_ratio n k hk
    have hr' : ((2 * n).choose (n + k + 1) : ℝ) * (n + k + 1) = ((2 * n).choose (n + k)) * (n - k) := by
      exact_mod_cast hr
    have hpos : (0 : ℝ) < n + k + 1 := by positivity
    have hck : ((2 * n).choose (n + (k + 1)) : ℝ) =
        ((2 * n).choose (n + k)) * ((n - k) / (n + k + 1)) := by
      rw [show n + (k + 1) = n + k + 1 by ring]; field_simp; linarith
    -- (n-k)/(n+k+1) ≤ exp(-(2k+1)/(2n))
    have hfac : ((n : ℝ) - k) / (n + k + 1) ≤ Real.exp (-(2 * (k : ℝ) + 1) / (2 * n)) := by
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have h1 : ((n : ℝ) - k) / (n + k + 1) = 1 - (2 * k + 1) / (n + k + 1) := by field_simp; ring
      rw [h1]
      have h2 : (2 * (k : ℝ) + 1) / (2 * n) ≤ (2 * k + 1) / (n + k + 1) := by
        apply div_le_div_of_nonneg_left (by positivity) hpos
        have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
        linarith
      have h3 := Real.add_one_le_exp (-(2 * (k : ℝ) + 1) / (2 * n))
      have : -(2 * (k : ℝ) + 1) / (2 * n) = -((2 * k + 1) / (2 * n)) := by ring
      rw [this] at h3 ⊢
      linarith
    have hnn : (0 : ℝ) ≤ ((n : ℝ) - k) / (n + k + 1) := by
      apply div_nonneg _ hpos.le
      have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
      linarith
    rw [hck]
    calc ((2 * n).choose (n + k) : ℝ) * ((n - k) / (n + k + 1))
        ≤ ((2 * n).choose n * Real.exp (-(k : ℝ) ^ 2 / (2 * n))) *
            Real.exp (-(2 * (k : ℝ) + 1) / (2 * n)) :=
          mul_le_mul ih' hfac hnn (by positivity)
      _ = ((2 * n).choose n : ℝ) * Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (2 * n)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; field_simp; ring

end Staircase
