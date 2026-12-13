import Mathlib

/-!
Hall–Littlewood transition coefficients, Section 7 (unimodality for hooks):
definitions. The three statements, in the paper's form, are in `Report.lean`.

Paper: V. Jandhyala, "A proof of Bhattacharya's positivity conjecture for Hall–Littlewood transition
coefficients, and unimodality for hooks", v3 (2026), doi:10.5281/zenodo.25138349.
-/

open Polynomial

namespace HLUnimodal

/-- The log-concavity inequalities for the coefficient sequence `c` of a real polynomial (extended
by zeros): `c (r+1)^2 ≥ c r * c (r+2)` for every `r` (at `r = -1` the condition `c 0 ^ 2 ≥ 0` is
automatic). The proofs work with this predicate; `LogConcave` adds nonnegativity. -/
def LCIneq (p : ℝ[X]) : Prop :=
  ∀ r : ℕ, p.coeff r * p.coeff (r + 2) ≤ p.coeff (r + 1) ^ 2

/-- Log-concavity in the paper's sense (Section 7): a nonnegative coefficient sequence, extended by
zeros, with `c_r^2 ≥ c_{r-1} c_{r+1}` at every index. -/
def LogConcave (p : ℝ[X]) : Prop :=
  (∀ i, 0 ≤ p.coeff i) ∧ LCIneq p

/-- The Gaussian polynomial `[n choose k]_q`, by the q-Pascal rule
`[n+1, k+1] = [n, k] + q^(k+1) [n, k+1]`. -/
noncomputable def gauss : ℕ → ℕ → ℝ[X]
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => gauss n k + X ^ (k + 1) * gauss n (k + 1)

end HLUnimodal
