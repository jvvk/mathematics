# Lean 4 formalisation (namespace `CosBound354383`)

Lean 4.34.0, Mathlib v4.34.0. Build: `lake exe cache get && lake build LeanProofs`, then `lake env lean CheckClaims.lean`
prints each statement below and its axioms (all: `propext`, `Classical.choice`, `Quot.sound`). No `sorry`, no
`native_decide`.

Notation: `f = cosPlus²` with `cosPlus x = max (cos x) 0`; `D n θ = Σ_{k=1}^n (f(k+θ) − 1/4)`, so
`E_n = sup_θ D n θ`; `Z n x = Σ_{k=1}^n x_k e^{ik}`.

| Paper | Lean name | File |
|---|---|---|
| The question at `n` is `D n θ ≤ 2` for all θ (Section 2) | `question_iff` | `Reformulation.lean` |
| Proposition 2.1, Theorem A(1) (Lee): `λ_n = max_θ Σ f(k+θ)`, attained by `x_k = cosPlus(k+θ₀)` | `lambda_eq_max` | `Reformulation.lean` |
| Fourier expansion of `f` (Section 2) | `coeff`, `hasSum_f` | `Fourier.lean` |
| Half-turn identity, Lemma 2.2 | `f_add_f_add_pi`, `D_eq` | `Defs.lean` |
| `E_n ≤ B_J + n T_J` (Section 7, item 3) | `B`, `T`, `upper_bound` | `UpperBound.lean` |
| Theorem E(1), polygon lower bound | `G_antiperiodic`, `lower_bound` | `LowerBound.lean` |
| Theorem E, final sentence: an odd `q` with a good enough approximation gives a counterexample | `fails_of_approx` | `Headline.lean` |
| Theorem B, Fourier side: summable spikes give bounded sums; bounded sums bound every spike | `bounded_of_summable`, `coeff_bound_of_bounded` | `Criterion.lean` |

`fails_of_approx` takes the continued-fraction estimate `|q/(2π) − p| < 1/Q` as an explicit hypothesis
(`happrox`); it is not an axiom.

**Not formalised.** The interval certificates of Theorems C and D (they are in `../verify/`, checked twice in
independent code); the odd-denominator range lemma (Lemma 4.1) and hence Theorem D and the continued-fraction form
(4) of Theorem B; the Riesz-product step (2)⇒(4) of Theorem B (only the single-coefficient bound is formalised);
the Gottschalk–Hedlund step and the identity `c* = max g − min g` of Theorem A(2); Theorem E(2); Remarks 5.1 and
6.2.

`scripts/mutants.toml` (run by `scripts/mutate.py`, copy mode) plants 41 changes in definitions and statements;
each must stop the build, judged by a nonzero exit plus a Lean error in the mutated file. Forty are false claims;
one (`lower_bound` for all `j`, not only odd `j`) is of unknown truth and checks that the proof uses oddness. The result is in `mutation-validation.log`.
