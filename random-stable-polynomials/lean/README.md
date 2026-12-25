# Lean formalisation

Lean 4 v4.36.0 with Mathlib v4.36.0. Namespace `GasullHurwitz`, one file `LeanProofs/GasullHurwitz.lean`.
`HStable p` says every complex root of the real polynomial `p` has negative real part, `SStable p` that every root
has modulus less than one. No `sorry`; `#print axioms` gives only `propext`, `Classical.choice`, `Quot.sound` for
every theorem and for `coeff_add_reflect_eq_mulVec` (`CheckClaims.lean`, `axiom-validation.txt`, 13 entries).

| Paper | Lean |
|---|---|
| Lemma 2.1 (1), reflection inequality on the half-plane, and its strict form at real x > 0 | `norm_eval_neg_le`, `abs_eval_neg_lt` |
| Lemma 2.1 (2), reflection inequality outside the disc | `norm_eval_reflect_le` |
| Lemma 2.2, F(x) + tF(−x) and F + tF* stay stable for \|t\| < 1 | `hstable_add_comp_neg`, `sstable_add_reflect` |
| Lemma 2.3, the bijection, in the unnormalised form `hstep A t = (X+1)A + t((X+1)A)(−X)`: stability and degree; every stable B of positive degree is `hstep A t` for some stable A and \|t\| < 1 (the proof takes t = B(−1)/B(1), which the statement does not record); uniqueness of (A, t) | `hurwitz_step`, `hurwitz_step_inv`, `hurwitz_step_unique` |
| Lemma 2.5, the Schur–Cohn bijection `sstep P t = XP + t·(XP)*`: stability and degree; every Schur stable B of positive degree is `sstep P t` for some stable P and \|t\| < 1 (the proof takes t = B(0)/lead(B)); uniqueness of (P, t) | `schur_step`, `schur_step_inv`, `schur_step_unique` |
| Lemma 2.5, Jacobian: det(I + tR) = (1+t)^⌈m/2⌉ (1−t)^⌊m/2⌋ for the m×m reversal R, and I + tR is the step on the middle coefficients | `det_one_add_smul_rev`, `coeff_add_reflect_eq_mulVec` |

Not formalised: the Jacobian (3) of the Hurwitz step, the Gaussian integral formula (Lemma 3.1), Proposition 1.1,
and Sections 4 to 7 (Theorems 1 to 3, Propositions 6.3 and 7.1).

`scripts/mutants.toml`: 12 mutants, each a variant of one named statement intended to be false (a widened region, a
dropped degree hypothesis, |t| ≤ 1 in place of |t| < 1, a wrong degree, a narrowed range of t, an index or exponent
off by one). The observed outcome for each is that the file no longer compiles; that alone does not show the
variant is false, and the error can arise elsewhere in elaboration (the run log records each first error). Run log:
`scripts/gasullhurwitz-mutation-run.txt` (12 of 12 rejected). It ran in lean-proofs-436 on a file byte-identical to
this one, with the same relative layout (`cwd = ".."`). Every row of the table above has at least one mutant.

Build: `lake exe cache get && lake build && lake env lean CheckClaims.lean`.
