# Lean formalisation

Lean 4 v4.36.0 with Mathlib v4.36.0. Namespace `GasullHurwitz` (`LeanProofs/GasullHurwitz.lean`, Section 2) and
`GasullHurwitz.Adjacent` (`LeanProofs/GasullHurwitz/Adjacent.lean`, Section 8, added in version 2).
`HStable p` says every complex root of the real polynomial `p` has negative real part, `SStable p` that every root
has modulus less than one. No `sorry`; `#print axioms` gives only `propext`, `Classical.choice`, `Quot.sound` for
every theorem listed below (`CheckClaims.lean`, `axiom-validation.txt`, 21 entries).

| Paper | Lean |
|---|---|
| Lemma 2.1 (1), reflection inequality on the half-plane, and its strict form at real x > 0 | `norm_eval_neg_le`, `abs_eval_neg_lt` |
| Lemma 2.1 (2), reflection inequality outside the disc | `norm_eval_reflect_le` |
| Lemma 2.2, F(x) + tF(−x) and F + tF* stay stable for \|t\| < 1 | `hstable_add_comp_neg`, `sstable_add_reflect` |
| Lemma 2.3, the bijection, in the unnormalised form `hstep A t = (X+1)A + t((X+1)A)(−X)`: stability and degree; every stable B of positive degree is `hstep A t` for some stable A and \|t\| < 1 (the proof takes t = B(−1)/B(1), which the statement does not record); uniqueness of (A, t) | `hurwitz_step`, `hurwitz_step_inv`, `hurwitz_step_unique` |
| Lemma 2.5, the Schur–Cohn bijection `sstep P t = XP + t·(XP)*`: stability and degree; every Schur stable B of positive degree is `sstep P t` for some stable P and \|t\| < 1 (the proof takes t = B(0)/lead(B)); uniqueness of (P, t) | `schur_step`, `schur_step_inv`, `schur_step_unique` |
| Lemma 2.5, Jacobian: det(I + tR) = (1+t)^⌈m/2⌉ (1−t)^⌊m/2⌋ for the m×m reversal R, and I + tR is the step on the middle coefficients | `det_one_add_smul_rev`, `coeff_add_reflect_eq_mulVec` |
| Theorem 4(b): `R(7,1) = (256/(24π³))^(1/14) (3/7)^(3/14) (4/7)^(2/7)`, from the definition of `R(p,β)` in Lemma 8.2 | `R_seven_one` |
| Theorem 4(c): `R(2,5/12) < 2^(-7/24)`, i.e. `3^6 2^12 < 5^5 π^6`; and `R(7,1)^14 < (8/9)^49` | `R_two_lt`, `R_seven_one_pow_lt` |
| Section 8: Hölder interpolation `∫w^{-(θa+(1-θ)b)} ≤ (∫w^{-a})^θ (∫w^{-b})^{1-θ}` (log-convexity of `M_k`), and the secant comparison drawn from it | `moment_interp`, `secant_of_interp` |
| Proof of Theorem 4(c): the telescoping count, and the two density statements (strict decreases above 7/12; steps with `q_j < (8/9)q_{j-1}` above 1/2) from the rate of Theorem 3, the liminf bound and Theorem 4(b), which are hypotheses | `density_large_steps`, `density_decreases`, `density_eight_ninths` |

The inverse statements `hurwitz_step_inv` and `schur_step_inv` assert existence of `(A, t)` resp. `(P, t)`; the formulas
`t = B(-1)/B(1)` and `t = B(0)/lead(B)` that the paper states appear only inside their proofs.

Not formalised: the Jacobian (3) of the Hurwitz step, the Gaussian integral formula (Lemma 3.1), Proposition 1.1,
Sections 4 to 7 (Theorems 1 to 3, Propositions 6.3 and 7.1), and in Section 8 Lemma 8.1 (simplex volume and the
Selberg-type moments), the Stirling asymptotics of Lemma 8.2 (so its consequence `ρ ≤ R(7,1)`, Theorem 4(b), is the hypothesis `hρ` of `density_eight_ninths`), the liminf
bound of Theorem 4(c), the per-parity corollary, and the certified ratios of Theorem 4(a) (Python certificates in
`verify/adjacent/`).

`scripts/mutants.toml`: 20 mutants, each a variant of one named statement intended to be false. Twelve are in
Section 2 (a widened region, a dropped degree hypothesis, |t| ≤ 1 in place of |t| < 1, a wrong degree, a narrowed
range of t, an index or exponent off by one); eight are in Section 8 (`R(2,5/12) < 2^(-1/3)`, `R(7,1)^14 < (8/9)^50`,
a wrong exponent in the closed form of R(7,1), a wrong telescoping count, the densities 7/12 and 1/2 raised to 3/5,
the interpolation for θ up to 2, and a secant bound off by a factor 2). The observed outcome for each is that the file no longer compiles; that alone does not show the
variant is false, and the error can arise elsewhere in elaboration (the run log records each first error). Run log:
`scripts/gasullhurwitz-mutation-run.txt` (20 of 20 rejected). It ran in lean-proofs-436 on files byte-identical to
these, with the same relative layout (`cwd = ".."`). Every row of the table above has at least one mutant.

Build: `lake exe cache get && lake build && lake env lean CheckClaims.lean`.
