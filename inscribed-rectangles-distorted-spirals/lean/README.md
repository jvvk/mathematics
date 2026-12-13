# Lean formalisation (partial): the algebraic and elementary steps

Lean 4.36.0 with Mathlib (revision pinned in `lake-manifest.json`). Build with
`lake exe cache get && lake build LeanProofs`, then `lake env lean CheckClaims.lean` prints each result's axioms:
every one of the 23 results uses only `propext`, `Classical.choice` and `Quot.sound` (`axiom-validation.txt`).
`cd scripts && python3 mutate.py mutants.toml` checks that 17 false variants of the statements fail to
compile (some are strengthenings, others replace a formula or an equality).

This version formalises the algebraic and elementary steps of the paper, not its main theorems. Theorems 2.5 to
2.7 and Rademacher's theorem are quoted from the literature; the Taylor expansions and the topological and analytic
arguments of Sections 3 to 11 are proved by hand in the paper. Sections 12 to 15, added in the second version, are
proved by hand and checked numerically in `../verify/`. None of these is formalised here.

Numbering below is that of the second version of the paper. Comments inside the Lean sources use the numbering of
the first version, in which identities (2), (11), (13) are now (3), (12), (14) and Theorems 1.4 and 1.6 are now
1.5 and 1.7; the sources are unchanged so that `SOURCE-SNAPSHOT.json` and the validation logs still match them.

| Paper | Lean (namespace `InscribedRect`, folder `LeanProofs/InscribedRect/`) |
|---|---|
| Lemma 2.1: the identities `z+w = x+y` and `z-w = ((1-ik)/(1+ik))(y-x)` for `z = Ay+Bx`, `w = By+Ax`, and `(1-ik)/(1+ik) = e^{-iθ}`. These are proved for all `x, y`, with no distinctness hypothesis and no geometric rectangle predicate; that they give a θ-rectangle when `x ≠ y` is the paper's one-line argument | `vertices`, `cA_add_cB`, `cA_sub_cB`, `ratio_eq_exp` (`Rectangle.lean`) |
| Lemma 2.2 and identity (3): `\|w₁\|²-\|w₂\|²+\|w₃\|²-\|w₄\|² = 0` | `alt_sq` |
| Lemma 2.3: the Jacobian of the squared radii has determinant `16 sin θ ≠ 0` | `sqradius_partials`, `jac_det`, `jac_det_ne_zero` |
| Theorem 1.3 (Section 5): the subarc bound `min(2R, (1+4πN)d) ≤ C d^{2/5}` when `N = R^{-3/2}` | `subarc_bound` (`Twisted.lean`) |
| Theorem 1.3: `N_m R_m² = 1/m` is not summable (infinite 2-variation), `(2N_m-1)R_m = 2m - m^{-2}` (inner distance), coordinate range of a turn | `NR_sq`, `not_summable_NR_sq`, `NR_lin`, `range_bound` |
| Theorem 1.5 (Section 6): the inequality behind the choice of `n` (a real inequality under stated hypotheses; the existence of the integers and the floor are by hand), the order of the four times, the faces of the Poincaré-Miranda box, the end of the integration and the final containment | `block_count`, `order`, `faces_zero`, `faces_one`, `integration_end`, `final_containment` (`Spiral.lean`) |
| Proposition 8.5: the two linear equations from (12) and the vanishing of their determinant, identity (14) | `membership_iff`, `det_identity` (`Rigidity.lean`) |
| Proposition 8.5: `MAM⁻¹ = cA` with `tr A ≠ 0` forces `c = 1`; a matrix commuting with `aI+bJ`, `b ≠ 0`, has the form `a'I+b'J` | `scalar_of_trace`, `commutes_J` |
| Lemma 9.2: a continuous midpoint-preserving function on an interval is affine | `affine_of_midpoint` (`Affine.lean`) |
| Theorem 1.7, end of Step 5: `limsup τ_{n+1}/τ_n ≤ 1` gives `Σ (τ_n+1) e^{-cn} < ∞` | `summable_of_ratio` (`Summation.lean`) |

`SOURCE-SNAPSHOT.json` records the source commit; `build-validation.log` is the isolated build.

## PaperLib

The development project's lakefile also declares PaperLib, vendored files of google-deepmind/formal-papers
under the Apache License 2.0 (`NOTICE`, `LICENSES/`), and the TauCeti package they need. Nothing in
`LeanProofs/InscribedRect/` imports them; they are shipped unchanged so that the lakefile is the one that was
validated, and `lake build LeanProofs` does not compile them.
