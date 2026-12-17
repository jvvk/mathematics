# Lean formalisation: the whole argument after Proposition 2

Lean 4 with Mathlib, pinned by `lean-toolchain` and `lake-manifest.json`. The sources are in
`LeanProofs/Commutator84/`; `CheckClaims.lean` prints each result named below and its axioms
(only `propext`, `Classical.choice`, `Quot.sound`; see `axiom-validation.txt`).

The one hypothesis is `GSHyp n`: Proposition 2 of the note (Goupil and Schaeffer, in the bijective form of
Chapuy, Féray and Fusy, Prop. 9), stated as in the note and cited, not proved. Everything else is proved.

| Lean name | In the note |
|---|---|
| `Fset n` | the solution set `F_n = {(u, v) : u v u⁻¹ v⁻¹ = c}`, with `c = finRotate n` |
| `card_carry` | Section 2: the `v` carrying one labelling of the cycles of `α` to a labelling of the cycles of `β` with the same sizes number `∏ i_j` (the rotation count) |
| `card_labs`, `count_comp` | Section 2: labellings of the cycles, and the `n!/∏ i_j` count of permutations with labelled cycles of given sizes |
| `labelled` | equation (labelled): `|F_n|` as a sum over compositions of labelled factorisations `c = αβ` |
| `O_labelled`, `lemma3` | Lemma 3, `O_n = 2^{n+1} (n−1)! |F_n|`, given `GSHyp n` |
| `lemma4` | Lemma 4, `O_n = 4 n! W_{n−1}`: the four sign-reversing involutions of Section 4 (`E_eq_O`, `E_eq_step3`, `Step4.cancel`, `Step4.O_eq`) |
| `first_count`, `second_count`, `V_eq`, `telescope` | Lemma 5, `(n+1) W_{n−1} = 2^n n!` for odd `n`: the two counts of the flagged telescope |
| `choose_bridge`, `V_closed`, `endpoint_sign` | the elementary identities used in Lemmas 3 and 5 |
| `eliminate`, `main` | Theorem 1: for odd `n`, `(n+1) |F_n| = 2n · n!`, given `GSHyp n` |

Not formalised: Proposition 2 itself (a cited theorem).

One route difference, recorded in `Count.lean`: the note's last count in Section 4 (`Phi_eq`, `Φ_m = m! W_m`) orders
the points and cuts; Lean makes the same count by symmetry. The count is the same.

Build: `lake exe cache get && lake build && lake env lean CheckClaims.lean`.
Mutation suite: `cd scripts && python3 mutate.py mutants.toml` (58 false variants of the stated results, one change each; all rejected, with every control passing; about five minutes).

## Version 3: the count with no hypothesis

`Stanley84.lean` proves the count of Theorem 1 for every odd `n` with no hypothesis, using the same `Fset n` from
`LeanProofs/Commutator84/Labelled.lean`:

| Lean name | Statement |
|---|---|
| `Commutator84.unconditional` | for odd `n`, `(n + 1) · |F_n| = 2n · n!` |
| `Commutator84.stanley84` | for odd `n`, `|F_n| = 2n · n! / (n + 1)` |

This is not the note's proof. It works with signed counts of invariant `k`-subsets, `χ_k(g)`, and their differences
`H_k = χ_k − H_{k−1}`, which are the hook characters of `S_n` written out combinatorially; the steps are their
orthogonality (`Corr84`, `Burn84`, `Slice84`, `Gram84`, `Norm84`), their values at the long cycle (`Rot84`), the
detection of the long cycle by their alternating sum (`DetectEq84`), the averaging identity
`∑_u H_k(g u h u⁻¹) = (n!/d_k) H_k(g) H_k(h)` (`HookAv84`), and the final telescoping sum (`Series84`). It is the
classical Frobenius argument, so it confirms the count but says nothing about the note's cancellation argument, which
remains formalised above with Proposition 2 as its hypothesis.

The 24 modules form the library `Unconditional` in `lakefile.toml`; the original library's options are unchanged.
`scripts/mutants.toml` now has 61 mutants: the 58 above and 3 on these two statements.

Provenance: written on 16 December 2026 by OpenAI's Codex, which developed the finite-sum argument and the interfaces,
with most modules drafted by Claude Sonnet (Anthropic) and corrected by Codex. The build, axiom check and the three new
mutants were run by Claude Opus 5.5 before release.
