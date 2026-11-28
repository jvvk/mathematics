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
