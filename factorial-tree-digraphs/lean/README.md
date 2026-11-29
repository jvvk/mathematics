# Lean formalisation: the whole proof

Lean 4 with Mathlib, pinned by `lean-toolchain` and `lake-manifest.json`. The sources are in
`LeanProofs/FactorialTree/`; `CheckClaims.lean` prints each result below and its axioms (only `propext`,
`Classical.choice`, `Quot.sound`; see `axiom-validation.txt`). No result is taken as a hypothesis.

A digraph on `n` vertices with in- and out-degree at most one is a partial injection; its components are the directed
paths and cycles of the paper. A vertex of the factorial tree at height `n` is a sequence `j` with `j_m < m`.

| Lean name | In the paper |
|---|---|
| `label_eq` | Lemma 2, with the cycle variable: the label is a sum over the down-walks, `q` per jump |
| `insS_bijective` | Case S of the bijection: inserting the new vertex after `x` (or as a loop when `x = 0`) |
| `insJ_bijective` | Case J, one step: inserting the new vertex at the start of an optional path is a bijection onto the digraphs in which it is a start; the full Case J (decoding the skipped values by rank into the path) is `psi` and `theta` in `Theta.lean` |
| `nStarts_del`, `nCycles_del` | Section 5: removing the new vertex changes no path or cycle unless it was a whole component |
| `theta_inj`, `theta_surj` | Theorem 3: `Θ_n` is injective and onto |
| `theta_counts` | Theorem 3 and Corollary 4: jumps are paths; steps from `m` with `j_m = 0` are cycles |
| `factorial_tree_cycles` | Corollary 4: the bivariate identity in `q` and `t` |
| `factorial_tree` | Theorem 1 (Stanley's Problem 1.23(a)), the case `t = 1` |

Build: `lake exe cache get && lake build && lake env lean CheckClaims.lean`.
Mutation suite: `cd scripts && python3 mutate.py mutants.toml` (15 false variants of the stated results, one change each; all rejected, with every control passing; transcript in `scripts/mutation-log.txt`).
