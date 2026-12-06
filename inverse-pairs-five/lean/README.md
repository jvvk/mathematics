# Lean proof sources

Lean 4.36.0; lake-manifest.json pins Mathlib to fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (v4.36.0) and
TauCeti to its v4.36.0 tag (d91980bdc2).
SOURCE-SNAPSHOT.json records the development commit and the hash of every file. Build caches are excluded.

    lake exe cache get
    lake build LeanProofs
    lake env lean CheckClaims.lean
    python3 scripts/mutants.py

The first command fetches the pinned Mathlib cache, the second compiles the proofs (the TauCeti and
PaperLib files they use compile from source: 15 to 20 minutes), the third prints the
statements and axioms of the headline results, and the last runs the mutation tests: each plants one wrong
definition, hypothesis or constant and checks that Lean reports an error in it. A timeout or a crash is a
harness failure, not a rejection, so the run ends `12 mutants, 0 problems` only if all twelve are
genuinely rejected.

**Weil's bound.** `WeilBound p` states `‖K u v‖ ≤ 2 √p` for the Kloosterman sums `K u v` with `u, v ≠ 0`
(A. Weil, 1948). It is not in Mathlib. `Weil.lean` proves it (`weilBound`) from
`AddChar.norm_kloostermanSum_le_two_mul_sqrt_card`, Weil's bound over every finite field in PaperLib, the
AI-generated Lean library of google-deepmind/formal-papers (commit 91adefe, 5 December 2026). Our `K p u v`
is its `kloostermanSum ZMod.stdAddChar u v` by definition (`K_eq_kloostermanSum`, proved by `rfl`).
`PaperLib/` holds the 17 files that proof needs, unchanged, under the Apache License 2.0 (`NOTICE`,
`LICENSES/`). The lemmas `rect`, `stair` and `main_ineq` still take `WeilBound p` as a hypothesis; `rate`
and `tendsto_five` supply it from `weilBound`, so Theorem 1 is unconditional. Version 1 of this folder
(tag `inverse-pairs-five-v1`, Lean 4.34.0) took `∀ p, WeilBound p` as a hypothesis of Theorem 1.

| Paper | Lean (namespace `InversePairs`) |
|---|---|
| Kloosterman sums, Weil's bound (statement) | `Rect.lean`: `ψ`, `K`, `WeilBound` |
| Weil's bound (proof, via PaperLib) | `Weil.lean`: `K_eq_kloostermanSum`, `weilBound` |
| `K(0,0) = p − 1`, `K(0,v) = K(u,0) = −1` | `Rect.lean`: `K_zero_zero`, `K_zero_left`, `K_zero_right` |
| Lemma 3 (rectangles): the expansion with `K + 1`, the geometric-series and sine bounds, the bound | `Rect.lean`: `N_main`, `norm_F_le`, `inv_sin_le`, `sum_norm_F_le`, `rect` |
| Lemma 4 (staircase): one column, columns summed | `Stair.lean`: `column`, `stair` |
| Divisor bound `d(n) ≤ D n^ε` | `Div.lean`: `divisor_bound` |
| Lemma 5: `R(m) ≤ ∑ d(1 + kp) ≤ (m/p) D (1+m)^ε` | `Bound.lean`: `R_le_div`, `R_le` |
| Lemma 2 (`|C(p) − 4| ≤ 8/√p`) and the factorisation of the all-pairs sum | `Sums.lean`: `sum_w_bounds`, `C_close`, `grid_sum` |
| The layer-cake identity, `T(X)` as a pair count | `Sums.lean`: `layer`, `Tc_eq` |
| Identity (2) | `Bound.lean`: `key_identity` |
| The final inequality before the choice of parameters | `Bound.lean`: `main_ineq` |
| Theorem 1 | `Limit.lean`: `rate`, `tendsto_five` |

Inverses are taken as `((a : ZMod p)⁻¹).val`. In Lean, `R` counts `a ∈ [2, p)`, and `Rc = R + 1` also
counts `a = 1`. `rate` uses the divisor bound with exponent `ε/4` and `log p ≤ p^(ε/2)/(ε/2)`, so its
statement has `p^(−1/8+ε)` directly.

Every result uses only propext, Classical.choice and Quot.sound (axiom-validation.txt). The folder was
compiled in an isolated build without the development cache (build-validation.log).
