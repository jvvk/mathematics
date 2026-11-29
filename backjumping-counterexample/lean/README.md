# Lean formalisation

Lean 4 with Mathlib (versions pinned in `lean-toolchain` and `lake-manifest.json`). Everything is in
`LeanProofs/BackjumpingCounterexample/Main.lean`; `Report.lean` prints the axioms of each result. Standard axioms
only (`propext`, `Classical.choice`, `Quot.sound`); see `axiom-validation.txt`.

All quantities are exact rationals. The finite tables (the distribution's 32 atoms, the co-independence conditions,
the 120 orders and their payoffs) are checked by the kernel (`decide +kernel`): these are the explicit witnesses
written out in the note. The game-theoretic step, that an optimal Searcher strategy gives zero weight to every order
that earns less than the value against an optimal Hider strategy, is proved in general.

| Note | Lean |
|---|---|
| Section 3: `Pr(S)` | `pr` |
| Lemma 1: a genuine distribution (the construction in the proof) | `μ`, `μ_nonneg`, `μ_sum`, `pr_eq_sum` |
| Lemma 1: co-independence (Definition 8 of the source), complete reducibility (Definition 9) | `CoIndep`, `Reducible`, `completelyReducible` |
| Lemma 1: the tree is forced | `top_split_unique`, `block_split_unique` |
| Lemma 1: the Bayesian factors `3/2, 3/2, 101/100` (Theorem 11 of the source) | `factor_12`, `factor_34`, `factor_block` |
| Section 2: backjumping | `nodes`, `Backjumping` |
| the orders (`σ ∈ orders ↔ σ` is a permutation) | `orders`, `mem_orders` |
| Theorem 2: the Searcher strategy of Table 1 guarantees `V` | `q`, `q_guarantees` |
| Theorem 2: the Hider strategy `x*` holds every order to `V` (appendix) | `xs`, `hider_bound`, `guarantee_le` |
| Theorem 2: orders visiting `0` first or second earn less than `V` (appendix) | `early_zero_lt` |
| Theorem 2: backjumping forces `0` into the first two visits | `backjumping_zero_early` |
| Theorem 2: every optimal Searcher strategy gives probability zero to every backjumping order | `optimal_no_backjump` |
| the whole counterexample in one statement | `conjecture14_counterexample` |

The Section 5 remark (backjumping only below the root also fails) is checked in `verify/` but not formalised.

`scripts/mutants.toml` with `scripts/mutate.py`: eight false variants (a larger value, block factor 1, pair factor 2,
a uniform Hider, `0` third also worse, backjumping without the root condition, a wrong empty-block mass, a wrong
Searcher weight); every one fails to compile.
