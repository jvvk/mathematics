# Lean formalisation

Lean 4 with Mathlib (versions pinned in `lean-toolchain` and `lake-manifest.json`). Everything is in
`LeanProofs/StickBreakingGreedy/Main.lean`; `Report.lean` prints the axioms of each result. Standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`); see `axiom-validation.txt`.

The process is recorded by stick lengths, the paper's notion of sameness: `live n` is the set of sticks after `n`
points, and the stick `brk n` is replaced by two new sticks whose lengths add up to its length. The hypotheses
(`Bounds`) are only the two size bounds, for every `n ≥ 1` and every live stick, with any constant `c > 0`
(`c = 1/ln 2` in the note); the ratio bound is a consequence (`ratio_lt_two`).

| Note | Lean |
|---|---|
| Lemma 2 of the note (Lemma 7 of BBF v2): the unique longest stick is broken | `brk_len_lt_of_mem` |
| Lemma 2: `c/(n+1) < ℓₙ < c/n` | `brk_len_bounds` |
| every stick is eventually broken | `exists_brk_eq` |
| proof of Theorem 1, the index window `N ≤ i ≤ 2N − 1` | `index_window` |
| the sticks present are exactly `I_N, …, I_{2N−1}` | `live_eq_image` |
| the tree is greedy: the pieces of `I_N` are `I_{2N}`, `I_{2N+1}` | `children`, `brk_len_rec` |
| the squeeze (BBF Theorem 8): `ℓₙ = c ln((n+1)/n)` | `eq_of_rec_bounds`, `brk_len_eq` |
| Theorem 1: after `n` points the lengths are `log₂((i+1)/i)`, `n ≤ i < 2n` (as multisets) | `bet_unique` |
| Section 6: the ratio bound follows from the two size bounds | `ratio_lt_two` |

The squeeze uses the elementary bounds `1/(m+1) ≤ ln((m+1)/m) ≤ 1/m` in place of Riemann sums.

`scripts/mutants.toml` with `scripts/mutate.py`: seven false variants of the stated results (a shorter index window,
other children, other lengths, base-3 logarithms, a weaker lower bound, a smaller ratio bound); every one fails to
compile.
