# Lean 4 formalisation (namespace `Averaging373175`)

Lean 4.34.0, Mathlib v4.34.0. Build: `lake exe cache get && lake build LeanProofs`, then `lake env lean CheckClaims.lean`
prints each statement below and its axioms (`propext`, `Classical.choice`, `Quot.sound`; `least_action` uses only
`propext`, `Quot.sound`). No `sorry`, no `native_decide`.

Model: a state is a `Multiset ℤ`; `Step M M'` replaces one copy each of `a ≠ b` with `a % 2 = b % 2` by two copies of
`(a+b)/2`; `Reach k M M'` is a legal sequence of exactly `k` moves; `Terminal M` says equal-parity values are equal,
equivalent to "no move exists" (`terminal_iff_no_step`); `M0 n = {1, …, n}`. `U n`, `L n` are the closed forms of
Theorem 2. `Psi s M = Σ(2x − s)²` is `4Φ`.

| Paper | Lean name | File |
|---|---|---|
| Theorem 2, maximum: `U(n)` is the greatest length of a complete sequence | `U_isGreatest` | `Averaging373175.lean` |
| Theorem 2, minimum: `L(n)` is the least length of a complete sequence | `L_isLeast` | `Averaging373175.lean` |
| Lemma 3 (Φ drops by (a−b)²/2) | `psi_step`, `Step.psi_drop` | `Upper.lean` |
| Proposition 4 (upper bound, for every legal sequence, complete or not) | `upper_bound` | `Upper.lean` |
| Section 3: firing reverses an averaging move | `Fire.reverse`, `FReach.reverse` | `Chip.lean` |
| Lemma 6 (least action, integer `v`) | `least_action` | `Chip.lean` |
| Convexity step of Theorem 5 | `convex_zero` | `Chip.lean` |
| Theorem 5, existence form: a legal firing sequence from `τ` with odometer `v` ends at `1_[1,n]` (this is what Corollary 7 uses; the paper's "every maximal sequence" form is not formalised) | `stabilise`, `reach_M0_of_odometer` | `Chip.lean` |
| `τ + Δv = 1_[1,n]`; `v` equals the paper's formula | `identity_odd`, `identity_even`, `vf_odd_eq_paper`, `vf_even_eq_paper` | `MaxConstr.lean` |
| Corollary 7 (`Σv = U(n)`, maximum attained) | `sum_vf`, `max_attained` | `MaxConstr.lean` |
| Proposition 8 (distinct values; parity for `n = 4k`) | `Step.D_le`, `Reach.D_le_and_inv`, `lower_bound` | `Lower.lean` |
| Proposition 9 (minimal sequences) | `min_odd`, `min_4k2`, `min_4k`, `min_attained` | `MinConstr.lean` |

Two routes differ slightly from the paper. Outside `[1, n]` the equality `w = 0` follows directly from
`0 ≤ u ≤ v = 0` there, so convexity is used only on `[1, n]`. `Σv = U(n)` is obtained by counting firings against
the drop of `Psi`, not by summing triangular numbers. The `n = 4k` argument is kept as the invariant "the sum of
`{1, …, n}` minus the sum of the distinct values present is even", which is equivalent to the paper's pairing.

**Not formalised.** The universal form of Theorem 5 (every maximal firing sequence from `τ` ends at `1_[1,n]`), which the extremal theorem does not need; the game for odd `n` (Section 5), which is not a theorem of the paper.

`scripts/mutants.toml` (from `lean/`: `python3 -I scripts/mutate.py scripts/mutants.toml` after `lake build LeanProofs`; copy mode; paths are resolved relative to the suite file's directory, `lean/scripts/`) plants 16 false
statements or definitions (formula constants, hypotheses, off-by-one bounds, the pile size, the support of `v`,
a table entry); each must stop the build, judged by a nonzero exit plus a Lean error in the mutated file. All 16
are rejected; the run is in `mutation-validation.log`.
