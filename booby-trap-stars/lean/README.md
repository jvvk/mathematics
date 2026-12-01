# Lean formalisation: the partition strategy is optimal on every star

Lean 4 (v4.34.0) with Mathlib, one file: `LeanProofs/BoobyTrapStars.lean`. Every theorem below depends only on
`propext`, `Classical.choice` and `Quot.sound`; the file prints the axioms of its headline results when it is
compiled, and `CheckClaims.lean` restates them.

Coverage: **the two guarantees that make up Theorem 1, not the game itself.** For a star whose arcs `a_j > 0` sum to
`1` and are all shorter than `1/2` (the note's hypothesis `a_1 < 1/2`), with `W* = max_S W(S)`, `booby_value` proves:

1. (attacker) for a set `S` attaining `W*`, the partition strategy pays exactly `W*` whichever box holds the trap,
   (`partition_pays_arc`, `partition_pays_centre`); that its probabilities sum to `1` is the separate theorem
   `partition_probs`;
2. (defender) the arc masses `m_j` lie in `[0, 1]` with total at most `1`, so the centre takes the rest (fact F2);
   every interval inside an arc pays at most `W*` (Lemma 2); every connected set through the centre pays at most
   `W*` (`(*)` and Lemma 3).

Not formalised:

- **The game as a zero-sum game over mixed strategies.** There is no measure on the star or on its connected
  subsets, and no statement "the value is `W*`". The defender is described by `B W a_j y`, the probability that the
  trap lies on arc `j` beyond distance `y` from the centre (`1 − W/(a_j − y)` for `y < a_j − W`, else `0`), and each
  payoff is written through these escape probabilities; `B_eq_integral` shows that `B` is the integral of the
  note's density `W/(a_j − t)²`. That the two guarantees together give the value is the standard argument, not
  formalised.
- **The case `a_1 ≥ 1/2`**, outside Theorem 1, which the note takes from Lidbetter and Lin (their Lemma 4).
- The remark (non-uniqueness of the defender; trees).

| Note | Lean |
|---|---|
| A star with `a_1 < 1/2`: `a_j > 0`, `Σ a_j = 1`, every `a_j < 1/2` | `Star` |
| `a(S)`, `W(S)`; `W*` exists | `aS`, `Wset`, `Wstar_exists` |
| The defender's escape probabilities, and their density `W/(a_j − t)²` | `B`, `B_eq_integral` |
| (F1) `a_j ≤ 2W*` (proved for every arc) | `F1` |
| (F2) the arc masses lie in `[0, 1]` and sum to at most `1` | `mass_mem`, `mass_le_one` |
| Lemma 2 (sets inside an arc) | `interval_le` |
| Lemma 3 (no connected partition beats the partition strategy) | `lemma_L` |
| `(*)` with Lemma 3: sets through the centre | `centre_le` |
| The partition strategy pays `W(S)` wherever the trap is | `partition_pays_arc`, `partition_pays_centre`, `partition_probs` |
| **Theorem 1**, the two guarantees | `booby_value` |
| The opening example: `W = 1/5` for arcs `1/4, 1/4, 1/5, 1/5, 1/10` | the closing `example` |

Route: Lemma 3 is proved without a minimiser. The note minimises the convex function `Φ` (compactness, first-order
conditions). The Lean proof splits on whether some arc of the star has `a_j ≥ 1/(r + 1)`: if so, Cauchy-Schwarz gives
`Φ ≥ (r + 1)²` directly and (F1) finishes as in the note; if not, tangent lines at `c₀ = 1 − a(E)` give
`Φ(b) ≥ Φ(a restricted to E)`, hence `r/Φ(b) ≤ r/Φ(a restricted to E) = W(S)` with `S` the complement of `E`. Lemma 2 follows the
repaired argument printed in the note.

## Build

The mutation runner needs Python 3.11 or later (`tomllib`).

```
lake exe cache get                                  # Mathlib build cache
lake build                                          # compiles the module and prints the axiom audit
lake env lean CheckClaims.lean                      # restates each headline result and its axioms
cd scripts && python3 mutate.py mutants.toml        # eleven false variants, each rejected
```

The mutation suite (`scripts/mutants.toml`, runner `scripts/mutate.py`) compiles a mutated copy of the file for
each of eleven false statements: a wrong constant in `W(S)`, an altered escape function (the tail `W/(a_j − y)`
halved, which also leaves a jump at the cut-off), the hypothesis `a_j < 1/2` weakened to
`a_j < 1`, (F1) as `a_j ≤ W*`, strict inequalities in Lemma 3 and Lemma 2, `(*)` for sets longer than the star, total
arc mass at most `1/2`, the density `W/(a_j − t)`, probabilities summing to `1/2`, and the opening example with
`1/4`. Every mutant is rejected and the untouched file compiles (`mutation-validation.log`).
