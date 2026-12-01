# Lean formalisation: equal visits are best

Lean 4 (v4.34.0) with Mathlib, one file: `LeanProofs/PatrolEqualVisits.lean`. Every theorem below depends only on
`propext`, `Classical.choice` and `Quot.sound`; the file prints the axioms of its headline results when it is
compiled, and `CheckClaims.lean` restates them.

Coverage: Theorem 1 in full, as stated in the note (detection rate `λ > 0`, any `m ≥ 1`, search times `x_j ≥ 0` with total `s > 0`, gap
total `Y > 0`; the gaps need not be nonnegative). Two things are not formalised:

- **The model.** There is no probability space. As in the note's Section 3, the expected remaining time `F_j` is
  any solution of the recursion (1), and `E[T]` is defined as `1/c` times the integral over the cycle of the two
  conditional expectations the note writes down (arriving `r` before the end of gap `j`: `r + F_{j+1}`; arriving `r`
  before the end of search `j`: `(1 − e^{−λr})/λ + e^{−λr}(y_j + F_{j+1})`). The recursion and these two
  expectations are taken as definitions, not derived from a model of the attacker.
- **The corollary's bookkeeping.** `equal_pattern_best` is the single-location form (replacing one location's
  pattern by equal searches and equal gaps with the same totals weakly lowers `E[T]`, strictly unless it was already
  equal). The step showing that averaging every location's visits on a Hamiltonian cycle gives location `i` equal
  gaps `(c − s_i)/m` is arithmetic in the note and is not formalised.

Indexing: visits are indexed by `Fin m`, so `j + 1` wraps round the cycle. `e lam x j = exp(−λ x_j)`.

| Note | Lean |
|---|---|
| Recursion (1) for `F_j` | `IsRec` |
| `E[T]` as `1/c` times the cycle integral, split into the `2m` pieces of Section 3 | `ET` |
| The right-hand side of Theorem 1 | `bound` |
| (1) has exactly one solution, so the theorem is not vacuous | `isRec_existsUnique` |
| Identity (2), written in `H_j = y_j + F_{j+1} − 1/λ`: `c E[T] = c/λ + Y/λ + ½ Σ H_j²(1 − e_j²)` | `c_mul_ET` |
| `Y = Σ H_j (1 − e_j)` | `Y_eq` |
| Jensen: `Σ tanh(λx_j/2) ≤ m tanh(λs/2m)`, equality iff all `x_j = s/m` | `jensen` |
| Weighted Cauchy-Schwarz (Lagrange's identity) | `lagrange` |
| **Theorem 1**: the bound, with equality iff `x_j = s/m` and `y_j = Y/m` for every `j` | `main` |
| Corollary, single-location form | `equal_pattern_best` |

Route: the Lean proof is shorter than the note's. The note writes `E[T]` as a quadratic form `yᵀKy` (3), computes
`1ᵀK⁻¹1` by interpolation (Lemma 3) and applies Cauchy-Schwarz in the `K`-inner product. The formalisation applies
weighted Cauchy-Schwarz directly to the recursion variables `H_j`, with weights `(1 − e_j)/(1 + e_j) = tanh(λx_j/2)`,
which gives the same inequality `Σ H_j²(1 − e_j²) ≥ Y² / Σ tanh(λx_j/2)` in one step. So eq. (3), the Green's
function of Section 4 and Lemma 3 are not formalised; the proof of Theorem 1 does not need them. Zero search times
need no separate case (their weight is 0). The equality analysis is the note's: Jensen forces equal searches, then
Cauchy-Schwarz forces equal gaps.

## Build

The mutation runner needs Python 3.11 or later (`tomllib`).

```
lake exe cache get                                  # Mathlib build cache
lake build                                          # compiles the module and prints the axiom audit
lake env lean CheckClaims.lean                      # restates each headline result and its axioms
cd scripts && python3 mutate.py mutants.toml        # nine false variants, each rejected
```

The mutation suite (`scripts/mutants.toml`, runner `scripts/mutate.py`) compiles a mutated copy of the file for
each of nine false statements: a wrong constant or an off-by-one in the bound, a strict inequality, the hypothesis
`Y > 0` dropped, a wrong equality case, a wrong coefficient in identity (2), Jensen reversed, a wrong search
integral and a wrong half-angle formula. Every mutant is rejected and the untouched file compiles
(`mutation-validation.log`).
