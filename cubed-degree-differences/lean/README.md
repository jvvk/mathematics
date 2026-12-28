# Lean proof: graphs with the largest sum of cubed degree differences

| Paper | Lean | Axioms |
|---|---|---|
| Theorem 1, the bound | `UnevenGraph.cubed_degree_differences_le` | standard |
| Theorem 1, equality | `UnevenGraph.cubed_degree_differences_eq_iff` | standard |
| The extremal graph exists | `UnevenGraph.exists_split` | standard |
| Lemma 5 | `UnevenGraph.g_lt` | standard |
| Section 3 with Lemma 6 | `UnevenGraph.score_bound` | standard |

The standard axioms are propext, Classical.choice and Quot.sound. The theorems are about `SimpleGraph V` for a finite type `V` with `n` elements, and
`G.degree` is Mathlib's degree. `IsSplit G k` says that there is a set `S` of `k` vertices such that two different vertices are adjacent exactly when
at least one of them is in `S`. `Gᶜ` is the complement. No result from the literature is assumed.

## Paper to Lean

| Paper | Lean, in `LeanProofs/UnevenGraph/` |
|---|---|
| Lemma 2 | `Reduce.lean`: `tangent`, `F_tangent`, `exists_rank`, `lin_le` |
| The matrix of a threshold graph | `Reduce.lean`: `degW_first`, `degW_one`, `degW_zero`, `F_degW` |
| Lemma 3 | `Matrix.lean`: `cube_le`, `score_le` |
| Lemma 4 | `Matrix.lean`: `coupled`, `correction` |
| The choice of orientation (1), and (2) | `Matrix.lean`: `score_swap`; `Word.lean`: `score_oriented`, `score_bound` |
| Lemma 5 | `Arith.lean`: `step_up`, `step_down`, `g_lt` |
| Lemma 6, small N | `Arith.lean`: `small_table`; `Bound.lean`: `good_small` |
| Lemma 6, 4b ≤ N | `Bound.lean`: `bd_form`, `ex_neg`, `ex_corr`, `ex_square`, `near_poly`, `good_near` |
| Lemma 6, 4b > N | `Boxes.lean`: `pp_le`; `Bound.lean`: `oriented`, `g_big`, `mid`, `good_mid` |
| Section 5 | `Main.lean`: `F_split`, `split_of`, `main_real` |

The table for small N runs in the Lean kernel (`decide +kernel`), not as compiled code.

## Check it

```
lake exe cache get
lake build LeanProofs
lake env lean CheckClaims.lean      # prints the axioms of every theorem in the first table
```

`scripts/mutants.toml` plants 16 false claims in the proof. All are rejected, and the untouched files pass:

```
cd scripts && python3 mutate.py mutants.toml      # Python 3.11 or later
```
