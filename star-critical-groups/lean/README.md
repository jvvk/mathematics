# Lean proof: the largest cyclic critical group on a star or a complete graph

In `LeanProofs/StarCritical/Main.lean`, for n ≥ 4:

- `StarCritical.largest_cyclic_star`: `IsGreatest {m | CyclicOrder (Star n) m} (a (n - 2))`
- `StarCritical.largest_cyclic_complete`: `IsGreatest {m | CyclicOrder (Kn n) m} (a (n - 2))`

`CyclicOrder G m` says that some arithmetical structure on `G` has a critical group isomorphic to `ZMod m`. `Star n` has the vertex set
`Option (Fin n)` with `none` as the centre. The sequence `a` starts at index 0 with 1, 2, 6, 42, so the paper's aₙ₋₁ is `a (n - 2)`.

The definitions `IsArith` and `CriticalGroup` are in `Group.lean`. The critical group of (d, r) is ker(rᵀ) / im(diag(d) − A). No result
from the literature is assumed.

## Paper to Lean

| Paper | Lean |
|---|---|
| Structures on the star, equation (1) | `isArith_iff` |
| Lemma 2 | `SD.card`, `SD.noFour` |
| Example that attains the bound | `card_x`, `cyclic_x` |
| Complete graphs | `kn_isArith`, `kn_equiv` |
| Lemma 4 | `compare` |
| Equation (4) | `Good.prod_inv_le` |
| Lemma 5 | `partial_le` |
| Equation (5), Curtiss | `Good.curtiss` |
| Lemma 6 | `Good.R_ge_odd`, `Good.R_ge_five`, `ext30_le`, `ext510_le` |
| Equation (6) | `Good.next_le` |
| Proposition 7 | `Good.prod_le`, with Step 1 `prod_le_of_R_lt`, Steps 2 and 3 `prod_growth`, Step 4 `const_bound` |
| Section 5, largest entries L, L | `core_one` |
| Section 5, largest entries L/2, L | `core_two` |
| Proposition 3 | `core_general` |

Lean uses the finite checks for n = 4, 5, 6 in Proposition 7 with slightly wider ranges, so the constant for n = 6 is 5420 there and 5292
in the paper.

## Check it

```
lake exe cache get
lake build LeanProofs
lake env lean CheckClaims.lean      # axioms: propext, Classical.choice, Quot.sound
```

`scripts/mutants.toml` plants 19 false or unprovable variants; all are rejected and the untouched files pass:
`cd scripts && python3 mutate.py mutants.toml` (Python 3.11 or later). `PaperLib/` is vendored by the source project and is not used by this proof.
