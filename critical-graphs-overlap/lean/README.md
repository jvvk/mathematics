# Lean proofs of forced overlaps in edge α-critical graphs

`EdgeCritical` in `LeanProofs/AlphaOverlap/Main.lean` says that deleting any edge increases Mathlib's `indepNum`. The two theorems are

- `AlphaOverlap.forced_overlap`: for every k ≥ 1 there is a connected edge α-critical graph on 17k+1 vertices with independence number 7k
  in which any two maximum independent sets have at least k common vertices.
- `AlphaOverlap.no_disjoint_pair`: for every n ≥ 18 there is a connected edge α-critical graph on n vertices without two disjoint maximum
  independent sets.

## Paper to Lean

| Paper | Lean |
|---|---|
| Lemma 3, sets that induce only one edge | `OnlyEdge`, `Good`, `Good.indepNum_eq`, `Good.edgeCritical` |
| The graph F, Proposition 4 | `F`, `F_crit`, `F_overlap`, `F_good` in `Graph.lean` |
| The graph F⁺, Proposition 5 | `Fplus`, `Fplus_good` in `GraphPlus.lean` |
| The gluing and Lemma 6 | `glue`, `glue_good`, `glue_connected` in `Glue.lean` |
| Theorem 1 | `has_overlap`, `forced_overlap` |
| Theorem 2 | `Has.add_two`, `has_order`, `no_disjoint_pair` |

Connectedness in `glue_connected` is proved under a stronger hypothesis than in the paper, which the graphs used here satisfy. The
computations for graphs with at most 12 vertices are **not** formalised.

## Check it

```
lake exe cache get
lake build LeanProofs
lake env lean CheckClaims.lean      # axioms: propext, Classical.choice, Quot.sound
```

`scripts/mutants.toml` plants 18 false or unprovable variants; all are rejected and the untouched files pass:
`cd scripts && python3 mutate.py mutants.toml` (Python 3.11 or later). `PaperLib/` is vendored by the source project and is not used by these proofs.
