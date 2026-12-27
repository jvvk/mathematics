# Lean proofs for t-tone colourings of long cycles and 3-tone colourings of trees

`LeanProofs/TTone/Defs.lean` defines a t-tone colouring by distances in a simple graph (`IsTToneColoring`) and the least number of
colours (`tToneChromaticNumber`). The two theorems are

- `TTone.cycle_eq_path`: for every t ≥ 2 there is an N such that the numbers for the cycle and the path on n vertices agree
  for all n ≥ N. `cycle_and_path` also gives their common value, the sum of max(0, t − C(i, 2)).
- `TTone.tree_eq_star`: a tree of maximum degree D, finite or infinite, has the same 3-tone number as the star with D leaves.

The description of the star's number by triple packings, and the values of the packing numbers, are **not** formalised.

## Paper to Lean

| Paper | Lean |
|---|---|
| The pattern, Lemma 2.1 | `pat`, `card_slot`, `card_colour`, `pat_good` in `Overlap.lean` |
| Equation (2) and Lemma 2.2 | `T_lt`, `T_slack` |
| Lemma 2.3, exchanges | `Pattern.Good.swap_lt` |
| Lemma 2.4, exchanges generate all permutations | `Pattern.Good.closure_swaps` |
| End of the proof of Theorem 2 | `Pattern.Good.eventually_cyclic`, `cycle_and_path` |
| Lower bound for paths | `path_lower` |
| Lemma 3.1 | `tone_of_data`, `exists_data` in `Trees.lean` |
| Lemma 3.2 | `Frame.exists_perm_disjoint` in `Packing.lean` |
| Theorem 4 | `tree_eq_star` |

## Check it

```
lake exe cache get
lake build LeanProofs
lake env lean CheckClaims.lean      # axioms: propext, Classical.choice, Quot.sound
```

`scripts/mutants.toml` plants 22 false or unprovable variants; all are rejected and the untouched files pass:
`cd scripts && python3 mutate.py mutants.toml` (Python 3.11 or later). `PaperLib/` is vendored by the source project and is not used by these proofs.
