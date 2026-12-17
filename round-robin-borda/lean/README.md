# Reproducing the Lean proof

Lean and Mathlib are pinned to v4.36.0. With elan and network access for the first dependency fetch, run from this directory

```sh
lake exe cache get
lake build
lake env lean CheckClaims.lean
```

The recorded build used a local cache of the pinned dependencies. The `#print axioms` output lists only propext, Classical.choice and Quot.sound.

## Statement and interpretation

The declaration Draft.optimal_iff_roundRobin quantifies over any finite agent type with decidable equality. The word is any list of agents, with one item per letter. Optimality compares the expected total to every other word of equal length. Runs consumes the queue head and appends it at the end. RoundRobin requires an initial queue containing every agent exactly once.

Profile is a function from agents to permutations on Fin m. Each permutation sends a labelled item to its rank counted from the bottom, starting at zero. Welfare averages total awarded scores uniformly over this full finite product. The definition of ranks uses a bijection splitProfile, whose inverse extracts the first chosen item, its rank in each order and the reduced profile. The lemmas chosen and survivor describe the bijection. The top rank of the picker is Fin.last. The survivor map skips exactly the deleted rank, preserving strict order, so recursively awarded ranks are transported back to the original scale. The definition score adds one.

## Proof map

- expected and formula derive the mean from the profile bijection.
- exchange, first and best_iff_greedy cover the optimisation step for arbitrary positive rational states with the Borda factors.
- gapStep, greedy_of_runs, runs_of_greedy and roundRobin prove the two directions of the rotation claim.
- optimal_iff_roundRobin combines these facts. No distributional or optimisation lemma is taken as an axiom.

The paper also proves a real-factor lemma and extensions to other rank and value distributions. These extensions are outside the Lean statement.

## Mutation tests

`python3 -I scripts/mutate.py scripts/mutants.toml` compiles eight altered copies of RoundRobin.lean, each a single wrong change to a definition or statement, and requires a Lean error in every one; the unchanged file must compile. The [recorded run](mutation-results.txt) rejected all eight.
