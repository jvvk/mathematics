# Lean formalisation

Lean 4.36.0 with Mathlib v4.36.0. One file, `LeanProofs/SymDigraph.lean`, namespace `SymDigraph`. An arc colouring is
a function `c : V → V → C` (the colour of `u → v`); a proper edge colouring is a function that is symmetric on adjacent
pairs and injective on the edges at each vertex.

| Paper | Lean name |
|---|---|
| Type-(2,3) colouring; proper edge colouring | `Proper23`, `ProperEdge` |
| Source, Proposition 4.5: χ′<sub>2,3</sub> ≤ χ′ (copying an edge colouring to both arcs) | `proper23_of_properEdge` |
| Source, Proposition 4.5: Δ ≤ χ′<sub>2,3</sub> | `degree_le_card` |
| Lemma 2.1 | `in_ne_out` |
| Section 1: at a vertex of degree at least the number of colours every edge agrees; on a graph of minimum degree k, a type-(2,3) colouring with k colours is a proper edge colouring (with Vizing's bound this gives χ′<sub>2,3</sub> = Δ + 1 for regular Class 2 graphs) | `agree_of_full`, `properEdge_of_regular` |
| Block palettes; Lemma 2.3(b) | `InPal`, `pal_ne_agree`, `pal_disj` |
| Lemma 2.4, list form (colouring the blocks from their palettes gives a proper edge colouring of G) | `merge`, `lift` |
| Lemma 2.5(a), one-edge block | `reduce_single` |
| Lemma 2.5(b), triangle of blocks | `reduce_triangle` |
| Lemma 2.6 for F = B: an orientation of all disagreeing edges with at most one incoming edge per block gives a proper edge colouring (Proposition 2.7 with the cited pseudoforest characterisation) | `fwd`, `properEdge_of_orientation` |

Not formalised: Vizing's bound χ′ ≤ Δ + 1 (cited), Lemmas 3.1 and 3.2, Theorems 1.2, 3.3 and 4.2, Lemma 4.1, the
multigraph form of Lemma 2.4, and Lemma 2.6 for a proper subgraph F of B. The fan and complete bipartite arguments
(Lemmas 3.1, 3.2 and 4.1, Theorems 1.2, 3.3 and 4.2) use Kempe-chain exchanges in multigraphs, for which Mathlib has no
library. The equivalence between pseudoforests and
orientations with in-degree at most one is cited (Hakimi 1965), not formalised.

## Check

```
lake exe cache get && lake build && lake env lean CheckClaims.lean
```

`CheckClaims.lean` prints the statement and the axioms of every theorem; all use only `propext`, `Classical.choice`
and `Quot.sound` (`axiom-validation.txt`). `scripts/mutants.toml` holds 12 proof-compilation mutants: each replaces a
statement by a false one (an off-by-one bound or a dropped hypothesis, with a counterexample in its comment), and each
must fail to compile (`scripts/mutation-run.txt`):

```
cd scripts && python3 mutate.py mutants.toml
```
