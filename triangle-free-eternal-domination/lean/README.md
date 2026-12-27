# Lean proof: triangle-free graphs with α = eternal domination number < clique covering number

`EternalHadamard.exists_graph_of_hadamard` in `LeanProofs/EternalHadamard/Main.lean`: let H be a square matrix with entries ±1, indexed by
a finite type with t ≥ 28 elements, whose columns are pairwise orthogonal. Then there is a finite graph with 4t − 1 vertices, without
triangles, whose independence number and eternal domination number are 2t − 1 and whose clique covering number is 2t.

`EternalHadamard.infinitely_many`: for every m ≥ 5 there is such a graph on 2^(m+2) − 1 vertices, from Sylvester's matrix of order 2^m.

The definitions are in `Graph.lean`. `EternallyDefends G k` says that there is a nonempty family of k-sets of vertices such that, for every
member S and every vertex v outside S, some u in S is adjacent to v and S − u + v is again in the family. `eternalDomNum` is the least such k,
and `cliqueCoverNum` is the chromatic number of the complement.

## Paper to Lean

| Paper | Lean |
|---|---|
| Lemma 3 | in `IsHadamard.code`; used as the field of `Code` |
| Lemma 4 | `Code.near` |
| Lemma 5, no triangles, order, clique covering number | `graph_cliqueFree`, `Code.card_vertices`, `Code.cliqueCoverNum_eq` |
| Equation (1), the bound α ≤ eternal domination number | `EternallyDefends.card_le` |
| Equation (2) | `card_guards` |
| Clean and good positions | `Clean`, `Good` |
| Lemma 6 | `Code.matched` |
| Section 4, an attack on a word | `Good.word` |
| Lemma 7 | `Code.choose` |
| Section 5, an attack on an end | `Good.edge` |
| Theorem 1 | `exists_graph_of_hadamard` |

**Not** formalised: that the graph is connected, Corollary 2 and Proposition 8.

## Check it

```
lake exe cache get
lake build LeanProofs
lake env lean CheckClaims.lean      # axioms: propext, Classical.choice, Quot.sound
```

`scripts/mutants.toml` plants 23 false or unprovable variants; all are rejected and the untouched files pass:
`cd scripts && python3 mutate.py mutants.toml` (Python 3.11 or later). `PaperLib/` is vendored by the source project and is not used by this proof.
