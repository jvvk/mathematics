# Lean proof that every digraph has a weak-odd covering with two colours

`WeakOdd.weak_odd_covering` in `LeanProofs/WeakOdd/Main.lean`: let V be finite and let the arcs be a finite type A with maps s, t : A → V
(tail and head). Then each arc can be given a nonempty set of colours from {0, 1} such that every vertex v has a colour that occurs an odd
number of times among the arcs leaving v, if there are any, and among the arcs entering v, if there are any. Loops and parallel arcs are
allowed, since s and t are arbitrary.

## Paper to Lean

| Paper | Lean |
|---|---|
| Halves of vertices, the graph G | `Inc` in `Component.lean`, `G` in `Split.lean` |
| Lemma 2, loops | in the proof of `weak_odd_covering` |
| Lemma 3, labelling a tree | `relabel` |
| Lemma 4, the exchange | `toggle`, `toggle_comp` |
| Lemma 5, one component | `exists_noncut`, `ok_of_ne`, `ok_of_even`, `ok_two`, `component` |
| Lemma 6, choosing the colours | `exists_colouring` in `Clauses.lean` |
| Theorem 1 | `loopless`, `weak_odd_covering` |

The remark on polynomial running time is **not** formalised.

## Check it

```
lake exe cache get
lake build LeanProofs
lake env lean CheckClaims.lean      # axioms: propext, Classical.choice, Quot.sound
```

`scripts/mutants.toml` plants 13 false or unprovable variants; all are rejected and the untouched files pass:
`cd scripts && python3 mutate.py mutants.toml` (Python 3.11 or later). `PaperLib/` is vendored by the source project and is not used by this proof.
