# Lean formalisation: Theorem 1.1 and Corollary 1.2

Lean 4 with Mathlib, pinned by `lean-toolchain` and `lake-manifest.json` (v4.34.0). `CheckClaims.lean` prints each
result below with its type and axioms (only `propext`, `Classical.choice`, `Quot.sound`; see `axiom-validation.txt`).
There are no hypotheses beyond those of the paper's statements, no `sorry` and no `native_decide`.

| Lean name | In the paper |
|---|---|
| `TC.tuza_main` | Theorem 1.1: if `S` is independent, meets every triangle, and every `x ∉ S` has `|L_x| ≤ 4` or `d_{H_2}(x) ≤ 3`, then `τ(G) ≤ 2ν(G)` |
| `TC.tuza_four` | Corollary 1.2: the same bound when the independent transversal has at most four vertices |
| `TC.coverNumber`, `TC.packingNumber` | `τ` and `ν` (`GraphDefs.lean`): least size of an edge set meeting every triangle, largest size of an edge-disjoint triangle family |
| `TC.LocalCondition` | the hypothesis on `x ∉ S`, with `H_2` written out: neighbours `y ∉ S` of `x` with `|L_x ∩ L_y| ≥ 2` |

The graph is a finite Mathlib `SimpleGraph`. A triangle is an ordered triple of pairwise adjacent vertices; two orders
of one triangle share all three edges, so a packing counts each triangle once.

How the proof is laid out:

1. `GraphLocal` converts the graph hypotheses to the list edge-colouring model of Section 2 (`Core`); `GraphCover` builds
   a cover of `G` from the chosen edges and spokes, and `GraphPack` builds an edge-disjoint triangle family from a proper
   partial list colouring.
2. `NetBound` assembles Section 3. `Optimal` takes a maximum partial colouring with `|D|` as large as possible (the
   tie-break of the paper); `Fan`, `Augment`, `Reach`, `Switch`, `Degree` and `Partner` are the recolouring fans and
   the local bounds.
3. `MarkCount`, `RingFacts`, `Peel` and `Colour` bound the conflict graph `B`; `Gain` and `Choose` are the averaging
   choice of `T`; `CoverBound`, `Bills` and `Savings` give Lemma 3.5, `τ ≤ 2ν + |D| − Σ d_x + |E(B[T])|`, and the
   payment.

Not formalised: Theorems 1.4, 1.5 and 4.8 (the topological method and peeling), and the computations of Section 6.

Build: `lake exe cache get && lake build && lake env lean CheckClaims.lean`.
Mutation suite: `cd scripts && python3 mutate.py mutants.toml` (4 false variants of the two stated results, one change
each, all rejected, with the control passing).

Provenance: written on 16 December 2026 by OpenAI's Codex, which designed the module interfaces, the graph definitions
and the final composition, with most proof modules drafted by Claude Sonnet (Anthropic) and corrected by Codex. The
build, axiom check and mutation suite in this folder were rerun by Claude Opus 5.5 before release.
