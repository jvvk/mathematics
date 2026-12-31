# Arc colourings of symmetric digraphs without monochromatic sources or 2-paths

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="A vertex v with two disagreeing edges whose incoming arcs share the colour a, forming one block with palette {a, b1, b2}, and an agreeing edge to w; beside it the inequality 2d(x) + d(y) ≤ 2h − 5, with degrees in the reduced graph of blocks, that every edge of a smallest obstruction satisfies."></p>

<p align="center"><b>Conjecture 4.6 of Kalinowski, Pilśniak and Prorok, χ′<sub>2,3</sub>(G↔) = χ′(G), holds for every graph of maximum degree at most six, and whenever a type-(2,3) colouring with Δ colours uses at most six colours on the arcs of disagreeing edges.</b><br><sub>Kalinowski, Pilśniak and Prorok, Art Discrete Appl. Math. 6 (2023) #P2.04, Conjecture 4.6.</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Colour the arcs of the symmetric digraph G↔ so that no two arcs leaving a vertex share a colour and no directed
path u → v → w with u ≠ w is monochromatic. The least number of colours, χ′<sub>2,3</sub>(G↔), lies between Δ(G) and
χ′(G), and Kalinowski, Pilśniak and Prorok conjectured that it always equals χ′(G): a graph whose symmetric digraph can
be coloured this way with Δ colours should be of Class 1. Prorok's 2025 thesis restates the conjecture, and the 2026
survey of Imrich, Kalinowski, Pilśniak and Woźniak still lists only the bounds.

Call an edge disagreeing when its two arcs have different colours. At each vertex, the disagreeing edges with the same
incoming colour form a block, and each block has a palette of colours it may use. The question becomes whether the
graph of blocks can be added to an auxiliary edge-coloured multigraph built from the agreeing edges and the palettes,
with recolouring allowed; palettes alone, without recolouring, are not enough.

- **Theorem 1.2.** If a type-(2,3) colouring with Δ(G) colours uses at most six colours on the arcs of disagreeing
  edges, then G is of Class 1. **Corollary 1.3:** the conjecture holds whenever Δ(G) ≤ 6.
- **Theorem 3.3.** For any number h of such colours, after removing blocks of one edge and triangles of blocks, every
  edge xy of a smallest set of block edges that cannot be added satisfies 2d(x) + d(y) ≤ 2h − 5 (degrees in the
  block graph).
- **Theorem 4.2 and Proposition 2.7.** The conjecture also holds whenever the block graph is complete bipartite, or a
  pseudoforest.

All proofs are by hand. The fan argument behind Theorem 3.3 is Vizing's, with a counting step of Hall type; Theorem
4.2 keeps a colour free at two vertices at once by parking it on a temporary edge. The conjecture is open from Δ = 7.

Preprint v1, 31 December 2026; not peer reviewed. Archived at Zenodo,
[doi:10.5281/zenodo.25848955](https://doi.org/10.5281/zenodo.25848955) (tag `symmetric-digraph-arc-colourings-v1`); Hexagon
[2612.13561](https://hexagonmath.org/2612.13561). The author used AI tools in this work: OpenAI's Codex
(gpt-6.3-astra) found the reduction to blocks, the local inequality (Lemma 3.2), Theorem 3.3 and Theorem 4.2;
Anthropic's Claude (Opus 5.5) checked every proof independently, wrote the Lean formalisation and the independent
computation, and drafted the text, as described in the paper's acknowledgement. The author is responsible for the
content.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Theorems 1.2, 3.3, 4.2 and Lemmas 3.1, 3.2, 4.1 | proved by hand in the paper; every step re-derived by a second reader |
| Source, Proposition 4.5: Δ ≤ χ′<sub>2,3</sub> ≤ χ′ (Vizing's χ′ ≤ Δ + 1 is cited, not formalised); Lemma 2.1; a type-(2,3) colouring with k colours of a graph of minimum degree k is a proper edge colouring (giving the regular Class 2 claim); Lemma 2.4 in list form; Lemma 2.5 (both reductions); the head-label colouring for an orientation of all disagreeing edges with at most one incoming edge per block (Proposition 2.7, with the cited pseudoforest characterisation) | Lean 4 with Mathlib, `lean/LeanProofs/SymDigraph.lean`; standard axioms only (`lean/axiom-validation.txt`); 12 proof-compilation mutants, each a false statement with its counterexample noted, all fail to compile (`lean/scripts/`) |
| The fan argument and Section 4 | paper only: they use Kempe-chain exchanges in multigraphs, which Mathlib does not provide |
| Remark in Section 5: the 995 connected graphs on 2 to 7 vertices include 40 of Class 2 (the counts of OEIS A099438), none with a type-(2,3) colouring by Δ colours | `verify/independent/claude_small_graphs.py` (CP-SAT; exits nonzero unless it reproduces the table below) and, separately written, `verify/codex/small.py` (backtracking); both give the same counts |
| The check can fail | 5 planted errors in the independent script, all rejected (`verify/mutants/`) |

| Vertices | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|
| Class 1 | 1 | 1 | 6 | 17 | 109 | 821 |
| Class 2 | 0 | 1 | 0 | 4 | 3 | 32 |
| Counterexamples | 0 | 0 | 0 | 0 | 0 | 0 |

## Contents

- `paper/`: `note.tex` and `note.pdf`.
- `lean/`: the Lean project (Lean 4.36.0, Mathlib v4.36.0), `README.md` mapping results to Lean names, the build and
  axiom logs, and the mutation suite.
- `verify/independent/`: Claude's check and its output (`claude_small_graphs.txt`).
- `verify/codex/`: Codex's search from the first round and its output (`small.txt`). Its last lines were added for the
  release, so that a wrong table or a counterexample exits nonzero.
- `verify/mutants/`: the mutation runner, the suite and its run.

## Reproduce

Python 3.9 or later with `networkx` and `ortools` for the independent check, `networkx` alone for Codex's (3.11 or later
for the mutation runner). Lean through `elan`.

```
cd verify/independent && python3 -I claude_small_graphs.py    # ends "OK: no connected Class 2 graph ..."; seconds
cd ../codex && python3 -I small.py                            # prints the table as (vertices, class) counts; exits 0
cd .. && python3 -I mutants/mutate.py mutants/independent.toml
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
