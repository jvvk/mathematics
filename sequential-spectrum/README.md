# Every finite set is the sequential spectrum of a connected graph

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Three number lines of slots for k = 1, 2, 4. Three slots are kept free for one vertex. For each k the vertex fills one of them and pendant edges fill the rest."></p>

<p align="center"><b>For every finite set S of positive integers there is a connected graph that is k-sequential exactly when k is in S.</b><br><sub>Slater's Conjecture 17 · Graph Theory: Favorite Conjectures and Open Problems 1 (2016), Chapter 14</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

A graph with n vertices and edges in total is *k-sequential* (also called k-super graceful) if the numbers k, k+1, …, k+n−1
can be placed on its vertices and edges, one on each, so that every edge carries the difference of the numbers at its ends.
A path with three vertices is k-sequential for k = 1 and k = 2 only. Slater conjectured that every finite set of positive
integers is the set of k allowed by some (connected) graph. A star with lcm(S) edges allows every k in S (Lau, Shiu and Ng);
the difficulty is to exclude every other k.

- **Theorem 1.2.** There is a constant C such that for every finite set S of positive integers, with T = max(S ∪ {1}), some
  connected graph with |V| + |E| ≤ C·T⁵⁰ is k-sequential if and only if k ∈ S.

The graph is a sparse random bipartite graph with pendant edges and a few further edges. Its random part is not rigid, unlike
the one used for Slater's Conjecture 15 in [graceful-spectrum](../graceful-spectrum). The proof shows instead that every
labelling is affine on the random part apart from a few vertices, and that a wrong affine labelling, apart from a short list of shifts treated separately,
repeats far more numbers than those few vertices can repair. The proof shows that such a graph exists; it does not name one, and the constant C is not computed.

Preprint v1, 23 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25571464](https://doi.org/10.5281/zenodo.25571464), identical to this folder at tag
`sequential-spectrum-v1`. Hexagon: [2612.06649](https://hexagonmath.org/2612.06649). The author used AI tools in this work. Claude (Anthropic, Opus 5.6) found a proof for graphs that
need not be connected. Codex (OpenAI, model gpt-6.3-astra) checked it, supplied missing estimates and found the proof for
connected graphs. Claude checked that proof line by line, wrote `check_graph.py` and the Lean proof, and drafted the paper; `check_slots.py` is
by Codex. The author is responsible for its content.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Theorem 1.2 without the bound C·T⁵⁰ | **formalised in Lean 4 with Mathlib**, standard axioms only; the Lean graph has a simpler construction than the paper's (see below) |
| The bound C·T⁵⁰ on the size | proved in the paper; checked line by line by Claude and in one Codex referee review; **not formalised** |
| No k outside S occurs (Sections 3 to 6) | proved in the paper and in Lean; not tested by computer |
| Every k in S occurs (Section 2) | proved in the paper and, for the simpler construction, in Lean; the paper's construction was tested on whole constructed graphs with n = 599,999 and reduced constants for S = {1,2}, {2,3}, {1,3} |
| Paths, reservoirs, protected vertices (Section 2) | proved in the paper; tested with the constants of the text for all 63 non-empty S ⊆ {1,…,6}, 192 labellings |

## Contents
- `paper/`: `sequentialspectrum.tex` and `sequentialspectrum.pdf`.
- `verify/check_graph.py`: builds whole graphs with smaller R and W than in the text, and with two edges instead of W+1
  at each protected vertex. It computes every edge number from the numbers of its two ends and checks the definition directly
  for every k in S. It also checks connectivity, and that a changed vertex number or an exchange of two vertex numbers is rejected. At this size about 250 vertices of Y meet no
  random edge, and some random choices are changed to attach them. Expected output: `verify/check_graph_output.txt`.
- `verify/check_slots.py`: checks the slot bookkeeping with the constants of the text, without the random edges. It shares no
  code with `check_graph.py`. Expected output: `verify/check_slots_output.txt`.
- `lean/`: the formal proof, `slater_conjecture_17`. For every finite set S of positive integers there is a finite connected
  graph that is k-sequential, for k ≥ 1, exactly when k is in S. It departs from the paper in one place. Each path of
  withheld slots that runs upwards is coupled with one that runs downwards along the same hubs, so the numbers of pendant
  edges do not depend on k, and the paper's reservoirs and parity conditions are not needed. See `lean/README.md`.

## Reproduce
Requirements: Python 3.9 or later (standard library only) and a LaTeX installation.

```
set -o pipefail
python3 -I verify/check_graph.py | diff - verify/check_graph_output.txt
python3 -I verify/check_slots.py | diff - verify/check_slots_output.txt
cd paper && latexmk -pdf sequentialspectrum.tex
```

The first check takes about ten seconds and the second under a minute.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
