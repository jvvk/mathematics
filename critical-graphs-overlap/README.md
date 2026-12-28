# Critical graphs in which all maximum independent sets overlap

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="The same graph with 18 vertices twice. On the left a largest independent set that misses the vertex u is shaded, on the right one that misses w. They share the vertex a1."></p>

<p align="center"><b>For every n ≥ 18 there is an edge α-critical graph on n vertices without two disjoint maximum independent sets.</b><br><sub>Disproves Conjecture 3.3 of Deniz, Levit and Mandrescu, Art Discrete Appl. Math. 6 (2023), #P1.01</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="search">searches</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

A graph is *edge α-critical* if the deletion of any edge increases its independence number α. Following a question of Krüger
([MathOverflow 121575](https://mathoverflow.net/questions/121575), 2015), Deniz, Levit and Mandrescu conjectured that every edge α-critical graph without isolated vertices has two
disjoint maximum independent sets.

- **Theorem 1.** For every k ≥ 1 there is a connected edge α-critical graph with 17k+1 vertices and α = 7k in which any two
  maximum independent sets have at least k common vertices.
- **Theorem 2.** For every n ≥ 18 there is a connected edge α-critical graph with n vertices that does not have two disjoint
  maximum independent sets.

One graph with 18 vertices does the work. The others come from gluing, a composition due to Wessel (1970); what is added here
is that forced overlaps add up. Whether 18 is the least possible number of vertices is open: orders 13 to 17 are not settled.

Preprint v1, 27 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25692643](https://doi.org/10.5281/zenodo.25692643),
identical to this folder at tag `critical-graphs-overlap-v1`. Hexagon: [2612.09456](https://hexagonmath.org/2612.09456). Prepared with AI assistance.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Theorems 1 and 2 | **formalised in Lean 4 with Mathlib**, standard axioms only |
| The graphs F and F⁺ (Propositions 4 and 5) | also checked by two programs that share no code, one of them over all vertex subsets |
| The gluing (Lemma 6) | proved in the paper; the case used is in Lean; tested on 156 random gluings |
| No counterexample with at most 12 vertices | **computed only**: a list of all connected graphs with at most 10 vertices, a SAT solver for 11 and 12 |

## Contents
- `paper/`: `overlap.tex` and `overlap.pdf`.
- `verify/`: `check.py` and `family.py` with their expected outputs, and `mutants.toml`, seven planted errors that they reject.
- `search/`: the computations behind the last section of the paper. See `search/README.md`.
- `lean/`: the formal proofs, `AlphaOverlap.forced_overlap` and `AlphaOverlap.no_disjoint_pair`. See `lean/README.md`.

## Reproduce
Requirements: Python 3.10 or later, networkx for `family.py`, and a LaTeX installation.

```
set -o pipefail
(cd verify && python3 -I check.py | diff - check_output.txt)
(cd verify && python3 family.py | diff - family_output.txt)
(cd paper && latexmk -pdf overlap.tex)
```

The programs take about five seconds. For the Lean proofs see `lean/README.md`.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
