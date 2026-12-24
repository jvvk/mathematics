# Every finite set is the graceful spectrum of a connected graph

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Four copies of a number line for k = 1, 2, 3, 4. Dots are fixed and circles slide right as k grows. At k = 2 and k = 4 a circle lands on a planted red dot, so only k = 1 and k = 3 work."></p>

<p align="center"><b>For every finite set S of positive integers there is a connected graph that is k-graceful exactly when k is in S.</b><br><sub>Slater's Conjecture 15 · Graph Theory: Favorite Conjectures and Open Problems 1 (2016), Chapter 14</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

A graph with m edges is *k-graceful* if its vertices can be given distinct labels from {0, 1, …, k+m−1} so that the
differences along the edges are exactly k, k+1, …, k+m−1. The triangle is k-graceful only for k = 1; the four-cycle is
k-graceful for every k. Slater conjectured that every finite set of positive integers is the set of k allowed by some
graph.

- **Theorem 1.2.** There is a constant C such that for every finite set S of positive integers, with
  T = max(S ∪ {1}), some connected graph with at most C·T¹⁰ vertices is k-graceful if and only if k ∈ S.

This proves Conjecture 15. The same chapter states the claim for every set S (Conjecture 8, from Slater's 1982 paper);
for infinite S it fails for finite graphs, because there are only countably many of them.

The graph is a sparse random bipartite graph with a triangle and T pendant edges attached at one vertex. With high
probability the bipartite part is rigid: every labelling that could belong to a k-graceful labelling is affine, with
the same slope on both sides. Planted vertices then receive equal labels for each unwanted k ≤ T, and the triangle
excludes every k > T. The proof shows that such a graph exists; it does not name one, and the constant C is not computed.

Slater's Conjecture 17, the same statement for k-sequential graphs, was open when this paper was written; it is proved in
[sequential-spectrum](../sequential-spectrum).

Preprint v1, 23 December 2026; not peer reviewed. Zenodo:
[doi:10.5281/zenodo.25570316](https://doi.org/10.5281/zenodo.25570316), identical to this folder at tag
`graceful-spectrum-v1`. Hexagon: [2612.06600](https://hexagonmath.org/2612.06600). The author used AI tools in this work. Codex (OpenAI, model gpt-6.3-astra) found the proof,
and a second Codex session, refereeing a draft, pointed out the connected version and the polynomial bound. Claude
(Anthropic, Opus 5.6) searched the literature, checked the argument line by line, wrote the program and drafted the
paper. The author is responsible for its content.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Rigidity (Proposition 2.1, Sections 3 to 6) | proved in the paper; checked line by line by Claude and in one Codex referee review; **not formalised and not tested by computer** |
| Intended labelling and collisions (Section 2) | proved in the paper; tested on 40 random sets S: 160 labellings valid, 115 collisions, 480 planted errors rejected |

## Contents
- `paper/`: `gracefulspectrum.tex` and `gracefulspectrum.pdf`.
- `verify/check_labelling.py`: builds small random instances of the construction and tests the intended labelling for
  each k ≤ T. It recomputes every difference from the labels, and exits nonzero on any failure. In 3 of the 40
  instances the random part is not connected, which can happen at this size. Expected output: `verify/output.txt`.
- No Lean formalisation accompanies this result.

## Reproduce
Requirements: Python 3.9 or later (standard library only) and a LaTeX installation.

```
python3 -I verify/check_labelling.py | diff - verify/output.txt
cd paper && latexmk -pdf gracefulspectrum.tex
```

The check takes a few seconds.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
