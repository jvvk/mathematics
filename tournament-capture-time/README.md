# Cops can need a long time to win on a tournament

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="A counter with one robber digit and three cop digits. In one round the number falls from 2400 to 2355 in base six."></p>

<p align="center"><b>No constant bounds the capture time of tournaments. With k ≥ 2 cops it can be of order n<sup>k+1</sup>, as large as on any graph.</b><br><sub>Answers a question of V. Slívová (2015), Question 2 of Khatri et al., arXiv:1811.06155</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

A tournament is a directed graph with exactly one arc between any two vertices. In Cops and Robbers on a tournament, the cops choose
their vertices, then the robber chooses one; in each round every cop may move along an arc, and then the robber may. The *capture
time* is the number of rounds that the smallest winning team of cops needs. Slívová asked whether one constant bounds it for every
tournament.

- **Theorem 1.** Let k ≥ 2, J ≥ 0 and N ≥ 2 with N ≡ 2 (mod 3). For all large n there is a tournament on n vertices with cop number k
  and capture time exactly (J + 1)(N + 1)^k + 1.
- **Consequence.** For each fixed k ≥ 2 the largest capture time of an n-vertex tournament with cop number k is of order n^(k+1). This
  matches the general upper bound, which comes from counting positions.

The construction is a counter: the cops' positions are the digits of a number, the robber holds one more digit, and no round can
lower the count by more than one. The constant factor is not determined.

Preprint v1, 28 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25726480](https://doi.org/10.5281/zenodo.25726480). Hexagon: [2612.10413](https://hexagonmath.org/2612.10413). Prepared with AI assistance, as described in the paper's acknowledgement.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Theorem 1 | proved in the paper for every k; **not formalised** |
| Two cops, six tournaments with up to 748 vertices | exact capture times (10 to 82 rounds) from a solver that sees only the adjacency matrix |
| The solver | agrees with a plain game-tree computation on 120 small tournaments |
| Three cops | steps of the proof only: joint cop moves, and the cops' strategy against every robber; **no exact solution** |
| The choice of cells in Lemma 3 | every case for k = 2, 3, 4 |

Six damaged versions of the construction or its rules are rejected or change the result, as they should.

## Contents

- `paper/`: `note.tex` and `note.pdf`.
- `verify/`: `counter.py` builds the tournament. `solve2.cpp` is the exact two-cop solver and `check_solver.py` its control.
  `check_proof.py` tests the steps of the proof. `run_all.sh` runs everything, and `expected.txt` is its output.

## Reproduce

Requirements: Python 3.10 or later, a C++17 compiler and a LaTeX installation.

```
cd verify && ./run_all.sh | diff - expected.txt      # about four minutes on a laptop
cd ../paper && latexmk -pdf note.tex
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
