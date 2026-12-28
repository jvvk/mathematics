# Graphs with the largest sum of cubed degree differences

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="A graph on ten vertices. Two vertices are joined to every other vertex and there are no other edges."></p>

<p align="center"><b>For every n ≥ 4 the sum of |dᵢ − dⱼ|³ over all pairs of vertices is largest when ⌊(n+1)/5⌋ vertices are joined to everything<br>and there are no other edges, or for the complement of that graph.</b><br><sub>Answers <a href="https://math.stackexchange.com/q/3564278">Mathematics Stack Exchange 3564278</a> and <a href="https://mathoverflow.net/q/353847">MathOverflow 353847</a></sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

For a simple graph with degrees d₁, …, dₙ let F be the sum of |dᵢ − dⱼ|³ over all ordered pairs (i, j).

**Theorem.** Let n ≥ 4 and k = ⌊(n+1)/5⌋. Every graph on n vertices has F ≤ 2k(n−k)(n−1−k)³. Equality holds only for the graph in which k
vertices are joined to every other vertex and there are no other edges, and for its complement.

The question was asked in February 2020. Aaron Meyerowitz guessed the answer on MathOverflow in the same month. We found no earlier proof.

Preprint v1, 28 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25730904](https://doi.org/10.5281/zenodo.25730904). Hexagon: [2612.10639](https://hexagonmath.org/2612.10639). Prepared with AI assistance: OpenAI's Codex found the proof of the upper bound, and Anthropic's Claude checked it, shortened its finite part, proved the remaining lemmas, wrote the Lean proof and drafted the text (details in the paper's acknowledgement). The author is responsible for the content.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| The theorem, with the case of equality | proved in the paper and **formalised in Lean 4 with Mathlib**, standard axioms only |
| The finite checks in Section 4 | also by `verify/check.py`, which shares no code with the Lean proof |
| The inequalities of Section 3 | tested by `verify/check.py` on every threshold graph with 4 ≤ n ≤ 15 |
| The maximum for small n | `verify/exhaustive.c` goes through all threshold graphs on n vertices; run for every n from 4 to 30 |

## Contents

- `paper/`: `note.tex` and `note.pdf`.
- `verify/`: `check.py` and `mutants.py`, which plants ten errors in it, all rejected. `run_all.sh` runs both, and `expected.txt` is the output.
  `exhaustive.c` is the exhaustive search.
- `lean/`: the formal proof. See `lean/README.md`.

## Reproduce

Requirements: Python 3.10 or later, a C compiler for the exhaustive search, and a LaTeX installation.

```
cd verify && ./run_all.sh | diff - expected.txt      # a few seconds
cc -O2 -o exhaustive exhaustive.c && ./exhaustive 24      # one n at a time; n = 30 takes about a minute
cd ../paper && latexmk -pdf note.tex
```

For the Lean proof see `lean/README.md`.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
