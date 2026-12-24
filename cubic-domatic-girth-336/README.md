# Cubic bipartite graphs of girth at least 336 split into three dominating sets

<!-- visual:start -->
<p align="center"><b>Every cubic bipartite graph of girth at least 336, and every cubic graph with a perfect matching and girth at least 337, splits into three dominating sets.</b><br><sub>New partial result on a published conjecture · in Lean (whole proof, including the exact computation)</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean proof</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Kostochka asked whether the vertex set of every cubic bipartite graph can be partitioned into three dominating sets, and Henning posed this as a conjecture ([Graph Theory: Favorite Conjectures and Open Problems 1](https://doi.org/10.1007/978-3-319-31940-7_15), Springer 2016, Chapter 15, Conjecture 4). Equivalently, some colouring with three colours gives every closed neighbourhood all three colours. This paper proves it for cubic bipartite graphs of girth at least 336, and more generally for cubic graphs with a perfect matching and girth at least 337 (Theorem 1).

Remove a perfect matching and colour each remaining cycle periodically, 0, 1, 2, 0, 1, 2, …, from a random phase per slot of 168 to 252 vertices. In each slot a window of 84 vertices is recoloured so that the phases of neighbouring slots fit, and each window vertex takes a missing colour from its matching partner. Each slot chooses at random between two disjoint candidate windows, and the vertices of the unchosen candidate keep their periodic colour and offer it to the windows of other slots. Girth keeps the partners of one window in distinct slots, so their offers are independent: blank with probability 1/2, each colour with probability 1/6. The probability that a window cannot be completed is computed exactly by a dynamic programme over sets of colour pairs (about 1.188 × 10⁻⁵), and the Lovász local lemma, with at most 29,242 dependencies per event, finishes the proof (e·p·(d+1) < 0.9444).

Preprint v1, 21 December 2026, not peer reviewed. Zenodo: [doi:10.5281/zenodo.25503777](https://doi.org/10.5281/zenodo.25503777), identical to this folder at tag `cubic-domatic-girth-336-v1`. Hexagon: [2612.05649](https://hexagonmath.org/2612.05649). The author used AI tools in this work: the two-window construction, the exact failure computation and the girth bound 336 were found by Codex (OpenAI, model gpt-6.3-astra), improving an earlier one-window version at girth 8850 found and formalised by Claude Opus 5.5 (Anthropic); Claude checked the construction independently and wrote the Lean formalisation and the paper. The author is responsible for its content.

## Contents

- `paper/`: `main.tex` and `main.pdf`.
- `lean/`: a Lake project pinned to Lean 4.36.0 and Mathlib v4.36.0. `LeanProofs/DomaticGirth336/` proves Theorem 1 from the graph up: cycle model and girth separation, slots and windows, the colouring and its correctness, the exact law of a bad event as a sum over fibres of the uniform product measure, the dependency count and the local lemma. The window constant M₈₄ is computed by the Lean kernel (`decide +kernel`, a few minutes): this is the proof's computer-assisted step. König's theorem (a cubic bipartite graph has a perfect matching) is cited, not formalised: the bipartite statement takes the matching as a hypothesis. `lean/README.md` maps the paper to Lean names, `CheckClaims.lean` prints their axioms, and `scripts/mutants.toml` holds the mutation tests.
- `verify/window_dp.py`: an independent exact-rational recheck of the window computation (sharing no code with Lean): agreement with brute force for windows of length at most 5, the weights F₁, F₂ and M₈₄, the dependency bound, the margin, and the failure of the test at width 83. `verify/mutants.toml`: 6 planted errors, all rejected.

## Reproduce

```
cd paper && latexmk -pdf main.tex
cd ../verify && python3 -I window_dp.py                       # under a second
python3 -I mutate.py mutants.toml                              # optional: 6 mutants, under a minute
cd ../lean && lake exe cache get && lake build LeanProofs && lake env lean CheckClaims.lean
cd scripts && python3 -I mutate.py mutants.toml                # optional: 15 mutants, about 40 minutes (pre-release run: runs/mutation-summary.txt)
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE). `lean/LeanProofs/Vendor/TauCetiLLL/` holds three files of the Lovász local lemma from TauCetiProject/TauCeti under the Apache License 2.0, and `lean/PaperLib/` unchanged files from google-deepmind/formal-papers under the same licence (`lean/NOTICE`, `lean/LICENSES/`); the proofs here do not import PaperLib.
