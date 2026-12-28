# t-tone colourings of long cycles, and 3-tone colourings of trees

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Left: a cycle of eight vertices with two of five colours at each vertex. Right: a tree of maximum degree three with three of nine colours at each vertex."></p>

<p align="center"><b>Long cycles need no more colours than paths, and for three colours per vertex a tree needs no more than a star.</b><br><sub>Cranston and LaFayette, Conjecture 4.5 (2023) · Bennett and Nichols, Conjecture 1, case t = 3 (2025)</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

In a *t-tone colouring* every vertex gets a set of t colours, and two vertices at distance d share fewer than d colours.
τ_t(G) is the least number of colours needed.

- **Theorem 2.** For every t ≥ 2 there is an N such that τ_t(C_n) = τ_t(P_n) for all n ≥ N. This is Conjecture 4.5 of
  Cranston and LaFayette (Australas. J. Combin. 86(3), 2023). The cases t = 2, …, 5 were known.
- **Theorem 4.** τ_3(T) = τ_3(S_Δ) for every tree T of maximum degree Δ ≥ 2, where S_Δ is the star with Δ leaves. This is
  the case t = 3 of Conjecture 1 of Bennett and Nichols ([arXiv:2510.13382](https://arxiv.org/abs/2510.13382)), who had checked 2 ≤ Δ ≤ 7.
  Their conjecture for t ≥ 4 is not treated here.

Both proofs start from a colouring with good local structure and repair it by exchanging pairs of colours. The proof gives
no useful value for N.

Preprint v1, 27 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25685706](https://doi.org/10.5281/zenodo.25685706),
identical to this folder at tag `t-tone-cycles-and-trees-v1`. Hexagon: [2612.09273](https://hexagonmath.org/2612.09273). Prepared with AI assistance.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Theorem 2 | **formalised in Lean 4 with Mathlib**, standard axioms only |
| Theorem 4, τ_3(T) = τ_3(S_Δ) | **formalised in Lean 4 with Mathlib**, standard axioms only, for finite and infinite trees |
| The value of τ_3(S_Δ) through triple packings | proved in the paper; the packing numbers are quoted from Brouwer, Shearer, Sloane and Smith; **not formalised** |
| The formula for τ_t(P_n) | quoted from Bickle and Phillips; for long paths it is also part of the Lean proof |
| The constructions | tested from the definitions by two programs, for small parameters only |

## Contents
- `paper/`: `ttone.tex` and `ttone.pdf`.
- `verify/`: `cycles.py` and `trees.py` with their expected outputs, and `mutants.toml`, seven planted errors that the
  programs reject. `verify/README.md` gives the ranges tested. No proof depends on them.
- `lean/`: the formal proofs, `cycle_eq_path` and `tree_eq_star`. See `lean/README.md`.

## Reproduce
Requirements: Python 3.9 or later (standard library only) and a LaTeX installation.

```
set -o pipefail
(cd verify && python3 -I cycles.py | diff - cycles_output.txt)
(cd verify && python3 -I trees.py | diff - trees_output.txt)
(cd paper && latexmk -pdf ttone.tex)
```

The programs take about ten seconds together. For the Lean proofs see `lean/README.md`.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
