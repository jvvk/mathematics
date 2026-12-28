# Most five-celled animals tile the plane

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Part of a tiling by the cells 0, 1, 2, 4, 5 of a line. Four shades show the four orientations of the tile, and one copy of each is outlined."></p>

<p align="center"><b>Take any five cells of the square grid, as far apart as you like. In the limit of large boxes, at least 98.36% of such patterns tile the plane by translations and rotations.</b><br><sub>Partial answer to a question of Klarner (1972), asked again as <a href="https://mathoverflow.net/q/380490">MathOverflow 380490</a></sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

An animal is a finite set of cells of the square grid, not necessarily connected. Does every animal with five cells tile the plane?
Coppersmith proved in 1985 that every animal with four cells does, and some with six cells do not. For five cells the question is still open.
Reflections are not used here.

- **Theorem 1.** The proportion of five-celled animals in an N × N box that tile has lower limit at least 14091662359/14325390625 > 0.9836.
  With half-turns only it is at least 393/403. Translations alone give 171/806, about 21%, by theorems of Szegedy and of Rao and Xue.
- **Theorem 2.** Five cells in a line, read as integers whose differences have no common factor, tile if exactly two of them agree modulo 5,
  and in most cases with two such pairs.
- **Theorem 3.** No finite list of period lattices can settle the question.

Whether every five-celled animal tiles is not settled. Section 7 of the paper lists the cases that remain.

Preprint v1, 28 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25730282](https://doi.org/10.5281/zenodo.25730282). Hexagon: [2612.10631](https://hexagonmath.org/2612.10631).
Prepared with AI assistance, as described in the paper's acknowledgement.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| The tiling rules: Lemmas 4, 6, 7, Theorems 2, 3, 8, Propositions 9, 10, 11 | proved in the paper and **formalised in Lean 4 with Mathlib**, standard axioms only; also run on random animals in `verify/` |
| Theorem 1: the counting in Section 5 | proved in the paper, **not in Lean**; the proportions are compared with random samples |
| 171/806 for translations alone | the enumeration is in `verify/`; the criterion is cited |
| Proposition 14 and the periodicity remark | proved in the paper only |
| Every animal in a 10 × 10 box tiles | computer search; a second program checks every tiling found and that no animal is missing |

## Contents

- `paper/`: `paper.tex` and `paper.pdf`. `fig_four.py` checks and draws Figure 3.
- `verify/`: `check_paper.py` codes each tiling rule from the wording of the paper, tests it on random animals and rejects altered rules.
  `check_density.py` and `translation_baseline.py` test the proportions, and `bound.py` recomputes the constant of Theorem 1.
  `check_lean_hypotheses.py` finds animals that meet the hypotheses of the Lean statements of
  Theorem 8 and Propositions 9, 10 and 11. `tile_dump.c` is the box search and
  `check_dump.py` checks its tilings. `run_all.sh` runs everything except the full box search; `expected.txt` is its output.
- `lean/`: the formal proof. See `lean/README.md`.

## Reproduce

Requirements: Python 3.10 or later, a C compiler and a LaTeX installation.

```
cd verify && ./run_all.sh | diff - expected.txt                                        # under a minute
cc -O2 -o tile_dump tile_dump.c && ./tile_dump 10 10 40 0 | python3 -I check_dump.py 10   # the 10 × 10 box, about two minutes
cd ../paper && latexmk -pdf paper.tex
```

For the Lean proof see `lean/README.md`.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
