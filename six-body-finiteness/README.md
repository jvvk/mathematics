# Finitely many central configurations for six bodies with comparable masses

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Left: five equal bodies at the corners of a regular pentagon with a sixth at the centre, each corner pulled to the centre. Right: the range of largest and second largest mass covered when the smallest mass is 1."></p>

<p align="center"><b>Six bodies whose largest mass is at most four times the smallest have only finitely many planar central configurations, up to similarity.</b><br><sub>Two families of masses in Smale's sixth problem · no exceptional masses inside them · proved by hand</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

In a central configuration the pull on each body points to the centre of mass and is proportional to the distance from
it. Smale's sixth problem asks whether every list of positive masses has only finitely many, up to similarity.

- **Theorem A.** Let a ≥ b be the two largest and c the smallest of six positive masses. If 1/√a + 1/√b ≥ 1/√c, there
  are finitely many planar central configurations. In particular this holds when the largest mass is at most four times
  the smallest.
- **Theorem B.** The same holds when five of the six masses are equal and the sixth is arbitrary. Not new as a statement:
  Dr.Jo proved it earlier with computer assistance ([Zenodo 25166170](https://doi.org/10.5281/zenodo.25166170), 13 December 2026). New here is the proof by hand.
- **Known before.** Four bodies (Hampton and Moeckel 2006); five bodies outside an explicit exceptional set (Albouy and
  Kaloshin 2012), with 2026 preprints on all five-body masses; six bodies for generic masses, with exceptions; equal masses
  by computer (Moczurad and Zgliczyński 2019). The paper gives the references.
- **Method.** Infinitely many configurations would give a curve of complex solutions. Where a body's squared distance from
  the centre of mass becomes infinite on that curve, the surviving potential energy is too small.
- **Later work.** One day after v1, Tomar posted a Lean-formalised proof for all six positive masses
  ([arXiv:2612.44272](https://arxiv.org/abs/2612.44272), 28 December 2026), which contains both theorems if it stands.

Preprint v2, 1 January 2027 (v1: 27 December 2026); not peer reviewed. v2 adds the references to Dr.Jo and Tomar and corrects the novelty and openness claims; the mathematics is unchanged. Zenodo: [doi:10.5281/zenodo.25688388](https://doi.org/10.5281/zenodo.25688388) (all versions), the folder at tag `six-body-finiteness-v2`. Hexagon: [2612.09344](https://hexagonmath.org/2612.09344). Prepared with AI assistance.

## What is checked, and how

| Part | Check |
|---|---|
| Theorems A and B | **By hand; not formalised in a proof assistant.** One AI system wrote the proof and a second read all of it twice, in parts. A third repaired one wrong step (found in the first read) and the gaps. A last check confirmed the repairs, recomputed 106 numerical comparisons and found no missing case. No human specialist has checked it |
| Polynomial inequalities used in the text | The programs in `verify/`, in exact integer or rational arithmetic. They check the inequalities, not the logic of the proof |
| The programs | 25 planted errors, each rejected |

## Contents

- `paper/`: `main.tex`, `body.tex` and `main.pdf`.
- `verify/`: the exact programs (table at the end of the paper) and `mutants.py`.

## Reproduce

```
cd paper && latexmk -pdf main.tex
cd ../verify && for f in sharp check_bounds check5 star chord_fixed four grid_limits cone_projection cone_links cone_grid thin unequal; do python3 $f.py; done
```

## Licence

The paper is released under CC BY 4.0 and the code under the MIT licence; the texts are `LICENSE-PAPERS` and `LICENSE-CODE` at the root of the jvvk/mathematics repository.
