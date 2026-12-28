# Catching the centroid

<!-- visual:start -->
<p align="center"><img src="https://raw.githubusercontent.com/jvvk/jvvk/94b3808cc162615b4da75b474ef30860491971b3/assets/centroid-circle.svg" width="760" alt="Catching the centroid"></p>

<p align="center"><b>A circle on a random diameter of a convex region surrounds a given interior point with probability at most 1/3 + (ln 3)/6 ≈ 0.5164, and only the centre of an equilateral triangle attains this.</b><br><sub>Conjecture proved · computer-assisted for triangles · weaker bound 14/27 in Lean</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean proof</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Pick two random points $`X`$ and $`Y`$ in a planar convex region $`K`$ and draw the circle with diameter $`XY`$. Dan asked on Mathematics Stack Exchange ([question 5101873](https://math.stackexchange.com/q/5101873)) which convex shape makes this circle most likely to contain the centre of $`K`$, by default the centroid. A disc or a square gives $`1/2`$, an equilateral triangle gives $`1/3 + \tfrac16\ln 3 \approx 0.5164`$, and Ethan Bolker conjectured there that the equilateral triangle is best. The paper proves this.

- **Theorem 1.** For every planar convex region $`K`$ and every interior point $`c`$, the circle surrounds $`c`$ with probability at most $`1/3 + \tfrac16\ln 3`$, with equality only when $`K`$ is an equilateral triangle and $`c`$ its centre.

The proof has three parts.

1. A best region is a polygon with an odd number $`m`$ of sides, and each of the $`m`$ corners that stick out of its reflection $`-K`$ holds more than 3.28% of the area (Proposition 4). By hand.
2. For $`m \ge 5`$ the smallest such corner holds at most 2.12% (Proposition 5). By hand.
3. For triangles the problem has four parameters, and an exhaustive search in interval arithmetic leaves only the equilateral triangle (Proposition 7). By computer.

The paper also keeps the main result of version 1, a short proof of the weaker bound $`14/27`$ for the centroid (Proposition 8). That bound is formally verified in Lean 4, with the theorems of Winternitz (in Grünbaum's form) and Stewart as hypotheses. Theorem 1 itself is not formalised.

Preprint v2, 28 December 2026 (v1: 10 October 2026); not peer reviewed. Zenodo: [doi:10.5281/zenodo.25726495](https://doi.org/10.5281/zenodo.25726495). Hexagon: [2612.10308](https://hexagonmath.org/2612.10308). Version 1 proved only the bound $`14/27`$. Prepared with AI assistance.

## Contents

- `paper/`: `note.tex`, `note.pdf`, and the figures, written by `gen_figs.py`.
- `verify/triangle/`: the computer-assisted part.
  - `triangle.cpp`: the search. The bounds by which boxes are discarded or shrunk are rounded outwards; ordinary rounding is used only for choices that do not affect validity, as the paper explains.
  - `run.py`: runs all 32 parts and checks that each one finished and that the totals are those of Table 1. `run.txt` is a recorded output.
  - `mutants.py`: eight wrong variants of the program. Six must fail its own checks, and two must be unfinished after 15,000 boxes, more than the correct program needs.
  - `recheck.py`: compares the program's enclosures with values computed straight from the definitions, sharing no code with it (tolerance $`10^{-11}`$).
- `lean/`: the Lean 4 proof of the bound $`14/27`$; `lean/README.md` maps results to Lean names.

The numerical programs of version 1 are not used any more. They are at the tag `catching-the-centroid-v1`. One of them, `exact.py`, is ordinary numerical quadrature and loses accuracy on extremely thin polygons.

## Reproduce

```
set -e
cd verify/triangle
python3 run.py 4                                  # all 32 parts, about three CPU minutes
c++ -O2 -std=c++17 -ffp-contract=off -o triangle triangle.cpp
python3 recheck.py ./triangle
python3 mutants.py
cd ../../lean
lake exe cache get
lake build LeanProofs
lake env lean CheckClaims.lean
cd ../paper
python3 gen_figs.py
latexmk -pdf note.tex
```

The Python programs need NumPy.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
