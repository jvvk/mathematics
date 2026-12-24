# Exactly four colours for unit-area parallelograms with a prescribed side direction

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="The colouring floor(2xy) mod 4 as coloured bands between hyperbolas, with an area-1 parallelogram with a horizontal side whose four corners have four different colours; beside it a table: one or two prescribed side directions need exactly 4 colours, and for horizontal, vertical and slope 1 the answer lies between 4 and 25"></p>

<p align="center"><b>The least number of colours of the plane with no monochromatic area-1 parallelogram having a side in one or two prescribed directions is exactly 4.</b><br><sub>Erdős and Graham's parallelogram question, with prescribed side directions as in Kovač, Theorem 6.</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Erdős and Graham asked whether every finite colouring of the plane has a colour class containing parallelograms of every area. Kovač (Proc. London Math. Soc., 2026; arXiv:2309.09973, Theorem 6) showed that the answer changes if the parallelogram must have a side parallel to one of finitely many given lines: a finite colouring then avoids all such parallelograms of area 1. For the two coordinate axes his construction uses five colours. This note determines the least number of colours for one or two prescribed directions: it is 4.

- **Four colours suffice.** The colouring $`c(x, y) = \lfloor 2xy\rfloor \bmod 4`$ has no monochromatic area-1 parallelogram with a horizontal or a vertical side: the alternating sum of $`2xy`$ over the corners is $`\pm 2`$, while four values in one colour class have an alternating sum of floors divisible by 4 and of fractional parts in $`(-2, 2)`$. A linear map handles any two directions.
- **Three colours never suffice, even for non-measurable colourings.** In every 3-colouring of the plane some colour class contains, for every $`A > 0`$, a parallelogram of area $`A`$ with a side in the prescribed direction. The proof restricts the colouring to a rational grid and takes an invariant measure on the colourings that avoid such parallelograms. Two colour-$`k`$ pairs at distance $`d`$ on rows `A_k/d` apart are forbidden, so the chance that a row has such a pair is at most 1/2. A return-time form of Kneser's theorem (Björklund, Fish and Shkredov, J. Éc. polytech. Math. 8, 2021, Corollary 1.7) bounds the same chance from below by $`\min (1, 2\beta )`$ for a colour of density `β`. Three colours then give `2 ≤ 3/2`.

For three directions the answer is open: for horizontal, vertical and slope 1 it lies between 4 and 25 (Kovač's construction). A positive answer to the original all-directions question was submitted on 28 November 2026 as a Lean proof to the Open Math Agents project (pull request 37124). That proof varies the side direction and does not bear on prescribed directions.

Note v1, 29 November 2026: a new result (an exact value in a prescribed-direction case of a published problem). Not peer reviewed. Zenodo: [doi:10.5281/zenodo.24657543](https://doi.org/10.5281/zenodo.24657543); GitHub tag `four-colours-prescribed-side-v1`. Hexagon: [2612.02293](https://hexagonmath.org/2612.02293).

AI use: the four-colouring and the proof of the lower bound were found with OpenAI's Codex (GPT-6.1). Anthropic's Claude Fable (5.2) simplified the lower-bound proof, and Anthropic's Claude (Opus 5.5) checked both, wrote the Lean formalisation and the verification programs, found the citation for the return-time theorem, and drafted the note. Codex also reviewed the note. The author directed the work and is responsible for its content.

## Contents

- `paper/`: `fourcolours.tex` and `fourcolours.pdf`.
- `verify/` (Python 3.11 or later, standard library only). Each check exits nonzero and prints `FAIL` on failure, and refuses to run under `python3 -O`.
  - `check_random_exact.py`: 400,000 random area-1 parallelograms with a horizontal or vertical side, in exact rational arithmetic; none is monochromatic. Also rechecks the colours in Figure 1.
  - `check_grid_exhaustive.py` (shares no code with the first): every area-1 parallelogram with a horizontal side on the 241 × 241 grid of rationals with denominators dividing 60 in $`[-2, 2]^{2}`$ (vertical sides by symmetry); none is monochromatic.
  - `run_all.py`: runs both.
  - `mutants/claims.toml` with `mutate.py`: four false variants (three colours, area 2, in each program); every one is rejected.
- `lean/`: a Lean 4 project pinned to the Mathlib version it was checked with. `FourColour.no_mono_horizontal` and `no_mono_vertical` (Proposition 2) use only the standard axioms. `ThreeColour.three_colour` (Theorem 3) uses only the standard axioms and the hypothesis `KneserOpen` (Kneser's theorem for compact abelian groups with no proper open subgroup); it proves its own form of the return-time theorem from it. `lean/README.md` maps the Lean names to the paper.

## Reproduce

```
cd verify
python3 run_all.py
python3 mutants/mutate.py mutants/claims.toml
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
cd scripts && python3 mutate.py mutants.toml
cd ../../paper && latexmk -pdf fourcolours.tex
```

`run_all.py` takes a few seconds; the Lean mutation suite about ten minutes.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
