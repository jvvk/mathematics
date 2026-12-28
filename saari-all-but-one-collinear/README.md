# Saari's conjecture when all bodies but one stay on a moving line

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Left: four bodies on a slanted line and a fifth body off it. Right: five bodies on one line that turns rigidly about the centre."></p>

<p align="center"><b>Five or more bodies move in a plane under gravity with constant moment of inertia. If all but one of them always lie on a common line, then the whole system turns as a rigid body.</b><br><sub>A case of Saari's conjecture (1970) · any n ≥ 5, any positive masses, the line may move freely · the general conjecture stays open for n ≥ 5</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Saari conjectured in 1970 that a solution of the Newtonian n-body problem with constant moment of inertia is a
relative equilibrium: all distances stay fixed.

- **Theorem 1.** Let n ≥ 5 bodies with positive masses move in the plane without collision, with constant moment of
  inertia. Suppose all bodies except one lie on a common line at every time (the line may translate and turn). Then the
  motion is a uniform rotation, and all n bodies are on one line. *Proved by hand; not formalised.*
- **Theorem 2.** The same, if in addition all n bodies are on one line at some time. *Proved in Lean 4.* It is the first half
  of the proof of Theorem 1.
- **Corollary 3.** These motions are exactly the uniformly rotating collinear central configurations of Euler and Moulton.
- **Known before.** Three bodies (McCord 2004; Moeckel 2005, 2008), and any number of bodies that are all collinear at
  every time (Diacu, Pérez-Chavela and Santoprete 2005). Recent work that we have not checked: four equal masses
  (Mitra and Cao, arXiv:2612.01111), and motions of complex span at most two (truth-mines, pull request 740).
- **Method.** If the last body crosses the line, the velocities are perpendicular to the line at the crossing, and the
  equations become real in imaginary time, where any motion other than a uniform rotation leads to a contradiction. If it
  never crosses, the motion is studied where its shape becomes infinite in complex time: either one body has equal masses
  on its two sides, which fixes it once for all, or groups of bodies with balanced masses stay close together, and the
  first force that does not cancel gives a contradiction.
- **Not shown.** The general conjecture stays open for four or more bodies. The argument does not apply to four bodies.

Preprint v1, 27 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25684488](https://doi.org/10.5281/zenodo.25684488), the folder at tag `saari-all-but-one-collinear-v1`. Hexagon: [2612.09343](https://hexagonmath.org/2612.09343). Prepared with AI assistance.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Theorem 2, and Corollary 3 with the additional assumption (2) | Lean 4 with Mathlib, `Saari.allButOneOnALine` and `Saari.admissible_iff`; no `sorry`, only the axioms `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 1 without assumption (2) (Sections 6 to 9) | **By hand, not formalised.** Checked step by step by one AI system and read in full twice by a second; a third reviewed Section 8.2 and replaced its argument. The errors and gaps found in these checks have been corrected, and the last full read found no wrong step. No human specialist has checked it |
| Formulas of Sections 6 to 9 | `verify/check_no_crossing.py`, exact symbolic computation, 23 formulas; 19 planted errors rejected. `verify/check_repairs.py`: 6 more, 4 planted errors rejected. This checks formulas, not the logic |
| The assumptions can be met (the five-body example of the introduction) | Lean, `Saari.Example.hypotheses_hold` |
| Altered statements | 25 mutants in `lean/scripts/mutants.toml`, each rejected by the unchanged proofs. This shows that the proofs use the assumptions, not that the altered statements are false |
| Formulas and constants of Sections 2 to 5 | `verify/check_paper.py`, exact arithmetic, written from the text and sharing no code with the Lean files; 11 planted errors rejected |
| The printed proof of Lemma 3.4 (convexity and Rolle's theorem) | on paper; the lemma itself is proved in Lean by polynomial identities |

## Contents

- `paper/`: `saari.tex` and `saari.pdf`.
- `lean/`: the formal proof (Lean 4.36.0, Mathlib 4.36.0); see `lean/README.md`.
- `verify/`: `check_paper.py`, `check_no_crossing.py` and `check_repairs.py` (need sympy), `mutate.py` and `mutants.toml` (Python 3.11 or later).

## Reproduce

```
cd paper && latexmk -pdf saari.tex
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
cd ../verify && python3 -I check_paper.py          # a few seconds
python3 -I check_no_crossing.py                    # a few seconds; --mutants for the planted errors
python3 -I check_repairs.py                        # a second
python3 -I mutate.py mutants.toml                  # optional: 11 mutants rejected
```

## Licence

The paper is released under CC BY 4.0 and the code under the MIT licence; the texts are `LICENSE-PAPERS` and `LICENSE-CODE` at the root of the jvvk/mathematics repository. Three definitions in `lean/LeanProofs/Saari/Statement.lean` are taken from truth-mines (MIT licence, see `lean/NOTICE`).
