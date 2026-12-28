# Does more contact tracing always lower the reproduction number?

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Two decreasing curves against the tracing probability. While the epidemic grows, the average over the people infected so far lies above the individual reproduction number. Both equal 1 at tracing probability 0.66."></p>

<p align="center"><b>In a standard epidemic model, tracing a larger share of contacts does lower the reproduction number. While the epidemic grows and some but not all contacts are traced, the individual reproduction number is smaller than the average over the people infected so far.</b><br><sub>Proves a conjecture of Zhang and Britton, Bull. Math. Biol. 84 (2022)</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

An infected person infects others at rate β, recovers at rate γ and is diagnosed at rate δ. Each infection can be traced with probability p.
When somebody is diagnosed, everybody connected to them by a chain of traceable infections stops infecting at once.

- **Theorem 1.** The individual reproduction number of Zhang and Britton is 2β / (βp + γ + δ + √((βp + γ + δ)² − 4βpγ)). It is strictly
  decreasing in p and in δ with the other parameters fixed, and, for p > 0 and fixed β and γ + δ, in the testing fraction δ/(γ + δ). They had conjectured
  the decrease in p and in the testing fraction. Their printed formula of 2022 has a slip in one denominator; taken as printed it is not decreasing in p.
- **Theorem 2.** Let 0 < p < 1. In a growing epidemic that does not die out, the average number of infections made by the people infected so far is
  larger than the individual reproduction number. The two numbers are equal at the threshold, where both are 1.
- **Theorem 3.** This average also decreases strictly in p, as long as the epidemic grows. So does the growth rate.

Whether the average of Theorem 2 decreases in the testing rate δ is left open.

Known before:
- The formula of Theorem 1 follows from formulas (4) and (19) of Britton and Zhang (2025, arXiv:2211.12869v3) for digital tracing, with their share of
  app users in the place of p (0 < p < 1). For γ = 0 the formula and its decrease in p are in Zhang and Britton (2022). New here are the proof that the number
  decreases for every γ, and the slip in the printed formula.
- Both papers say that the individual reproduction number is not the average in a growing epidemic, and Britton and Zhang (2025) explain the bias in words. New here
  are the formula for the average and the proofs of Theorems 2 and 3.
- The critical tracing probability (Britton and Zhang 2025), and, without recovery, a similar bias for the sizes of the groups of traceable people
  (Bertoin 2023).

Preprint v1, 28 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25719990](https://doi.org/10.5281/zenodo.25719990),
identical to this folder at tag `contact-tracing-reproduction-number-v1`. Hexagon: [2612.10542](https://hexagonmath.org/2612.10542). AI tools contributed substantially to this research; the paper ends with a note that says how.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Theorem 1, from the component process | **formalised in Lean 4 with Mathlib**, standard axioms only |
| The slip in the printed formula, and that it is not decreasing | **formalised** with the expected number of events, which Lean computes from the sequence of events; the printed infinite series for it is **not formalised**, and the reproduction number it gives was compared numerically at 72 points |
| Theorems 2 and 3, for the explicit formulas of Section 4 | **formalised** |
| Convergence of the averages over the epidemic (Nerman's theorem), that the solution of the forward equations is the law of the process, the derivation of the formulas of Section 4 from the process, the step from the epidemic to its components | cited or argued in the paper; **not formalised** |
| Both reproduction numbers | compared with simulations of the process that use no formula |
| Numbers and curves in the paper | the formula values and every point of the four curves are recomputed by a separate program, the simulated values by `simulate.py`, and compared with the text |

## Contents
- `paper/`: `tracing.tex`, `tracing.pdf` and the data of Figure 2.
- `verify/`: `paper_numbers.py` recomputes the numbers and curves of the paper; `printed_formula.py` compares the formula defined in Lean, copied by hand, with the
  series printed in 2022; `growth_from_lean.py` evaluates the growth-phase number at four points from a hand copy of the Lean definitions; `scan.py` tests
  Theorem 2, the decrease of both reproduction numbers and of the growth rate in p, and the open question on 300 random sets of parameters (it does not
  test the survival curves S(a)); `simulate.py` simulates the process. `explore.py` holds the formulas used by the last
  three, `figdata.py` writes the data of Figure 2, and `mutants.toml` holds planted errors that the programs reject.
- `lean/`: the formal proof. See `lean/README.md`.

## Reproduce
Requirements: Python 3.11 or later with NumPy and SciPy, and a LaTeX installation.

```
(
set -e   # bash or zsh: stop at the first failure
cd verify
python3 paper_numbers.py
python3 printed_formula.py
python3 growth_from_lean.py
python3 scan.py
python3 simulate.py
cd ../paper && latexmk -pdf tracing.tex
)
```

This takes less than a minute on a laptop with six free cores. `python3 ../lean/scripts/mutate.py mutants.toml`, run in `verify/`, repeats the
test with planted errors (about four minutes). For the Lean proof see `lean/README.md`.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
