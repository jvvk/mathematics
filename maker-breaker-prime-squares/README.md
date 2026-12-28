# A Maker-Breaker game with unit fractions: Maker can win on {1, …, p²}

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="The five forced moves 1, 1848, 1849, 1806, 1846 on the numbers 1 to 1849, and two bars showing that 1118 and 1677 each complete a sum equal to 1."></p>

<p align="center"><b>Maker can win on {1, …, 43²}, and on {1, …, p²} for infinitely many primes p.</b><br><sub>Disproves Conjecture 5.6 of Gaiser and Horn, Integers 24 (2024), #A42</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Maker and Breaker take turns to claim numbers from {1, …, n}. Maker moves first and wins on owning numbers with
1/x₁ + … + 1/x_k = 1/y, where the x_i may repeat. f(k, −1) is the least n for which Maker can force a win. Gaiser and Horn
([arXiv:2309.09145](https://arxiv.org/abs/2309.09145)) proved k+1 ≤ f(k, −1) ≤ k+2 for k ≥ 4, and conjectured f(k, −1) = k+2 when k+1 is the
square of an odd prime.

- **Theorem 3.** Let p = 43, or let p be a prime with p ≡ 82 (mod 143). Then f(p²−1, −1) = p² = k+1. So the conjecture
  fails for infinitely many primes; the first in the family is 797.

After 1 and p² Maker claims p²−3, which makes two threats at once. Which other primes behave like this is open. We do not
know whether 43 is the least.

Preprint v1, 27 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25685708](https://doi.org/10.5281/zenodo.25685708),
identical to this folder at tag `maker-breaker-prime-squares-v1`. Hexagon: [2612.09274](https://hexagonmath.org/2612.09274). Prepared with AI assistance.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Maker wins on {1, …, p²} for p = 43 and for infinitely many primes p | **formalised in Lean 4 with Mathlib**, standard axioms only |
| The lower bound f(k, −1) ≥ k+1 | quoted from Gaiser and Horn, with a short proof in the paper; **not formalised** |
| The line of play | checked in exact arithmetic for p = 43 and for all p < 60000 in the family |
| No double threat of this kind for p < 43; only 1846 for p = 43 | computed by the same program; it does not decide the game for p < 43 |

## Contents
- `paper/`: `primesquare.tex` and `primesquare.pdf`.
- `verify/`: `check.py`, its expected output, and `mutants.toml`, five planted errors that the program rejects.
- `lean/`: the formal proof, `makerWins_43`, `makerWins_family` and `infinite_counterexamples`. See `lean/README.md`.

## Reproduce
Requirements: Python 3.9 or later (standard library only) and a LaTeX installation.

```
set -o pipefail
(cd verify && python3 -I check.py | diff - check_output.txt)
(cd paper && latexmk -pdf primesquare.tex)
```

The program takes about a second. For the Lean proof see `lean/README.md`.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
