# A broken stick and a Feynman diagram

<!-- visual:start -->
<p align="center"><img src="https://raw.githubusercontent.com/jvvk/jvvk/a56f33dfb3cc4e4d00cef571d0339b3cdb9f0ce3/assets/broken-stick.svg" width="760" alt="A broken stick and a Feynman diagram"></p>

<p align="center"><b>The chance that six random pieces of a stick make a tetrahedron is a three-loop Feynman diagram; version 2 gives an exact series for it, 0.0125749944…, not 1/79.</b><br><sub>Exact series proved · algebra of the Feynman identity in Lean · no finite closed form</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean proof</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Break a stick at five random points and lay the six pieces, in a fixed order, on the edges of a tetrahedron. Benjamin Dickman asked on MathOverflow ([question 142983](https://mathoverflow.net/q/142983)) how often a tetrahedron with these edge lengths exists when the pieces may go on the edges in any order. The earlier numbers were bounds and numerical estimates, one of which, $`1/79`$ for the fixed order, turns out to be wrong.

**An exact series (Theorem 2, new in version 2).** Attach two numbers $`(H, F)`$ to each pair of positive integers $`(a, b)`$, starting from

| $`(a,b)`$ | $`(1,1)`$ | $`(1,2)`$ and $`(2,1)`$ | $`(2,2)`$ |
|---|---|---|---|
| $`H`$ | $`\tau`$ | $`\pi^2/4`$ | $`\pi/2`$ |
| $`F`$ | $`-\tau/2 + \pi^2/(8\tau)`$ | $`-\pi^2/8`$ | $`-\pi/3`$ |

with $`\tau = \Gamma(1/4)^4/(16\pi)`$, and increase $`a`$ by 2 with $`H' = H + F/a`$, $`F' = (aF - bH')/(a+b+1)`$, and $`b`$ in the same way. Simple products and binomial sums of these numbers give $`d_k`$, and

$`p_3 = \frac{32}{81} \sum_{k \ge 0} \binom{k+4}{4} \frac{d_k}{3^k} = 0.01257499441669883314740796860330\dots`$,

with a proved error bound that falls like $`3^{-k}`$ times a polynomial. The proof is by hand and complete in the paper. Z. He announced a different convergent series in December 2026, with an error bound that falls like $`N^{-\varepsilon}`$, $`0 < \varepsilon < 1`$ ([abstract](https://api.datacite.org/dois/10.5281/zenodo.25066395); the text has been removed). By a relation that Z. He also announced (its leading term is explained in the paper), $`p_3/2880`$ is the constant in the count of tetrahedra with integer edges and perimeter $`m`$, $`t_m \sim m^5/229025.9466\dots`$, in place of the $`229024`$ conjectured from data by East, Hendriksen and Park.

**A Feynman integral (Theorem 1).** The probability is also a Feynman integral. For $`N = n(n+1)/2`$ pieces laid on the edges of an $`n`$-simplex,

$`p_n = C_n \int \prod \beta_e^{(n-2)/2} e^{-\sum \beta } / U(\beta )^{(n+1)/2} d\beta`$,   $`C_n = 2^{N-n} \pi^{-N/2} \Gamma_n((n+1)/2)`$,

where $`U`$ is the first Symanzik polynomial of the complete graph $`K_{n+1}`$ (a sum over spanning trees). So $`p_n`$ is the vacuum diagram of $`K_{n+1}`$ in dimension $`n + 1`$ with unit masses and every propagator raised to the power $`n/2`$:

- $`n = 2`$: a one-loop triangle in three dimensions, which gives the classical $`1/4`$;
- $`n = 3`$: the three-loop tetrahedron in four dimensions with propagators $`(q^{2} + 1)^{-3/2}`$, $`p_3 = (\pi^{2}/16) T`$;
- $`n = 4`$: $`p_4 = 1.0584 \times 10^{-4}`$ (Monte Carlo).

The route is classical step by step (exponential spacings, Schoenberg's criterion, the Schwinger representation, Siegel's matrix gamma integral, Kirchhoff's matrix-tree theorem); the link between the broken stick and this Feynman diagram, with its constant, was new in version 1 (10 October 2026) as far as a dated literature search could find. The matching measure on edge lengths was known (David, Duplantier and Guitter 1993; Baratin and Freidel 2007). Two numerical integrations agree with the series to within $`10^{-12}`$, which corrects the value $`1/79`$ reported from simulation. For the question as asked, with the pieces placed in any order, the probability is $`0.0652817 \pm 0.0000003`$, consistent with the estimates of 2013. No finite closed form is known for either probability, and the question for any order remains open.

Preprint v2, 28 December 2026 (v1: 10 October 2026); not peer reviewed. Zenodo: [doi:10.5281/zenodo.25726515](https://doi.org/10.5281/zenodo.25726515). Hexagon: [2612.10357](https://hexagonmath.org/2612.10357). Version 2 adds Theorem 2. The algebra of Theorem 1 for the triangle and the tetrahedron is checked in Lean 4 (`lean/`, standard axioms only); Lean does not state the theorem itself, and the analytic inputs are quoted; Theorem 2 is not formalised. Prepared with AI assistance.

## Contents

- `paper/`: `note.tex`, `note.pdf` and the figure sources `fig_*.tex`.
- `lean/`: a Lake project pinned to Lean 4.34.0 and Mathlib v4.34.0; `lean/README.md` maps results to Lean names, `CheckClaims.lean` prints their axioms, `scripts/mutants.py` runs 14 mutation tests.
- `verify/`:
  - `series.py`: Theorem 2, with 100 digits of $`p_3`$; `series.py pslq` runs the integer-relation search.
  - `marked.py`: $`p_3`$ by the hinge reduction and quadrature in elliptic coordinates (`cyl` mode), the triangle control, and plain Monte Carlo.
  - `feynman_hp.py`: $`p_3`$ from the simplex form of Theorem 1 by sector decomposition and Gauss quadrature; `feynman.py` the same by Monte Carlo.
  - `general_n.py`: Theorem 1 tested by Monte Carlo on both sides for $`n = 2, 3, 4`$ (`general_n.log` is the run quoted in the paper).
  - `unmarked.c`: the unordered probability by randomised quasi-Monte Carlo over the 30 essentially different orders.
  - `check.py` compares the programs with the numbers stated in the paper, using smaller samples for the Monte Carlo ones (`check.py converge` runs the full quadrature sequences, about five minutes); `mutants.py` checks that eight wrong variants of the programs fail it.
  - `recheck/recheck.py`: an independent check sharing no code with the rest (direct Monte Carlo excluding $`1/79`$, the simplex form with its own spanning-tree enumeration, the constants in mpmath, Zare's $`1/54`$, $`p_4`$, the unordered value over all 720 orders, the angular integral (12) and the numbers $`c_{ij}`$, $`i, j \le 5`$, by quadrature) and four mutants of its own. `recheck-full.log` is the full run.

## Reproduce

```
cd verify
python3 series.py                                   # Theorem 2, a second
python3 check.py && python3 mutants.py            # about a minute each
python3 marked.py cyl 40 24                         # p_3 = 0.0125749944167..., about a minute
python3 marked.py mc 3e8                            # the plain simulation quoted in the paper
python3 feynman_hp.py 44                            # the second method, about a minute
python3 general_n.py 2e7                            # Theorem 1 for n = 2, 3, 4
cc -O2 -o unmarked unmarked.c -lm && ./unmarked unmarked 26 16 1   # unordered probability
python3 recheck/recheck.py                          # about two minutes
cd ../paper && latexmk -pdf note.tex
cd ../lean && lake exe cache get && lake build LeanProofs && lake env lean CheckClaims.lean
```

The Python programs need NumPy, SciPy and mpmath.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
