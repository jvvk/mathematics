# The probability that a Gaussian random polynomial is Hurwitz or Schur stable

<!-- visual:start -->
<p align="center"><b>A random polynomial with independent standard normal coefficients is Hurwitz stable with probability p_n ~ C·2^(−n(n+1)/2)(πn)^(n/4), and p_n strictly decreases. The Schur probability q_n has an exponential rate ρ in [1/2, 1/√2].</b><br><sub>Gasull, Problem 21 (2021) · p_1 = 1/2, p_2 = 1/4, p_3 = 1/16 · C ≈ 0.819 · q_1 > … > q_8 certified · strict decrease of q_n for every n remains open</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Let Q(x) = A_n x^n + … + A_0 have independent standard normal coefficients. Let p_n be the probability that every
root of Q has negative real part (Hurwitz stable: the linear differential equation with characteristic polynomial Q
is asymptotically stable) and q_n the probability that every root lies in the open unit disc (Schur stable: the
same for the linear recurrence). Gasull (SeMA J. 2021, arXiv:2012.02524, Problem 21) asked for the asymptotics of
p_n and whether p_n is strictly decreasing, and the same for q_n.

- **Strict decrease of p_n (new).** p_n < √(n/2^(n−1)) · p_(n−1) for every n ≥ 1.
- **Asymptotic equivalent of p_n (new).** p_n ~ C·2^(−n(n+1)/2)(πn)^(n/4), with C ∈ (0, ∞) an explicit expectation
  over independent beta-type variables (C ≈ 0.819 by simulation; no closed form). The proof writes the stable polynomials of degree n as an n-step
  recursion in one parameter t ∈ (−1, 1) per degree, with an exact Jacobian; the half-plane form is the Cayley image
  of the classical Schur–Cohn step.
- **Volume of the stable simplex.** The probability that Σ b_i x^i is Hurwitz stable for (b_0, …, b_N)
  uniform on the probability simplex is N!·∏_(k≤N) ⌊k/2⌋!⌊(k−1)/2⌋!/k!.
- **Rate of q_n (new).** ρ = lim q_n^(1/n) exists, 1/2 ≤ ρ ≤ 1/√2, log q_n ≤ n log ρ + O(√n log n),
  liminf q_n/q_(n−1) ≥ ρ/√2, and q_n < q_(n−1) on a set of degrees of lower density at least 1/2. q_1 > … > q_8 by a
  certified computation. Strict decrease for every n is open; an exact formula for q_(n−1)/q_n as an expectation
  is given, and simulations to n = 256 put q_n/q_(n−1) near 0.585.

Preprint v1, 25 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25653791](https://doi.org/10.5281/zenodo.25653791), the folder at tag `random-stable-polynomials-v1`. Prepared with AI assistance.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Section 2: Lemmas 2.1 and 2.2, the bijections of Lemmas 2.3 and 2.5, the determinant behind the Schur–Cohn Jacobian | Lean (`lean/`), axioms standard, no `sorry`; 12 statement variants intended to be false, each observed to make the build fail (`lean/scripts/`; coverage in `lean/README.md`) |
| Jacobian (3), Lemma 3.1, Theorems 1 to 3 | proofs on paper (Jacobian (3) and Lemma 3.1 also checked numerically by `verify/recheck.py`) |
| Proposition 1.1, p_1 to p_3, the integral formula of Lemma 3.1 for the half-plane (against p_2, p_3 and direct sampling of p_4 to p_7) and for the disc with the Jacobian of Lemma 2.5 (against direct q_2 to q_8), q_1 = 1/2, q_2 to q_8 inside the certified enclosures (within four standard errors), the enclosures equal to the certificate output | `verify/recheck.py`: Monte Carlo with roots from companion-matrix eigenvalues, sharing no code with the programs below |
| Proposition 6.3 (enclosures of q_2 to q_8) | `verify/certify.cpp`: bounds the integral over boxes of interlacing coordinates with outward rounding (error budget in the proof of Proposition 6.3; the flags in Reproduce are part of it); it prints the enclosures, compared by hand with `finalbounds.txt`; `certify_audit.cpp` is the same program with counters, printing the largest prefix sum and box count used in the rounding argument (`certify_audit.log`) |
| Proposition 7.1 (ratio identity) | `verify/u_ratio_check.py`, against the direct ratios for n = 2 to 8 |
| Simulations of Section 7 | generators only, with no pass/fail test: `verify/ratio.cpp` (Hamiltonian Monte Carlo), `explore.py`, `fixed.py`, `experiment.py`; outputs `ratios.txt`, `numerical.txt`, `fixed.txt`, `results.txt` |
| Planted errors in the two Python checks | 9 mutants, each rejected with a FAIL diagnostic (`verify/mutants.toml`, `verify/mutation-run.log`) |

## Contents

- `paper/`: `stable.tex` and `stable.pdf`.
- `verify/`: `recheck.py` and `u_ratio_check.py` (Python 3.9 or later with NumPy; about two minutes and a few
  seconds), `certify.cpp`, `certify_audit.cpp` and `ratio.cpp` (C++17), the exploratory scripts (NumPy and SciPy) with their outputs,
  `mutate.py` and `mutants.toml` (Python 3.11 or later).
- `lean/`: the Lean 4 formalisation; see `lean/README.md`.

## Reproduce

```
cd paper && latexmk -pdf stable.tex
cd ../verify && python3 -I recheck.py                       # prints PASS
python3 -I u_ratio_check.py                                 # prints PASS
c++ -std=c++17 -O3 -ffp-contract=off -ftrapv -fno-fast-math certify.cpp -o certify
./certify                                                   # about two minutes; compare with finalbounds.txt
c++ -std=c++17 -O3 -ffp-contract=off -ftrapv -fno-fast-math certify_audit.cpp -o certify_audit
./certify_audit 2> audit.txt                                 # optional; compare audit.txt with certify_audit.log
python3 -I mutate.py mutants.toml                           # optional, about fifteen minutes
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
```

## Licence

The paper is released under CC BY 4.0 and the code under the MIT licence; the texts are `LICENSE-PAPERS` and `LICENSE-CODE` at the root of the jvvk/mathematics repository. The Lean folder includes Apache-2.0 files listed in `lean/NOTICE`, not used by the formalisation.
