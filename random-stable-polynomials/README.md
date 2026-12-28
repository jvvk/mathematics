# The probability that a Gaussian random polynomial is Hurwitz or Schur stable

<!-- visual:start -->
<p align="center"><b>A random polynomial with independent standard normal coefficients is Hurwitz stable with probability p_n ~ C·2^(−n(n+1)/2)(πn)^(n/4), and p_n strictly decreases. The Schur probability q_n has an exponential rate ρ in [1/2, 0.6586], and q_1 > … > q_21.</b><br><sub>Gasull, Problem 21 (2021) · p_1 = 1/2, p_2 = 1/4, p_3 = 1/16 · C ≈ 0.819 · q_1 > … > q_21 certified · strict decreases have lower density > 7/12 · strict decrease of q_n for every n remains open</sub></p>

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
- **Rate of q_n (new).** ρ = lim q_n^(1/n) exists, 1/2 ≤ ρ ≤ (256/(24π³))^(1/14)(3/7)^(3/14)(4/7)^(2/7) = 0.65857…,
  log q_n ≤ n log ρ + O(√n log n), and liminf q_n/q_(n−1) > ρ^(12/7).
- **Adjacent ratios (new in version 2).** q_n < q_(n−1) for 2 ≤ n ≤ 21, by certified computation in exact integer and
  rational arithmetic (q_n/q_(n−1) ≤ 39/40 for 3 ≤ n ≤ 17; ≤ 0.926, 0.922, 0.987, 0.988 for n = 18 to 21). On
  intervals of degrees (M, N] with N − M ≥ εN, the proportion of j with q_j < q_(j−1) is eventually greater than 7/12. Strict decrease for every n is open; an exact formula for q_(n−1)/q_n as an expectation
  is given, and simulations to n = 256 put q_n/q_(n−1) near 0.585.

Preprint v2, 26 December 2026 (v1: 25 December 2026); not peer reviewed. Version 2 adds Section 8 (adjacent ratios): q_1 > … > q_21, ρ ≤ 0.6586 and lower density greater than 7/12, replacing q_1 > … > q_8, ρ ≤ 1/√2 and density 1/2. Zenodo: [doi:10.5281/zenodo.25670229](https://doi.org/10.5281/zenodo.25670229) (version 2; version 1: [doi:10.5281/zenodo.25653791](https://doi.org/10.5281/zenodo.25653791)), the folder at tag `random-stable-polynomials-v2` (version 1: `random-stable-polynomials-v1`). Hexagon: [2612.08333](https://hexagonmath.org/2612.08333). Prepared with AI assistance.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Section 2: Lemmas 2.1 and 2.2, the bijections of Lemmas 2.3 and 2.5, the determinant behind the Schur–Cohn Jacobian | Lean (`lean/`), axioms standard, no `sorry`; 12 statement variants intended to be false, each observed to make the build fail (`lean/scripts/`; coverage in `lean/README.md`) |
| Section 8: the closed form of R(7,1), the inequalities `R(2,5/12) < 2^(-7/24)` and `R(7,1)^14 < (8/9)^49`, the Hölder interpolation and secant comparison, and the density argument of Theorem 4(c) (rate, liminf bound and Theorem 4(b) as hypotheses) | Lean (`lean/`, `GasullHurwitz.Adjacent`), axioms standard, no `sorry`; 8 statement variants intended to be false, each observed to make the build fail |
| Jacobian (3), Lemma 3.1, Theorems 1 to 3 | proofs on paper (Lemma 3.1 also checked numerically by `verify/recheck.py`, and the Jacobian (3) in integrated form, through the simplex volumes; the pointwise Jacobian is not tested) |
| Proposition 1.1, p_1 to p_3, the integral formula of Lemma 3.1 for the half-plane (against p_2, p_3 and direct sampling of p_4 to p_7) and for the disc with the Jacobian of Lemma 2.5 (against direct q_2 to q_8), q_1 = 1/2, q_2 to q_8 inside the certified enclosures of `finalbounds.txt` (within four standard errors; the paper prints these enclosures rounded outwards to five decimals, and contains them), the enclosures equal to the certificate output | `verify/recheck.py`: Monte Carlo with roots from companion-matrix eigenvalues, sharing no code with the programs below |
| Proposition 6.3 (enclosures of q_2 to q_8) | `verify/certify.cpp`: bounds the integral over boxes of interlacing coordinates with outward rounding (error budget in the proof of Proposition 6.3; the flags in Reproduce are part of it); it prints the enclosures, compared by hand with `finalbounds.txt`; `certify_audit.cpp` is the same program with counters, printing the largest prefix sum and box count used in the rounding argument (`certify_audit.log`) |
| Proposition 7.1 (ratio identity) | `verify/u_ratio_check.py`, against the direct ratios for n = 2 to 8 |
| Simulations of Section 7 | generators only, with no pass/fail test: `verify/ratio.cpp` (Hamiltonian Monte Carlo), `explore.py`, `fixed.py`, `experiment.py`; outputs `ratios.txt`, `numerical.txt`, `fixed.txt`, `results.txt` |
| Theorem 4(a) (Section 8), degrees 3 to 17 (q_n/q_(n−1) ≤ 39/40) | `verify/adjacent/deg3-17/certify.py`: integer and rational certificate (`certificate.txt`); independent recheck sharing no code, `verify/adjacent/independent/deg3-17/` |
| Theorem 4(a) (Section 8), degrees 18 to 21 | `verify/adjacent/deg18-21/verify.sh`: exact moments (`fourier.py`, `contract.cpp`), cap bounds (`caps.py`) and the combination (`combine.py`), output `certificate.txt`; independent recheck in ball arithmetic, `verify/adjacent/independent/deg18-21/` (python-flint) |
| Planted errors in the degree 3 to 21 certificates | 4 mutants (ratio bounds these certificates cannot establish), each rejected by the certificate's own `FAIL: degree ...` diagnostic with exit status 1 (`verify/adjacent/mutants-*.toml`, `mutation-deg3-17.log`, `mutation-deg18-21.log`) |
| Planted errors in the two Python checks | 9 mutants, each rejected with a FAIL diagnostic (`verify/mutants.toml`, `verify/mutation-run.log`) |

## Contents

- `paper/`: `stable.tex` and `stable.pdf`.
- `verify/`: `recheck.py` and `u_ratio_check.py` (Python 3.9 or later with NumPy; about two minutes and a few
  seconds), `certify.cpp`, `certify_audit.cpp` and `ratio.cpp` (C++17), the exploratory scripts (NumPy and SciPy) with their outputs,
  `mutate.py` and `mutants.toml` (Python 3.11 or later).
- `verify/adjacent/`: the certificates for Theorem 4(a) (Section 8) (`deg3-17/`, Python 3.10 or later; `deg18-21/`, Python 3.10 or later
  plus clang++ with C++17), their independent rechecks (`independent/deg3-17/` needs mpmath; `independent/deg18-21/` needs
  python-flint and sympy), and the planted-error suites (Python 3.11 or later).
- `lean/`: the Lean 4 formalisation of Section 2 and of the non-computational steps of Section 8 (the constants and inequalities of
  Theorem 4(b) and (c), the Hölder step and the density argument); see `lean/README.md`.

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
cd adjacent/deg3-17 && python3 -B certify.py               # prints the degree 3-17 bounds; compare certificate.txt
cd ../deg18-21 && sh verify.sh                              # degrees 18-21; writes moments.txt, caps.txt, certificate.txt
cd ../independent/deg3-17 && sh run.sh                      # independent recheck
cd ../deg18-21 && sh run.sh                                 # independent recheck (python-flint)
cd ../.. && python3 -I ../mutate.py mutants-deg3-17.toml     # optional
python3 -I ../mutate.py mutants-deg18-21.toml               # optional
cd ../../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
```

## Licence

The paper is released under CC BY 4.0 and the code under the MIT licence; the texts are `LICENSE-PAPERS` and `LICENSE-CODE` at the root of the jvvk/mathematics repository. The Lean folder includes Apache-2.0 files listed in `lean/NOTICE`, not used by the formalisation.
