# Primitive solutions of m d(m) = n d(n) and symmetric primes

<!-- visual:start -->
<p align="center"><b>The equation m d(m) = n d(n), with d the number of divisors, has infinitely many primitive solutions.</b><br><sub>Guy, Unsolved Problems in Number Theory, B12 · (18, 27), (1875, 3125), … · m = p^x q^(qx−1), n = p^(x−1) q^(qx) exactly when {p, q} is a symmetric prime pair · infinitely many such pairs by Banks, Pollack and Pomerance (2019)</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

18 d(18) = 27 d(27) = 108. Since d is multiplicative, every solution of m d(m) = n d(n) gives infinitely many by
multiplying both sides by a number coprime to them, so Guy asked (problem B12) whether there are infinitely many
*primitive* solutions: pairs m < n such that (m/g, n/g) is not a solution for any common divisor g > 1. OEIS
A338384 (2020) says the answer "seems not to be known", and Noppakaew and Pongsriiam (J. Integer Seq. 2023,
Example 9) proposed the primitive solutions as a problem for the reader.

- **Prime ratios (new).** For primes p < q a solution with m/n = p/q exists exactly when q − p divides p − 1, that is,
  when {p, q} is a symmetric pair (gcd(p − 1, q − 1) = q − p; Fletcher, Lindgren and Pomerance 1996) or {2, 3}. Every such
  solution is a multiple of m = p^x q^(qx−1), n = p^(x−1) q^(qx), x = (p − 1)/(q − p), which is the only primitive one.
  Examples: (18, 27), (1875, 3125).
- **Infinitely many symmetric pairs (known).** Banks, Pollack and Pomerance, Integers 19 (2019) A54, Lemma 2, give
  arbitrarily large sets of pairwise symmetric primes, by Heath-Brown's sets and Maynard's theorem.
- **Theorem.** Hence there are infinitely many primitive solutions, in Guy's sense and in the finer sense of OEIS
  A338385.

Preprint v1, 24 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25601387](https://doi.org/10.5281/zenodo.25601387), identical to this folder at tag `n-times-divisor-count-v1`. Hexagon: [2612.07222](https://hexagonmath.org/2612.07222). Prepared with AI assistance.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Lemma 3, Proposition 4 (existence iff, all solutions, primitivity, uniqueness), Theorem 2 from Theorem 5 | Lean (`lean/`), with the consequence of Theorem 5 that symmetric pairs with arbitrarily large least element exist as the stated hypothesis `SymmetricPairsUnbounded`; axioms standard; 16 mutants rejected |
| Theorem 5 (Banks, Pollack and Pomerance) | cited; Theorem 2 is also deduced directly from Maynard's theorem along their proof (two primes), with Maynard's theorem as the hypothesis `MaynardTwo` |
| Counts up to n = 300,000 (10,156 solutions; 38 and 46 primitive), the first 20 rows of OEIS A338385, the (20000, 25000) example | `verify/recheck.py` |
| Lemma 3 for p < q ≤ 3000; Proposition 4's primitivity for q ≤ 300 | `verify/recheck.py` |
| Planted errors in the recheck | 11 mutants, all rejected (`verify/mutants/`) |

## Contents

- `paper/`: `n-times-divisor-count.tex` and `n-times-divisor-count.pdf`.
- `verify/`: `recheck.py` (Python standard library, about 10 seconds), `mutate.py` and `mutants/` (the suite and its last run).
- `lean/`: the Lean 4 formalisation; see `lean/README.md`.

## Reproduce

```
cd paper && latexmk -pdf n-times-divisor-count.tex
cd ../verify && python3 -I recheck.py                      # prints ALL CHECKS PASSED; refuses to run under -O
python3 -I mutate.py mutants/recheck.toml                  # optional, under a minute, Python 3.11 or later
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
cd scripts && python3 mutate.py mutants.toml               # optional, about 15 minutes
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
