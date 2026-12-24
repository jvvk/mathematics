# Infinitely many primitive solutions of m d(m) = n d(n)

<!-- visual:start -->
<p align="center"><b>The equation m d(m) = n d(n), with d the number of divisors, has infinitely many primitive solutions.</b><br><sub>Guy, Unsolved Problems in Number Theory, B12 · (18, 27), (1875, 3125), … · m = p^x q^(qx−1), n = p^(x−1) q^(qx) whenever q − p divides p − 1 · prime pairs from Maynard's theorem</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

18 d(18) = 27 d(27) = 108. Since d is multiplicative, every solution of m d(m) = n d(n) gives infinitely many by
multiplying both sides by a number coprime to them, so Guy asked (problem B12) whether there are infinitely many
*primitive* solutions: pairs m < n such that (m/g, n/g) is not a solution for any common divisor g > 1. OEIS
A338384/A338385 (2020) say the answer "seems not to be known".

- **Theorem.** There are infinitely many primitive solutions, in Guy's sense and in the finer sense of OEIS A338385.
- **Prime ratios.** For primes p < q a solution with m/n = p/q exists exactly when q − p divides p − 1; then the
  only primitive one is m = p^x q^(qx−1), n = p^(x−1) q^(qx) with x = (p − 1)/(q − p). Examples: (18, 27), (1875, 3125).
- **Infinitely many prime pairs.** Choose integers A with b − a dividing a for all a < b in A (e.g. {12, 14, 15, 16}).
  Then any two primes among the values at + 1, a ∈ A, form such a pair, and Maynard's theorem (Compos. Math. 2016,
  Theorem 3.4) makes two of them prime for infinitely many t.

Preprint v1, 24 December 2026; not peer reviewed. Prepared with AI assistance.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Lemma 3, Proposition 4, Lemma 5, Theorem 2 from Theorem 6 | Lean (`lean/`), Maynard's theorem as the stated hypothesis `MaynardTwo`; axioms standard; 11 mutants rejected |
| Theorem 6 (Maynard) | cited, not formalised |
| Counts up to n = 300,000 (10,156 solutions; 38 and 46 primitive) and OEIS A338385 | `verify/recheck.py` |
| Lemma 3 for p < q ≤ 3000; Proposition 4's primitivity for q ≤ 300 | `verify/recheck.py` |
| Planted errors in the recheck | 9 mutants, all rejected (`verify/mutants/`) |

## Contents

- `paper/`: `n-times-divisor-count.tex` and `n-times-divisor-count.pdf`.
- `verify/`: `recheck.py` (Python standard library, about 10 seconds), `mutate.py` and `mutants/` (the suite and its last run).
- `lean/`: the Lean 4 formalisation; see `lean/README.md`.

## Reproduce

```
cd paper && latexmk -pdf n-times-divisor-count.tex
cd ../verify && python3 -I recheck.py                      # prints ALL CHECKS PASSED
python3 -I mutate.py mutants/recheck.toml                  # optional, under a minute, Python 3.11 or later
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
cd scripts && python3 mutate.py mutants.toml               # optional, about 15 minutes
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
