# Integers that are sums of two positive cubes in exactly k ways

<!-- visual:start -->
<p align="center"><b>For every k ≥ 0 there are infinitely many positive integers that are sums of two positive cubes in exactly k ways.</b><br><sub>The count of representations hits every value, not only arbitrarily large ones · explicit construction on u³ + v³ = 9</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

1729 = 1³ + 12³ = 9³ + 10³ is a sum of two positive cubes in two ways, and it is classical that for every positive integer r some positive integer is a sum of two positive cubes in at least r ways (Hardy and Wright, Theorem 412). Whether every count occurs *exactly* needs more: the usual construction clears denominators and can create representations nobody asked for. (Wilson, J. Integer Seq. 2 (1999), attributes the exact form to Hardy and Wright, but their theorem and proof give "at least".)

- **Theorem.** Let P = (2, 1) on the curve u³ + v³ = 9, let W_n be the denominator of nP, and let n₁ < n₂ < … be the n for which both coordinates of nP are positive (1, 6, 8, 13, 15, …). With $`D_k = \mathrm{lcm}(W_{n_1}, \dots, W_{n_k})`$, the integer 9(3ᵃD_k)³ is a sum of two positive cubes in exactly k ways, for all integers k ≥ 1 and a ≥ 0. For k = 0 any N ≡ ±3, ±4 (mod 9) works.
- **Example (k = 2).** With D = 348671682660, 9D³ = D³ + (2D)³ = 415280564497³ + 676702467503³, and there is no third way. (The fractions of 6P are Dudeney's 1907 answer to a puzzle in *The Canterbury Puzzles*.)

The curve has rank one, so every representation of 9d³ is a multiple of P in the positive quadrant with denominator dividing d. A theorem of Everest, Ingram and Stevens (LMS J. Comput. Math. 12 (2009), Theorem 1.2) gives each W_n, n > 1, a prime factor no earlier W_m has, so d = 3ᵃD_k admits exactly the first k positive multiples and excludes every later one.

Preprint v1, 22 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25542545](https://doi.org/10.5281/zenodo.25542545), identical to this folder at tag `taxicab-exact-k-v1`. Prepared with AI assistance.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Lemma 1 (rational points of u³ + v³ = 9) | coordinate change verified in the paper; generator from Cremona's tables (LMFDB 243.a1); conductor 243, rank bounds [1, 1], no torsion and saturation of (1, 0) at primes ≤ 1000 by PARI/GP in `certificate.gp` (the Python check does not repeat these) |
| Lemma 2 (representations = positive multiples) | proved in the paper; `recheck.py` compares it, using the multiples up to n = 60, with brute force for every d ≤ 400 |
| Lemma 3 (primitive divisors) | cited (Everest, Ingram and Stevens 2009); both programs check it for 2 ≤ n ≤ 60 |
| Theorem 2, k ≤ 3 | `certificate.gp` counts the representations of 9D_k³ and 9(3D_k)³; `recheck.py` constructs them and checks they are exactly the scaled points n_jP |
| Planted errors | 12 mutants (6 per program), all rejected |

Both programs count representations with the divisor criterion of Broughan (J. Integer Seq. 6 (2003), Theorem 2.1).

## Contents

- `paper/`: `taxicab-exact-k.tex` and `taxicab-exact-k.pdf`.
- `verify/`: `README.md` there lists each command, what it checks and how long it takes.
  - `certificate.gp`: PARI/GP certificate on the Weierstrass model y² + y = x³ − 1.
  - `recheck.py`: Python standard library, the chord-and-tangent law on u³ + v³ = 9 itself; shares no code with the certificate.
  - `mutate.py`, `mutants/`: the planted-error suites and their last run.

## Reproduce

```
cd paper && latexmk -pdf taxicab-exact-k.tex
cd ../verify
sh check.sh                                       # runs both checkers; passes only on exit 0 and the sentinel from each
gp -q certificate.gp                              # about 2 seconds (PARI/GP 2.15 or later)
python3 -I recheck.py                             # about 2 seconds (Python 3.10 or later)
python3 -I mutate.py mutants/recheck.toml && python3 -I mutate.py mutants/certificate.toml   # optional, under a minute, Python 3.11 or later
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
