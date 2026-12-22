# Integers that are sums of two positive cubes in exactly k ways

<!-- visual:start -->
<p align="center"><b>For every k ≥ 0 there are infinitely many positive integers that are sums of two positive cubes in exactly k ways.</b><br><sub>The count of representations hits every value, not only arbitrarily large ones · explicit construction on u³ + v³ = 9</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

1729 = 1³ + 12³ = 9³ + 10³ is a sum of two positive cubes in two ways, and it is classical that the number of ways can be made as large as one likes (Hardy and Wright, Theorem 412). Whether every count occurs *exactly* needs more: the usual construction clears denominators and can create representations nobody asked for.

- **Theorem.** Let P = (2, 1) on the curve u³ + v³ = 9, let W_n be the denominator of nP, and let n₁ < n₂ < … be the n for which both coordinates of nP are positive (1, 6, 8, 13, 15, …). With D_k = lcm(W_{n₁}, …, W_{n_k}), the integer 9(3ᵃD_k)³ is a sum of two positive cubes in exactly k ways, for every k ≥ 1 and a ≥ 0. For k = 0 any N ≡ ±3, ±4 (mod 9) works.
- **Example (k = 2).** With D = 348671682660, 9D³ = D³ + (2D)³ = 415280564497³ + 676702467503³, and there is no third way.

The curve has rank one, so every representation of 9d³ is a multiple of P in the positive quadrant with denominator dividing d. A theorem of Everest, Ingram and Stevens (LMS J. Comput. Math. 12 (2009), Theorem 1.2) gives each W_n, n > 1, a prime factor no earlier W_m has, so fixing d to admit the first k positive multiples excludes every later one.

Preprint v1, 22 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25542545](https://doi.org/10.5281/zenodo.25542545), identical to this folder at tag `taxicab-exact-k-v1`. Prepared with AI assistance.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Lemma 1 (rational points of u³ + v³ = 9) | coordinate change verified in the paper; curve data (conductor 243, rank 1, no torsion, generator saturated) by PARI/GP in `certificate.gp` |
| Lemma 2 (representations = positive multiples) | proved in the paper; `recheck.py` compares it with brute force for every d ≤ 400 |
| Lemma 3 (primitive divisors) | cited (Everest, Ingram and Stevens 2009); both programs check it for 2 ≤ n ≤ 60 |
| Theorem 2, k ≤ 3 | both programs list every representation of 9D_k³ and 9(3D_k)³ |
| Planted errors | 12 mutants (6 per program), all rejected |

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
gp -q certificate.gp                              # about 2 seconds (PARI/GP 2.15 or later)
python3 -I recheck.py                             # about 2 seconds (Python 3.10 or later)
python3 -I mutate.py mutants/recheck.toml && python3 -I mutate.py mutants/certificate.toml   # optional, under a minute
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
