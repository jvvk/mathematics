# Areas shared by exactly k Pythagorean triangles

<!-- visual:start -->
<p align="center"><b>For every k ≥ 0 there are infinitely many integers that are the area of exactly k right triangles with integer sides.</b><br><sub>Fermat (1643): "as many as one pleases" · here every count exactly · T(6e_n²) = τ(n) on the congruent-number curve y² = x³ − 36x</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

The triangles (20, 21, 29) and (12, 35, 37) both have area 210, and 840 is the area of three. Fermat wrote to Mersenne in 1643 that one can find as many right triangles with integer sides and a common area as one pleases (Dickson, *History*, II, p. 173). Whether every count occurs *exactly* needs more: scaling rational triangles to a common denominator can create triangles nobody asked for.

- **Theorem.** Let Q = (25/4, −35/8) on y² = x³ − 36x, write x(nQ) = A_n/D_n² in lowest terms and e_n = D_n/2. Then the number of integer right triangles of area 6e_n² is exactly τ(n), the number of divisors of n. So for k ≥ 2, $`6e_{p^{k-1}}^2`$ is the area of exactly k triangles, for every prime p; for k = 1, every 6·4^r works; for k = 0, any N not divisible by 6.
- **Example (n = 2).** 6 · 70² = 29400 is the area of (210, 280, 350) and (49, 1200, 1201) and of no other integer right triangle. (29400 already appears in Roldán's 2020 list of areas shared by exactly two triangles, and in OEIS A009127, areas shared by more than one.)

A rational triangle of area 6 is a pair {R, −R} of nonzero points of 2E(ℚ) = ℤQ. An integer triangle of area 6M² comes from the multiple mQ whose scaling factor e_m divides M. Divisibility of elliptic divisibility sequences (Silverman and Stange 2011) and primitive divisors (Everest, McLaren and Ward 2006) show that e_m divides e_n exactly when m divides n.

Preprint v1, 22 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25543176](https://doi.org/10.5281/zenodo.25543176), identical to this folder at tag `fermat-equal-area-exact-k-v1`. Prepared with AI assistance.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Lemma 1 (triangles of area 6 = halvable points) | proved in the paper, using Halbeisen and Hungerbühler, Corollary 2 |
| Lemma 2 (E(ℚ) = ℤP ⊕ E[2]) | proved in the paper; conductor, torsion, rank bounds [1, 1] and every finite fact used in the proof by PARI/GP in `certificate.gp` |
| Lemma 3 (scaling factor e_m = D_m/2) | proved in the paper; `recheck.py` computes the scaling factor directly and compares it with D_m/2 for m ≤ 60 |
| Lemmas 4 and 5 (divisibility, primitive divisors) | cited (Silverman and Stange; Everest, McLaren and Ward); `certificate.gp` checks primitive divisors for 2 ≤ m ≤ 60 and the index lemma for m ≤ 30 |
| Theorem 2, n ≤ 6 | `recheck.py` counts the triangles of area 6e_n² from Euclid's parametrisation and checks they are the scaled triangles of mQ, m \| n |
| Planted errors | 11 mutants (5 and 6), all rejected |

## Contents

- `paper/`: `fermat-equal-area-exact-k.tex` and `fermat-equal-area-exact-k.pdf`.
- `verify/`: `README.md` there lists each command, what it checks and how long it takes.
  - `certificate.gp`: PARI/GP certificate for the curve facts.
  - `recheck.py`: Python standard library; counts triangles from Euclid's parametrisation; shares no code with the certificate.
  - `mutate.py`, `mutants/`: the planted-error suites and their last run.

## Reproduce

```
cd paper && latexmk -pdf fermat-equal-area-exact-k.tex
cd ../verify
sh check.sh                                       # runs both checkers; passes only on exit 0 and the sentinel from each
gp -q certificate.gp                              # under a second (PARI/GP 2.15 or later)
python3 -I recheck.py                             # about 3 minutes; --quick stops at n = 5 (a second)
python3 -I mutate.py mutants/recheck.toml && python3 -I mutate.py mutants/certificate.toml   # optional, under a minute, Python 3.11 or later
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
