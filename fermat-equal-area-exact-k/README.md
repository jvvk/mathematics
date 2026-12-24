# Areas shared by exactly k Pythagorean triangles

<!-- visual:start -->
<p align="center"><b>For every k ≥ 0 there are infinitely many integers that are the area of exactly k right triangles with integer sides.</b><br><sub>Fermat (1643): "as many as one pleases" · here every count exactly · T(6e_n²) = τ(n) on the congruent-number curve y² = x³ − 36x · v2: the same for triangles with a 120° angle</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

The triangles (20, 21, 29) and (12, 35, 37) both have area 210, and 840 is the area of three. Fermat wrote to Mersenne in 1643 that one can find as many right triangles with integer sides and a common area as one pleases (Dickson, *History*, II, p. 173). Whether every count occurs *exactly* needs more: scaling rational triangles to a common denominator can create triangles nobody asked for.

- **Theorem.** Let Q = (25/4, −35/8) on y² = x³ − 36x, write x(nQ) = A_n/D_n² in lowest terms and e_n = D_n/2. Then the number of integer right triangles of area 6e_n² is exactly τ(n), the number of divisors of n. So for k ≥ 2, $`6e_{p^{k-1}}^2`$ is the area of exactly k triangles, for every prime p; for k = 1, every 6·4^r works; for k = 0, any N not divisible by 6.
- **Example (n = 2).** 6 · 70² = 29400 is the area of (210, 280, 350) and (49, 1200, 1201) and of no other integer right triangle. (29400 already appears in Roldán's 2020 list of areas shared by exactly two triangles, and in OEIS A009127, areas shared by more than one.)

- **Theorem 3 (v2, 120° triangles).** Let Q′ = (361/16, 4389/64) on y² = x(x+5)(x−15), and e′_n half the square root of the denominator of x(nQ′). Then exactly τ(n) integer triangles with a 120° angle have ab = 20e′_n² (area (√3/4)ab). So every count k ≥ 0 of such triangles with a common area occurs infinitely often. The primitive divisors come from an explicit form of the Everest, McLaren and Ward argument for this curve (Lemma 6).

A rational right triangle of area 6 is a pair {R, −R} of nonzero points of 2E(ℚ) = ℤQ. An integer right triangle of area 6M² comes from the multiple mQ whose scaling factor e_m divides M. Divisibility of elliptic divisibility sequences (Silverman and Stange 2011) and primitive divisors (Everest, McLaren and Ward 2006) show that e_m divides e_n exactly when m divides n.

Preprint v2, 23 December 2026 (v1: 22 December 2026); not peer reviewed. Version 2 adds Section 7 (Theorem 3, triangles with a 120° angle). Zenodo: [doi:10.5281/zenodo.25571856](https://doi.org/10.5281/zenodo.25571856), identical to this folder at tag `fermat-equal-area-exact-k-v2` (v1: [doi:10.5281/zenodo.25543176](https://doi.org/10.5281/zenodo.25543176)). Hexagon: [2612.07217](https://hexagonmath.org/2612.07217). Prepared with AI assistance.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Lemma 1 (triangles of area 6 = halvable points) | proved in the paper, using Halbeisen and Hungerbühler, Corollary 2 |
| Lemma 2 (E(ℚ) = ℤP ⊕ E[2]) | proved in the paper; conductor, torsion, rank bounds [1, 1] and every finite fact used in the proof by PARI/GP in `certificate.gp` |
| Lemma 3 (scaling factor e_m = D_m/2) | proved in the paper; `recheck.py` computes the scaling factor directly and compares it with D_m/2 for m ≤ 60 |
| Lemmas 4 and 5 (divisibility, primitive divisors) | cited (Silverman and Stange; Everest, McLaren and Ward); `certificate.gp` checks primitive divisors for 2 ≤ m ≤ 60 and the index lemma for m ≤ 30 |
| Theorem 2, n ≤ 6 | `recheck.py` counts the triangles of area 6e_n² from Euclid's parametrisation and checks they are the scaled triangles of mQ, m \| n |
| Theorem 3: group, scaling, divisibility (Section 7) | proved in the paper as for Lemmas 1-4; `certificate120.gp` checks conductor 1200, torsion, rank bounds [1, 1], x(P′ − T), the integral points, D′_m even, the index lemma |
| Lemma 6 (primitive divisors for the 120° curve) | proved in the paper; `certificate120.gp` checks, in exact rational arithmetic, the height constants, an interval for ĥ(P″), the duplication formula and resultant, the inequality for 6 ≤ m ≤ 10⁴, and primitive divisors for 2 ≤ m ≤ 60 |
| Theorem 3, n ≤ 5 | `certificate120.gp` and `recheck120.py` count the pairs; `recheck120.py` also uses the parametrisation d(m² − k², 2mk + k²) for n ≤ 3, and checks the triangles are the scaled triangles of mQ′, m \| n |
| Planted errors | 26 mutants (5, 6, 9, 6), all rejected |

## Contents

- `paper/`: `fermat-equal-area-exact-k.tex` and `fermat-equal-area-exact-k.pdf`.
- `verify/`: `README.md` there lists each command, what it checks and how long it takes.
  - `certificate.gp`: PARI/GP certificate for the curve facts.
  - `recheck.py`: Python standard library; counts triangles from Euclid's parametrisation; shares no code with the certificate.
  - `certificate120.gp`, `recheck120.py`: the same pair of checks for Section 7 (120° triangles).
  - `mutate.py`, `mutants/`: the planted-error suites and their last run.

## Reproduce

```
cd paper && latexmk -pdf fermat-equal-area-exact-k.tex
cd ../verify
sh check.sh                                       # runs all four checkers; passes only on exit 0 and the sentinel from each
gp -q certificate.gp                              # under a second (PARI/GP 2.15 or later)
python3 -I recheck.py                             # about 3 minutes; --quick stops at n = 5 (a second)
gp -q certificate120.gp                           # about a second
python3 -I recheck120.py                          # about a second
python3 -I mutate.py mutants/recheck.toml && python3 -I mutate.py mutants/certificate.toml && python3 -I mutate.py mutants/recheck120.toml && python3 -I mutate.py mutants/certificate120.toml   # optional, under a minute, Python 3.11 or later
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
