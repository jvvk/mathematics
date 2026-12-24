# Integers that are a square plus a cube in exactly k ways

<!-- visual:start -->
<p align="center"><b>For every k ≥ 0 there are infinitely many positive integers N = x² + y³ (x, y ≥ 1) in exactly k ways.</b><br><sub>The count hits every value, not only arbitrarily large ones · the middle third of the real curve and ternary digits, no primitive divisor theorem</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

The number 2·553350⁶ is a square plus a positive cube in exactly two ways,

169433679720375000² + 306196222500³ = 228355009922164103² + 174016613231³.

Fermat claimed that 25 is the only square that becomes a cube when 2 is added (Dickson, *History*, Vol. II, pp. 533–534), and the number of representations of N as x² + y³ is known to be unbounded: scaling a Mordell curve of positive rank by sixth powers makes more and more of its rational points integral. OEIS A078359 is the count itself and A122054 lists the least N with exactly n representations for n ≤ 18 (A274053 among squarefree N, for 1 ≤ n ≤ 7); A179162 and A392144 list the least N for which Y² = X³ + N has exactly n integral solutions (all of them, and those with Y ≥ 0). The curve Y² = X³ + 2, its generator P = (−1, 1) and the sixth-power scaling for powers of 2 appear in an answer of Somos (Mathematics Stack Exchange 4875434, March 2024), and Poonen (J. Amer. Math. Soc. 16 (2003)) combined denominator subgroups with Vinogradov's equidistribution on a connected real curve for Hilbert's Tenth Problem. Whether every count occurs *exactly* needs more, since a construction of k representations can bring extra ones with it.

- **Theorem.** For every k ≥ 0 there are infinitely many positive integers N with exactly k representations N = x² + y³, x, y ≥ 1.
- **Exact formula.** On E: Y² = X³ + 2 (Cremona 1728a1, rank one, generator P = (−1, 1)) write X(nP) = A_n/D_n². Then 2d⁶ has exactly #{m ≥ 1 : X(mP) < 0, D_m | d} representations, and 2D_n⁶ has exactly as many as n has divisors m with X(mP) < 0.
- **Construction.** X(mP) < 0 exactly when mθ mod 1 lies in (1/3, 2/3), the middle third between the two real points of order 3, where θ = 0.5645982… is the elliptic logarithm of P. For n = 3^(k−1)p the divisors that count are read off from the ternary digits of θ and of pθ mod 1, and Vinogradov's theorem gives infinitely many primes p with exactly k. Examples: n = 5, 15, 153, 1269 for k = 1, 2, 3, 4.

A representation of 2d⁶, divided by powers of d, is a point of E(ℚ) = ℤP with −2^(1/3) ≤ X < 0. Strong divisibility of D_n gives m | n ⇒ D_m | D_n; for the converse, on this bounded arc 2 log D_m equals the canonical height of mP up to a bounded error, and a height estimate shows D_m grows strictly along divisor chains ending at an m with X(mP) < 0. The squarefree version (A274053) is not covered.

Preprint v2, 24 December 2026 (v1: 23 December 2026); not peer reviewed. Version 2 adds the Lean formalisation in `lean/`; the mathematics is unchanged. Zenodo: [doi:10.5281/zenodo.25601513](https://doi.org/10.5281/zenodo.25601513), identical to this folder at tag `square-plus-cube-exact-k-v2` (v1: [doi:10.5281/zenodo.25577250](https://doi.org/10.5281/zenodo.25577250), tag `square-plus-cube-exact-k-v1`). Prepared with AI assistance.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Lemma 1 (representations of 2d⁶ are points of E with X < 0) | both programs compare the formula with a brute-force count of x² + y³ = 2d⁶ for every d ≤ 200 |
| Lemma 2 (E(ℚ) = ℤP) | conductor, minimality, trivial torsion, rank bounds [1, 1], a certified interval for ĥ(P) and the generator search with bound 60 (shown large enough) in `certificate.gp` |
| Lemmas 3 and 4 (strong divisibility, growth) | proved in the paper; both programs check strong divisibility (m, n ≤ 60 and ≤ 40) and that D_m increases; `certificate.gp` certifies the height constants and the threshold 9.03 |
| Lemma 5 (the middle third) | `certificate.gp` checks X(mP) < 0 ⇔ mθ mod 1 ∈ (1/3, 2/3) for m ≤ 60 and the points at 1/3, 2/3, 1/2 |
| Theorems and examples | both programs confirm the counts 1, 2, 3, 4 for n = 5, 15, 153, 1269; `recheck.py` builds every representation of 2D_n⁶ for n = 6, 15, 45 and checks it |
| Lean 4 (`lean/`) | Lemma 1 (representations and points), the denominator facts, the count formula, Theorems 1 and 2 and the second part of Theorem 3, proved from the Mordell–Weil group (Lemma 2), strong divisibility (Lemma 3), growth (Lemma 4), the first part of Theorem 3 (from Lemma 5), Vinogradov's theorem and Siegel's theorem taken as explicit hypotheses; the case k = 0 unconditionally; standard axioms; 12 Lean mutants rejected |
| Planted errors | 15 mutants (9 in the certificate, 6 in the recheck), all rejected |

## Contents

- `paper/`: `square-plus-cube-exact-k.tex` and `.pdf`.
- `lean/`: Lean 4 formalisation (its own Lake project; `lean/README.md` maps each result to its Lean name and lists the cited inputs taken as hypotheses).
- `verify/`: `README.md` there lists each command, what it checks and how long it takes.
  - `certificate.gp`: PARI/GP certificate.
  - `recheck.py`: Python standard library, with its own group law in exact rational arithmetic; shares no code with the certificate.
  - `check.sh`: runs both.
  - `mutate.py`, `mutants/`: the planted-error suites and their last run.

## Reproduce

```
cd paper && latexmk -pdf square-plus-cube-exact-k.tex
cd ../verify
sh check.sh                                       # runs both checkers; prints BOTH CHECKERS PASSED (about 2 minutes)
gp -q certificate.gp                              # about 12 seconds (PARI/GP 2.15 or later)
python3 -I recheck.py                             # about 100 seconds (Python 3.10 or later)
python3 -I mutate.py mutants/certificate.toml && python3 -I mutate.py mutants/recheck.toml   # optional, about 15 minutes, Python 3.11 or later
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean   # Lean: statements and their axioms
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
