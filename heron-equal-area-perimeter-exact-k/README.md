# Exactly k Heron triangles with the same perimeter and area

<!-- visual:start -->
<p align="center"><b>For every k ≥ 0 there are infinitely many pairs (P, A) shared by exactly k triangles with integer sides, perimeter P and area A.</b><br><sub>The count hits every value, not only arbitrarily large ones · strong divisibility on the bounded oval, no primitive divisor theorem</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

The triangles (315, 420, 525) and (287, 468, 505) both have perimeter 1260 and area 66150, and no other integer triangle has both. Van Schooten already found two isosceles rational triangles with equal perimeters and areas (Dickson, *History*, Vol. II, p. 201), and van Luijk (J. Number Theory 123 (2007)) proved that arbitrarily many integer triangles can share a perimeter and an area. Whether every count occurs *exactly* needs more, since a construction of k triangles can bring extra ones with it. The cubic used here is the one in Schinzel's proof (Serdica Math. J. 22 (1996)) that k integer triples can share a sum and a product, and its 3-isogeny and generator appear in Everest, Miller and Stephens (Proc. AMS 132 (2004), Example 1.4); what is new is the exact count. For odd n the same count holds for unordered triples of positive integers with sum 6D_n and product 6D_n³ (Kelly's and Schinzel's problem; OEIS A103277).

- **Theorem.** Let G′ = (−8, 1) on E′: y² = x³ − 189x − 999 and write x(nG′) = A_n/D_n² in lowest terms. For every λ ≥ 1, the number of integer triangles with perimeter 12λ and area 6λ² is the number of odd m with D_m | λ; for every odd n it is τ(n) at λ = D_n.
- **Corollary.** Count 0: every odd perimeter. Count 1: perimeter 12·2^j, area 6·4^j. Count k ≥ 2: perimeter 12D_n, area 6D_n², n = p^(k−1) for any odd prime p.
- **Example (k = 2).** D₃ = 105: perimeter 1260, area 66150, the two triangles above.

A triangle is the point (s − a : s − b : s − c) on the cubic 36xyz = (x+y+z)³ (the ratio of (3, 4, 5)), an elliptic curve of rank one; the positive rational points lie on the bounded real oval and are the odd multiples of a generator and their translates by the 3-torsion (which permute the sides). The least integral perimeter of the m-th triangle is 12D_m, read off a 3-isogenous curve. Strong divisibility of D_n gives m | n ⇒ D_m | D_n; for the converse, the x-coordinate on the bounded oval lies in [−9, 3), so 2 log D_m equals the canonical height of mG′ up to a bounded error, and a height estimate shows D_m grows strictly along divisor chains. The primitive version (Bremner 2006, OEIS A385976) is not covered.

Preprint v2, 24 December 2026 (v1: 23 December 2026); not peer reviewed. Version 2 adds the Lean formalisation in `lean/`; the mathematics is unchanged. Zenodo: [doi:10.5281/zenodo.25601509](https://doi.org/10.5281/zenodo.25601509), identical to this folder at tag `heron-equal-area-perimeter-exact-k-v2` (v1: [doi:10.5281/zenodo.25575293](https://doi.org/10.5281/zenodo.25575293), tag `heron-equal-area-perimeter-exact-k-v1`). Prepared with AI assistance.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Lemma 1 (the cubic is E: Y² = X³ − 9X + 9) | polynomial identity modulo C in `certificate.gp`; `recheck.py` works on C directly |
| Lemma 2 (E(ℚ) = ℤG ⊕ ℤ/3) | rank bounds, torsion, G ∉ 2E(ℚ), and the Zagier search with a certified height bound in `certificate.gp` |
| Lemmas 3 to 5 (odd multiples, least perimeter 12D_m via the 3-isogeny) | proved in the paper; both programs check positivity and the least perimeters (m ≤ 41 and m ≤ 31) |
| Lemmas 6 and 7 (strong divisibility, growth) | proved in the paper; both programs check strong divisibility; `certificate.gp` certifies the height constants |
| Theorem and Corollary | both programs count triangles directly for odd n ≤ 9; `recheck.py` matches the brute-force count for every even P ≤ 2400 |
| Lean 4 (`lean/`) | the model and its symmetries, the torsion, the isogeny algebra and denominators, D_1 and D_2, the count formula, the Theorem, the Corollary and the main result, proved from the Mordell–Weil group (Lemma 2), Lemma 3, Vélu's isogeny, strong divisibility (Lemma 6) and growth (Lemma 7) taken as explicit hypotheses; standard axioms; 15 Lean mutants rejected |
| Planted errors | 15 mutants (9 in the certificate, 6 in the recheck), all rejected |

## Contents

- `paper/`: `heron-equal-area-perimeter-exact-k.tex` and `.pdf`.
- `lean/`: Lean 4 formalisation (its own Lake project; `lean/README.md` maps each result to its Lean name and lists the cited inputs taken as hypotheses).
- `verify/`: `README.md` there lists each command, what it checks and how long it takes.
  - `certificate.gp`: PARI/GP certificate.
  - `recheck.py`: Python standard library, on the cubic itself; shares no code with the certificate.
  - `check.sh`: runs both.
  - `mutate.py`, `mutants/`: the planted-error suites and their last run.

## Reproduce

```
cd paper && latexmk -pdf heron-equal-area-perimeter-exact-k.tex
cd ../verify
sh check.sh                                       # runs both checkers; prints BOTH CHECKERS PASSED
gp -q certificate.gp                              # about 1 second (PARI/GP 2.15 or later)
python3 -I recheck.py                             # about 10 seconds (Python 3.10 or later)
python3 -I mutate.py mutants/certificate.toml && python3 -I mutate.py mutants/recheck.toml   # optional, about a minute, Python 3.11 or later
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean   # Lean: statements and their axioms
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
