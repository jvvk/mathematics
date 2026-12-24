# Almost-prime points on Catalan's spheres x² + y² + z² = 3m²

<!-- visual:start -->
<p align="center"><b>Every large odd m prime to 5: 3m² = x² + y² + z² with each coordinate a product of at most 8 primes, at most 16 in all; for a positive proportion of m, at most 5 each and 8 in all.</b><br><sub>Catalan's claim with primes replaced by almost-primes · quaternions of norm m, the Ramanujan bound and a three-dimensional sieve</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

3·9² = 243 = 5² + 7² + 13².

Catalan claimed that three times any odd square prime to 5 is a sum of the squares of three primes other than 2 and 3 (*Nouvelle Correspondance Mathématique* 3, 1877, Question 214; Dickson, *History*, Vol. II, p. 266). The claim fails for m = 1 and m = 3, since such a sum is at least 75, and a search finds no other failure up to m = 60 000. For large m it is a thin case of Hua's open conjecture that every large n ≡ 3 (mod 24) with 5 ∤ n is a sum of three squares of primes. For general n the best almost-prime results allow at most 27 prime factors in each coordinate or 67 in the product (She, Sun and Zhou, arXiv:2606.04744, 2026), after Blomer and Brüdern's 521 (2005). The prime statement stays open here.

- **Theorem 1.** For every sufficiently large odd m with 5 ∤ m there are ≫ m^(1−ε) triples with x² + y² + z² = 3m², xyz squarefree and prime to 30m, Ω(x), Ω(y), Ω(z) ≤ 8 and Ω(xyz) ≤ 16, every prime factor at least m^(83/3500).
- **Theorem 2.** For a positive proportion of m ≡ 1 (mod 60) there is such a triple with Ω(x), Ω(y), Ω(z) ≤ 5 and Ω(xyz) ≤ 8 at once.
- **Elementary facts.** The congruence is solvable in units modulo every N, and no finite list of primes is enough: for each B, infinitely many eligible m have every prime representation using only primes above B.

Every primitive point of the sphere x² + y² + z² = 3m² is, up to sign, an image a(i+j+k)ā of a Hurwitz quaternion of norm m (a parametrisation already in Ionascu, 2016). The sieve counts these quaternions, with multiplicity, by the condition d | xyz, which is a condition on a in residue classes modulo d, and the Ramanujan bound for weight-two forms gives error O_ε((md)^(1/2+ε)), uniformly in the level (the spectral step follows Lubotzky, Phillips and Sarnak). That is level of distribution m^(1/3) for each m. Averaging over m, the quaternion ranges over a four-dimensional ball; Poisson summation, Gauss sums and the fact that the coordinate forms have no rational zeros raise the level to M^(1−δ). A Selberg sieve of dimension 3 with Richert weights, whose constants are written through a Poisson process and certified in exact arithmetic, finishes both theorems.

Preprint v1, 24 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25596156](https://doi.org/10.5281/zenodo.25596156), identical to this folder at tag `catalan-three-prime-squares-v1`. Hexagon: [2612.07127](https://hexagonmath.org/2612.07127). Prepared with AI assistance: OpenAI Codex and Claude (Anthropic) originated most of the mathematics; the paper's "Use of AI" section says who did what.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Proposition 1.1 (no failures 7 ≤ m ≤ 60 000) | `search_b.py` searches to 60 000; `search_a.py`, written separately and sharing no code, confirms the range to 10⁴. Each stops at the first representation found |
| Small cases with three distinct primes (only 7, 19, 51 fail up to 3000) | `distinct_small.py` |
| Lemma 3.1 (parametrisation, fibres of size ≤ 24) | `local_densities.py` enumerates every primitive point for small m and checks that each is ±X(a), with fibres ≤ 24 |
| Local densities (4.1), (4.2) | `local_densities.py`: (4.1) for p ≤ 47 by enumeration; (4.2) exactly for prime powers ≤ 1100 of 3, 7, 11, 17, …, 31, and to within τ(m)√(mp) for 13 and 169, where the main term is not an integer |
| Lemmas 6.2 and 6.3 (planes, Fourier bounds) | `fourier_counts.py`: 4-dimensional FFT for 7 ≤ p ≤ 37; the sizes of the sets x = y = 0 and x = y = z = 0 equal those of the predicted unions of planes (sizes only; the subspaces themselves are not checked), and \|S(h;p)\| ≤ 3.31p at generic h |
| Sieve constants L < 0.00449, B₀ ≤ 4.7912, B(14,2/3) ≤ 4.3095 | `certify_L_B0.py`, `certify_B14_23.py` in exact rational arithmetic; `float_L_B0.py`, `float_B14_23.py` independently in floating point |
| Elementary steps: failures at m = 1, 3, the quaternion identity, congruences mod 30, parity, anisotropy (Lemma 6.1), the obstruction behind Proposition 2.2, injectivity (Lemma 6.5) | Lean 4 with Mathlib, `lean/` |
| Not machine-checked | the equidistribution bound (Proposition 3.2, which rests on the Ramanujan bound), the local density recursion, Poisson summation and the sieve; these are proved in the paper |
| Planted errors | 16 mutants in the Python checks (four of them ask for a tighter numerical threshold than the certificate establishes, rather than state a false claim) and 12 in the Lean, all rejected; logs in `verify/mutants/mutation-logs/` and `lean/scripts/mutation-logs/` |

## Contents

- `paper/`: `catalan-three-prime-squares.tex`, `references.bib` and the `.pdf`.
- `verify/`: the Python checks; `README.md` there lists each command and its run time. `mutate.py` and `mutants/` hold the planted-error suite and its last run.
- `lean/`: the Lean 4 project (Mathlib, Lean v4.36.0); `lean/README.md` maps results to Lean names.

## Reproduce

```
cd paper && latexmk -pdf catalan-three-prime-squares.tex
cd ../verify
sh check.sh                                  # every check, about 15 seconds (Python 3.10+, NumPy 2.0+)
python3 -I mutate.py mutants/verify.toml     # optional planted-error suite, about 1 minute (Python 3.11+)
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
