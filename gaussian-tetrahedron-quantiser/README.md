# The optimal four-point quantiser of the standard Gaussian in three dimensions

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Left: the optimal four points for the standard Gaussian in three dimensions, a regular tetrahedron centred at the origin with circumradius w about 1.18862 and mean squared error 3 minus w squared, about 1.58718. Right: the proof splits the shift size m into ranges: m = 0 by the strict simplex mean width inequality, 0 &lt; m &le; 0.45 by a Lorentz boost and the four-cap theorem, 0.45 to 0.7 and 0.7 to 5.5 by soft covers certified in interval arithmetic, and m &ge; 5.5 by one rational evaluation"></p>

<p align="center"><b>Four points minimising the mean squared distance to a standard Gaussian vector in ℝ³ form a regular tetrahedron centred at the origin with circumradius 2√3·arccos(−1/3)/π^{3/2} ≈ 1.18862: Tarpey's conjecture for p = 3.</b><br><sub>Settles a conjecture · computer-assisted (exact and interval arithmetic)</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Tarpey (J. Classification 15, 1998, Section 5.1) conjectured that the optimal $`p+1`$ points for quantising $`N(0, I_p)`$ are the vertices of a regular simplex centred at the origin. The planar case was settled by Gou and Long ([arXiv:2611.36858](https://arxiv.org/abs/2611.36858)).

**Theorem.** For every four points $`c_1, \dots, c_4 \in \mathbb{R}^3`$ and $`G \sim N(0, I_3)`$, $`\mathbb{E}\min_i |G - c_i|^2 \ge 3 - w^2 = 1.58718\ldots`$, where $`w = 2\sqrt3\arccos(-1/3)/\pi^{3/2}`$. Equality holds exactly for the regular tetrahedron with centre $`0`$ and circumradius $`w`$.

The problem is equivalent to the shifted support function inequality $`\mathbb{E}\max_i\langle G + y, u_i\rangle \le \sqrt{|y|^2 + w^2}`$ for four unit vectors $`u_i`$. At $`y = 0`$ this is the strict simplex mean width inequality (in three dimensions Sun, Hu and Lan, [arXiv:2008.04827](https://arxiv.org/abs/2008.04827); in all dimensions Mulgund, [arXiv:2609.28452](https://arxiv.org/abs/2609.28452)). For $`0 < |y| \le 9/20`$ the paper proves a uniform bound with margin $`|y|^2/500`$ by a height-dependent Lorentz boost of the sphere, which lets the four-cap theorem on the sphere (Fejes Tóth 1948 and 1950; in general dimension Jin, Li, Tan and Wang, [arXiv:2612.06442](https://arxiv.org/abs/2612.06442)) be applied at every cap height. For $`|y| \ge 9/20`$ soft-covering bounds (the dual bound of Gou and Long, with new covers) are certified in interval arithmetic at 15 field strengths, and for $`|y| \ge 11/2`$ by one rational evaluation.

Preprint v1, December 2026, not peer reviewed. Zenodo: [doi:10.5281/zenodo.25136814](https://doi.org/10.5281/zenodo.25136814), identical to this folder at tag `gaussian-tetrahedron-quantiser-v1`. Hexagon: [2612.02577](https://hexagonmath.org/2612.02577). **AI-generated.** The proofs were produced with Claude Opus 5.5 (Anthropic, lead: reduction, checks, paper), Codex (OpenAI, gpt-6.3-astra: the weak-field theorem, the large-field bound and both interval certificates) and Claude Fable 5.2 (Anthropic: slicing, planar soft cover, convex interpolation). The author does not claim to have checked the mathematics independently; see Section 9 of the paper.

## Contents

- `paper/`: `tarpey-p3.tex` and `tarpey-p3.pdf` (pdfLaTeX; the figure is TikZ in the source).
- `verify/weak-field/r78_certificate.py`: Theorem 6.1. Exact expansion over ℚ of the polynomial of Section 6.4 (degree 40 in `i`, at most 89 in `j` and 19 in `k`; 70,200 positive coefficients) and the constants of Lemma 6.8 in 160-bit Arb. Needs `python-flint`.
- `verify/large-field/exact_checks.py`: Theorems 4.1 and 4.4. The 23-row Poisson table, the tails, the rational bounds on `w²` and the evaluation of `B13(11/2)`, in exact rational arithmetic. (It also checks two side results of the research log that the paper does not use.)
- `verify/band-0.7-5.5/`: Section 5.1. `certify_band.py` encloses the 122 vertex values in 600-digit interval arithmetic (`mpmath`) and checks the eight interpolation intervals; `branch_checks.py` checks that every region choice in the evaluator is made on an interval that excludes 0, and that every normal-distribution call is in the domain of the formula it uses. `certify_node1.py` supplies the normal distribution enclosures and, run on its own, certifies an alternative cover at `m = 1` (coefficients and truncation differ from Table 2; not used in the proof).
- `verify/band-0.45-0.7/`: Section 5.2. `band.py certify` encloses the 896 vertex values with Arb balls (`python-flint`) and stores them in `band_progress.json`; `band.py assemble` checks the six interpolation intervals from that file.
- `verify/independent/`: checks that share no evaluation code with the certificates (evidence, not proof): `check_A12_claude.py` (float recomputation of the 122 values), `cert_rig.py status` (an independent chain on `[0.7, 5.5]` with a different cover and polygon treatment; Arb balls with some nearest-rounded float conversions, so evidence only), `check_A14_band.py` (Bessel-quadrature recomputation of the 896 values), `claude_indep_check.py` (float checks of Lemma 6.5 and Theorem 6.1).

## Reproduce

```
cd verify/weak-field && python3 r78_certificate.py            # PASS, about 2 s
cd ../large-field && python3 exact_checks.py                   # ALL EXACT CHECKS PASSED
cd ../band-0.7-5.5 && python3 branch_checks.py                 # BRANCH CHECKS PASSED, about 25 s
python3 certify_band.py                                        # ALL BAND CHECKS PASSED, about 8 min
cd ../band-0.45-0.7 && python3 band.py assemble                # ALL INTERPOLATION CHECKS PASSED
# full recomputation of the 896 lower-band vertices: move band_progress.json aside, then
#   python3 band.py certify 0.45 0.475 0.5 0.55 0.6 0.65 0.7 && python3 band.py assemble
cd ../independent && python3 check_A12_claude.py && python3 check_A14_band.py ../band-0.45-0.7 && python3 cert_rig.py status
cd ../../paper && pdflatex tarpey-p3.tex && pdflatex tarpey-p3.tex
```

Tested with Python 3.14.3, python-flint 0.9.0, mpmath 1.3.0, NumPy 2.5.3 and SciPy 1.18.1. Every command listed above exits nonzero if a check fails; do not run them with `python3 -O`, which the certificate drivers refuse. There is no Lean formalisation of this paper.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
