# Verification code

Two programs check the algebraic identities of the paper and illustrate its theorems numerically. They share no
code: `check.py` is Python with NumPy and SciPy, and `recheck.wls` is Wolfram Language. Neither is part of a proof;
the proofs are in the paper, and their algebraic and elementary steps are formalised in `../lean/`. The results
added in the second version (Sections 12 to 15) are checked only numerically, here, and are not formalised.

| File | What it checks | Paper |
|---|---|---|
| `check.py` | the vertex formula on 2000 random rectangles; the alternating sum of squared radii | Lemmas 2.1, 2.2 |
| | the local inverse: θ-rectangles with prescribed squared radii near 1, solved with SciPy's `fsolve` | Lemma 2.3 |
| | the cofactor vanishes exactly on parallel normals (3000 random and 3000 planted cases) | Lemma 8.1 |
| | the constructed systems are singular, and the determinant identity holds on 3000 of them | identity (14) |
| | π/3-rectangles on the image of `t^{-1/2} e(t)` under `diag(2, 1/2)` in two tails (near t = 92 and t = 320). The starting guesses come from stepping θ and the distortion; those intermediate solves are not checked. The final solve must report convergence, and its output passes an independent geometric test | Theorem 1.6 |
| | this `diag(2, 1/2)` image is not monotone in its distance from the limit point (the map `p + v\|p\|` of Figure 1 is checked in `figs.py`) | Theorem 1.6 |
| | on the twisted discs, for one sample pair per scale (two points one turn apart on a ray), the diameter of the turn between them over `d^{2/5}` stays within a factor 1.2 for `m = 2..10` (observed 1.938 to 1.979); an illustration of the scaling, not a search for the worst pair; and `N_m R_m² = 1/m` | Theorem 1.3 |
| | a band of `N` turns whose angle rises linearly by `N` as `r` falls from `R` to `R/2` changes `G` by `∫_R^{R/2} r² dφ = 7NR²/12` (quadrature with the paper's slope `-2N/R`); identity (19) for `ω(d) = d^0.4` and `ω(d) = d^{1/3} log(1/d)^{-1/2}`, both sides computed in logarithmic variables | Theorem 1.4 |
| | `G` computed exactly from its definition, in rational arithmetic, for the piecewise linear angle with `N = 4^k` and alternating signs: successive band increments are `-7/12, 7/12, -7/12, ...` | Remark 13.1 |
| | the limiting alternating sum `1 - e^{-d/c} - e^{-2d/c}(1 - e^{-l/c})`, `l = d + 3d²/2`, is positive for `c = 1` and negative for `c = 2`, and is within `2d³` of `(2/c² - 3/(2c)) d²`, at 200 sample values of `d` in `[0.001, 0.1]` (a sample; the paper proves the expansion) | Theorem 1.10 |
| | the reflection identity `F(2b-d) - F(2a-c) = h` on random equal-height passages: it holds for affine and logarithmic profiles and fails for a quadratic one | Lemma 14.1 |
| `check.py --mutants` | a control run (no mutant) that must pass, then eleven planted errors: vertex formula, sign of the alternating sum, cofactor, residual angle, Hölder exponent, band mass `7/24`, band slope with the wrong sign, `N = 2^k` in the alternating example, windings all of one sign, `l = d + d²/2` in the sign switch, and the reflection `2a + c`. A mutant counts as caught only if the run completes within 600 s, ends with its `FAILED` summary and fails the check it targets; a timeout or crash counts as inconclusive | |
| `recheck.wls` | Lemmas 2.1 and 2.2, the Jacobian `16 sin θ` and identity (14) symbolically; the Figure 1 square and both π/3-rectangles again with `FindRoot` at 40 digits. Exits 1 on any failure | |
| `figs.py` | writes the TikZ coordinates of Figures 1 and 3 into `../paper/figs/`. Before writing it checks, with explicit tests that also run under `python -O`: every continuation step of SciPy's `fsolve` (MINPACK's hybrid method) has a finite residual below 1e-11; the Figure 1 square has equal sides and diagonals to 1e-12, corners on four different turns and shorter diagonal above 0.05; and the distorted spiral `p + v\|p\|` is not monotone in distance from its limit point while the undistorted one is | Figures 1, 3 |
| `visual.py` | writes `../visual.svg`, the header image (a close-up of Figure 1(b)) | |

`recheck.wls` needs a working Wolfram Engine licence; if the kernel cannot start (for example in a sandbox without
network access) the run hangs rather than failing, so stop it and treat that run as inconclusive, not as a pass.
On Linux `timeout -k 10 300 wolframscript -file recheck.wls` does this automatically.

Expected output: `check.py` prints eighteen `PASS` lines and `ALL PASS`; `check.py --mutants` reports the control as
`ALL PASS`, each of the eleven mutants as caught, and ends `mutants: all caught`; `recheck.wls` prints `ALL PASS`.
