# Verification code

Two programs check the algebraic identities of the paper and illustrate its theorems numerically. They share no
code: `check.py` is Python with NumPy and SciPy, and `recheck.wls` is Wolfram Language. Neither is part of a proof;
the proofs are in the paper, and their algebraic and elementary steps are formalised in `../lean/`.

| File | What it checks | Paper |
|---|---|---|
| `check.py` | the vertex formula on 2000 random rectangles; the alternating sum of squared radii | Lemmas 2.1, 2.2 |
| | the local inverse: θ-rectangles with prescribed squared radii near 1, by Newton's method | Lemma 2.3 |
| | the cofactor vanishes exactly on parallel normals (3000 random and 3000 planted cases) | Lemma 8.1 |
| | the determinant identity on 3000 singular systems | identity (13) |
| | π/3-rectangles on the image of `t^{-1/2} e(t)` under `diag(2, 1/2)` in two tails (near t = 92 and t = 320), each confirmed by an independent geometric test | Theorem 1.5 |
| | the distorted spiral of Figure 1 is not monotone in its distance from the limit point | Figure 1 |
| | on the twisted discs the worst ratio `diam / d^{2/5}` is the same at every scale `m = 2..10`, and `N_m R_m² = 1/m` | Theorem 1.3 |
| `check.py --mutants` | five planted errors (vertex formula, sign of the alternating sum, cofactor, residual angle, Hölder exponent), each of which must make a check fail | |
| `recheck.wls` | Lemmas 2.1 and 2.2, the Jacobian `16 sin θ` and identity (13) symbolically; the Figure 1 square and both π/3-rectangles again with `FindRoot` at 40 digits | |
| `figs.py` | writes the TikZ coordinates of Figures 1 and 3 into `../paper/figs/`, after checking that the four points of the Figure 1 square form a square to 1e-12 | Figures 1, 3 |
| `visual.py` | writes `../visual.svg`, the header image (a close-up of Figure 1(b)) | |

Expected output: `check.py` prints nine `PASS` lines and `ALL PASS`; `check.py --mutants` reports each of the five mutants
as caught and ends `mutants: all caught`; `recheck.wls` prints `ALL PASS`.
