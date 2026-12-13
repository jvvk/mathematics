# Verification code

Two programs check the algebraic identities of the paper and illustrate its theorems numerically. They share no
code: `check.py` is Python with NumPy and SciPy, and `recheck.wls` is Wolfram Language. Neither is part of a proof;
the proofs are in the paper, and their algebraic and elementary steps are formalised in `../lean/`.

| File | What it checks | Paper |
|---|---|---|
| `check.py` | the vertex formula on 2000 random rectangles; the alternating sum of squared radii | Lemmas 2.1, 2.2 |
| | the local inverse: θ-rectangles with prescribed squared radii near 1, solved with SciPy's `fsolve` | Lemma 2.3 |
| | the cofactor vanishes exactly on parallel normals (3000 random and 3000 planted cases) | Lemma 8.1 |
| | the determinant identity on 3000 singular systems | identity (13) |
| | π/3-rectangles on the image of `t^{-1/2} e(t)` under `diag(2, 1/2)` in two tails (near t = 92 and t = 320), each confirmed by an independent geometric test | Theorem 1.5 |
| | this `diag(2, 1/2)` image is not monotone in its distance from the limit point (the map `p + v\|p\|` of Figure 1 is checked in `figs.py`) | Theorem 1.5 |
| | on the twisted discs, for one sample pair per scale (two points one turn apart on a ray), the diameter of the turn between them over `d^{2/5}` stays within a factor 1.2 for `m = 2..10` (observed 1.938 to 1.979); an illustration of the scaling, not a search for the worst pair; and `N_m R_m² = 1/m` | Theorem 1.3 |
| `check.py --mutants` | a control run (no mutant) that must pass, then five planted errors (vertex formula, sign of the alternating sum, cofactor, residual angle, Hölder exponent); a mutant counts as caught only if the run completes within 600 s, ends with its `FAILED` summary and fails the check it targets; a timeout or crash counts as inconclusive | |
| `recheck.wls` | Lemmas 2.1 and 2.2, the Jacobian `16 sin θ` and identity (13) symbolically; the Figure 1 square and both π/3-rectangles again with `FindRoot` at 40 digits | |
| `figs.py` | writes the TikZ coordinates of Figures 1 and 3 into `../paper/figs/`. Before writing it checks, with explicit tests that also run under `python -O`: every continuation step of SciPy's `fsolve` (MINPACK's hybrid method) has a finite residual below 1e-11; the Figure 1 square has equal sides and diagonals to 1e-12, corners on four different turns and shorter diagonal above 0.05; and the distorted spiral `p + v\|p\|` is not monotone in distance from its limit point while the undistorted one is | Figures 1, 3 |
| `visual.py` | writes `../visual.svg`, the header image (a close-up of Figure 1(b)) | |

Expected output: `check.py` prints nine `PASS` lines and `ALL PASS`; `check.py --mutants` reports the control as `ALL PASS`, each of
the five mutants as caught, and ends `mutants: all caught`; `recheck.wls` prints `ALL PASS`.
