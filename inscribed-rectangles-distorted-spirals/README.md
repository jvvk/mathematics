# Inscribed rectangles at the quadratic variation threshold and on distorted spirals

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="680" alt="A spiral that winds infinitely often around its limit point, after the bi-Lipschitz map that moves each point p to p + v|p|, with a square (copper) whose four corners lie on four different turns. The distorted spiral is not rectifiable, its distance from the limit point rises and falls on every turn, and it is not Liouville regular."></p>

<p align="center"><b>New classes of Jordan curves and spirals that inscribe rectangles of every shape: curves of finite 2-variation, Hölder-type curves with exponent above 1/3, and bi-Lipschitz images of spirals, many of them outside the classes covered by earlier criteria.</b><br><sub>Rectangular peg problem (Toeplitz 1911, open) · new partial results · proofs by hand, algebraic steps formalised in Lean</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Toeplitz asked in 1911 whether every Jordan curve contains the four corners of a square. The rectangular
version asks, for every angle $`\theta\in(0,\pi)`$, for four points on the curve forming a rectangle whose
diagonals meet at angle $`\theta`$ (a θ-rectangle). Both questions are open. Greene and Lobb proved that every
Jordan curve inscribes rectangles of a set of shapes of positive measure, and for each prescribed shape the answer
is known for smooth curves and, through a criterion of Asano and Ike, for every Liouville regular Jordan curve: a
class containing the rectifiable and locally monotone curves, curves of finite $`p`$-variation for $`p<2`$ (Li and
Pan) and the quasicircles.

This paper proves:

1. A Jordan curve for which the convex hulls of disjoint subarcs have bounded total area is Liouville regular. This
   covers finite 2-variation, the endpoint of Li and Pan's $`p<2`$, and coordinates of finite $`p`$- and
   $`q`$-variation with $`1/p+1/q=1`$.
2. A Jordan curve whose smaller arc between two points at distance $`d`$ has diameter at most $`Cd^{\alpha}`$ with
   $`\alpha>1/3`$ is Liouville regular. There is such a curve that none of the earlier sufficient conditions
   for Liouville regularity covers (rectifiability, local monotonicity, finite $`p`$-variation for $`p<2`$, and the variation and conformal criteria of
   Asano and Ike), even after any bi-Lipschitz change of coordinates.
3. Every tail of a spiral $`r(t)e^{2\pi it}`$ contains rectangles of every shape when $`r`$ is nonincreasing with no
   exponential upper bound, by a direct argument that does not pass through Liouville regularity. For squares, under
   the stronger hypothesis $`\int r^2=\infty`$, this appeared earlier in AI-written research notes posted in October
   2026.
4. This survives an arbitrary bi-Lipschitz homeomorphism of the plane when $`r`$ has a scaling limit, or when $`r`$
   decreases strictly with $`r(t+1)/r(t)\to1`$ and is not $`\ell^p`$-summable for some $`p`$. In particular every
   nonrectifiable bi-Lipschitz image of such a spiral contains every rectangle shape in every tail, including images
   that are not Liouville regular and not monotone in their distance from the centre, like the one pictured.

The mechanism for the spirals is one identity: the four corners of any rectangle satisfy
$`|w_1|^2-|w_2|^2+|w_3|^2-|w_4|^2=0`$ about every point. On a spiral this turns the search for a rectangle into
comparing the drops of the squared radius across two pairs of turns, and a continuity argument finishes once a sign
change is found. For distorted spirals a blow-up and a rigidity argument show that a missing rectangle shape would
force the limiting loops to be concentric circles with affine or exponential growth, which a scaling limit rules out.

Parts of the spiral argument have precedents, credited in Section 1.3 of the paper: the identity is the British flag
theorem, which Fabian applied to squares on a spiral on MathOverflow in 2021, and the October 2026 notes already give,
for squares on undistorted spirals, the sign-change criterion, the reduction to affine or exponential profiles
(classically, Nagumo's characterisation of translation-equivariant means) and a computer-assisted analogue of the
rigidity step. New here are every rectangle shape, the weaker hypothesis in 3, arbitrary bi-Lipschitz distortion in 4,
and results 1 and 2.

Preprint v1, 13 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25151837](https://doi.org/10.5281/zenodo.25151837), identical to this folder at tag `inscribed-rectangles-distorted-spirals-v1`. The Lean formalisation in `lean/` covers the algebraic and
elementary steps only (the rectangle identities, the Jacobian, the determinant identity of Section 8, the
midpoint lemma, and the arithmetic of Sections 5, 6 and 10); the topological and analytic arguments are proved by
hand in the paper and are not formalised. The proofs were found by Codex (OpenAI) in attempts directed by the
author, and each was checked independently by Claude (Anthropic), with a second Codex check for the two distorted
spiral theorems. Claude did the literature search; the precedents above were found later by a Codex referee review
of this release. Claude wrote the exposition, figures, verification code and Lean, as
described in the paper's section on AI. The author is responsible for the content.

## Contents

- `paper/`: `inscribed-rectangles-distorted-spirals.tex` and `.pdf`, and `figs/`, the TikZ coordinates of Figures 1
  and 3 written by `verify/figs.py`.
- `verify/`: `check.py` (identities and numerical illustrations, with five planted mutants), `recheck.wls` (an
  independent Wolfram recheck sharing no code), `figs.py` and `visual.py`. `verify/README.md` maps each check to the
  result it supports.
- `lean/`: the Lean 4 formalisation of the algebraic and elementary steps, with its axiom report and a mutation
  suite. `lean/README.md` maps each statement of the paper to its Lean name.

## Reproduce

Requirements: Python 3.10 or later with NumPy and SciPy; Wolfram Engine (any recent version) for the recheck; a TeX
installation with TikZ; for the Lean, `elan` (the toolchain is pinned in `lean/lean-toolchain`).

```
cd verify
python3 check.py                # under a minute; nine PASS lines, then ALL PASS
python3 check.py --mutants      # the control passes and every planted mutant is caught
wolframscript -file recheck.wls # ALL PASS
python3 figs.py                 # rewrites ../paper/figs/ (identical files)
cd ../paper && latexmk -pdf inscribed-rectangles-distorted-spirals.tex
cd ../lean && lake exe cache get && lake build LeanProofs && lake env lean CheckClaims.lean
```

The last command prints each Lean result with its axioms: only `propext`, `Classical.choice` and `Quot.sound`. In
`lean/scripts`, `python3 mutate.py mutants.toml` (Python 3.11 or later) checks that 17 false variants of the
statements fail to compile.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code and Lean under the
[MIT licence](../LICENSE-CODE), except the vendored PaperLib files in `lean/`, which are under the Apache License 2.0
(`lean/NOTICE`).
