# Closed affine manifolds whose geodesics run forever in one direction

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="700" alt="Left: a circle about a point q with two marked failure points w1 and w2 on its boundary, joined by a blue chord. Right: a shaded half-space above a line, with a failure point w on the line and three nested circles tangent to the line at w, growing upward along the normal N."></p>

<p align="center"><b>If every affine geodesic of a closed incomplete manifold runs forever in at least one direction,<br>the developing map misses a nonempty convex set, and the Euler characteristic is zero.</b><br><sub>Chern's conjecture, a delimited case · proofs checked by two models, not formalised</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="proofs">proofs</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Chern conjectured that every closed affine manifold has Euler characteristic zero. Kostant and Sullivan proved it for complete manifolds in 1975, and Klingler for special affine manifolds in 2017; the general case is open. The trouble in the incomplete case is that some geodesics stop in finite time. On the Hopf manifold, the quotient of $`\mathbb R^n\setminus\{0\}`$ by $`x\mapsto2x`$, a geodesic aimed at the missing origin stops, but run backwards it goes on forever.

Call a closed affine manifold *one-sided* if every nonconstant maximal geodesic is unbounded in at least one direction of its parameter.

**Theorem 1.** Let $`M`$ be a connected closed affine manifold that is one-sided and not complete, with developing map $`D\colon\widetilde M\to\mathbb R^n`$. Then $`K=\mathbb R^n\setminus D(\widetilde M)`$ is a nonempty closed convex set preserved by the holonomy. If $`D`$ is not injective, $`K`$ is an affine subspace of codimension two.

**Corollary 2.** A closed one-sided affine manifold whose developing map is onto is complete.

**Corollary 3.** A closed one-sided affine manifold of positive dimension has Euler characteristic zero. Equivalently, a closed affine manifold of positive dimension with $`\chi(M)\ne0`$ has a nonconstant geodesic whose maximal parameter interval is bounded at both ends.

**Theorem 4** (for every closed affine manifold of positive dimension with $`\chi(M)\ne0`$) locates such geodesics: for every continuous Riemannian metric $`g`$ there is a point $`x=x(g)`$ at which the directions of nearest geodesic failure contain an affinely independent set with zero in the relative interior of its hull, and the chords between them develop to geodesics bounded at both ends.

The key observation (left panel): in a ball of existence, the chord between two nearest failure points develops to a geodesic that fails at both ends. So an incomplete one-sided manifold has a single nearest failure point everywhere, the failure radius has unit gradient, and the balls of existence grow into half-spaces (right panel). Compactness is then used only in the plane case, to force the supporting lines through one point. Seven glued half-planes show that compactness cannot be dropped from Corollary 2.

**Prior work.** The closest precedent is Fried's *Closed similarity manifolds* (1980): for closed incomplete similarity manifolds he finds a unique shortest vector on which the exponential map is undefined, and shows that each point of the universal cover has an affine half-space neighbourhood; here one-sidedness replaces the similarity structure. Choi (1999, Corollary 1.5) shows that a Lie group with a left-invariant affine structure is either $`(n-1)`$-convex or has universal cover equal to the universal cover of the complement of a closed convex set. In dimension two, Theorem 1 and Corollary 2 also follow from Baues's classification of affine two-tori. The unit-rate growth in Lemma 3.2 is the Euclidean case of a lemma of Caffarelli and Crandall (2010), and growing balls into a half-space is the Bunt–Motzkin argument that Chebyshev sets are convex; the balanced condition of Theorem 4 is the critical-point criterion of Chazal, Cohen-Steiner and Lieutier (2009). The largest ball in the domain of the exponential map and the continuity of its radius appear in Goldman's treatment of incomplete similarity manifolds (Lemma 11.4.9 of his *Geometric structures on manifolds*); Alexandre's visible set is the maximal star-shaped domain; separating nearest directions by a half-space is Grove and Shiohama's isotopy lemma; Fried, Goldman and Hirsch's fixed-point theorem gives a point of the omitted set in the radiant case, so it is nonempty there. Corollary 3, once Theorem 1 gives an invariant convex omitted set, follows by Kostant and Sullivan or by a classical averaging argument. We found no statement of Theorem 1 beyond dimension two, of Corollaries 2 and 3, Theorem 4 or of the one-sided hypothesis in the literature (search of 1 and 2 January 2027; the paper lists the sources). The result settles no case of Chern's conjecture defined by other means: its hypothesis is a condition on geodesics.

Preprint v1, 2 January 2027; not peer reviewed. Tag `chern-one-sided-v1`. Status: **proofs checked by two independent models, not formalised in Lean.** Codex wrote both rounds of proofs; Claude checked the structure theorem line by line; Claude Fable checked the whole paper line by line (verdict: correct with gaps; one false sentence in Example 7.3 and five gaps, all fixed; see `checks/`). A Codex referee review of this release (verdict: minor; missing prior work, five wording errors, one small gap, weak script checks) was followed by fixes and a fix check; so was an earlier draft containing Theorem 4.

The author used AI tools in this work. OpenAI's Codex (GPT-6.3-Astra) found the theorems and their proofs in two rounds: Theorem 4 first, and Theorem 1 in answer to a question left open in the earlier draft. Anthropic's Claude (Opus 5.5) checked the proofs, searched the literature and wrote the text. Claude Fable checked the proofs of both drafts, and separate Codex sessions refereed both. The author is responsible for the content.

## Contents

- `paper/`: `chern-one-sided.tex` and `chern-one-sided.pdf` (13 pages).
- `proofs/`: the proofs as Codex delivered them. `round1-contact.md` is the source of Theorem 4; `round2-structure.md` and `round2-report.md` are the source of Theorem 1 and its corollaries. The paper's proofs are rewritten from these and supersede them where they differ.
- `checks/`: `q44-claude-check.md` (Claude's line-by-line check of round 2), `one-sided-fable-check.md` (Fable's check of this paper) and `contact-fable-check.md` (Fable's check of the earlier draft).
- `verify/certificate/checks.py` (Codex) with its recorded output `checks.out`: exact rational tests of the seven-half-plane example of Section 7 (which copies overlap, and how many points lie over each cell) and of the affine identities behind the labels of Section 4.
- `verify/independent/checks.py` (Fable, sharing no code): symbolic checks of the gradient identity of Lemma 3.1 and the ball and half-space identity of Proposition 3.3, random tests of Theorem 4(3) for $`1\le k\le n\le6`$, exact checks of Example 7.3, and numerical checks of Lemmas 3.1, 3.2 and 4.5 in model cases. Fable wrote the tests; Claude added the pass/fail checks and the exit status after the referee review, without changing the tests.

The theorems are proved in the paper; the scripts check finite statements and identities the proofs use, and no step depends on them.

## Reproduce

Requirements: Python 3.11 or later with SymPy, NumPy and SciPy; LaTeX with TikZ. Run the scripts without `python -O`, which would switch off the certificate's assertions.

```
cd verify/certificate && python3 checks.py | diff - checks.out   # exact; no output means it matches
cd ../independent && python3 checks.py                            # about ten seconds; ends ALL CHECKS PASSED, exit 0
cd ../../paper && latexmk -pdf chern-one-sided.tex
```

## Licence

Text and figures CC BY 4.0; code MIT.
