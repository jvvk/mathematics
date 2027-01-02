> **Note added by Claude, 2 January 2027, after the Codex referee review.** Labels below follow the draft Fable read:
> "Thm 2" is Theorem 4 of the built paper, "Lemma 4.6" is Lemma 4.5, Propositions 4.7 and 4.8 are Propositions 4.6 and 4.7, and (4.3), (4.4) are
> equations (3), (4). In T6 the
> script lists every sampled direction within 1e-9 of the minimum: six directions, in two clusters of three about
> (-3, 0) and (0, -0.7). The table below reports the two true minima; the script now checks that every sampled direction
> lies in one of the two clusters. The script now exits nonzero if any test fails.

# Independent check: "Closed affine manifolds whose geodesics run forever in one direction"

Checker: Claude Fable (second model), 1 January 2027. Input: `claim.txt` (the full LaTeX paper).
Scripts and output: `verify/independent/checks.py` in the release folder.

Bottom line: I found no error in any theorem, lemma, proposition or corollary. Every proof goes through. There are
four small unjustified steps (all true, all fillable in one or two lines) and one false sentence in Example 7.3 whose
conclusion is still true for a different reason. The literature statements in the Introduction and "Relation to other
work" were not checked; they are outside the proofs.

## 1. The claim, restated

Setting: M a connected affine manifold of dimension n >= 1 without boundary, X its universal cover, D: X -> V = R^n a
developing map, h the holonomy. "Closed" = compact without boundary. M is *one-sided* if every nonconstant maximal
affine geodesic has a parameter interval unbounded in at least one direction. *Complete* = every geodesic defined on R.

- **Theorem 1.** M closed, connected, one-sided, not complete. Then K = V \ D(X) is nonempty, closed, convex and
  holonomy invariant. If D is not injective, K is an affine subspace of codimension two.
- **Corollary 2.** Closed connected one-sided with D onto implies complete.
- **Corollary 3.** Closed connected one-sided, n >= 1, implies chi(M) = 0 (uses Kostant-Sullivan in the complete case).
- **Theorem 2.** M closed connected, chi(M) != 0, g any continuous Riemannian metric. Then some x has
  0 < r_x < infinity and nearest failure directions u_0..u_k (1 <= k <= n), affinely independent, 0 in the relative
  interior of their hull; each chord between r_x u_i and r_x u_j is a geodesic with maximal interval bounded at both
  ends; some pair has g_x(u_i,u_j) <= -1/k.
- **Proposition 5.1.** Closed affine M whose developing image misses a nonempty holonomy-invariant convex set has chi = 0.
- Sections 3 and 4 up to Proposition 4.7 are claimed without compactness; only Proposition 4.8 uses it.

Ambiguities (none affects truth):
1. The letter h is used for both the holonomy and the support function of Section 4; m for dim W and for the number of
   cover sets in Proposition 5.1; K for the omitted set and K_x for a hull.
2. Theorem 1's codimension-two clause silently forces n >= 2 when D is not injective (true: for n = 1, m = 1 and D is injective).
3. The second form of Corollary 3 drops "connected"; harmless (pass to a component with chi != 0).
4. Theorem 2(2) says the open segment "develops to" a geodesic; what is meant is its image under the exponential map
   (the projection of s_z of the developed chord).
5. The label theta(P) depends on the chosen lift alpha; only differences are used, so this is fine.
6. Example 7.2: for c = 2 pi the quotient is the Hopf surface with factor e, not the factor 2 of Example 1.1. "Of this kind" is loose.

## 2. Tests run

`nice timeout 600 python3 checks.py` (sympy 1.14, numpy 2.5.3, scipy 1.18.1). Output, condensed:

| Test | What | Result |
|---|---|---|
| T1 | Lemma 3.1 two-sided inequality, symbolic (n = 3): both expansions | residuals 0 and 0 |
| T2 | Prop 3.3: y in ball(w+RN, R) iff \|y-w\|^2 < 2R N.(y-w) when \|N\| = 1; T_k recursion | residual 0; T_k = (3/2)^k - 1 exactly, so T_k -> infinity |
| T3 | Thm 2(3): identity for k = 1..6 (symbolic); 4000 random balanced configurations for each 1 <= k <= n <= 6; regular simplex; minimal positive combinations in R^3 (300 trials, LP) | identity OK; max of (min G_ij + 1/k) = 0.0, never positive; simplex gives exactly -1/k (bound sharp); 0 failures of affine independence or k <= n |
| T4 | Example 7.3, exact rational arithmetic | pairs two or more steps apart with intersecting domains: (1,4),(1,5),(1,6),(1,7),(2,5),(2,6),(2,7),(3,6),(3,7),(4,7). Pairs exactly two apart: none intersect. Consecutive triples: none intersect. Consecutive pairs: all intersect. |
| T5 | Eq. (4.4) transformation of half-planes under z -> Az+b, det A > 0, 2000 random cases; lift f | max error 2e-14; f increasing and f(t+pi) = f(t)+pi in every case |
| T6 | Example 7.4 (quadrant, x = (3, 0.7)) and Hopf with invariant metric | r_x = 1, C_x = {(-3,0),(0,-0.7)} = {-x_1 e_1, -x_2 e_2}; Hopf r_x = 1, C_x = {-x} |
| T7 | Lemma 4.6: p = h u + d v from a subgradient lies in F_theta, random polygons, 106,000 inequality checks | 0 violations |
| T8 | Lemmas 3.1, 3.2 in the model Omega = R^2 minus a square, 2000 points | \|grad r - N\| <= 7e-10; r(q+tN) = r+t and w unchanged to 2e-15 |

Counterexample search (by hand, against known closed affine manifolds):
- Affine 2-tori (developing images: plane, half-plane, quadrant, punctured plane and its covers). Plane: complete.
  Half-plane: K a half-plane, D injective. Punctured plane: K a point, codimension 2, D possibly not injective.
  Quadrant: not one-sided (Example 7.4). All agree with Theorem 1.
- Hopf^n x S^1 for n >= 3: K a line of codimension n >= 3, and D is injective, as the theorem requires.
- Hopf x Hopf: complement is a union of two planes, not convex; the manifold is not one-sided (a line can hit both
  planes at different points). Consistent.
- Universal cover of R^2 \ {0} (Example 7.2): E_z = V minus the ray from 0 opposite to D(z); unique nearest failure point
  0; H_z = {y : D(z).y > 0}; labels fill R; h = 0; every F_theta = {0}. Matches Proposition 4.8.
- Seven half-planes (Example 7.3): labels 0, pi/2, ..., 3 pi; supporting lines x = 0, y = 0, x = 1, y = 1 have no common point;
  K empty. This shows Proposition 4.8 fails without compactness, as the paper says, and does not contradict Prop 3.3.
No counterexample found at boundary cases n = 1, k = 1, k = n, I of length exactly pi, labels differing by exactly pi.

## 3. Proof check, step by step

Section 2
- Branch image open; s o D = id on it. **VALID.**
- Lemma 2.1 (agreement; branch on V implies diffeomorphism). **VALID.** Uses X connected and Hausdorff.
- Uniqueness of lifts; E_z is the developed domain of exp. **VALID.**
- Lemma 2.2 (openness, continuity of endpoint, E_z = V implies complete). **VALID.** Standard Lebesgue-number argument.
- "Complete iff D is a diffeomorphism onto V"; r(z) positive and finite for incomplete M; a nearest failure point exists. **VALID.**
- Lemma 2.3. **VALID.** (The half-open segment [D(z), w) lies in B_z and its end lies in W, so the two branches give a continuous lift.)
- Lemma 2.4. **VALID.** Uses strict convexity of the Euclidean ball.

Section 3
- Unique nearest failure point from one-sidedness and Lemma 2.4. **VALID.**
- Lemma 3.1, inequality (3.1). **VALID**, but terse: the lower bound needs "s_z restricted to the small ball lifts every
  segment from q', so the ball lies in E_{z'}"; the paper says only "agrees with s_{z'} at q'".
- Lemma 3.1, "so rho is 1-Lipschitz on B_z". **GAP.** (3.1) compares only with the centre z. For two points y_1, y_2 of B_z
  one must apply the lower bound at z_1 = s_z(y_1), which needs y_2 in B_{z_1} and s_{z_1}(y_2) = s_z(y_2) (true by
  Lemma 2.1 on the convex set B_z ∩ B_{z_1}), or else |y_1 - y_2| >= r(z_1) and the bound is trivial. True, two lines.
- Lemma 3.1, r(z) <= |q - w(z')|, continuity of w, the squared inequalities, gradient N. **VALID** (algebra rechecked, T1).
- Lemma 3.2 (maximum argument, r(z_1) = r + t, w(z_1) = w). **VALID.**
- Proposition 3.3. **VALID** (T2). N(z_1) = N follows from w(z_1) = w and r(z_1) = r + t.

Section 4
- Lemma 4.1 (1), (2), (4), (5). **VALID.**
- Lemma 4.1 (3). **GAP** (trivial): the form lambda a_P + mu a_Q must be nonzero for the set to be a half-space; this
  follows from (2) but is not said.
- Lemma 4.2. **VALID.**
- Proposition 4.3, m = 1 and m >= 3. **VALID.** Unstated but standard: a convex cone that spans W has nonempty interior
  in W; finitely many subspaces of dimension <= 2 do not cover an open set of a space of dimension >= 3.
- Labels (existence of alpha, uniqueness of the representative, local constancy). **VALID.**
- Lemma 4.4 (1). **GAP** (trivial): when the labels differ by exactly pi there is no "shorter arc"; that case is
  Lemma 4.1(2) directly. For a difference in (pi, 2 pi) the argument is correct.
- Lemma 4.4 (2), (3). **VALID.** (Includes the case theta(P) = theta(Q), where the shortest chain has length one.)
- Support function, finiteness of h, P_theta, equation (4.2). **VALID.**
- Inequality (4.3). **GAP** (trivial): one must check that the combined branch has label theta and not theta + 2 pi k. It
  does: at a common point x both theta_1 and theta_2 lie in (alpha(x) - pi, alpha(x) + pi), hence so does theta.
- Lemma 4.6. **VALID** (T7). Convexity of g is sublinearity of the 1-homogeneous extension of h, which is (4.3).
- Proposition 4.7. **VALID**, including the two endpoint labels at distance exactly pi.
- Proposition 4.8: action of deck transformations, Gamma of index <= 2, compact C with Gamma C = X (standard covering theory). **VALID.**
- Proposition 4.8: lift f, theta(gamma Q) = f(theta(Q)), f(I) = I, equation (4.4). **VALID** (T5).
- Proposition 4.8: choice of theta_0; every f fixes a finite endpoint and theta_0. **VALID.**
- Proposition 4.8: boundedness of T_j p, both cases. **VALID.**
- Proposition 4.8: every interior supporting line passes through p. **VALID.** I rechecked the affine-combination
  identity, T_j z_j = Pi D(y_j), membership T_j q in F_{f_j(psi)}, and the final strict-versus-weak contradiction
  (y in U_R gives u_phi . Pi D(y) > b_R >= h(phi)).
- Proposition 4.8: conclusion K = Pi^{-1}(p). **VALID.** This is the only place, with the choice of theta_0, where length > pi is used.
- Proof of Theorem 1. **VALID.**

Section 5
- Proposition 5.1. **VALID.** Equivariance d gamma X_k = X_{h(gamma)k} o gamma rechecked; convexity used exactly once; K need not be closed.
- Corollaries 2 and 3. **VALID.**

Section 6
- C_x compact and nonempty. **VALID.**
- "Lemmas 2.3 and 2.4 hold with B_z replaced by B_x, since B_x is convex." **GAP** (trivial): Lemma 2.4 needs the open
  chord between two boundary points to lie in the open set, which is strict convexity. An ellipsoid is strictly convex, so the claim is true.
- Step 1. **VALID.**
- Step 2 (lower and upper semicontinuity of r_x, closedness of the failure set, upper semicontinuity of C_x). **VALID.**
- Step 3 (separating covector, partition of unity, Poincare-Hopf). **VALID.**
- Step 4 (minimal combination, affine independence, parts (1), (2), (3)). **VALID** (T3). The bound -1/k is sharp.

Section 7
- Example 7.1 (half-space and line). **VALID.**
- Example 7.2. **VALID**, with the factor-e remark above.
- Example 7.3, sentence "Copies two or more steps apart have disjoint domains". **WRONG.** Copies 1 and 4 (x > 0 and
  y < 0) intersect, as do nine other such pairs (T4). What the construction needs, and what is true, is that copies
  *exactly two* steps apart are disjoint, so no three consecutive copies share a point and an identification class has
  at most two points, in consecutive copies. With that sentence replaced, the rest of the example (Hausdorff,
  one-sided, D onto and not injective, incomplete) is **VALID**.
- Example 7.4. **VALID** (T6).
- Closing remark (D a covering onto Omega: one-sided iff V \ Omega convex). **VALID.**

Unstated results used, all standard: Caratheodory-type reduction (proved in the text), existence of a subgradient of a
finite convex function at an interior point, tube lemma, lifting of maps to the circle from a simply connected space,
existence of a compact set meeting every orbit of a cocompact deck group.

Not checked: the attributions and literature statements in Section 1 (Benzecri, Kim-Lee, Jo-Kim, Klingler,
Bucher-Connell-Lafont, Smillie, Goldman, Alexandre, Wan, Cocos) and the novelty statement.

## 4. Consequences

No step fails in a way that threatens a result. Fixes:
1. Example 7.3: replace "two or more steps apart" by "exactly two steps apart" (equivalently: no three consecutive half-planes have a common point).
2. Lemma 3.1: add the two-line argument for the Lipschitz bound between arbitrary points of B_z.
3. Lemma 4.1(3): say the combined form is nonzero by (2). Inequality (4.3): say why the combined label is theta.
4. Lemma 4.4(1): treat a difference of exactly pi by Lemma 4.1(2).
5. Section 6: say "strictly convex" for the ellipsoid.
6. Optional: rename the support function to avoid the clash with the holonomy h.

VERDICT: CORRECT WITH GAPS
