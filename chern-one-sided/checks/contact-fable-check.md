# Independent check: "Closed affine manifolds with nonzero Euler characteristic have a geodesic bounded at both ends"

Checker: Claude Fable 5.2 (second model), 1 January 2027. Input: `claim.txt` in the scratch folder.

Summary: Theorems 1 and 2, Corollary 1.2 and the examples are correct. One defect: the "more precisely" form of
Lemma 2.3 is stated for an arbitrary open set W, and for that statement the proof's first move ("shrink W to a round
ball") is invalid; the statement is false for general local diffeomorphisms. Both uses of the lemma (Steps 2 and 4)
only need the ball version, which the proof does establish, so nothing downstream breaks. A few small unstated
details are listed as GAP; none is serious.

## 1. Restatement

Setting: M connected closed (compact, no boundary) affine manifold, dim n >= 1; p: M~ -> M universal cover;
D: M~ -> V = R^n developing map (local diffeomorphism, affine in charts). g any continuous Riemannian metric on M.
E_x = set of v in T_xM whose geodesic exists on [0,1]; r_x = sup radius of a g_x-ball about 0 inside E_x;
C_x = g_x-unit vectors u with r_x u not in E_x (defined when r_x finite).

- **Theorem 2.** If chi(M) != 0 then there exist x, with 0 < r_x < infinity, and u_0..u_k in C_x, 1 <= k <= n, with
  (1) u_i affinely independent and 0 in the relative interior of their hull; (2) for every i != j the chord
  (r_x u_i, r_x u_j), developed from x, is a nonconstant geodesic of M with maximal parameter interval exactly (0,1);
  (3) some pair has g_x(u_i,u_j) <= -1/k <= -1/n.
- **Theorem 1.** If every nonconstant maximal geodesic of M has parameter interval unbounded on at least one side,
  then chi(M) = 0.
- **Corollary 1.2.** If D is a covering onto its image Omega and V \ Omega is convex, then chi(M) = 0.

Ambiguities (none affects truth):
- Corollary 1.2 omits "connected" and "n >= 1"; the Setting section supplies both. For disconnected M apply it per
  component.
- Theorem 2 for n = 1 is vacuous (M is a circle, chi = 0). Theorem 1 correctly excludes dimension 0 (a point has
  chi = 1 and no nonconstant geodesic).
- In Theorem 2(2), "the open segment in T_xM develops to a geodesic" means: identify T_xM with V by dD_z, translate
  to q = D(z), and lift by the branch s. This is what the proof does; the statement is readable but loose.
- Example 3.2 says "with the Euclidean metric" at (1,1). The Euclidean metric is not Gamma-invariant, so it is not a
  metric on M; what is meant is any metric on M that equals the Euclidean one at that point. Harmless.

## 2. Tests run

Script `t.py` in the scratch folder (numpy, floating point), output:

```
part3 trials 84000 max over trials of (min G_ij + 1/k) = 4.44e-16 (must be <= 0)
simplex k 1..5: off-diagonal Gram entry = -1/k exactly (bound in (3) is sharp)
quadrant (1,1) eucl: r = 1, C at angles 180 and 270 degrees
quadrant (1,1) and (3,0.5), invariant metric dx1^2/x1^2 + dx2^2/x2^2: r = 1, C at 180 and 270 degrees
quadrant (2,1) eucl: r = 1, C at 270 degrees only
```

- Part (3): 84,000 random balanced configurations (n <= 6, 1 <= k <= n, k+1 affinely independent unit vectors with a
  strictly positive combination equal to zero). In every one min_{i != j} G_ij <= -1/k up to rounding. The regular
  simplex attains equality, so -1/k cannot be improved.
- Quadrant example: r and C recomputed; matches the paper. With the Gamma-invariant metric the two failure
  directions are orthogonal at every point, hull misses zero everywhere, consistent with chi = 0.
- Hopf example by hand: x + tv hits 0 at time t0 iff v = -x/t0; its g_x-norm is 1/t0; failure by time 1 needs
  t0 <= 1, so the smallest failing norm is 1, attained only at v = -x. r_x = 1, C_x = {-x}. Matches.
- Counterexample attempts on the theorems: the known closed affine manifolds with chi = 0 that I tried (complete
  tori, Hopf manifolds, half-space torus {x_1 > 0}/<(2x_1, y), y -> y + e_i>, quadrant torus) are all consistent. No
  closed affine manifold with chi != 0 is known, so Theorem 2 cannot be tested on a non-vacuous instance; the tests
  above check the linear algebra and the examples only. The proof is what carries the claim.
- Counterexample to Lemma 2.3 as literally stated (general local diffeomorphism, not necessarily from a closed
  manifold): see Section 3, Lemma 2.3.

## 3. Step-by-step check

**Lemma 2.1 (lifting).** VALID. Geodesic on [0,1] lifts through z by path lifting for p; its development is the
affinely parametrised segment. Conversely a D-lift of the segment is straight in charts. Uniqueness of lifts under a
local homeomorphism of Hausdorff spaces: standard.

**E open, E_x open and star-shaped.** VALID. Standard (domain of the exponential map of a smooth connection is
open). r_x > 0 follows.

**C_x compact and nonempty when r_x < infinity.** VALID. If the whole g_x-sphere of radius r_x lay in the open set
E_x, compactness gives a larger ball in E_x, contradicting the sup.

**Branch s on B_x, smooth, D o s = id, s(q) = z.** VALID. s(q + v) = exp_z(v).

**Lemma 2.2 (agreement).** VALID. Agreement set is closed (Hausdorff) and open (near a common value m, D is
injective on a neighbourhood N, both s_i map a neighbourhood into N, and D o s_1 = D o s_2).

**Lemma 2.3 (failure).** The first sentence, and the version with W a round ball about w (or any W with W ∩ B_x
connected): VALID, proof correct. (W ∩ B_x is convex and nonempty since w is on the boundary of B_x; t = s there;
concatenating s on [q,w) with t near w lifts [q,w]; contradiction with Lemma 2.1.)

The "more precisely" sentence as written, for an arbitrary open W with agreement "at some point of W ∩ B_x":
**WRONG as stated / proof step invalid.** "Shrink W to a round ball about w" can discard the point where t and s
agree, and for a general W the set W ∩ B_x need not be connected, so Lemma 2.2 does not carry the agreement to
points near w. For a general local diffeomorphism the statement is false: let B be an open disc in R^2, w a boundary
point, p a point of B far from w, and W an open tube that starts in a small disc U about p, leaves B, runs around
outside B and ends in a disc about w. Glue B and W along U only (U is a union of components of B ∩ W, so the
quotient X is Hausdorff) and let D: X -> R^2 be the obvious immersion. Then t = (inclusion of W) agrees with
s = (inclusion of B) at p, and t is a local inverse near w, yet the segment from the centre of B to w does not lift:
the B-sheet and the W-sheet are not glued near w. Whether this can happen for the developing map of a closed affine
manifold is irrelevant; the proof given does not exclude it.
Impact: none on the theorems. Step 2 applies the lemma with W a small ball about w inside B', where s' = s on all of
W ∩ B_x; Step 4 applies it with W a small ball about q + b and agreement at chord points inside W ∩ B_x. Both are
the ball version. Fix: state the lemma for W a ball about w (or require W ∩ B_x connected).

**Step 1 (radii finite).** VALID. If r_x = infinity, s: V -> M~ is a global section; s(V) is open (s is a local
diffeomorphism) and closed (it is {m : s(D(m)) = m}); so s is onto, D is a diffeomorphism, M is complete.
Kostant-Sullivan applies to exactly this case (closed complete affine manifold). Correctly applied.

**Step 2, lower semicontinuity.** VALID, with one unstated routine detail (GAP, minor): passing from "a
neighbourhood in TM of the compact ball at x lies in E" to "the open r-balls at nearby x' lie in E" needs a
tube-lemma argument in a local trivialisation, using continuity of g. Standard.

**Step 2, upper semicontinuity.** VALID. Checked: z' = s(q') is a lift of x' for x' near x because p o s is a local
diffeomorphism at q; s and s' agree at q'; B_x ∩ B' is convex so they agree on it; a small ball W about w inside B'
has W ∩ B_x nonempty, and s' = s there, contradicting Lemma 2.3 (ball version). If r_x' were infinite, B' = V
contains w and the same contradiction applies. So r_x' <= |w - q'| in the norm transported from g_x' by dD_z', which
is continuous in q' and tends to r_x. Note the argument also works with no appeal to Step 1 at x'.

**Step 2, closedness of the graph of C and the neighbourhood form.** VALID. Uses continuity and finiteness of r,
closedness of TM \ E, and local compactness of the unit sphere bundle (g continuous).

**Step 3 (separating covectors, patching, Poincaré-Hopf).** VALID. Recomputed: for y the g_x-nearest point of the
compact convex K_x to 0, g_x(y,u) >= |y|^2 > 0 on K_x. The constant-coefficient extension is positive on C_x' for x'
near x by the neighbourhood form of Step 2. With a partition of unity subordinate to the cover, omega is a positive
combination on each nonempty C_x', hence nowhere zero. Poincaré-Hopf is applied to a continuous nowhere-zero vector
field on a closed, possibly non-orientable manifold; that version is standard (GAP only in the sense that the
continuous and non-orientable version is used without comment; alternatively dualise omega with a smooth metric, or
note that omega itself is smooth in the smooth structure and a nowhere-zero section of T*M ≅ TM suffices).

**Step 4, part (1).** VALID. Minimal positive representation of 0 is affinely independent (redone: with an affine
dependence mu, lambda - tau mu stays a convex combination summing to zero and loses a term at
tau = min over mu_i > 0 of lambda_i/mu_i). k >= 1 since 0 is not a unit vector; k <= n. All lambda_i > 0 plus
affine independence gives "relative interior".

**Step 4, part (2).** VALID. Strict convexity of the g_x-norm puts the open chord inside the open ball, so s lifts
it. If the lifted geodesic c(t) extended past t = 1 with limit w~, a local inverse tau of D on a small ball W about
q + b with tau(q + b) = w~ satisfies tau(D(c(t))) = c(t) = s(D(c(t))) for t near 1, so tau agrees with s at points of
W ∩ B_x: contradiction with Lemma 2.3 (ball version) for u_j. Same at t = 0. Maximal intervals upstairs and
downstairs coincide. The interval is exactly (0,1); the geodesic is nonconstant because u_i != u_j.

**Step 4, part (3).** VALID. Recomputed: sum over i != j of lambda_i lambda_j = 1 - sum lambda_i^2 > 0 (k >= 1, all
lambda_i > 0), so the strict inequality is legitimate; sum lambda_i^2 >= 1/(k+1) by Cauchy-Schwarz; the right side
is then >= 0. Hence some G_ij <= -1/k <= -1/n, and the angle is >= arccos(-1/k) >= arccos(-1/n). Numerically
confirmed and sharp (regular simplex).

**Theorem 1 from Theorem 2(2).** VALID.

**Corollary 1.2.** VALID. For a covering D: M~ -> Omega, maximal geodesics of M~ correspond to components of
(line ∩ Omega) by path lifting. A bounded component is an open segment with both endpoints in K = V \ Omega and
interior in Omega, impossible for convex K. Then Theorem 1. (Unstated: connectedness and n >= 1, from the Setting.)

**Converse remark after the corollary.** VALID. If closed K is not convex, a segment between two points of K meets
Omega, and the component of the line's intersection with Omega through such a point is a bounded open segment.

**Example 1.1 and the Hopf computation after Definition 2.2.** VALID (redone above). For n = 2 the universal cover
is not R^2 \ {0} but the geodesic statements are unaffected.

**Example 3.2 (quadrant).** VALID (redone above), with the wording point about the "Euclidean metric" noted in
Section 1.

**Remark 3.3.** VALID; it restates that g is arbitrary in Theorem 2.

## 4. If a step fails

Only the over-general sentence of Lemma 2.3 fails. The claim needed downstream (W a ball about w) is true and is
proved by the argument given. Restate the lemma with W a round ball about w, or with W ∩ B_x connected, and every
later use goes through unchanged. Theorems 1 and 2 and Corollary 1.2 stand.

Other remarks, not errors:
- "The proof uses only two results from the literature" also uses openness of the exponential domain and
  Carathéodory's theorem; both are textbook.
- The upper-semicontinuity argument in Step 2 does not need Step 1, so Steps 1 and 2 could be stated in either
  order.
- I did not check the novelty statement or the descriptions of the cited literature; the task was the mathematics.

VERDICT: CORRECT WITH GAPS
