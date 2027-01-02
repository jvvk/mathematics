# Claude check of Codex Q4.4 proof (proofs/round2-structure.md), 2027-01-01 ~23:45

Claim: closed connected one-sided affine M, incomplete => K = V \ D(M~) nonempty closed convex holonomy-invariant;
if D noninjective, K is an affine subspace of codimension 2. Answers Question 4.4: NO.

Read line by line. No error found.
- Sec 1: uniqueness of nearest failure w(x) from one-sidedness (chord argument, Euclidean metric upstairs);
  bounds (1) and the swapped bound; squaring gives r C^1 with |grad r| = 1 (checked the algebra: lower bound uses
  q' = q + d). Maximum argument for r - c|y-q| on the closed rho-ball: interior max impossible since |grad r| = 1 > c;
  equality in (1) only at q + rho N; new ball internally tangent at w, same nearest failure (radial segment through q).
  Iteration exhausts {N.(y-w) > 0}. So D(X) is a union of open half-spaces: K convex, closed, invariant. Valid; no
  compactness used.
- Sec 2: m = 1 and m >= 3 gluing: checked the three observations (opposite meeting normals cover V; positive
  combinations restrict the glued branch and keep U_P cap U_Q; triple intersection transfers meeting), W_P = W,
  open cone of normals through x, choice of R off finitely many 2-planes, chain transfer. Gives injectivity, K != 0.
- Sec 3 (m = 2): labels via lift of N (X simply connected), (2), interval I, converse (shortest-chain extremum
  removal), thresholds h attained, (3), (4), convexity of g_theta, subgradient point in F_theta, extension from
  |phi-theta| < pi/2 to < pi via (4), boundedness. |I| <= pi gives K != 0 without compactness.
- Sec 4 (compact, |I| > pi): circle lift f with f(t+pi) = f(t)+pi, label equivariance by connectedness, (6),
  fixed reference label, boundedness of T_j p, the limit (7) and contradiction with a branch through the limit point.
  Conclusion K = Pi^{-1}(p). Valid.
- Sec 5 noncompact example consistent (m = 2, |I| > pi, K empty).
checks.py rerun: 5952 exact identity tests pass (not load-bearing).
Consequence: Theorem 1 of the paper follows from this theorem plus Prop 4.1; Question 4.4 answered negatively.
Second-model check: Codex wrote it; an independent Fable check is owed before any release (house rule).
