# Lemma S (type d is forced to be mirror-symmetric). Claude, 2026-12-30. Codex check (d-symmetry-codex.md): CORRECT WITH GAPS;
steps 0 and 5 repaired below with Codex's arguments, each re-checked by Claude.

Combinatorics. Type 3^3 4^2 5 has V = 7, E = 11. Pentagon v1..v5 (each of degree 3); two further vertices a (degree 3)
and b (degree 4), with a~v1,v2,b and b~v3,v4,v5,a. Faces: triangles a v1 v2, b v3 v4, b v4 v5; quadrilaterals
a v2 v3 b, b v5 v1 a; the pentagon. (Labelling, completed after Codex: two facets of a convex polyhedron share at most one edge, so the pentagon
meets five distinct facets and each quadrilateral has its two other vertices off the pentagon, forcing ab to be an
edge. Five edges remain, one leaving each pentagon vertex, so deg a + deg b = 7 with degrees 3 and 4. Going round
the pentagon, each change of off-base endpoint gives a quadrilateral, so there are exactly two changes: consecutive
blocks of sizes two and three.)

Claim. If P of this type circumscribes a sphere S (centre O) touching every face at its centroid, then the reflection
sigma in the bisector plane of the dihedral angle at edge b v4 is a symmetry of P.

Proof.
1. O lies on the bisector plane of edge b v4 (equidistant from both face planes), so sigma fixes S and swaps the planes
   of T1 = b v4 v3 and T2 = b v4 v5. It therefore swaps their tangent points, the feet of the perpendiculars from O.
2. The tangent points are the centroids: sigma((b+v4+v3)/3) = (b+v4+v5)/3. As sigma fixes b and v4, sigma(v3) = v5.
3. Through a line missing S there are exactly two tangent planes. The planes of quad a v2 v3 b and of T1 are the two
   through line b v3; sigma sends them to the two tangent planes through line b v5, namely T2's and quad b v5 v1 a's.
   It sends T1 to T2, so it sends quad a v2 v3 b to quad b v5 v1 a.
4. Likewise the pentagon plane and T1 are the two tangent planes through v3 v4; sigma maps them to the two through
   v5 v4 (T2 and the pentagon). So the pentagon plane is fixed.
5. (Repaired; the first draft asserted this without proof, and Codex's exact example shows the two triangle
   conditions alone do not force it.) The quadrilateral planes are swapped, so the mirror is parallel to their
   common line ab (a reflection taking plane Q1 to Q2 has mirror orthogonal to n1 -+ n2); the line is invariant,
   hence lies in the mirror, and sigma(a) = a. Now sigma(Q1) and Q2 lie in one plane and share a, b, v5. Their fourth
   vertices sigma(v2) and v1 lie on the same ray from v5: the line (pentagon plane) cap (Q2 plane), on the inner side
   of T2 (sigma maps the inner side of T1 to that of T2). If they differed, one quadrilateral would strictly contain
   the other, the difference being a triangle beyond a supporting edge of the smaller one, so the two area centroids
   would differ. But both centroids equal the tangent point of the Q2 plane. Hence sigma(v2) = v1, sigma(v1) = v2,
   and the sixth plane a v1 v2 is fixed.
6. sigma permutes the six face planes and fixes S, so it permutes the half-spaces containing S; P is their
   intersection, so sigma(P) = P. QED

The edge lines miss S: an edge line touching S would put the tangent points of both its faces at the same point of
the edge, which cannot be the centroid of a non-degenerate face.

Uses tangency at the centroids of the two triangles at b v4 and of the two quadrilaterals, plus circumscription.
(Codex's PROOF.md fixes the sixth plane instead from the pentagon centroid; either works.)
