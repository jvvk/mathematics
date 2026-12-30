**Lemma S is true. The submitted proof has a gap in step 5, and its final assertion that only two centroid conditions are needed is false.**

## 1. Precise claim

Let \(P\subset\mathbb R^3\) be a bounded, full-dimensional convex polyhedron with six facets, comprising three triangles, two quadrilaterals and one pentagon. Suppose a sphere \(S\) of positive radius, centered at \(O\), is inscribed in \(P\) and touches each facet at its area centroid.

Then reflection \(\sigma\) in the internal dihedral bisector plane at \(bv_4\), with the labeling given in the input, satisfies \(\sigma(P)=P\) and exchanges the quadrilaterals.

The bisector must be the **internal** one. The proof also occasionally uses “quadrilateral” ambiguously for its supporting plane.

## 2. Exact computational checks

I ran `python3 -B explore_s.py` to construct rational examples, followed by `python3 -B check_s.py` using exact rational arithmetic. Complete scripts and outputs are in this folder.

- [explore_s.py](./explore_s.py) · [Output](./explore_s.out)
- [check_s.py](./check_s.py) · [Output](./check_s.out)

The second script exhaustively enumerates the 462 possible selections of six additional edges after fixing the pentagon. It also tests all primitive integer tangent-plane normals of integer length at most 25 against a fixed circumscribed square pyramid, enumerating vertices by triple-plane intersections and independently computing polygon area centroids.

Exact output:

```text
graphs: {'all': 462, 'degrees': 50, 'joined': 20, 2: 10, 4: 10}
cuts: {'normals': 1086, 'strict': 84, 'boundary': 13}
boundary (distinct planes, V): {(5, 5): 3, (6, 6): 10}
centroid flags (base,T+,T-,Q+,Q-,cut), mirror: {('NYYNNN', True): 9, ('NYYNNY', True): 1, ('NYYNNN', False): 74}
example: NYYNNN False
a -13/12 0 5/6
b 0 0 3
1 -23/17 -11/17 -1
2 -3/7 11/7 -1
3 0 2 -1
4 2 0 -1
5 0 -2 -1
base centroid: 6050/32963 -13310/296667 -1
```

All 13 boundary cuts lose the required combinatorial type. The geometric enumeration covers this particular family only.

### Exact counterexample to the weakened assertion

Take the unit sphere centered at the origin and the six inequalities

\[
z\ge-1,\qquad
\pm2x\pm2y+z\le3,\qquad
-12x+5y\le13,
\]

with independent signs in the middle four inequalities.

Every plane is tangent to the unit sphere. The vertices are precisely those printed above, with the required incidences. The two specified triangular centroids are

\[
(2/3,2/3,1/3),\qquad(2/3,-2/3,1/3),
\]

exactly their tangency points.

Nevertheless, reflection \(y\mapsto-y\) sends the sixth plane to

\[
-12x-5y=13,
\]

which is absent. Thus the claimed symmetry fails under the weakened hypotheses. The base centroid printed above also confirms that this is not a counterexample to the full lemma.

## 3. Proof audit

| Step | Status | Reason |
|---|---|---|
| \(V=7,E=11\) | OK | Face-edge counting gives \(2E=22\). Euler gives \(V=7\). |
| Combinatorial labeling | GAP | Correct, but the degree argument alone is insufficient. The adjacency and consecutiveness arguments are missing. |
| 1. Bisector and sphere | OK | The interior center is equidistant from the two supporting planes. Internal bisector reflection fixes \(O,b,v_4\), preserves \(S\), and exchanges the planes and perpendicular feet. |
| 2. Exchanging \(v_3,v_5\) | OK | Reflections preserve affine combinations. Subtracting the two fixed vertices from the centroid identity gives the result. |
| Edge lines miss \(S\) | OK | Two distinct tangent planes cannot contain a common point of the sphere, by uniqueness of the tangent plane there. |
| 3. Two tangent planes through a line | OK | A perpendicular cross-section through \(O\) reduces this to the standard theorem that an exterior point admits exactly two tangents to a circle. |
| 3. Exchanging quadrilateral planes | OK | The other tangent plane through each corresponding edge is uniquely determined. Exchange of the actual polygons remains unproved here. |
| 4. Fixing the pentagon plane | OK | The same uniqueness argument applies. Alternatively, \(v_3,v_4,v_5\) already determine that plane. |
| 5. Permuting all six planes | **GAP** | Only five planes have been accounted for. Nothing established so far forces the remaining plane to be fixed. The counterexample demonstrates the obstruction. |
| 5. Recovering \(P\) from its half-spaces | OK, conditional | Once all six planes are permuted, preservation of \(S\) selects the correct half-spaces. Their intersection is \(P\), a standard convex-polytope fact. |
| Final weakened assertion | **WRONG** | Refuted by the explicit example above. |

The missing combinatorial argument is short. The pentagon has five distinct neighboring facets, since two facets of a convex polyhedron cannot share two different edges. Each quadrilateral therefore has its other two vertices off the pentagon, forcing \(ab\) to be an edge. Exactly five edges remain, one leaving each pentagon vertex. The off-base vertex degrees are consequently three and four. A change of off-base endpoint around the pentagon gives a quadrilateral, so there are exactly two changes. This forces consecutive blocks of sizes two and three.

## 4. Repair of step 5

There is a direct repair using the quadrilateral centroids.

Write \(Q_1,Q_2\) for the quadrilaterals. Their supporting planes are exchanged, so their intersection line \(ab\) lies in the reflection plane. Hence \(a\) is fixed.

Now compare \(\sigma(Q_1)\) and \(Q_2\). They have three common vertices \(a,b,v_5\). Their fourth vertices \(\sigma(v_2)\) and \(v_1\) lie on the same ray from \(v_5\), along the intersection of the pentagon and \(Q_2\) planes. The ray is determined by the inner half-space of \(T_2\).

If these fourth vertices differ, one quadrilateral strictly contains the other. Their difference is a nondegenerate triangle lying beyond a supporting edge of the smaller quadrilateral. Consequently their area centroids differ, by the area-weighted centroid formula.

But their centroids coincide, since both are the perpendicular foot from \(O\) to the plane of \(Q_2\). Therefore

\[
\sigma(v_2)=v_1.
\]

As \(a\) is fixed, the sixth plane \(av_1v_2\) is fixed. All six supporting planes are now accounted for, and the original half-space argument completes the proof.

This repair needs the two quadrilateral centroid conditions in addition to the two specified triangular ones. It establishes the original lemma independently of the comparison proof.

VERDICT: CORRECT WITH GAPS
