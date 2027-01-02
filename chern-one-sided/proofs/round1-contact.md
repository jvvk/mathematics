# Finite affine intervals and balanced failure directions

**Theorem.** Let M be a connected closed affine manifold of positive dimension. If every nonconstant maximal affine geodesic has unbounded parameter interval in at least one direction, then \(\chi(M)=0\). More generally, the following conclusion holds if \(\chi(M)\ne0\).

Fix **any** continuous positive definite metric g on M. There is a point x and an open ball about zero in \(T_xM\), measured using \(g_x\), with the following properties.

* All the geodesics from x with initial vectors in that ball exist through time 1.
* There are \(k+1\) distinct boundary vectors \(v_0,\ldots,v_k\), \(1\le k\le n\), affinely independent, such that each geodesic with this initial vector fails at time 1, and zero is in the relative interior of their convex hull.
* The open chords between each pair develop on one sheet and give nonconstant geodesics whose maximal affine parameter intervals are bounded at both ends. In fact the convex hull minus its vertices lifts into that same sheet. At least one pair makes an angle of at least \(\arccos(-1/n)\) at zero in the chosen metric.

Here failure means there is no continuation in the manifold, not just failure of injectivity of a chart. A geodesic is straight in every affine coordinate chart with the same affine parameter, so the boundedness of a maximal interval is intrinsic. No holonomy or regularity assumptions on a boundary in the developing space are used.

## Largest inverse balls

Use the developing map D on the connected universal cover as in REPORT §3. At a lift z of x identify \(T_xM\) with the developing vector space V using \(dD_z\). If \(p=D(z)\), the vectors whose geodesics reach time 1 form an open star about zero. Indeed lifting \(p+tv\) for \(0\le t\le1\) gives the geodesic through z, and a lift of the entire segment persists for nearby segments through the same local branch, by a finite subdivision and successive inverse charts. Existence upstairs and downstairs are equivalent by path lifting for the universal covering. Endpoints of these lifts depend smoothly on v, by the same inverse charts, so the star translated by p has a single smooth inverse branch through z. Conversely any ball with such a branch is in this star after translation back by p.

If the radius of the largest such ball is infinite at even one point, the branch on V is a right inverse j of D. Its image is open by local invertibility and closed as the equality set of \(jD\) and identity. D is then bijective. Every nonidentity affine holonomy transformation acts without fixed points on V, so its linear part has eigenvalue one, by solving the affine fixed point equation. MATRIX and TRACE give vanishing.

Hence under nonvanishing all these radii \(r_x\) are positive and finite. Let \(C_x\) be the set of unit directions v in the metric \(g_x\) for which the segment to \(p+r_x v\) fails at its endpoint. It is a nonempty compact set by openness and finite radius, and is well defined downstairs by change of lift. In the following arguments the open ball itself has its branch as above. Restriction to any one of the radial segments at a failure has no end limit on the cover, since an inverse chart at a limit would extend it.

Both \(r_x\) and the family \(C_x\) have useful continuity properties. Work in a fixed small chart with nearby lifts and a fixed developing frame. Every strictly smaller concentric closed ball remains inside the original open ball even after moving its center and metric slightly. Its branch goes through the nearby lifts. This proves lower semicontinuity of r. For the upper bound take a failed endpoint q on the boundary. Any branch on a ball centered at a nearby \(p'\) which contains q in its interior would agree with the original one on the intersection by convexity, since both agree near \(p'\) when \(p'\) is close enough to p. Equality is open and closed there by local invertibility and Hausdorff separation. Hence it would extend the failed ray. This gives
\[
                            r_{x'}\le |q-p'|_{g_{x'}},
\]
so r is continuous. The graph of C in the unit tangent bundle is closed: if \(v_j\in C_{x_j}\) converges to v at x, failure persists in the limit by openness of existence of the segment and continuity of r. In local coordinates this also implies that \(C_{x'}\) stays inside any open neighborhood of \(C_x\) for \(x'\) close enough to x, by compactness of the nearby unit spheres.

## Separation and chords

If zero is outside the convex hull of \(C_x\), a covector strictly positive on \(C_x\) exists. Indeed the convex hull is compact, because every convex combination reduces to at most \(n+1\) terms: if there is affine dependence, vary the coefficients along a nonzero relation summing to zero until the first coefficient becomes zero, with all remaining coefficients nonnegative. Iterate. The closest point of the hull to zero now gives the separating covector by the derivative of squared norm along segments. By closedness of the graph this covector, constant in local coordinates, stays positive on nearby sets. If separation holds everywhere, patch these covectors by a partition of unity. The result is a nowhere-zero covector field by strict positivity on each nonempty set \(C_x\). The metric dual and TRACE contradict nonvanishing.

Thus zero lies in a convex hull. Take a smallest finite combination giving it. Its coefficients are positive, its unit directions affinely independent by the reduction argument, and there are at least two. Multiply by the common radius to obtain the vectors in the theorem. Every convex combination involving two distinct directions with positive coefficients lies in the open ball by strict convexity. In particular each open chord lifts by the common branch. It cannot be continued through either end. Otherwise a local inverse at the lifted endpoint would agree with the ball branch in an open piece approaching the endpoint along the chord, hence throughout the connected intersection with a small ball at that endpoint. This extends the failed radial segment, impossible. The same argument excludes continuation downstairs by lifting such a continuation.

Finally for unit vectors \(u_i\) and coefficients \(\lambda_i>0\) summing to one with \(\sum\lambda_i u_i=0\), if all off-diagonal inner products were greater than \(-1/k\) then
\[
            0=\left|\sum\lambda_i u_i\right|^2>
                    (1+1/k)\sum\lambda_i^2-1/k\ \ge\ 0
\]
by the square-sum inequality. Thus some inner product is at most \(-1/k\le-1/n\). This completes the proof.

## A consequence for a covering developing map

If D covers its open image \(\Omega\), the absence of bounded maximal intervals is equivalent to convexity of \(V\setminus\Omega\), allowing the empty set. Indeed the geodesic intervals are exactly components of line intersections with \(\Omega\), by covering path lifting. A bounded component has two endpoints in the complement, while a segment joining complement points and meeting \(\Omega\) contains a bounded component. This check also explains why one cannot just replace failure of a segment by encountering an omitted point in the general theorem.

## Boundary tests for the hypothesis

For \(n\ge2\), the quotient of \(V\setminus\{0\}\) by the powers of \(2I\) is compact by radial coordinates and incomplete. Its linear determinant takes the value \(2^n\). No straight line has a bounded component in this punctured space, since a line loses at most one point. For the universal covering one gets the same intervals by path lifting, including in dimension two. Thus the one-sided test includes incomplete non-special structures. There is also a direct radial vector field in this example.

The one-sided condition is not necessary. On the positive quadrant in dimension two let the two independent generators double the first and second coordinates respectively. The logarithmic coordinates give a compact translation torus quotient and in particular a nonzero tangent field, while the affine line \(t\mapsto(t,1-t)\) has maximal interval \((0,1)\). This persists after passage to the quotient by covering path lifting. The two Euclidean closest failure directions from \((1,1)\) are the two negative coordinate directions. Their convex hull misses zero. This also distinguishes having a pair of failures from the stronger balancing condition in the theorem.
