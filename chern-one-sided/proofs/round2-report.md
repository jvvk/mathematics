# Research log

## Result

**No such closed manifold exists.** The conjecture reached after the small tests and branch analysis was that the omitted set is convex in general, and nonempty for incomplete one-sided structures on closed manifolds. Sections 1–4 of [round2-structure.md](round2-structure.md) prove both statements. They also show that noninjective development in the closed one-sided case forces the omitted set to be an affine subspace of codimension two. Thus (a) and (c) are incompatible under one-sidedness. No condition on the holonomy group beyond equivariance is required.

The log below records the development of the proof. The final proof replaces the preliminary width argument and uses no computational assumptions. There is no outstanding step in the proposed solution.

Started 2027-01-01 23:24 GMT. Read the question, the branch and chord arguments in paper.tex and the introduction of the unrefereed local Wan text.

## Small tests

Ran `python3 -B small.py` (see small.out). Two point obstacles on a line give a bounded gap. The test line in the quadrant survives only for the integer 0, in the right half-plane for all nonpositive integers, and in the punctured plane for all integers. This suggests searching for a single convex obstacle. A log spiral exterior on an unwrapped angular coordinate tests that idea. Its threshold changes from 1 to 4.810477 after one turn. On a line avoiding 0 the log radius minus the linear threshold has second angular derivative 1+t² in the example. Thus one-sidedness need not force a covering without compactness.

## Working ideas

For a Euclidean norm upstairs, the paper's chord argument gives a unique closest failure at every point of an incomplete one-sided structure. Try to extend the corresponding normal out to infinity by a unit gradient flow, giving a branch over an entire half-space. The remaining issue is compatibility across different sheets, especially for normals rotating in a two-plane. No general conclusion yet.

## Half-spaces and rank reduction

Candidate proof: the unique nearest failure gives a C¹ unit gradient for the inverse-ball radius, by comparing nearby balls against each other's failure. Following this gradient makes the radius grow at unit speed. Its balls sweep an open half-space. The half-spaces form a connected intersecting family upstairs. Overlapping branches agree on the whole intersection, and their union contains branches for positive sums of the two defining affine inequalities. In rank at least three a generic extra normal propagated along any finite chain avoids the spans of successive pairs. Triple intersections then force agreement even between distant branches. Need to check dependent pairs and the construction of the extra normal.

In rank two, unwrap the normal angle using the gradient on the simply connected cover. Heights h of maximal half-spaces should be locally support functions on an interval I. On a full angular line, a width h(θ)+h(θ+π) scales just like the normal coordinate. Cocompactness sends a far point to a compact region, so both forward and backward widths must shrink to zero in a bounded angular range. At a direction of nonlinearity of h this suggests isolated corners separated by at least π. A long extension of the corresponding support segment would then be impossible to bring back to compact angular and spatial ranges. Finite endpoints require a separate argument because opposite widths might not exist.

## Candidate general negative answer (23:28 GMT)

The pieces now appear to fit. Rank ≥3: the span of the normals of neighbors is unchanged along an edge, since one can tilt an intervening half-space slightly toward any of its neighbors while keeping any prescribed point of it. This yields an open cone of actual normals through one point and supplies the generic one.

Rank two: label each half-space by the lift of its normal angle within π of the continuously lifted nearest outward normal at points in its branch. Branches through a point have labels of diameter <π. Local extrema can be deleted from a chain of labels by triple intersections, so labels differing by <π imply overlap. This defines h on an interval. If the interval has a finite endpoint, its translates by integer multiples of π in the interior are fixed by the orientation-preserving subgroup. At each such angle the support segment must collapse to a point (otherwise extend its line and use cocompactness). Between two consecutive such angles the width must vanish by cocompactness, hence h is linear there. The same point then satisfies every weak half-space inequality. If the interval is the full line, the width argument at every angle of nonlinearity makes each isolated, and the segment argument again excludes it. The intersection of weak inequalities is intrinsically the complement of the developing image.

Next: write and independently check the proof. Replace the gradient flow with an elementary maximum argument on a closed ball for r minus a small multiple of distance.

## Written argument through the support inequalities

Sections 1–3 of [round2-structure.md](round2-structure.md) now give convexity without compactness, injectivity in normal span of dimension other than two, and a real interval of normal labels in the planar case. Two checks mattered. The maximum argument must use a coefficient strictly below one and then pass to the limit. For the labels, a shortest chain cannot have a weak interior extremum, since its two neighbors then meet by a triple intersection. A support point only needs to support directions at angular separation strictly below π, so no continuity at an included endpoint is being assumed.

## First full proof (23:31 GMT)

All cases are now written. A finite endpoint gives a progression of fixed directions by the lifted inverse-transpose action. The escape arguments force single support points there and zero width between consecutive ones. For the full line, the limit of images of an angle of nonlinearity has zero width on both sides. This isolates it, so the sequence of such angles is eventually constant and zero width transfers back to the original angle. The support segment argument excludes every remaining angle of nonlinearity.

Audit in progress. A further consequence to check is that in the only potentially noninjective case the omitted set must be an affine subspace of codimension two. A common fixed point on the quotient plane allows one to lift its radial vector field to the compact manifold.

## Simplification during independent recheck (23:34 GMT)

The two escape arguments are unnecessary. I first observed that a fixed point of the induced plane action permits short radial paths by compactness. In fact the same reasoning needs only bounded images of one reference point after bringing a sequence back to a compact region. A point p of a support segment at a fixed interior label works for an interval with a finite endpoint. On the full real line, the images of any one reference label stay bounded whenever the images of a prescribed label do, since lifted maps commute with adding π. Support segments in a compact angular interval are uniformly bounded by the inequalities at nearby normals. Thus the same reference point works in both cases.

At an interior label ψ take a support point q. If p is off that supporting line, take points on the line through p and q just inside the strict half-plane and tending to q. Bring these points upstairs back to a compact set. Their limit would be in a fixed branch, but the transformed q must lie outside that branch's half-plane by the support inequality. Bounded transformed p forces transformed q to have the same projected limit, a contradiction. This proves the stronger claim directly. Replacing the longer proof with this one.

## Checks, examples and limitations

* [small.py](small.py) and [small.out](small.out) contain the initial line and spiral tests. The line through \((1,1)\) in direction \((-1,1)\) has maximal intervals \((-1,1)\), \((-\infty,1)\), and \(\mathbb R\) in the quadrant, right half-plane, and punctured plane. The printed integer tests sample these intervals.
* The floating point spiral test suggested a genuine obstruction to assuming a covering. On \(\{(\theta,r):r>\exp(\theta/4)\}\) with \(\theta\in\mathbb R\), develop by \((r\cos\theta,r\sin\theta)\). This is a simply connected domain in the \((\theta,\log r)\) coordinates. A line not through the origin has polar form \(r=d/\cos(\theta-\phi)\) on a lifted open angular interval of length \(\pi\), with \(d>0\). Its log radius minus \(\theta/4\) has second derivative \(\sec^2(\theta-\phi)>0\) and tends to positive infinity at both ends. Its nonpositive set is an interval, possibly empty or a point. Each component of the positive set therefore goes out to infinity in at least one direction on the line. On a radial line one can go outward forever. The image is the punctured plane since \(\theta\) can be decreased by full turns. Moving radially inward reaches the strictly positive threshold at finite time, so a path in this image fails to lift all the way from that sheet. This proves the covering approach alone is insufficient.
* A simpler, stronger test in Section 5 of [round2-structure.md](round2-structure.md) glues seven half-planes. It has **surjective** incomplete one-sided development on a noncompact surface. This checks that compactness cannot be dropped in assertion 2. [checks.py](../verify/certificate/checks.py) enumerated the 25 sign cells for the thresholds 0 and 1 on the two axes. It found all six consecutive overlaps, no overlaps two steps apart, and one to three points per coordinate value in the glued surface. The table in [checks.out](../verify/certificate/checks.out) counts points of that surface.
* The same program checked 5,952 combinations of an orientation-preserving integral matrix and nonzero integral normal with entries in \([-2,2]\). For the indicated rational data it verified the transformation of excess over a threshold, the cancellation for opposite widths considered earlier, and the affine combination used in (7). These are exact finite checks. The identities in the proof hold by algebra for arbitrary real data. The output files can be reproduced with `python3 -B small.py` and `python3 -B checks.py`.
* The local Wan preprint was a potential test because it asserts surjective noninjective development. Direct chart tracing was unnecessary once the theorem excluded every such closed example. See [round2-structure.md](round2-structure.md) for the conditional conclusion and sources.

## Final review

The main obstruction was a possible change of sheets. A half-space on one sheet need not agree with a distant one even over a common developed point. The seven-chart test illustrates this directly. The proof uses agreement only after proving a meeting upstairs. In the planar case the compactness argument compares \(T_jq\) with a branch through the limit of the \(y_j\). It requires no uniform bound on the matrices \(A_j\), which might diverge. Formula (7) uses only boundedness of \(T_jp\) and convergence of \(T_jz_j\). I checked the two ways of bounding \(T_jp\), the possibility of included angular endpoints, the lift of the action despite the noninvariant metric, and the distinction between the universal covering and the developing map. All cases of the normal span are exhausted.

The original question is settled by the theorem, so I stopped before the partial-result time threshold. A separate question for further work is whether in the codimension-two case the developing map must cover its image. The proof does not need or claim this.
