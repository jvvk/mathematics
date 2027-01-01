# A uniform approximation for either convention

Here is a supplementary series representation even on the intervals without a closed solution. The finite subproblems grow rapidly, so I do not count it as a solution of the requested classification.

For an integer $n\ge 2$, let $P_n$ be the following finite algebraic optimization in the parameter $k$. Use $n$ points $z_i$ in the closed unit disk with $z_1=0$. Minimize
$\sum_{i=1}^{n-1}\|z_{i+1}-z_i\|$, requiring this sum to be at most one. Use the three weighted normals of [direct.md](direct.md). For each nonzero difference $d=z_i-z_j$ and each of the three normals, take the two rotations carrying that normal to a direction perpendicular to $d$. At these rotations require the sum of the three maxima over the $n$ points to be at least one. Exclude the all-zero configuration. With reflections, repeat with the mirrored normals. These are explicit finite tests involving just arithmetic, comparisons and square roots, since a rotation between unit vectors uses their dot product and determinant.

The tests are equivalent to escape for the joining polygonal path. The support functions are maxima over the listed vertices. Between successive tests the maximizers are fixed up to coincidences, and the sum is sinusoidal. The gaps are less than $\pi$ by the antipodal pairs for just one difference and two independent normals. Thus the continuous test follows by sine interpolation. In particular the feasible set is closed by the equivalent continuous condition. A unit segment is feasible, so a minimum exists. Equivalently one can specify $P_n$ by real quantifier elimination, using polynomial inequalities for the square roots and comparisons for maxima.

For each $m\ge16$ both conventions satisfy
$$
 \boxed{ (1-144/m^2) P_{4m}\ \le E\le P_{4m}.}
$$
To prove this, first $E\le\pi s$ since a semicircle of radius $s$ has width at least $s$ in every direction and the forest fits in a strip of width $s$. Indeed of two antipodal extreme points of the full circle in any direction at least one belongs to the semicircle and the center lies in its convex hull.

Take an escape of length $L$ approaching $E$ and choose an $\epsilon$-net of its image. The hull of the net has perimeter at most $2L$. To see this, close a visiting path with the chord, shortcut to a cycle on the hull vertices, and uncross to get the convex boundary (any diagonal forces a crossing on the rest of the cycle). If collinear, two endpoints suffice in what follows.

List the hull vertices cyclically starting just after a chosen cut in the cyclic order of edge directions, with outgoing edge directions nondecreasing in one unwrapped turn. Partition into consecutive blocks by both outgoing direction in $m$ half-open equal angle bins and cumulative distance along the boundary in $m$ equal perimeter bins. There are at most $2m$ blocks since both indices are nondecreasing. Retain the first and last vertex of each block. Within a block all intermediate vertices lie within $4\pi L/m^2$ of the chord of its retained endpoints. Indeed the subchain has length at most $2L/m$, and all its edges and its chord lie in a cone of opening $2\pi/m$. Orthogonal projection on the chord is monotone and the perpendicular change is bounded by length times the opening. Hence the support function of the retained points differs from that of the original escape in any unit direction by at most $\epsilon+4\pi L/m^2$.

Visit those at most $4m$ points in their order on the original curve by straight chords of total length at most $L$. The sum of weighted supports is at least
$$
 1-(1/c+1/s+R)(\epsilon+4\pi L/m^2).
$$
Divide all coordinates by this lower bound when positive to get an escape. If the resulting length exceeds one use the unit segment instead. Translate to begin at zero and pad by repeated points as necessary. Send $\epsilon$ to zero and $L$ to $E$, using
$4\pi(1/c+1/s+R) E\le4\pi^2(k+1+1/c)<144$
from $\pi^2<10$ and $\sqrt2<1.5$. This proves the bound and, for example, the absolutely convergent identity
$$
 E=P_{64}-\sum_{j=0}^\infty (P_{64\cdot2^j}-P_{128\cdot2^j}).
$$
Monotonicity follows by padding. The inequality supplies a uniform relative stopping rule. The identity does not explain changes in the optimizer, which is the main unresolved issue.

