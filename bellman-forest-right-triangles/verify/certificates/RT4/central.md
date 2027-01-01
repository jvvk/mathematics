# Exact series for the central reflection interval

This theorem uses both hands. It holds throughout \([.36315,.37151]\), overlapping the two outer formulas in overlap.md. There is no assumption about the number of smooth arcs. This matters because the two sets of active rotations appear to overlap near the middle of this interval. The argument gives an exact series with finite algebraic terms and a geometric tail estimate.

Use \(s,c,q,t,e,n_v,e_v\) as in overlap.md. Write \(M=(\pi/2+t)/2,\ a=\cos M=\sqrt{(1-s)/2},\ b=\sin M=\sqrt{(1+s)/2}\).
A variable \(w=\tan(v-M)\) specifies a rotation \(\pi+v\).

## The formula

For \(m=200\cdot 2^j,\ j\ge0\) use the grid
\[
 {\cal W}_m=\{i/m:-m/8\le i\le m/8,\ i\in\mathbb Z\}.
\]
Take nonnegative real variables \(p,J,\nu_w\) and define
\[
 U=\sum_w\nu_w,\quad V=\sum_w w\nu_w,\qquad
 B=p+J+\sum_w\sqrt{1+w^2}\,\nu_w.
\]
In the next displays vector coordinates are horizontal and **downward**, in that order. Form
\[
 r=(c(J+aU+bV),\ p+sJ+c(bU-aV)),\qquad
 R=r+(sp+J)(c,-s),\qquad
 F=(qp+2cJ+2bU+2aV,\ c^2 p).
\]
Let \(L_m\) be the maximum of B under the following **linear** inequalities.
For each \((x,y)=r,R,F\) and \(z=0,1/m,\ldots,1\), require
\[
 x+zy\le\sqrt{1+z^2},\qquad zx+y\le\sqrt{1+z^2}.
\]
For each \(z\in{\cal W}_m\), require
\[
 (a-bz)R_x+(b+az)R_y+
 \sum_w[(w-z)_++s(-w-z)_+]\nu_w\le\sqrt{1+z^2},
 \qquad d_+=\max(d,0).
\tag{1}
\]
These prescriptions use only finite operations. Equivalently take the largest B over the feasible solutions obtained by turning any full rank square subsystem of the bounding inequalities, including nonnegativity, into equalities. Indeed all variables are bounded by the first two coordinate cuts on r and the origin is feasible. A vertex maximizes B, as one sees by moving within the maximizing face to successively more independent tight constraints.

The answer is
\[
 \boxed{\displaystyle E_{\rm both}=2q\left[L_{200}-
 \sum_{j=0}^\infty (L_{200\cdot2^j}-L_{200\cdot2^{j+1}})\right].}
\]
The summands being subtracted are nonnegative. At every listed m one has
\[
 \boxed{\displaystyle \frac{2q L_m}{1+1/(8m^2)}\ \le E_{\rm both}\le\ 2q L_m.}
\tag{2}
\]
Thus the formula specifies a real number by explicit algebraic operations, comparisons and an absolutely converging sum, including when the contact pattern changes. The rest of this file proves the formula and the auxiliary finite inequalities it uses.

## A finite path problem and its dual

Use scaled lengths as in overlap.md. Fix m. Use a right half path with arbitrary planar displacements. Its vertices in order are \(T,P_w\) for increasing w, then D, then E. Start T on the vertical axis and finish E on the horizontal axis, which specifies translation given the displacements. Write \(T=(0,h), D=(X,H), E=(x,0)\). Reflect to obtain the other half. Impose just
\[
 qX+s^2H+c^2h\ge1,\qquad cx+cX+sH\ge1,
\]
\[
 P_w\cdot n_v+sP_{-w}\cdot n_{\pi/2+t-v}+cx\sin(v-t)\ge1
 \qquad(v=M+\arctan w).
\tag{3}
\]
These are evaluations at specific vertices at rotations \(0,\pi/2+t,\pi+v\), respectively, as checked by rotating the scaled vectors of high.md. In particular the last expression uses the opposite endpoint for Q. They are sufficient for these rotations, even if the named vertices do not maximize their projections. No convexity or prescribed direction of steps is imposed in this finite problem.

Let \(D_m\) be the minimum half length. The following dual gives exactly \(D_m\). Multiply the rows by \(p,J,\lambda_w=\sqrt{1+w^2}\nu_w\), respectively. Maximize the total B subject to the coefficient vector on **each displacement** having norm at most one. The coefficient on DE is r, the one just before D is R. As one moves backwards across \(P_w\), add
\[
 (\nu_w+s\nu_{-w})(b+aw,-a+bw)
\tag{4}
\]
to the current coefficient, ending with F. These assertions follow by summing coefficients of the vertices after each step, using \(h\) equal to total descent and x equal to total horizontal displacement. In particular \(\sin(M-t)=a,\ \cos(M-t)=b\). All coefficients have nonnegative components, since the first increases and the second decreases in this backward computation, ending at \(c^2p\).

For completeness, the dual assertion follows by mapping the compact convex unit ball for total half length to the vector of row values. Let d be the largest achievable minimum coordinate there. It is positive by taking a single strictly rightward and descending DE step with all previous vertices equal. The image is disjoint from the open orthant with all coordinates greater than d. Separation gives a nonzero supporting functional with nonnegative coefficients, which can be normalized to sum to one. Its maximum on the image is exactly d. This maximum is the largest of the norms of the displacement coefficients, by the triangle inequality with equality using just one step. Scaling the functional by \(1/d\) proves dual attainment with total \(1/d=D_m\). Conversely every feasible functional has total at most \(D_m\). Equality forces every nonzero step of a minimizing path to point along its unit coefficient, and every row of positive weight to be tight.

## Relation to the algebraic terms

For a test direction \((\cos\theta,\sin\theta)\) in the first quadrant consider the maximum projection of the coefficients from R back to F. Each increment (4) projects with sign that of \(v-\theta\), so all positive contributions occur before any negative one. Outside the angular grid interval the maximum is at F or R. Within it put \(z=\tan(\theta-M)\). Multiplication of the maximum by \(\sqrt{1+z^2}\) gives exactly the left side of (1). Thus a feasible dual point is feasible for \(L_m\).

Between knots that left side is affine. The function \(\sqrt{1+z^2}\) has second derivative at most one. On a mesh of step \(1/m\) the chord above the function differs from it by at most \(1/(8m^2)\), by subtracting the quadratic interpolation error bound. The same argument applies to the directional cuts on r,R,F, using the ratio of smaller to larger direction coordinate. Since the square root is at least one, every coefficient norm for an \(L_m\)-feasible point is at most \(1+1/(8m^2)\). Hence
\[
 L_m/(1+1/(8m^2))\le D_m\le L_m .
\tag{5}
\]
On refining the grid, old exact dual weights remain feasible by filling in zeros. Conversely split each finer \(\nu\) linearly between its enclosing coarser knots, preserving U,V. Every coarser hinge row (1) is preserved because its only possible breaks are at coarser knots. All coarse direction cuts remain valid, and B can only increase by convexity. This proves \(D_m\) increases weakly and \(L_m\) decreases weakly. They have the same limit.

## Uniform estimates

Here are auxiliary bounds proved below by integer interval checks. Put
\[
 B_0=1.07748+.113(k-.36315).
\]
For all the grids an optimal exact dual point satisfies
\[
 B_0-.000014\le D_m\le B_0+.000012,\quad
 p>.85,\quad J>.08,\quad U<.11,\quad
 .132<r_x<.148,\quad F_x<.65,\quad R_x>.50 .
\tag{6}
\]
Every minimizing path has terminal length \(n=|DE|\) between .149 and .246 inclusive.

### Lower bound for arbitrary paths

Apply the projection lemma of high.md. In the early cases the verification in switch.py gives \(2.18q>2q D_m\). When both t are late take the dual weights on the specified rotations and on their mirrors as in overlap.md. Split down equally. In each list, in local coordinates with vertical positive upwards, one has
\[
 p(q,c^2),\quad
 (\lambda_w+s\lambda_{-w}) n_v,\quad
 (sp+J)n_e,\quad(cJ,0),\quad
 c\lambda_w(\sin(v-t),-\cos(v-t)),\quad (0,-p-sJ).
\]
Within each collection take increasing local normal angle. All band angles v are between t and e. The full sum is horizontal with size \(F_x+qp<1\) since \(p<1\) by (6). The suffixes from after the first force to just after e are precisely the tested coefficients in the upward convention. Later deletions shrink both coordinate magnitudes. Without down omit t, and use horizontal bound .65, positive vertical bound \((1+s)\sqrt{65/64}\,U+s^2p+sJ\), negative magnitude bound \(c\sqrt{65/64}\,U\). Both norm bounds are below one by (6), \(s<.35,\ J<.23\). This proves \(E_{\rm both}\ge 2qD_m\).

### Upper bound

By (6) the first two rows in (3) are equalities. The terminal vector r is a unit vector since \(n>0\). Write it as \((\cos g,\sin g)\). Hence
\[
 x=(1+n\cos(g+t))/(2c),\qquad (X,H)=(x-n\cos g,n\sin g),
 \qquad h=(1-qX-s^2H)/c^2 .
\]
All previous nonzero displacements have directions \(e_v\) with \(.50<\cos v<.65\), since their unit coefficients have horizontal components between \(R_x,F_x\). These angles lie inside \([M-\arctan(1/8),M+\arctan(1/8)]\), by the sine and cosine formulas at the endpoints. The angles are nondecreasing in traversal order, since (4) is horizontally positive when nonzero. Also \(e<g<\pi/2\). Thus adjoining the bottom edge to the symmetric path gives a convex boundary.

At each band rotation \(\pi+v\), inequality (3) holds on the grid. Throughout the band the sum of actual supports is at least \(1-4/m\). Indeed choose the nearest knot, use its same three points, and note that after anchoring T at zero the radius is at most \(D_m<1.08\), while the sum of the three normal lengths is \(1+s+c<3\) and the angular distance is at most \(1/m\). This covers N at the positive band and P at the negative band because the angular interval reflects into itself under \(v\mapsto\pi/2+t-v\).

The code events.py checks the remaining rotations uniformly with just T,D,E and their mirrors. It checks \(\pi+t\) and the six events at signed angles \(\pm g\) separately. It uses fixed triples on each half of the band for Q and P at positive angles and N and Q at negative angles. Zero and \(\pi/2+t\) were already checked, so sine interpolation proves escape after scaling by \(1/(1-4/m)\). Symmetry covers the other hand. Thus
\[
 E_{\rm both}\le 2qD_m/(1-4/m).
\]
Taking the limit and using monotonicity proves (2) and the series. Compactness also gives a minimizing curve by taking a uniformly convergent subsequence parametrized with bounded speed, since supports converge and length is lower semicontinuous by the partition definition.


## Integer certificate for (6) and n

All checks use the interval arithmetic described in high.md. In central.py, model implements the displayed formulas. The table central.json consists of integer suggestions only. The verifier checks every required inequality independently. The generation mode make uses SciPy with profile.py and mom2.py, but is unnecessary for verification.

**Lower witnesses.** Three arrays of nonnegative weights at each k node use \(p,J\) and the 25 grid points \(i/200,\ -12\le i\le12\), present in every grid. The allowed norm for r alone is changed to \(1+\eta\), with every other bound still one. The following lower bounds on the witness masses hold.
\[
\begin{array}{c|ccc}
 \eta&0&-.002&.002\\\hline
 B-B_0\ \text{at least}&-.000014&-.000480&.000310
\end{array}
\]
Function atom evaluates squared norm slacks starting with r, then R, then all 25 updates (4), then the mass slack. The first witness proves the lower bound in (6). On any path satisfying (3) every witness gives \(D_m+\eta n\ge B\) if the path minimizes length, since just the norm bound on the last step changed. Combining the two perturbed witnesses with \(D_m\le B_0+.000012\) gives the asserted interval for n.

**Upper witnesses.** Coarsen an exact dual optimum to the 51 knots \(i/200,\ |i|\le25\) by the same splitting argument. This preserves p,J,U,r,R,F. Impose all 51 rows (1) and the cuts \(zx+y\le\sqrt{1+z^2}\) on r for \(1000z=110,112,\ldots,180\) and on R,F for \(1000z=580,584,\ldots,900\). These cuts are valid by the exact norm bounds before coarsening. The sum of variables is at most two since \(r_x+r_y\le2\) and each coefficient in this sum is at least one. Indeed those for p and J are \(1,c+s\), and for \(\nu_w\) they are \(c(a+b+(b-a)w)\), greater than one in the given range.

The eight goals in model are exactly the upper bound on B and the seven other inequalities in (6). For the latter seven one may add the row \(-B\le .000014-B_0\), since coarsening only increases B. For each goal \(g\cdot v\le H\), bounds takes the suggested nonnegative combination \(a\cdot v\le b\) of allowed rows. It verifies
\[
 H-b+2\min(0,\min_i(a_i-g_i))>0,
\]
which proves the claim. The extra row has index \(-1\) and is disallowed for the B goal.

**Interpolation.** All witness weights and combination multipliers interpolate linearly between k nodes. The ten initial intervals cover [.36315,.37151] exactly. Function rec bisects until check passes, giving 166 accepted subintervals. On an interval with normalized coordinate \(u\in[0,1]\), it suffices to bound each scalar residual f by
\[
 \min(f(0),f(1))-\tfrac14(\sup f'-\inf f').
\]
Indeed subtracting the chord gives \(u(1-u)\) times the difference of the two mean slopes on either side. In the code both k and the weights are jets whose derivative is the endpoint difference, so minseg implements this bound with directed rounding. For the upper witnesses it applies to each component before taking minima. No inference from sampled signs alone is made. The independent event check in events.py bisects the three-dimensional parameter box for \(k,n,\cos g\) into 237 accepted boxes.

**Evaluation.** series4.py builds the stated linear program. Its floating solution only proposes bounds. A nonnegative combination of the rows, checked by intervals and corrected for the worst coefficient deficit using the sum bound two, gives an upper bound. For the lower bound it rounds the nonnegative variables and divides by the largest exact-dual coefficient norm (using an upper enclosure of that norm). The printed integer endpoints have scale \(10^{-15}\). For example at \(k=.3673,\ m=800\) the result is
\[
 .697733225497719\le E_{\rm both}\le .697733361773812.
\]
The series itself and the theorem do not require any numerical LP solver to be exact.

