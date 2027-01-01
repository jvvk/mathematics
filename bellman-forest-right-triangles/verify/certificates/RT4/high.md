# The reflection problem from .66156 to .9695

All bounds here are for **both** hands. Set \(s=\sin t,c=\cos t,k=\tan t,r=1/k,R=k+r\).
The three transitions are the unique crossings in the indicated brackets, in order of increasing k.

|Crossing|Lower k|Upper k|
|---|---:|---:|
|\(C=P\)|.662644564|.662644565|
|\(P=W\)|.711452419|.711452420|
|\(W=Z\)|.966238253|.966238254|

Use **C, P, W, Z** successively, changing at these crossings. P and W are the branches between C and Z. Each is realized by a polygonal path. (Note added 1 January 2027: P is not new as a path; it is Deng's steep zigzag for isosceles triangles, arXiv:2612.38085, Section 2.8, after normalisation and with his \(K_0\) replaced by \(R\). What is new here is its optimality range for right triangles.) The changes in this table occur because different traversal orders exchange optimality. The theorem concerns values and examples of optimizers, without uniqueness of paths.

## Projection lemma

Take \(P_0=(1,k), Q_0=(-1,r), N_0=(0,-R)\), and rotate them clockwise by u. The sum G of the three supports must be at least 1, for every u and, when reflections are allowed, also for the vertical mirror of the triple. A support at vector n means the maximum of the scalar product with n over the path. Indeed at \(u=t\) they become \((1/c,0),(0,1/s),(-1/c,-1/s)\). With bounds 0,0,1 they define a rotated copy of the triangle. Since their sum vanishes and the first two are independent, translation can equalize the three slacks. Strict inclusion is possible exactly for positive total slack.

Here are details of the reduction from arbitrary rectifiable paths. For a finite noncollinear sample take a shortest open tour of the convex hull vertices, each once. Shortcutting bounds its length by the path length. Two crossing edges would allow a strict improvement by reversing the intervening subpath. Consequently each prefix is a contiguous cyclic block of vertices with the current vertex at an end. Indeed the next vertex must be adjacent to the current one in the hull of current and remaining vertices, since a diagonal leaving unvisited vertices on both sides must later be crossed. This proves the block property inductively, also for the reversed tour.

Take the first prefix whose union of exterior normal arcs has length at least \(\pi\), and call its last vertex V. Each arc has length below \(\pi\), so the preceding and following groups are both nonempty. The unchanged end of the previous union is a normal separating the groups (the normal of their joining hull edge), and its antipode belongs to the arc of V. Rotate this normal to down. Read two lists from the ends towards V, in local coordinates horizontally outward and vertically up. Each list supports angles 0 to \(\pi\) from up toward its side. Assign up to V, down to its bottom vertex on that side, and other angles to a supporting vertex, breaking ties by earliest list occurrence. A prefix excluding V supports an interval by the block property. At the first inclusion of the bottom vertex this is a terminal interval, whose angles are called early. All others are late. A prefix without down can contain only early angles. With down it must contain all early angles.

More explicitly, on either side all the normal arcs strictly between V and the bottom edge belong to that list, since the two groups are consecutive on the hull and V supports up. Truncate the arc of V at up for each list. The union assigned to a prefix before reaching V remains an interval even with the tie rule, which only determines inclusion of its endpoints. The prefix ending at the bottom vertex therefore supports a suffix of the angular list. Nestedness proves the early and late assertions. In particular, when t is late, a prefix containing down is a suffix, and a prefix without down omits everything up through t. When t is early every prefix containing down contains all entries from t onwards. Such restrictions still hold if some angles have zero weight.

Place nonnegative masses on tests, assigning weighted vectors to the indicated vertices. Exact down may be split arbitrarily between the two bottom vertices, since their heights coincide. If every prefix excluding V has force sum of norm at most M, the length bound is total mass divided by M. Indeed with V translated to zero, on either list
\[
 \sum_i F_i\cdot x_i=\sum_{i<n}\left(\sum_{j\le i}F_j\right)\cdot(x_i-x_{i+1}),\qquad x_n=0.
\]
This holds also for integrated masses. For finite \(\epsilon\)-nets of an escape path the lower bound gets a factor \(1-(1/c+1/s+R)\epsilon\), by the support error. Let \(\epsilon\) decrease to zero. A collinear path shorter than one fits on an interior slice parallel to the hypotenuse.

In upper bounds one need only test rotations putting a normal on an edge normal or in an arc of smooth normals. Between such events the three supports use fixed points, giving a sinusoid. Gaps shorter than \(\pi\) are covered by sine interpolation of the endpoint values. The rotations at local signed clockwise normal angle v from up are \(\pi+v,t+v,t-\pi/2+v\) for N,Q,P respectively. Even one edge gives gaps below \(\pi\). The same interpolation applies whenever one fixed triple suffices at both ends. Indeed for endpoints a and b at distance less than (pi), the two interpolation coefficients at u are (sin(b-u)/sin(b-a)) and (sin(u-a)/sin(b-a)). Both are nonnegative and their sum is at least one. For a path whose convex hull boundary contains a closing chord not in the path, only the endpoints of that chord are needed to compute its support.

## Three polygonal upper bounds

**P.** Define
\[
 a=(\sqrt{4R^2-9}-R)/3,\qquad b=(R-a)/2,\qquad P=(1+a^2)^{-1/2}.
\]
Put \(x=1/(2b), y=1/a\). Join
\((0,1),(x,0),(x+y,1),(2x+y,0)\) and divide by \(x+y+R\).
Because \(b^2=a^2+3/4\), the unit directions have horizontal components \(P/2,P,P/2\) and vertical magnitudes \(bP,aP,bP\). Taking dot products gives length P.

**Z.** Take \(x=y=1\), heights \(0,-k/3,0,-k/3\) at abscissae 0,1,2,3 and divide by \(3+k^2/3\). The length is \(Z=(1+k^2/9)^{-1/2}\).

Before division both hulls and their mirrors are parallelograms generated by \((x+y,0),(x,h)\) with \(h=\pm1\) or \(\pm k/3\) respectively. Each generator contributes the maximum absolute projection on the three normals, by centering it and using that the three projections sum to zero. At 0 this gives at least the divisor, using N on the second generator in P, and P or Q in Z. At the five remaining events modulo \(\pi\), functions para and zig check the strict inequality directly. These are \(t,t+\pi/2,-\arg(x+ih),t-\arg(x+ih),t+\pi/2-\arg(x+ih)\).

**W.** Write
\[
 X=\frac{\sqrt{1+m^2}}{2(1+km)},\quad h=(1-2X)/R,\quad H=h+mX,\quad B=XH/(H+h).
\]
Minimize \(V(k,m)=2\sqrt{X^2+(H+h)^2}\) on \([.10,.14]\), calling the value W. This is a scalar algebraic prescription. For \(D=2X,\ Y=4/R+(m-4/R)D\), solve \(D D'+Y Y'=0\) in m. Function convex checks positive derivative of this last expression and opposite signs at the endpoints. Join
\[
 (-X,h),(-B,0),(0,H),(B,0),(X,h).
\]
Each half has slope magnitude \((H+h)/X\) on both segments, giving V. At 0 use both outer endpoints and a bottom point, obtaining \(2X+Rh=1\). At \(\pi+\arctan m\) use the two outer endpoints and the top point, obtaining \(2X(1+km)/\sqrt{1+m^2}=1\). Function W checks the remaining edge events by maxima over the five points. The upper edge normals have tangents \(\pm m\), the lower ones are down and proportional to \((\pm(H+h),-X)\). Symmetry supplies the mirror tests.

## Both t late

For \(k\ge .663\) take masses \(p,cA\) at \(0,\pi+t\) and their mirrors, where \(A=(1-\sqrt{4c^2-r^2})/2,\ p=1/2-A\). Split down equally. The lists are
\[
 (1,r)/2,\quad p(1,k),\quad(A,0),\quad(0,-R/2+kA).
\]
The full sum is \((1,0)\). Omitting the first gives norm \(1/(2s)<1\), omitting the second too gives norm one by the quadratic for A, and down alone suffices. Without down the first entry cannot occur, and the remaining upward or horizontal vectors sum to norm below one. Function D compares \(2(p+cA)\) with P or \(V(k,.12)\), proving a bound at least \(\min(P,W)\).

**C, for \(.66156\le k\le .663\).** Put \(x=(1-Rh)/2,w=c-1+kh,D=2x+w\), and \(n=c-Rh,\ m=\sqrt{(1-rh)^2+(s-h)^2-s^2}\). Use acute angles \(\alpha,\beta\) satisfying
\[
 (1-rh,s-h)=s(\sin\alpha,\cos\alpha)-m(\cos\alpha,-\sin\alpha),
\quad (D+kh,s-2h)=s(\sin\beta,\cos\beta)+n(\cos\beta,-\sin\beta).
\]
Put \(p=1/2-\cos\alpha,\ A=\cos\beta-k(\sin\beta-\sin\alpha)\). Solve
\[
 Rp+rA+k(\cos\alpha-\cos\beta)=\sin\beta
\]
in h with \(0<h<c/R\) and positive m. Then
\(C=2[p+cA+s(\beta-\alpha)]\).
The first vector equation and the second are inverted by cap3.fun (the squared norms are \(m^2+s^2,n^2+s^2\)). The residual decreases strictly on the acute domain. Indeed differentiating the normal projections gives \(\alpha'=-(r\sin\alpha+\cos\alpha)/m<0,\ \beta'=((r-k)\sin\beta+2\cos\beta)/n>0\), and the residual is \(R/2-r\cos\alpha+(r-k)\cos\beta+\sin\alpha-2\sin\beta\). The domain is an interval. The first vector has positive decreasing coordinates, and its angle solution from up is its own angle plus \(\arccos(s/\sqrt{s^2+m^2})\), acute exactly when \(1-rh<s\). The second gives its angle from up minus \(\arctan(n/s)\), in \((-\pi/2,\pi)\) with positive derivative at either acute boundary. cap3.solve brackets by signs using the mean value theorem in k.

Join \((\pm x,h)\) horizontally. On the right take the tangent of length m, the arc
\[
 (-x-kh,h-kD)+s(\sin v,\cos v),\qquad\alpha\le v\le\beta,
\]
and the tangent of length n to \((x+w,0)\), mirroring on the left. The equations give precisely these displacements. At 0 the top corners and a bottom point give 1. At \(\pi+t\) use the left endpoint, a bottom point and the right top corner for \(D/c+h/s=1\). At \(t+v\) use the right endpoint, the arc point and left top corner, giving one by substitution. cap3.verify checks the remaining four isolated events by maxima and the five remaining arc intervals by a fixed triple at both ends, as well as the signs and angle orders.

Use the preceding masses and additionally density s on \(t+v\) on the arc and its mirror. Put \(d=\cos\alpha-\cos\beta,e=\sin\beta-\sin\alpha,Y=kd-e\). The identical arrays are
\[
 (p+A)(1,r),\quad p(1,k),\quad(d+ke,Y),\quad(d,e),\quad(A,0),\quad k(e,-d),\quad(0,-Rp-rA).
\]
Angles are \(t,\pi/2-t,\pi-t-v,v,\pi/2,\pi/2+v,\pi\), ordered by \(\alpha>\pi/2-t,\ 2\alpha+t>\pi\). The full sum is \((1,0)\). Omitting the first gives squared norm \(1-2(p+A)+(p+A)^2/s^2\le1\). Omitting the second too gives \((\cos\alpha+d+ke,-\sin\alpha+Y)\) of norm below one. Through the third row the sum moves at speed \(1/c\) with acceleration magnitude \(1/c\), by integrating \((\sin v+k\cos v,k\sin v-\cos v)\). Both ends have norm at most one, the last being \((\cos\alpha,-\sin\alpha)\) by the root equation. Since \(c+\beta-\alpha<1\), the norm is below \(1/c\) throughout by distance to an end. Squared norm has positive second derivative, so the ends suffice. Through the fourth row the sum is \((\cos v,-\sin v)\), and further deletions decrease both coordinate magnitudes. Without down omit the first, bounding horizontal by \(1-p-A\), absolute vertical by \(kp+Y+e\) since \(kd<kp\). All strict comparisons are checked by cap3.verify. Assign the first three rows to the top corner, the fourth to the arc and the rest to the endpoint. From the bottom inward these cumulative sums are the unit outward tangents, including on the horizontal segment up to its midpoint. Integrating the projection identity therefore gives length equal to total mass C. This proves both the upper bound and the lower bound for this order.


## At least one t early

Mirror so that the smaller infimum of early angles occurs on the left. Use the tangent f of this infimum, truncated above at \(b_0=.174\), and similarly g on the right, so \(0\le f\le g\le b_0\). The tests below prove a bound at least \(\min(P,W,Z)\). Use masses h at zero, p at its mirror, \(W_1\sqrt{1+f^2}\) at the mirror of \(\pi+\arctan f\), \(U\sqrt{1+g^2}\) at \(\pi+\arctan g\). Write \(W_1=w+z,\ U=u+v\). Split down as \(T,R(h+p)-T\). Set
\[
 A_x=R(x,1),\quad B_x=(1+kx,x-k),\quad C_x=(1-rx,-r-x).
\]
The left array is
\[
 wA_f,\ zA_f,\ h(1,r),\ p(1,k),\ UB_g,\ W_1 C_f,\ (0,-T).
\]
The right array interchanges \(f,g;\ w,u;\ z,v;\ h,p;\ W_1,U\) and replaces T by the other split. These follow by rotation. On the left the distinct angles in order are \(\arctan f,t,\pi/2-t,\pi/2+t-\arctan g,\pi-t+\arctan f,\pi\).

Use the first slot as late and the second as early, by limits on the fixed polygon from below and above the infimum. When truncated strictly, only a late slot is used. At zero assign the late slot to V. For ties one may take supporting vertices by limits, in direction order, since projections are unchanged. More explicitly on the polygon there are only finitely many changes of supporting vertex. A split at the infimum uses the adjacent constant assignments, which preserve the interval property, with the late portion excluded before down and the early one included with down. At an unsplit coincident direction use the same assignment. At zero the near-up early portion can still use the limiting supporting vertex. An unused zero slot imposes no further condition.

There are four cases in cert.py.

* A uses both true thresholds below the cutoff, both t early.
* B has both t early with just the right threshold truncated, so \(v=0\).
* E has both t early and both thresholds truncated, so \(v=z=0\).
* C (a code letter independent of the cap) has right t late and \(U=0\). At the left cutoff \(z=0\) by the check on the boundary. This covers all larger left thresholds as well.

In A,B,E enumerate every interval without down excluding slot 0, and every suffix with down starting at slot 0 or 1, numbering from zero. Indeed with the second slot zero this still includes all possibilities requiring t. In case C do the same on the left, and on the right allow all suffixes, but without down require start after slot 2. Where both true thresholds are zero, the first slots assigned to V can simply be omitted. Boundary choices at the cutoff may always use the late limit.

### Near equal thresholds in A

This is the sharp part for the five-vertex path. Put \(m=(f+g)/2,\ d=g-f,\ L=\sqrt{1+m^2}\), and
\[
 a=m+4[(1+km)/L-1]/R,\quad Z_0=a/(2m),\quad
 P_0=4a/R,\quad h=P_0(1-b)/2,\quad p=P_0-h .
\]
Here \(b\) is a rational constant from local.py, depending on the k interval. Set
\[
 Rw=a+dZ_0,\qquad Ru=a-dZ_0,\qquad T=2a,\qquad
 D=1+ma-d^2 Z_0/2.
\]
Choose \(W_1,U\) by
\[
 (1+kf)W_1+(1+kg)U=D-P_0,\quad
 (k-f)W_1-(k-g)U=d Z_0+bP_0(r-k)/2.
\]
The determinant in absolute value is positive. Function inner solves for the difference and sum. These choices make slots 1 through 5 sum to \((1,a)\) on each side, since \(fRw=gRu=D-1\). With down this becomes \((1,-a)\), and with both down and late the result is \((D,\pm dZ_0)\). Use norm bound \(M=\sqrt{1+a^2}\).

For an explicit check of shorter intervals, on either side let x be the local threshold, y the other one, and write W for the local total, U for the opposite one. In inner the code variable z is the early magnitude \(RW-Rw\) in this local notation. Removing slot 5 or slot 1 from the sum \((1,a)\) gives the first two norm tests after positivity, by squaring. Removing both gives the next test. Intervals within slots 1–3 are bounded by the entire sum there since components are nonnegative. Those ending at 5 starting at 3 or 4 are checked, with 5 alone dominated by 4–5. For intervals ending at 4 there remains only 3–4, checked by absolute component bounds, or 4 alone. These are all intervals.

The total mass is at least \(V(k,m)M\). Indeed replace both radicals at f and g by their tangents at m. The resulting mass minus
\[
 P_0+L(1+ma-P_0)/(1+km)=V(k,m)M
\]
is
\[
 \frac{d}{2L(1+km)}
 \left[(k-m)(W_1-U)-d Z_0 L^2\right].
\]
The bracket is positive by the second linear equation and the check
\(bP_0(r-k)>d(W_1+U+2Z_0m^2)\).
Thus the scalar minimization suffices even for unequal angles.

The domain used has \(d\le .032,\ m\ge .10\). For k intervals with endpoints .710, .730, .770, .880, .950, .970 in succession the upper m bounds are .128, .128, .124, .118, .117 and the respective b values .070, .115, .160, .275, .475. Function rec subdivides these full boxes with outward interval arithmetic. The condition inner in cert.py only skips boxes contained in this union.

### Small f in case C

> **Erratum (31 December 2026, found by the independent check).** The entry \(X=Rz\) for \(L\,1:3\) in the table below is wrong: \(p=1/2+f-h\) contributes its own \(f\), so the sum is \(S_x=1/2+f(1+Rz)\). With the correct entry the measure of this subsection proves less than \(P\) for every \(f>0\) in the strip, and `local.py` passes only because it tests the printed entry. This subsection and `local.mixed` therefore do not prove the strip. The proof of the strip is the repaired measure of the independent check (`verify/independent/rt4_high_smallf.py`, strip `C2`): the same measure at \(f=0\), with \(f\)-slopes \(-.03, .09, .09, -.09, -.09\) for \(h, p, w, W_1, T\), total mass at least \(1-.03f\), certified on 59,199 boxes (see `verify/independent/COLDCHECK.md` and the paper, Section 4.2). The original text is kept below unchanged.

For \(.661\le k\le .714,\ 0\le f\le .012\) use a,b from P and \(M^2=1+a^2=b^2+1/4\). Use
\[
 h=.139-.98(k-.661),\ p=1/2+f-h,\ W_1=1/2-f,\quad
 w=[k/2+h(r-k)+a/2]/R-.48 f,\quad T=(a+k)/2+.85 f .
\]
Total mass is at least one. local.mixed deletes the zero slots and checks all required norms. For the three intervals touching equality it checks the linearized square exactly. With \(\mu=-.48,\tau=.85\) the sum has form \((x,y)+f(X,Y)\), with entries
\[
\begin{array}{c|cc|cc}
 &x&y&X&Y\\\hline
 L\,1:3&1/2&b&Rz&-r-R\mu\\
 L\,1:5&1&-a&kW_1-Rw&-R\mu-W_1-\tau\\
 R\,2:3&1/2&-b&kW_1-1&W_1-r+\tau
\end{array}
\]
by addition (inclusive indices after deletion). Each satisfies \(2(xX+yY)+f(X^2+Y^2)<0\). Right 1 through 3 uses the last row plus \(h(1,k)\).

### Small f near the square

For \(.960\le k\le .970,\ 0\le f\le .012\), use \(h=U=0\) and \(a=k/3,\ p_0=4k/(3R)\), with
\[
 p=p_0-f,\quad w=p_0/2-.55f,\quad W_1=1-p,\quad T=2a+1.1f.
\]
Here \(z\ge0\) since \(3p_0/2\le1\). Again the mass is at least one. The code round3/sharp.py is rerun on this range. Its right intervals are unrestricted, so no assumption about right t is needed. After deletion of zeros left 2 through 3 has sum \((1-rfW_1,k-RW_1-fW_1)\), positive components at most \(1,a\) since \(k-R(1-p_0)=4k/3-r\le a\). Full left and right sums have equal norm. Five further critical sums are tested in order by less as above, with \(M^2=1+a^2\). They are right full, left 1–3, left 1–4, right 0–1, right 1–2, respectively. Their constant vectors are \((1,-a),(1,a),(1,-a),(1,a),(1-p_0,-a-rp_0)\), all of squared norm \(M^2\) since \(p_0=2(1-ar)/(1+r^2)\). The coefficients of f in sharp follow by addition. Other permitted intervals are checked directly.

### Remaining boxes

The certificate in cert.py interpolates seven integer weights \(h,p,w,z,u,v,T\) multilinearly over each box. A common scale is immaterial. The files A,B,C,E.json store vertex suggestions. They can be generated by a floating LP with successive tangent cuts (argument make). Only integer checks count. Here is the verification algorithm in detail.

Multiply every force by \(2k\). The allowed norm is \(2k\) times mass times the reciprocal of the proposed lower bound. For this reciprocal use an affine minorant of either \(1/P\) or \(1/V(k,m_0)\) for a fixed rational \(m_0\in[.10,.14]\), either of which suffices. Function line takes endpoint lower estimates by the mean value theorem from the center with a derivative enclosure over the entire interval. Linear interpolation is valid since on the left half one uses the upper derivative bound and on the right the lower one, forming a concave broken line. Radical mass factors use tangent minorants as in tangent. All minorants used are positive.

The resulting vectors and radii have degrees at most 3,2,2 in \(k,f,g\). To verify them, think of choosing a low or high endpoint independently for each occurrence of the interpolation parameter, with high probability equal to the relative box coordinate. The weight uses one choice for each variable. Each remaining f,g factor uses one further choice. In the remaining quadratic expressions in k use two choices K,J, with \(k^2\) replaced by KJ and k by \((K+J)/2\). In twice k times the reciprocal line use \(K\,\mathrm{line}(J)+J\,\mathrm{line}(K)\). These substitutions give the correct expression in expectation by independence. Outcomes with the same counts of high choices have equal probability, so it suffices to sum by counts and check each summed vector lies in the disk of the summed radius. This is tensor Bernstein interpolation. In arr and bp the endpoint grid has denominator \(10^9\), vectors and bounds are multiplied by \(10^{27}\), minorants use denominator \(10^{15}\), and the radius contribution is rounded down. All interval sums are checked by integer squares. Boxes with f strictly above g are discarded. The recursion starts with the ranges in run, excluding the two separately treated small-f strips of C, and otherwise skips only certified special cases. The final numbers of accepted boxes in A,B,C,E are 1818,43,33,6.

## Assembly and reproducibility

Run **sh verify.sh** from this directory with Python, SciPy and NumPy. The high part consists of high.py, local.py and cert.py EBCA. See verified.log. The imported arithmetic in round1/verify.py stores endpoints as integers in units \(10^{-15}\). Addition and negation are exact, products take extrema with floor and ceiling, division uses positive reciprocal bounds, and square roots use integer square root with an extra upper unit. The arctangent uses ten alternating terms and a next-term error. Jet from round3/check.py propagates derivatives by elementary calculus. Function cover bisects on failure. Assertions must be enabled. The few floating suggestions such as the point in line and h bracketing guesses are checked by enclosures or independent inequalities.

high.py checks C and its derivative against P on [.661,.663], P escape on [.661,.714], W escape on [.710,.970], Z escape on [.960,.970]. The comparisons use the derivative of the minimized V with m held fixed because its m derivative vanishes. Function best in bounds.py brackets the critical point by bisection with uncertain signs retained. In sw, the slope of \(V^2/2\) divided by V bounds the m derivative for a mean value enclosure. Functions compare and zcmp give \(P'>0>W'\) through .970 and \(W'>Z'\) from .710 onward. For the assembly one also needs \(Z>P\) below .710 and \(P>W\) above .714. The first follows from \(P'>0,\ Z'<0\) and the comparison at .710. The second follows from the same monotonicity of P and W. Thus the signs at the rational switch brackets and strict derivative inequalities select the stated branches. The lower bound uses C or the simple D estimate for both t late, and \(\min(P,W,Z)\) for all other orders. Each selected branch has the matching escape path on its winning range.

