# Thin right triangles

I obtain exact results for **direct** motions on \(0<k\le .23321\) and **with reflections** on \(0<k\le .278\). All decimal endpoints here are rational. I use radians. Below I give a scalar algebraic root prescription for each answer. Both answers have the same leading term as \(t\to0\).

## Normalization and projection principle

Take the forest with vertices \((0,0),(c,0),(0,s)\), where \(c=\cos t,s=\sin t,k=s/c,q=sc\). Reflect the constructions if the forest is mirrored. Use **units of q** for coordinates and lengths. For a compact path let \(H\) be its support function. Rotate all three vectors
\[
 P=(q,s^2),\qquad Q=(-q,c^2),\qquad N=(0,-1)
\]
clockwise through \(u\). The sum \(G(u)\) of the three supports must be at least 1 at every angle. Indeed at \(u=t\) the strict inequalities with these normals and bounds \(0,0,1\) describe the negative of the open scaled triangle. The sum of the normals is zero, and the first two are independent. A translation achieving positive slacks exists iff the sum of the slacks is positive, since one can make the first two equal to one third of that sum. This proves the criterion for direct motions. Include its vertical mirror as well when reflections are allowed.

Here is a proof of the projection principle used below. Sample finitely many noncollinear points of a curve. A shortest open tour of the hull vertices, each once, is no longer than the curve by shortcutting. Its edges cannot cross, by reversing the subpath between crossing edges to shorten strictly. The next vertex must be adjacent in the convex hull of the current and still unvisited vertices. Otherwise the diagonal leaves vertices on both sides and a later edge must cross it. Thus each prefix is a contiguous cyclic block, the last vertex being at one end. The same holds backwards.

Grow this block until its union of closed exterior normal arcs first has length at least \(\pi\). Call the last vertex added \(V\). Each vertex arc has length less than \(\pi\), so there are vertices before and after \(V\). The unchanged end of the previous union is the normal of an edge between the two groups, with antipodal normal in the arc of \(V\). Rotate this edge to the bottom, and reverse the tour if necessary so the earlier group supports the left side. Read two lists from the tour ends toward \(V\), each ending with \(V\). Use coordinates outward horizontally and up vertically on each list. Local normal angle goes from 0 at up to \(\pi\) at down. Assign up to \(V\), down to the respective bottom vertex and every intermediate angle to a supporting vertex on its side, using the first in list order in ties. A prefix before \(V\) has an interval of assigned directions by the block property, possibly empty. At the first visit to the bottom vertex the interval is a terminal interval. Call its angles early, all others late. A prefix without down contains only early angles. A prefix with down contains every early angle.

Put nonnegative masses (including continuous distributions) on tests. Assign each resulting weighted vector to its supporting vertex. The total downward force in the exact down direction may be divided arbitrarily between the bottom vertices since their heights agree. If all possible prefix sums have norm at most \(M\), total test mass \(W\) gives the length bound \(W/M\) in scaled units for escape. In fact, translating \(V\) to zero, on each list
\[
 \sum_i f_i\cdot x_i=\sum_{i<n}(f_1+\cdots+f_i)\cdot(x_i-x_{i+1}),\quad x_n=0,
\]
where \(f_i\) is the assigned force. This bounds total weighted support by \(M\) times length. Apply this to finite \(\epsilon\)-nets, with the case and masses allowed to depend on the net. Support sums fall by at most \((1+s+c)\epsilon\), so uniform bounds pass to the limit. Collinear sets shorter than the hypotenuse fit on an interior parallel slice. All claimed answers are at most the hypotenuse.

## Formula

Write \(n_v=(\sin v,\cos v), e_v=(\cos v,-\sin v)\), \(c_v=\cos v,s_v=\sin v\). Mode S uses reflections, D0 and D1 are direct. Use D0 up to a switch \(k_f\) and D1 above it, where
\[
 .055809702277181< k_f < .055809702396391.
\]
Choose the single root parameter \(x\) as specified below. Set
\[
 y=x\text{ in S},\qquad y=x-k/(1+c)\text{ in D},\qquad
 h=(1-qx)/c^2,\quad D=cy+sh.
\]
The path goes from \(O=(-y,0)\) through \(T=(0,h)\) to \(E=(x,0)\). Describe both halves going from T outward, in their respective outward coordinates. The following are circle centers and radii.
\[
\begin{array}{c|cc}
 &\text{center}&\text{radius}\\\hline
 M&(-cD,sD)&1\\
 N'&(-y,-k(x+y))&1/c\\
 U&(-x-kh,kx)&1/c\\
 L&(s^2 y-c^2 x,-q(x+y))&1
\end{array}
\]
On the right take the outer envelope of M and \(N'\) in D, of M and L in S. On the left take U and L in D0, just L in D1, and the mirror of the right in S. More precisely use
\[
\begin{array}{c|cc}
 &\text{right}&\text{left}\\\hline
 D0&M[d,a],N'[a,b]& U[H,A],L[A,B]\\
 D1&M[d,a],N'[a,b]&L[A,B],\ H=A\\
 S&M[d,a],L[a,b]&\text{same},\quad(H,A,B)=(d,a,b).
\end{array}
\]
Each arc consists of center plus radius times \(n_v\). Join the pieces by straight tangents, including at T and the endpoints. Determine the first and last angles by equating the support of the corresponding circle to the projection of T and of the bottom endpoint respectively. Choose negative derivative of (point projection minus circle support) at the first angle and positive at the last. At a switch of circles equate supports with positive derivative of second minus first. These rules give positive straight lengths, since \(n'_v=e_v\). All angles are acute. For explicit evaluation of \(X\sin v+Y\cos v=r\), use
\[
 (c_v,s_v)=(rY+zX,rX-zY)/(X^2+Y^2),\quad
 z=\pm\sqrt{X^2+Y^2-r^2}
\]
with the specified derivative sign. At switches divide differences by \(k\) before solving. For S the switch has \(\tan a=(3x+kh)/(kx+h)\).

Here are the scalar equations and the answers. In S put
\[
 p=[s_a-c(s_{a-t}-s_{d-t})]/c^2.
\]
Solve
\[
 qp+c(c_{d-t}-c_{a-t})+c_{a+2t}-c_{b+2t}=c_b.
\]
Then
\[
 \boxed{E_{\rm both}=2q(p+b-d).}
\]
In D define
\[
\begin{aligned}
 qp&=c_b-c(c_{A+t}-c_{B+t})-(c_{H-t}-c_{A-t})/c-k(s_b-s_a),\\
 sj&=c_B-s(s_{B+t}-s_{A+t})-c(c_{d-t}-c_{a-t})-(c_{a+t}-c_{b+t})/c,\\
 Z&=s_B-s(c_{A+t}-c_{B+t})-c(s_{a-t}-s_{d-t})-(s_{b+t}-s_{a+t})/c.
\end{aligned}
\]
Solve
\[
 c^2p+cj=s_b+Z-c(s_{B+t}-s_{A+t})-k(c_a-c_b)-(s_{A-t}-s_{H-t})/c .
\]
Then
\[
 \boxed{E_{\rm direct}=q[p+j+B-A+(A-H)/c+a-d+(b-a)/c].}
\]
Take any root in the certified brackets of check.py and bridge.py on the stated ranges. Equivalently use any root passing the checks of the proof including the angle order. The upper and lower bounds imply independence of choice. The switch is where \(H=A\) in D0, with the precise root selection below.

## Upper bound

For the four types of circles these evaluations in P,Q,N order give the support requirement on a point of the indicated half. Use left/right coordinates as for the centers, and write \(C[v]\) for a point on that half.
\[
\begin{array}{c|c|c}
 u&\text{points}&\text{required projection onto } n_v\\\hline
 \pi+v&T,O,C_R[v]&1+M\cdot n_v\\
 t+v&E,C_R[v],O&1/c+N'\cdot n_v\\
 t-v&T,C_L[v],E&1/c+U\cdot n_v\\
 \pi-v&O,E,C_L[v]&1+L\cdot n_v
\end{array}
\]
This follows by the rotation formula. For example the first two terms at \(\pi+v\) sum to \(D\sin(v-t)\). The indicated projections suffice for the entire right interval \([d,b]\) and left interval \([H,B]\). Indeed, in D the second support minus first divided by k is increasing through the switch, with variable part
\[
 (c^2h-qy)\sin v-(x+y+cD)\cos v
 \quad\text{or}\quad
 [q(x+y)+h]\sin v-[c^2(x+y)+x]\cos v
\]
respectively. In D1 the left difference is already nonnegative at A. In S the corresponding variable part for L minus M divided by q is \((kx+h)\sin v-(3x+kh)\cos v\). Also L dominates \(N'\) and M dominates U on this whole interval, since after dividing center differences by \(s^2\) their projections are
\[
 2x(\sin v+k\cos v),\qquad (x+kh)\sin v+(h-kx)\cos v,
\]
both above \(1/[c(1+c)]\), the divided radius excess. These inequalities are checked at once using \(s_d,c_b\) as lower bounds.

For clarity here are all intervening tests. A fixed triple gives a sinusoid, so values at least 1 at both ends suffice on a gap shorter than \(\pi\), by sine interpolation. The first and last tangent points can be replaced by T or the corresponding endpoint at the boundary angle.
* From 0 to \(t+d\) use E,T,O. At 0 this gives \(qx+c^2h=1\).
* From \(t+b\) to \(\pi-B\) use Q at E and N at O. Switch P from E to O at \(t+\pi/2\), giving \(c(x+y)>1\).
* From \(\pi-H\) to \(\pi+t\) use O,E,T. At the latter angle the value is \(sy+ch\), equal to 1 in D and \(1/c\) in S. From there to \(\pi+d\) use Q at O and N at T. Switch P from O to T at \(\pi+t+\arctan(y/h)\). With P at T the expression at \(\pi+t+w\) is \(c(y\sin w+h\cos w)\). Its maximum is the switch value, and the negative derivative in the first tangency puts the switch before d in the v coordinate.
* From \(\pi+b\) to \(2\pi+t-B\) use T,O,E.
* From \(2\pi+t-H\) to \(2\pi\) use Q at T and N at E. Switch P from T to E at \(2\pi+t-\arctan(3/5)\). Both triples there exceed one by the two tests with \(\sqrt{34}\) in verify.

All gaps are shorter than \(\pi\) by the certified angle order \(d,H>t,\ b,B<\pi/2-t,\ d+H>\pi/2+t\). In S mirror symmetry covers the reflected tests.

## Sharp projection proof

Suppose t is late on both lists. Use the following test masses in D.
* Put p at 0 and j at \(\pi+t\). Split the total exact down magnitude \(p+cj\) into Z on the left and the remainder on the right.
* For each actual arc use its row of the preceding table with density equal to its radius in v. In particular omit U in D1.

In S use p at 0 and density 1 for M and L in their table rows, then include the mirror of each of these tests with the same mass. Split exact down equally. Thus each list gets magnitude p, and the two arrays are identical.

Here is a detailed check. In D the following rows give the forces apart from the down split. Each pair in an arc row is a density. Entries with zero span can be ignored.
\[
\begin{array}{c|c|c}
 &\text{left}&\text{right}\\\hline
 0&p(q,c^2)&p(q,s^2)\\
 \pi+t&j(s,0)&j(s,c)\\
 M&s(c_{v-t},s_{v-t})+c(s_{v-t},-c_{v-t})&n_v\\
 N'&(s_{v+t},-c_{v+t})/c& n_v+k(c_v,-s_v)\\
 U& n_v& k(c_v,s_v)+(s_{v-t},-c_{v-t})/c\\
 L& n_v+s(c_{v+t},-s_{v+t})&c(s_{v+t},-c_{v+t})
\end{array}
\]
The first angle on each side is t. After it, before the main \(n_v\) rows, come the positive upward P contributions from M on the left and U on the right. Their local angles are \(\pi/2+t-v,\pi/2-v\) respectively, below H and d by the angle tests. After the main rows come the horizontal \(j(s,0)\) on the left and the \(p(q,s^2)\) on the right, then only downward pointing vectors. In S use the 0 row and its mirror, M and L and their mirrors. On either side this gives in order
\[
 p(q,c^2),\quad s(c_{v-t},s_{v-t})\ [d,a],\quad
 n_v\ [d,b],\quad p(q,s^2),
\]
then the downward densities
\[
 c(s_{v-t},-c_{v-t})\ [d,a],\qquad
 c(s_{v+t},-c_{v+t}),\ s(c_{v+t},-s_{v+t})\ [a,b].
\]
The order among downward densities is immaterial.

Integrating the rows **after** the main rows including down gives \(e_B\) on the left and \(e_b\) on the right, exactly by the root equations. For example in S the last two densities sum to \((\sin(v+2t),-\cos v)\). Thus a suffix beginning within the main rows gives \(e_v\) by integration. Starting later on the left in D can only decrease both coordinates in absolute value. Starting later on the right or on either side in S, first delete \(p(q,s^2)\), obtaining squared norm \(1+sp(sp-2c_{b+t})\le1\), then use the same monotonicity. Both down splits are positive.

Including part or all of a preceding upward density in a suffix also preserves the bound. At the start angle \(v_0\) of the main rows the suffix is \(e_{v_0}\). The dot product with a unit normal of local angle w in this preceding density is \(-\sin(v_0-w)\). The code bounds total preceding band magnitude by \(2\sin(d+H-\pi/2-t)\), which suffices by squaring. In D1 one may instead integrate the left band over length u from its largest local angle. The added vector has length \(2s\sin(u/2)\) at local angle \(\pi/2+t-d-u/2\), so it suffices that \(s\sin(u/2)\le\sin(H-\pi/2-t+d+u/2)\), immediate since the latter angle is between \(u/2\) and \(\pi/2\). Finally including t gives equal norms on the two sides by the zero vector sum of each triple. In S the vertical coordinate vanishes by symmetry. In D the left sum is
\[
 (c_H+qp+s(s_{a-t}-s_{d-t}),\ c^2p-s_H+s(c_{d-t}-c_{a-t})).
\]
The norm is checked strictly below one in both modes.

Without down one cannot include the first angle. The horizontal coordinate is at most the sum of all remaining horizontal components. The vertical coordinate lies between minus the sum of all negative magnitudes and the sum of positive components. In verify, hor, neg, up implement these bounds by integration, with extra nonnegative terms permitted. The sums of squares are less than one.

For equality, evaluate the weighted projections directly on the constructed path using the table triples and their mirrors where indicated. The exact down vectors are split between O and E. The first forces at t and the preceding upward densities act at T. On each half the cumulative sum from the bottom is the outward unit tangent along every segment and every arc, as just computed. Hence the weighted evaluations sum to path length, by integrating the projection identity (write each position relative to T as the integral of the tangent and interchange the two finite integrals). All the evaluations are one. This proves equality to total mass.

## Remaining orders

For any t early use only direct tests. In orders.py take masses \(p,w,A,B\) at \(0,\pi,t,\pi+t\), and split exact down as \(T,p+cB-T\). The resulting two arrays there follow by rotation, at angles \(t,\pi/2,\pi/2+t,\pi-t,\pi\) on the left and \(t,\pi/2-t,\pi/2,\pi-t,\pi\) on the right. Cases are early-early, early-late and late-early. Enumerate every consecutive interval, requiring the first entry with down on early sides, excluding the first without down on late sides. The integer weights in orders.log give \(W/M>2.3\), above all claimed scaled lengths. Only the exact checks on the integer weights matter.

## Interval details, crossing, and limit

All the verification scripts here use the integer intervals I at scale \(10^{15}\) in round1/verify.py. Addition uses endpoints, negation reverses them, multiplication uses all four products with outward rounding, reciprocals have positive denominators and are rounded out, and square roots use integer square root with one unit added at the upper end. atan_small requires an argument strictly between -1 and 1, uses the first ten alternating terms and bounds the error by the absolute next term. All spans used in gap are acute differences of acute angles. Floating root searches supply guesses only. Run python3 -B check.py, bridge.py, orders.py and values.py separately with assertions enabled. Counts in the logs are accepted closed subintervals, each checked throughout. Recursive bisection covers both endpoints.

In xyz the angle functions are computed before the scalar residual. The sign-changing brackets returned by bracket give existence by continuity, since the interval evaluation with x ranging through that bracket verifies the domain. In D let \(R_1,R_2,W\) denote the right sides for \(qp,sj,c^2p+cj\). The residual is \(R_1+R_2-kW\), and \((R_1-R_2)/s=cp-j\) gives the other linear equation for the weights. For D0 the latter quotient would lose precision near zero. Jet holds the value, divided difference from zero with x fixed, and value at zero. For example \([fg]=[f]g+f(0)[g]\) and \([\sqrt f]=[f]/(\sqrt f+\sqrt{f(0)})\). At zero \(d=H,a=A,b=B\) and \(R_1=R_2\) for every x in the domain. Thus this computation encloses the continuous extension. The same class with both values at a common point implements ordinary derivatives.

On \([.055,.056]\) bridge.py checks both systems except for the branch-selecting inequalities. Both x derivatives of the residual are positive throughout \([.531,.532]\), containing the sign brackets. Hence each root is unique there and differentiable. Implicit differentiation verifies that \(c_H-c_A\) for D0 decreases and the divided L minus U support difference at A in D1 increases, with endpoint signs opposite. When the D0 angles coincide, T is tangent to L there too (the support difference has positive derivative, so the derivative of T minus L is negative). The D1 system thus has that same root. The two changes coincide. Bisection gives the stated switch enclosure. In this overlap the checks with a reversed span are used only on the side where the angles are ordered. Elsewhere uniqueness of the auxiliary parameters is unnecessary.

For the limit, the root at zero in the small brackets satisfies
\[
 x\sin d+\cos d=1,\quad 2x\sin b=1,\quad 2\cos b=\cos d.
\]
These follow by substitution in either system. At zero the common normalized mass in the limit is
\[
 C=2(\sin d+b-d).
\]
Indeed in S we have \(p=\sin d\) and in D0 \(p+j=2\sin d\) by the vertical equation. For a direct continuity argument at zero, \(x=\tan(d/2)\) and \(\sin b=1/(2x)\), so \(2\cos b-\cos d\) increases strictly with x, with positive derivative there. The D0 residual is twice this quantity and the S residual is its negative. Thus both admit continuous roots for all sufficiently small k. The strict checks hold there by continuity from zero (the root equations and strict tests at zero are also evaluated by values.py). Both conventions therefore give \(E=Ct+O(t^2)\), since \(q=t+O(t^3)\) and the formulas extend differentiably (the divided difference of an analytic function extends analytically). The values.py check uses 15 terms for the angle difference at zero and bounds the next term by \(10^{-13}\). It gives \(2.278291641435<C<2.278291641445\). This derives the limit without invoking a strip theorem.

For the last endpoint refinements also run **python3 -B extend.py**. This applies the same interval tests to the additional closed intervals reported in the log, with endpoints in millionths.

## First effect of allowing reflections

More precisely, writing \(x,d,a,b\) now for the limiting parameters, I get
\[
 E_i=Ct+B_2 t^2+D_i t^3+O(t^4),\qquad
 B_2=2(\cos d-3+\sqrt{1+9x^2}).
\]
For \(i=\mathrm{direct},\mathrm{both}\) respectively,
\[
 .57122766<D_{\rm direct}<.57122770,\qquad
 1.04469465<D_{\rm both}<1.04469466.
\]
In particular \(.47346696<D_{\rm both}-D_{\rm direct}<.47346699\).

Here is the quadratic coefficient directly from the path. In scaled length the first variation of a straight piece is the dot product of the unit tangent with the difference of its endpoint velocities. All joins are tangent. On a circle piece, differentiating radius times span gives the tangent endpoint terms plus the integral of the velocity dotted with \(n_v\) in angle (integrate by parts using \(e'_v=-n_v\)). The endpoint terms therefore telescope. This computation is valid for the common tangent that vanishes at zero by taking the right limit, since the piece lengths and angles extend analytically. The radii have derivative zero at zero. With primes for k derivatives at zero, let u be the horizontal endpoint coordinate of the half under consideration and w that of the other half, both outward. The two center velocities from the table are \((-w'-1,x),(-w',-2x)\) on both halves in either mode. Also \(h'=-x\). Thus the variation of each half is
\[
 -x\sin d+u'\cos b-w'(\cos d-\cos b)
 -(\cos d-\cos a)+x(\sin a-\sin d)-2x(\sin b-\sin a).
\]
The terms in \(u',w'\) cancel in the sum since \(\cos d=2\cos b\). Using the limiting equations and \(\tan a=3x\) gives \(B_2\).

For exact evaluation of the cubic coefficient let \(W_i(k)\) be the scaled answer in the corresponding formula. Then \(D_i=W_i''(0)/2-2C/3\) since \(k=\tan t\) and \(q=t-2t^3/3+O(t^5)\). Run **python3 -B series.py**. It uses the same brackets and residual f at zero. Two nested differentiations store \(((u,u'),(u',u''))\), so the mixed entry gives the second derivative by the product and chain rules. First compute \(x'=-f_k/f_x\). For \(x''\) use minus the second derivative of \(f(k,x+kx')\) at zero divided by \(f_x\). Evaluate the formulas with both derivatives inserted. The divided difference in D0 still uses a separate outer Jet, whose base k is zero with x unchanged. For an angle v the second derivative is \(c_v s_v''-s_v c_v''\). In D0 the angular sum is \(b-d+B-H+(1/c-1)(A-H+b-a)\), so the last product contributes just \(b-d\) to its second derivative at zero. The log lists bounds in units of \(10^{-15}\), first the common quadratic and then the cubic coefficient for each mode, finally the difference. Analyticity follows from the nonzero residual derivative, strict radical domains, and the removable divided difference discussed above.
