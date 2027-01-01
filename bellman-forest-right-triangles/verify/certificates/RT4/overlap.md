# Reflections near twenty degrees

The formulas cover \([.35274,k_-]\) and \([k_+,.38026]\), with the two inner endpoints defined in the last paragraph. Use \(\sigma=1\) on the first interval and \(\sigma=-1\) on the second. Read **from the outside in**, increasing k for the first, decreasing it for the second. Use modes **3, 1, 0, 2** in succession. These numbers are local to over.py. The three switches for each sign are the unique zeros specified below, with the following brackets of width \(10^{-7}\).

|Change|+ bracket starts at|− bracket starts at|Event|
|---|---:|---:|---|
|3 to 1|.3527468|.3802561|The two bands meet and a radius \(1/s\) arc starts.|
|1 to 0|.3604718|.3754944|The separate final unit arc disappears.|
|0 to 2|.3613042|.3731029|A unit arc opens next to the radius \(1/s\) arc.|

## Prescription

Use the projection lemma of high.md, proved there for arbitrary paths, but divide coordinates by \(q=sc\) and multiply normals by q. Put \(e=\pi/2-t,\ M=(\pi/2+t)/2\). Let
\(n_v=(\sin v,\cos v),\,e_v=(\cos v,-\sin v)\).
A signed parameter u stands for \(v=M+\sigma u\), and in this section write \(N(u)=n_v,\ E(u)=e_v\). Write \(\Phi(x,y)=(sx+cy,cx-sy)\), so \(\Phi N(u)=N(-u)\).

The main unknowns are angles \(0<A<B<C\le D,\ e<g<\pi/2\), test weights p,J and lengths \(n,m,l,o\), with the exceptions and additional variables below. Define the nonnegative density \(\lambda\) in u by the following intervals, zero elsewhere. Zero length spans have no mass.

* Mode 3 uses \(A=B=C<D\), density one on \([C,D]\). Here \(m=l=0\).
* Modes 1,0,2 have density \(1/s\) on \([A,B]\). Mode 1 also has density one on \([C,D]\). Modes 0 and 2 take \(D=C\).
* Mode 2 adds density one on \([-A,-i]\), with \(0<i<A\).

Write \(S_0=\int\lambda,\ I=\int\lambda\sin(v-t),\ J_1=\int\lambda\cos(v-t)\) with respect to u. These integrals are just spans and differences of sines and cosines. The answer, for both hands, is
\[
 \boxed{2q(p+J+S_0).}
\]

To specify the roots use the equations below, or equivalently function run in over.py. The dual equations are
\[
 \cos g=cJ+cI,\quad \sin g=p+sJ+cJ_1,\qquad
 e_g+(sp+J)n_e+\Delta=E(u_*).
\]
For \(\sigma=1\), \(u_*=D,\Delta=0\). For \(\sigma=-1\), \(u_*=-B\) except in mode 3 where it is C, and \(\Delta=s(E(-C)-E(-D))\).
In modes 1 and 0 take
\[
 \tan((B-A)/2)=s\sin(2A)/(1-s\cos(2A)),\qquad C=2A+B.
\]
In mode 2 impose
\[
 s[E(i)-E(A)]+[E(A)-E(B)]/s=E(-i)-E(C).
\]

Use a symmetric path with right endpoint \((x,0)\), penultimate point F and top T defined by
\[
 x=\frac{1+n\cos(g+t)}{2c},\qquad F=(X,H)=(x,0)-n e_g,\quad
 T=(0,h),\quad h=(1-qX-s^2H)/c^2.
\]
Let \(L,R=T,F\) in that order when \(\sigma=1\), reversed when \(\sigma=-1\). Construct from L to R, so the traversal in these instructions is reversed in the latter case. A segment of length d at u has displacement \(\sigma d E(u)\). An arc of radius r centered at U has positions \(U+rN(u)\).

1. In mode 3 put \(K=L\). Otherwise go length m at \(-B\), continue on a tangent arc of radius \(1/s\) from \(-B\) to \(-A\), center U, then go length l at \(-A\). This reaches K except in mode 2. There, continue on a tangent unit arc centered at \(U_2\) from \(-A\) to \(-i\), then length \(l_2\) at \(-i\) to K.
2. From K go length o at C. In modes 3 and 1 continue on the tangent unit arc centered at V from C to D, then length \(r_0\) at D. Require the resulting point to equal R. Centers are determined by the starting positions. This completes the part between T and F. Finish the half by the segment from F to \((x,0)\), then use its reflected half as well. More precisely the full path goes from \((-x,0)\) via the mirrored F and T, then via F to \((x,0)\).

Put \(O=(c^2x,-qx)\). Impose
\[
\begin{array}{ll}
 K+s\Phi U+O=0 &\text{except in mode 3},\\
 U_2+s\Phi K+O=0 &\text{in mode 2},\\
 m=\tan A/s,\quad o=\tan A &\text{in mode 1},\\
 V+s\Phi L+O=0 &\text{in mode 3}.
\end{array}
\]
Select a root certified by verifyover.calc with the signs below. All angular quantities in the root system are algebraic via tangent parameters. The numerical solver only supplies a center and a matrix. The contraction argument below proves existence, and the matching bounds make the value independent of choices.

## Escape

The signs and orders in verifyover.test give a convex boundary on adding the bottom chord. The angles \(M\pm D\) are strictly between t and e. At rotation zero the choice F,T,bottom gives one. At \(\pi/2+t\) use a bottom point, the right endpoint and the mirror of F to get \(cx+cX+sH=1\).

The key rotation is \(\pi+v\). Use the left endpoint for Q and the two upper halves for N and P. In right half coordinates let \(H(u)\) be support at \(N(u)\). The evaluation becomes
\[
 G_0(u)=H(u)+sH(-u)+O\cdot N(u).
\]
Here the P support uses the reflected half. This check covers the N event at v and the P event at \(-(\pi/2+t-v)\). We prove \(G_0\ge1\) on \([-D,D]\) with equality throughout the density bands.

The center equations give equality on \([A,B]\) in modes 1,0,2 (using K and the arc U), on \([-A,-i]\) in 2, and on \([C,D]\) in 3. On \([B,C]\) use K,L. At B the value is one and the right derivative is \(sm\), since at \(-B\) the tangent segment of length m changes the supporting point to L. Thus on this interval the evaluation is \(\cos(u-B)+sm\sin(u-B)\). It suffices that \(sm\ge\tan((C-B)/2)\), checked directly in modes 0 and 2. In mode 1 there is equality since \(C-B=2A\). At C the derivative just before the segment change is then \(-\tan A\). The segment of length o changes it to zero. On the arc C to D the evaluation is one plus a sinusoid, so remains one. This proves also the center equation for V in mode 1.

For the central and opposite intervals let \(G_K\) be the sinusoid obtained using K twice.
In modes 1 and 0 it has value one and derivative \(-sl\) at A. Thus \(G_K(-A)=\cos(2A)+sl\sin(2A)\ge1\) by \(sl\ge\tan A\), sufficient throughout \([-A,A]\). In mode 2 it has value one and derivative \(l_2\) at \(-i\). To check \(l_2\ge\tan i\), on \([i,A]\) the evaluation is
\[
 G_K(u)+s\{l_2\sin(u-i)+1-\cos(u-i)\}.
\]
This follows by using the arc \(U_2\) instead of K at \(-u\). At A the expression equals one. Solving gives
\[
 (l_2-\tan i)[\sin(A+i)+s\sin(A-i)]
 =(1-s)(1-\cos A/\cos i)\ge0 .
\]
Consequently \(G_K(i)\ge1\), and interpolation works on \([-i,i]\). On \([i,A]\) interpolate after subtracting s, as the above expression is s plus a sinusoid.

For modes 1,0,2 consider \(G_0(-u)\) on \([A,B]\). It is \(1/s\) plus a sinusoid. Its initial derivative is l in mode 2, and otherwise \(l-\sin(2A)+sl\cos(2A)\ge0\) since \(sl\ge\tan A\). Its initial value is at least one. The expression is at least one throughout by the cosine addition formula, and has nonnegative derivative at B since its initial value is below \(1/s\) (checked below). The derivative increases by m at B. Interpolation, or the expression from B with initial derivative at least m, gives at least one through C since \(m\ge \tan((C-B)/2)\). In mode 3 the central interval uses L twice, with value one and derivative \(-o\) at C, so \(o\ge\tan C\) suffices. For either remaining arc \([C,D]\) the opposite evaluation \(G_0(-u)\) is s plus a sinusoid with endpoint at D checked using L,R. This completes the claim.

The remaining normals of the two halves within the band require Q and P at positive v, N and Q at negative v. For each of these four intervals test exhibits a fixed triple by checking both ends. It checks all six rotations for normals \(\pm g\), and the outstanding bottom rotation \(\pi+t\), by separate maxima. The normal rule in high.md completes the proof of escape.

## Lower bound

If either t is early use four isolated tests at \(0,\pi,t,\pi+t\) in scaled units. The finite check orders in round3/orders.py is rerun by switch.py. With masses \(p,w,A,B\) and left down split T, the left and right arrays are
\[
\begin{aligned}
 &p(q,c^2),\ (sB,0),\ w(q,-s^2),\ A(s,-c),\ (0,-T),\\
 &B(s,c),\ p(q,s^2),\ (sA,0),\ w(q,-c^2),\ (0,T-p-cB).
\end{aligned}
\]
The first angle is t. On a late side exclude it without down, on an early side require it with down. The three weight rows per k interval handle both early, right late, left late. All permitted norms times 2.18 are less than the total mass. This suffices since \(2(p+J+S_0)<2.18\) for the proposed answer.

When both t are late, place masses p,J at \(0,\pi/2+t\) and density \(\lambda\) at \(\pi+v\), and include their mirrors. Split down equally. On each list the ordered forces are
\[
 p(q,c^2),\quad [\lambda(u)+s\lambda(-u)]N(u)\,du,\quad
 (sp+J)n_e,\quad (cJ,0),\quad
 c\lambda(u)(\sin(v-t),-\cos(v-t))\,du,\quad (0,-p-sJ).
\]
Use increasing local angle for each distribution, taking positive measure even when u runs backwards. The first angle is t and the band is between t and e. The last distribution lies strictly after the horizontal. These rows follow by rotating the vectors. The suffix after e is \(e_g\) by the two scalar equations. Further deletions decrease both coordinate magnitudes.

The suffix through the main band equals the unit tangent E wherever the construction uses a segment or arc. To see this, at the last tangent use the vector equation with \(\Delta\) (for the minus sign this includes the reflected slack density s from the C–D interval). Wherever the combined density is one it propagates by \(dE/du=-\sigma N\). Across the gap from \(-i\) to C, taking \(i=A\) in modes 1 and 0, the equation required is precisely the vector equation of mode 2. In modes 1 and 0 it reduces to \(\sin((B-A)/2)=s\sin((C+A)/2)\) and equality of midpoints, by the chord formula. These follow from the prescription. There is no such gap in mode 3.

Here are the intermediate norm checks. A density s on an interval outside a unit tangent, added backwards or removed forwards, gives a norm at most one. For a span w the added or removed vector has length \(2s\sin(w/2)\) and helpful projection magnitude at least this length times \(\sin(w/2)\) along the tangent, by the midpoint angle and total span below \(\pi/2\). This handles the outer reflected band and the portion \([i,A]\) of the gap, reading from the appropriate end. The portion A to B has density \(1/s\), bounded at both ends by the preceding check and the constant vector on B to C. Its squared norm is convex by the speed and acceleration argument in high.md, now with \(1/s\) in place of \(1/c\), since \(s+2D<1\). Finally the whole sum is horizontal by symmetry. Its magnitude is at most the first tangent's horizontal component plus \(qp\) and any preceding slack mass \(s(D-C)\) for the positive sign. Without down omit t and use this horizontal bound without \(qp\), positive vertical bound \((1+s)S_0+s^2p+sJ\) and negative magnitude bound \(cS_0\). test verifies the required norms.

Assign t to T, the e row to F and later rows to the endpoint. In the middle band use the equality contacts just proved, with the portions in the gap acting at K and any outer slack at L. The cumulative unit tangents along all path pieces therefore give equality by the integrated projection identity. This proves the formula.


## Finite verification and switches

The arithmetic and subdivision conventions are those of high.md. In over.py the first eight variables are \(\tan A,\cos g,p,J,n,m,l,o\). In modes 1,3 append \(\tan D,r_0\), in mode 2 append \(\tan i,\tan B,\tan C,l_2\). Angles are acute. Uppercase angle pairs in the program include the shift M and sign, and lowercase partners use the opposite offset. The subscript 0 pairs omit M. The integral evaluations use endpoint differences. In particular the test for \(G_0(-A)<1/s\) in 0 and 1 uses \(1+2sl\tan A<1/s\). In 2 the value is one. Mode 3 has no such check. Since \(\sin D<.09\), \(2D<.2\).

For each accepted k interval, calc uses the residual F returned by run. Let y be the fixed center, B the fixed proposed inverse, \(k_0\) the midpoint rounded down, and r the vector of positive radii. At y the displacement for the map \(x\mapsto x-BF(k,x)\) belongs to
\[
 d=-BF(k_0,y)-B F_k([k],y)([k]-k_0).
\]
In the box of radii r the derivative lies in \(M=I-BF_x\). The code checks \(|d_i|\le r_i/2,\ \sum_j |M_{ij}|r_j<r_i/2\) using interval absolute upper bounds. Thus the map preserves the box and contracts in the weighted maximum norm. Its fixed point is a root since \(BF_x\) is invertible, hence B is. The image box gives the enclosure returned. In detail mode the implicit derivative satisfies \(x'=-BF_k+Mx'\). Twice the weighted norm of the first term supplies a bound, then ten substitutions sharpen it. Root selection only requires the certified boxes, with no assumption about the global number of solutions.

runover.py covers the six inner ranges away from the switches. switch.py covers both short mode 3 ranges and the six transition windows. On each window test omits just the signs decided by the transition (including lengths forced to zero). The respective signed quantities are

|Modes in inward order|Outgoing quantity|Incoming quantity|
|---|---|---|
|3,1|\(\tan A\)|\(\tan A\)|
|1,0|\(\tan D\cos C-\sin C\)|\(sm-\tan A\)|
|0,2|\(sl-\tan A\)|\(\tan A-\tan i\)|

Each outgoing quantity decreases in the inward direction and each incoming one increases, with opposite endpoint signs verified. The computed endpoint roots are checked inside the window contraction box. The larger boxes used for derivatives contain the concentric smaller ones used for the signs. At the transition the root maps into the other box as checked by trans, with these identifications.

* In 1 at \(A=0\), \(A=B=C=0,\ m=o=0\). The segment l becomes o in 3. The V center condition follows from the value and derivative at C proved above, also at zero span.
* In 1 at \(C=D\), combine \(o+r_0\) into the segment o of 0. Since \(sm=\tan A\) the other critical quantity vanishes.
* In 0 at \(sl=\tan A\), set \(i=A,\ l_2=\tan A\) and reduce l by \(l_2\). The additional center condition in 2 follows since \(G_K(-A)=1\) and \(G_K'(-A)=\tan A\), giving the correct normal and tangential components for \(U_2=K-N(-A)-\sigma l_2 E(-A)\). The new dual equation reduces to the old chord identity.

These inclusions and contraction uniqueness prove common switches. For the last extension use meeting.py. The same mode 2 checks hold up to the zero of \(\tan i\) in [.363156988,.363156989] for the positive sign and [.371504084,.371504085] for the negative sign. Each derivative is strictly negative in the inward direction on its bracket, with opposite endpoint signs verified inside the same contraction box. Only the sign of \(\tan i\) is deferred there, and the proof allows \(i=0\) by the same identities. This is where the unit-density band reaches its own reflected copy. Use the series of central.md between these zeros. That formula is proved on the larger interval [.36315,.37151] and so necessarily agrees at both joins.

