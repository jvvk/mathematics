# Direct motions from .23321 through .34695

This closes the first direct gap. The units and projection lemma are as in overlap.md and high.md. Only rotations and translations are used here. All numerical inequalities in the proof are certified by dcheck.py, drun.py and dswitch.py. The program direct.py gives the equations in evaluation order.

Use modes \(-1,0,1,2,3,4,5\) in order as k increases. Each switch is the unique crossing specified at the end, in a bracket of width \(10^{-7}\).

|Enter mode|Bracket starts at|Change|
|---|---:|---|
|0|.2332126|A new left arc arises, opposite a right corner.|
|1|.2477968|The final right arc of radius \(1/c\) vanishes.|
|2|.2985671|A left terminal segment opens at the P-down test.|
|3|.3245519|A right terminal segment opens.|
|4|.3422306|The unit right arc vanishes.|
|5|.3433567|The unit left arc vanishes.|

## Construction and answer

Let \(n_v=(\sin v,\cos v),\ e_v=(\cos v,-\sin v),\ e=\pi/2-t,\ W=\pi/2+t\).
Use angles represented by cosine-sine pairs in the code. Lengths are in units of \(q=sc\).

The endpoint abscissae are \(-y,x\), both at height zero. The top is \(T=(0,h)\). Describe both halves outward from T in local coordinates positive toward their respective sides. The last segments of lengths \(d,d_0\) start at \(V=(y,0)-d e_F\) on the left and \(Y=(x,0)-d_0 e_G\) on the right. Use
\[
 B=e-\arcsin z,\quad w=\sqrt{1-z^2}.
\]
Before mode 2 put \(F=B,\ d=J=0,\ x+y=1/(cw)\).
From mode 2 put \(F=2e-B,\ J=2z,\ x+y=(1-dz)/c,\ d=z/[w(1+w)]\), except that d becomes free in 5.
Before mode 3 put \(d_0=v_0=0\). From mode 3 use
\(R=e-\arcsin v_0,\ G=2e-R\).
In all modes take
\[
 x-y=k/(1+c)-d_0v_0/c,\qquad h=(1-sy)/c.
\]
Define centers
\[
 L=(s^2y-c^2x,-q(x+y)),\quad M=(-cD_0,sD_0),\ D_0=cy+sh,\qquad Q=(-y,-k(x+y)).
\]

For angles a,b,C,D put
\[
 \delta=2\arctan u,\quad
 \tan((b-a)/2)=s\sin\delta/(1-s\cos\delta),\qquad
 D=a-\delta,\quad C=b+\delta.
\]
Put \(H=W-b,\ A=W-a\), except in mode \(-1\) where \(u=0\) and \(H=A\) is an independent angle. Take \(m=u\) up to mode 3, then make m independent.
Define
\[
 K=M+n_b+m e_b,\qquad U=T+(m/s)e_H-n_H/s .
\]
Use the equations
\[
 (K-T)\cdot n_D=0,\qquad (U-L)\cdot n_A+1/s-1=0.
\]
In mode 5 replace the second by \((V-U)\cdot n_A=1/s,\ A=B\).

* Left half. Take the tangent of length \(m/s\), the arc \(U+n_v/s\) on \([H,A]\), then the common tangent to \(L+n_v\) on \([A,B]\), then tangent to V. In 5 omit L and go straight by tangent from the U arc to V. Finish by the segment to the endpoint. In \(-1\) start directly by the tangent from T to the L arc.
* Right half. Take TK, then a tangent at C to \(M+n_v\) on \([C,R]\). In \(-1,0\) follow by common tangent to \(Q+n_v/c\) on \([R,G]\) then tangent to Y. In 1,2,3 go from the M arc by tangent to Y. In 4,5 replace the M arc and its tangents by KY in direction \(e_C\), with \(C=R\). Finish with the last segment when present.

The remaining right tangency equations are as follows. Whenever an angle is determined by a single projection equation below, use the solution with positive derivative of the left side with respect to the angle.
\[
\begin{array}{c|l}
 -1,0 &(Q-M)\cdot n_R=1-1/c,\quad ((x,0)-Q)\cdot n_G=1/c\\
 1,2,3 &(Y-M)\cdot n_R=1 \quad(G=R\text{ in }1,2)\\
 4,5 &(Y-K)\cdot n_C=0,\quad R=C .
\end{array}
\]
The code divides the first equation by k. In 3 use the indicated equation as a residual, checking the derivative sign. All tangencies follow by these equations. In particular \(K=M+n_C-u e_C\) when \(m=u\), by the half-angle identity. At V the L equation follows from
\[
 (V-L)\cdot n_B=c(x+y)w+d\sin(F-B)=1.
\]
The tangential projection onto \(e_B\) is \(c(x+y)z-d\cos(F-B)\), positive for \(z>0\) since before mode 2 it is \(z/w\), and from mode 2 through 4 it simplifies to d. The remaining tangent signs are checked by dot products or by the choice of root. All path angles are acute in increasing order on each half (equalities at zero spans). In particular \(t<D\le a\le b\le C\le R<e,\ t<H\le A\le B\le e\), with G either below e or the reflection of R across e. For modes \(-1,0\), \(R\le G<e\). Thus the bottom chord closes a convex boundary.

For the remaining equations and the answer use the measures
\[
 d\mu(v)=\left(s^{-1}{\bf1}_{[a,b]}+{\bf1}_{[C,R]}\right)dv,\qquad
 d\nu(v)=c^{-1}{\bf1}_{[R,G]}dv\quad\text{only in }-1,0
\]
and zero \(\nu\) otherwise. Define
\[
 (l_1,l_2)=\int_A^B n_{v+t}\,dv,\quad
 (m_1,m_2)=\int n_{v-t}\,d\mu,\quad
 (t_1,t_2)=c\int n_{v+t}\,d\nu,\quad
 (n_1,n_2)=c\int n_v\,d\nu .
\]
Before mode 3 determine p by \(qp=\cos G-cJ-cl_1-kn_2\). From mode 3 set \(p=2v_0/s\) and impose \(\cos G=cJ+cl_1\).
Use
\[
 sj=\cos F-sl_2-cm_1-t_1/c,\quad
 Z=\sin F-sl_1-cm_2-t_2/c,
\]
\[
 p+sJ+cj-Z=\sin G+{\bf1}_{i<3}s^2p-cl_2-kn_1,
\]
where i denotes the mode. Then the answer is
\[
 \boxed{q[p+j+J+\mu(\mathbb R)+\nu(\mathbb R)+B-A].}
\]
The root selection in enc uses variables \(z,u,\cos a\) (replace u by \(\cos H\) in \(-1\)), appending \(v_0,d_0\) from 3, m from 4 and d in 5. Use any certified solution, as equality of bounds proves independence of choice.

## Upper bound

Use signed clockwise angles v for normals and the test and event conventions in high.md, with vectors scaled by q. At 0 take Y,T,bottom, and at \(\pi+t\) take the left endpoint, bottom,T. These give one by the definitions of x,y,h. At \(\pi/2+t\) take bottom, the right endpoint and V. The value \(c(x+y)+d\sin(F-e)\) is at least one and is one from mode 2.

The following event checks result by substitution. In each, when the indicated point is on the proper arc its projection equals the required support.

* At \(\pi+v\), use the left endpoint for the second support and T for the first. The right half must supply \(1+M\cdot n_v\). At \(t+v\) use right endpoint, right half, left endpoint. The right half must supply \(1/c+Q\cdot n_v\). Thus in \(-1,0\) both tests hold on \([C,G]\), since \((Q-M)\cdot n_v\) is increasing through the switch by its component signs. In 1 the first circle still dominates up to R by the check at R. In 2–5 the second test is checked by a fixed triple over \([C,R]\). The first is automatic on the M arc. In 4,5 the only such angle C uses K, giving \(1+\cos\delta-1+m\sin\delta\ge1\) after adding the other terms, since \(m\ge u\).
* At \(\pi-v\) use left endpoint, right endpoint, left half. The last required projection is \(1+L\cdot n_v\). This is attained on the L arc. On \([H,A]\) the U arc suffices because its support minus the L requirement is nonnegative at A, and for \(v=A-r\) it equals
\[
 (1/s-1)(1-\cos r)+\big((U-L)\cdot n_A+1/s-1\big)\cos r
   +(L-U)\cdot e_A\sin r.
\]
In mode 5 the middle coefficient equals \((V-L)\cdot n_B-1\), nonnegative by \(dw(1+w)\ge z\).
* At \(\pi+v,\ a\le v\le b\), take the left U arc at \(W-v\), the left endpoint and K. This gives one since
\(K+s\Phi U+(c^2y,-qy)=0\), with \(\Phi\) as in overlap.md. This covers the P events of that left arc. For the P events at normals from \(-A\) to \(-B\) in modes 0–4, keep K and the left endpoint and use the L arc's initial point. At angle parameter \(A+r\) the value is
\(\cos r+s(L-U)\cdot e_A\sin r\), sufficient by the half-angle check leftP. At the isolated N event of the D segment in the mode 0 switch window near \(-1\), the same expression applies with \(r=\delta\) and \(s(L-U)\cdot e_A>u\).
* In \(-1\) the N event D is on the M arc. The left P events now use T on both halves and the left endpoint at the initial event \(\pi+W-H\). With \(r=D+H-W\ge0\) the value is \(\cos r+((K-T)\cdot e_D)\sin r\), at least one by start. Use the initial L point instead of the left T, preserving the projection there. The same triple at the final event is checked in leftP.

The rest are the vertex and fixed triple checks in dcheck.test. They include Q on the whole negative band from \(-H\) through \(-B\), P over the positive band C through R (through G for \(-1,0\)), and all remaining rotations at D and at the terminal segment normals \(-F,G\) when present. For the left terminal segment opening at \(z=0\), its N test uses the right endpoint twice and the left endpoint, giving \((1-dz)(w+kz)\ge1\) since \(k\ge z/(1+w)+d(w+kz)\). Sine interpolation proves the rest. Zero spans can retain their coincident endpoint tests.

## Lower bound

For any t early use the four direct tests of overlap.md. drun.py checks the 2.18 scaled bound for all such orders, strictly above the proposed scaled answer.

For both t late put masses \(p,j,J\) at \(0,\pi+t,\pi/2+t\) respectively. Add \(\mu,\nu\) at \(\pi+v,t+v\) respectively, and unit density over \(A\le v\le B\) at \(\pi-v\). Split exact down as \(Z,p+sJ+cj-Z\). Apart from down, the contributions in local coordinates are
\[
\begin{array}{c|l|l}
 &\text{left}&\text{right}\\\hline
 p&p(q,c^2)&p(q,s^2)\\
 j&(sj,0)&j(s,c)\\
 J&J n_e&(cJ,0)\\
 \mu&s n_{W-v}+c(\sin(v-t),-\cos(v-t))& n_v\\
 \nu&(\sin(v+t),-\cos(v+t))& c n_v+s e_v\\
 [A,B]& n_v+s e_{v+t}&c(\sin(v+t),-\cos(v+t)).
\end{array}
\]
The rows involving measures give densities relative to those measures. This table follows by rotation. On the left after t come the reflected contributions of \([C,R]\) strictly before H (allow equality at a boundary), then unit density on \([H,A]\) from \([a,b]\), then unit density on \([A,B]\), followed by e, horizontal and downward forces. On the right after t come the \(\mu\) bands then the unit density of \(\nu\) when present, e, horizontal and downward forces. All downward contributions have nonnegative horizontal components.

On the left the suffix after e is \(e_F\) by j,Z. Including e gives \(e_B\) by the half-angle identity for J. On the right after e it is \(e_G\) in modes 3–5, becoming \(e_R\) on including e by \(sp=2v_0\). In earlier modes the suffix including e is \(e_G\), and deleting e gives squared norm \(1+sp(sp-2\cos(G+t))\le1\). These facts follow by summation using the p and down equations. Subsequent deletions after e reduce both coordinate magnitudes.

Along unit density bands the suffix is \(e_v\). Across \([D,C]\) on the right the integrated force is
\[
 (e_a-e_b)/s=e_D-e_C
\]
by equality of midpoints and the equation for b. On \([a,b]\) the norm bound follows from convexity of the squared norm as in high.md, with speed and acceleration magnitude \(1/s\) and \(s+(b-a)/2<1\) from the bounds on u. On the left the preceding density s is harmless by the midpoint argument in overlap.md. Finally the full sums have equal norms by zero total force. With
\((X,Y)=\int_C^R n_{v-t}\,dv\),
the left full sum is
\((\cos H+sY+qp,c^2p-\sin H+sX)\), checked in full.
Without down omit t. The horizontal bounds and vertical intervals on the left and right respectively are
\[
 \cos H+sY,\ [Z-\sin F,\sin F-\sin H+sX],\qquad
 \cos D,\ [p+sJ+cj-Z-\sin G,\sin G-\sin D+{\bf1}_{i<3}s^2p].
\]
These sum the positive and negative contributions separately. Their norm checks are left and right.

For equality use the isolated triples and arc contacts from the upper proof, with exact down split at the endpoints. In particular the right band \([a,b]\) acts at K and the corresponding reflected forces act on U. The e rows act at V and Y, the t rows at T, and all forces later than e at bottom endpoints. Thus each piece has its unit tangent as the cumulative outward force. The projection identity gives length equal to total scaled mass.

## Switches and reproducibility

The interval proof in overlap.md applies verbatim to enc. drun.py covers the regions outside the switch windows, dswitch.py covers each window. For each switch the following quantity on the outgoing branch and the one on the incoming branch are certified to increase through zero, with sign changes at the bracket endpoints. In the table \(c_X=\cos X\).

|Enter|Outgoing|Incoming|
|---|---|---|
|0|\(\cos(D+H)+s\)|u|
|1|\(c_G-c_R\)|\(1+(M-Q)\cdot n_R-1/c\)|
|2|\(-z\)|z|
|3|\(sp-2\cos(G+t)\)|\(d_0\)|
|4|\(c_R-c_C\)|\(m-u\)|
|5|\(c_B-c_A\)|\(dw(1+w)-z\)|

At each outgoing zero the same solution satisfies the incoming equations. For 0 replace the independent \(\cos H\) by \(u=0\). For 1 the common support equals the endpoint projection at R, with positive tangential derivative because the two old tangent lengths add. For 2 take \(z=0\). For 3 append \(sp/2,0\), since removing the e force gives \(e_{2e-R}\) at equality. For 4 append \(m=u\), combining the tangents at C. For 5 append d, as V lies on the common tangent. dswitch checks containment of these images in the incoming contraction boxes, proving equality of the switches by uniqueness. The checks omitted locally in test are exactly the signs covered by these crossings and the equivalent angle or length conditions. No previous value theorem is used.

