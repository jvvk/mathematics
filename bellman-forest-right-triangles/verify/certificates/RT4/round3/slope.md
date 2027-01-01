# Direct motions on .51134 through .5203

Use the projection principle of thin.md with natural coordinates and test vectors divided by \(sc\), namely \((1,k),(-1,r),(0,-R)\), with \(r=1/k,R=k+r\). Here is a branch with a new left segment followed by a short overlap with the one-arc formula of round 2. Everything used is proved here.

## Formula

Denote four acute angles by \(\lambda,\alpha,\beta,\gamma\) with cosine-sine pairs \((L,l),(A,a),(B,b),(G,g)\). Use variables \((l,A,n,d,y,m)\) as in slope.py. With \(\delta=2t+\lambda,\ C=\cos\delta,S=\sin\delta\), define
\[
 b-rB=a,\qquad
 p=2s\sin(t+\lambda),\qquad G=k(a-kp-l).
\]
Above the transition replace the definition of p by \((L-A-k(a-l))/(1-k^2)\). Put
\[
 D=c^2[sb+nB-k(nb-sB)],\quad H=c^2[k(sb+nB)+nb-sB],\quad x=HG/g.
\]
Use
\[
 O=(0,0),\quad I=(x,H),\quad V=(X,h)=I+d(C,S),\quad
 T=(T_x,U)=V+y(L,-l),\quad E=(x+D,0).
\]
Solve
\[
 l=rp+k(A-B)-(b-a)-g,\quad L=G+p+A,
\]
\[
 T_x+rU=c,\quad yL+rh+kU=1,
\qquad (-kH,-kD)+s(a,A)-m(A,-a)=T-I.
\]
Above the transition replace the second equation by \(d=0\) (that equation already follows from the new p). Take a root certified in enclose. The transition is the zero of d on the first branch, between .52026164 and .52026166. My answer is
\[
 \boxed{E_{\rm direct}=p+cG+s(\beta-\alpha).}
\]

## Path and escape

Join O,I,V,T, then take the tangent to the arc
\[
 I+(-kH,-kD)+s(\sin v,\cos v),\quad \alpha\le v\le\beta,
\]
and finish by its tangent to E. The two tangent lengths m and n follow from the equations. The angles obey \(0<\lambda<t<\delta<\pi/2-t<\gamma,\alpha<\beta<\pi/2\) with \(\gamma<\alpha\) and \(\gamma+\alpha+t>\pi\). These inequalities and positivity of lengths except possibly zero d are certified by test. Thus closing by EO gives a convex boundary.

At zero use T,V,E in normal order. At \(\pi+t\) use O,E,T. Both values are one. At \(t+v\) use E, the arc point at v and I, giving one by substitution. The other bottom test \(t+\pi/2\) uses O,E,I giving \(D/s+H/c>1\). For the remaining edge normals \(-\gamma,-\delta,\lambda\) check all three rotations by the rule in middle.md. On the two remaining arc rotation intervals use fixed triples at both ends. Function test implements this enumeration with the five displayed points, omitting the vanished edge on the upper branch. Sine interpolation gives escape throughout.

## Lower bound

Both t late. Take masses \(p,cG\) at \(0,\pi+t\) and density s at \(t+v\) over the arc. Split exact down into g on the left and \(Z=Rp+rG-g=b-k(A-B)\) on the right, by the equations. Write \(Y=k(A-B)-(b-a)\). The local arrays in order are
\[
\begin{aligned}
 &(p,rp),\ (A,Y),\ (G,0),\ (0,-g),\\
 &(G,rG),\ (p,kp),\ (A-B,b-a),\ k(b-a,B-A),\ (0,-Z).
\end{aligned}
\]
The angles are respectively \(t,\pi-t-v,\pi/2,\pi\) and \(t,\pi/2-t,v,\pi/2+v,\pi\). The second left entry integrates \((\sin v+k\cos v,k\sin v-\cos v)\), using \(B=k(b-a)\).

Full sums are \((L,l),(L,-l)\). On the left omit the first entry, leaving \((G+A,Y-g)\). This is \((C,-S)\) since \((L,l)-(C,-S)=2s\sin(t+\lambda)(1,r)\) on the first branch. On the upper branch its squared norm minus one equals \(p[p-2s\sin(t+\lambda)]/s^2\), nonpositive by the transition check. Omit the band as well to get \((G,-g)\). In between the sum traces a circle of radius \(1/c\) at speed \(1/c\), and its norm stays below \(1/c\) by distance to the nearer endpoint since \(c+(\beta-\alpha)/2<1\). The second derivative of squared norm is at least \(2/c^2-2|\text{sum}|/c>0\). Thus the endpoints suffice. Down alone also works.

On the right omit the first entry for \((p+A,kp-a)\), of norm below one. Omit the next as well for \((A,-a)\). Removing a partial third row gives \((\cos v,-\sin v)\) until \((B,-b)\). Thereafter both coordinate magnitudes decrease. Without down, horizontal and absolute vertical coordinates are bounded by \((G+A,Y)\) and \((p+A,kp+b-a)\) on the two sides, since \(p>A\) and the left band points upward. All bounds are in test.

For equality use V as the common list end. The left arc forces act at I. Thus the left cumulative vectors are \((G,-g)\) on OI and \((C,-S)\) on IV when present. On the right they are the unit tangents along the tangent-arc-tangent path, then \((L,-l)\) on VT. By the projection identity length equals total mass.

For remaining orders other checks a common bound of .869, larger than the formula. The four rows at each thousandth in slope.log apply respectively to both t early, left t early and right t late, left t late and right \(t/2\) early, left t late with \(t/2\) late and t early on the right. Entries are masses at \(0,\pi,t,\pi+t,\pi+t/2\), then left down split. The ordered arrays are given in other, by rotating the test vectors. On the left the angles are \(t,\pi/2,\pi/2+t/2,\pi/2+t,\pi-t,\pi\), on the right \(t/2,t,\pi/2-t,\pi/2,\pi-t,\pi-t/2,\pi\). Enumerate all intervals using the early and late rules. The zero fifth mass in the first two cases allows the first right slot to be deleted. Norm squared times \(.869^2\) is strictly below mass squared.

Run **python3 -B slope.py**. The root and derivative checks are the contraction and implicit differentiation procedure of middle.md. On the transition window test everything except d's sign on the first branch and the norm after the first left entry on the upper branch. Both d and the upper branch \(p-2s\sin(t+\lambda)\) decrease through zero. At the latter zero the upper-branch solution satisfies the first system, and lies inside its contraction box. Thus the zeros coincide, proving the asserted signs. Away from the window direct interval checks suffice.

For the last endpoint refinements also run **python3 -B extend.py**. This applies the same interval tests to the additional closed intervals reported in the log, with endpoints in millionths.
