# Direct motions through the final gap

The following switches complete the continuation from mode 18 to .51134. At the two last switches the optimal path can change discontinuously. We prove equality of the values via the supporting forces.

|Enter|Bracket|Change|
|---|---|---|
|19|(.5100242134,.5100242136)|A right arc of radius \(1/c\) opens in the scaled units.|
|20|(.5112915219,.5112915222)|The last left unit arc disappears. A left segment can be dropped.|
|21|(.5113345180,.5113345182)|The mass at \(\pi/2+t\) vanishes. A right segment can be dropped.|

## Mode 19

Use mode 18 notation with \(z=z_2,\ J=2z,\ A=e-\arcsin z,\ F=e+\arcsin z\). The left initial path from T to V, the top \(T_r=T+\rho e_{B_0}\), and the right tangent from \(T_r\) to Y remain. Drop the measure \(\mu\). Use (1) of middle.md with **c in place of s** for \((B,b,d,I)\) and parameter u. Set
\[
 G=\pi-t-d,\quad H=\pi-t-b,\quad C=2e-G,\quad
 p=2\sin(G-e)/s,\quad j=\cos I/s,\quad Z=\sin I.
\]
Define
\[
 d\xi(v)=({\bf1}_{[F,B]}+c^{-1}{\bf1}_{[b,d]})\,dv,\qquad
 (n_x,n_y)=\int n_v\,d\xi .
\]
Require \(\cos G=cJ+n_x,\ \sin G=p+sJ+cj-Z+n_y\). The answer is
\[
 \boxed{q(p+j+J+B-F+(d-b)/c).}
\]

Write \(E=(x,0)\), with \(x+y\) now determined by the last left tangency. In local left coordinates require
\[
 V+E=n_F-\frac{z}{1+\sqrt{1-z^2}}e_F .
\]
This includes \(cx+V\cdot n_e=1\). Take the tangent to the unit arc about \(-E\) over \([F,B]\), then length u at B to \(K=-E+n_B+u e_B\), then go to \((y,0)\) by tangent at I. Thus \((x+y)\sin I=(n_B+u e_B)\cdot n_I\).

On the right take the tangent of length \(d_0\) from Y at G to a radius \(1/c\) arc from G to H, then the tangent of length \(u/c\) to E. Thus
\[
 \Delta=Y-E=-d_0 e_G+(n_G-n_H-u e_H)/c.
\]
Use the same h and top equations as in middle.md, and
\[
 x-y=k/(1+c)-\Delta\cdot n_e/c+d_x+d_y/k,\qquad
 (Y-T_r)\cdot n_C=0 .
\]
The variables in runB are \(z,m,d_0,\cos I,u,\rho\).

### Verification

checkB in bcheck.py certifies convex order and lengths. The bottom tests are unchanged, with \(\Delta\) giving the new equation at zero. At \(\pi-v\) use a left point L, right point R and E for P, giving
\[
 (L+E+c\Psi(R-E))\cdot n_v,\quad
 \Psi(x,y)=(cx+sy,sx-cy).
\]
This also handles Q at \(\pi-t-v\). Over \([F,B]\) use R equal to E and the unit arc. Over \([b,d]\) use K and the right arc. Indeed \(\Psi n_{\pi-t-v}=n_v,\ \Psi e_{\pi-t-v}=-e_v\), so the center term cancels by \(K+E=n_b-u e_b\). At I use K and Y, giving \(\cos(I-d)+cd_0\sin(I-d)\ge1\). All remaining events are certified by fixed triples or maxima in checkB.

The early cases follow from insert.md. For both t late the forces are as in that file with the indicated measures. On the left the suffix \(e_I\) is followed only by horizontal and down. The chord identity gives \(e_B\) from \(e_I\), with intermediate norms at most one by convexity since \(c+(d-b)/2<1\). Unit density gives \(e_F\), J then gives \(e_A\), and the full sum has norm one. On the right after e the sum is \(e_G\), by the two component equations. Deleting through the right arc gives \(e_H\) by unit density. The remaining upward band at \(\pi-t-v,\ F\le v\le B\) has density c and comes after H. The midpoint argument applies. Later deletions decrease both component magnitudes. Including e gives \(e_C\). The no-down bounds are \(\cos A,\sin I-\sin A\) on the left, and \(\cos C,[-s|\xi|,\sin G-\sin C+c|\xi|]\) on the right. These checks and the equality contacts (left arc, right arc, opposite endpoint or K, and the original bottom tests) prove the formula.

### Switch from 18

The outgoing quantity is \(-\sin(t+G+I)\), the incoming one u. At the outgoing zero take \(u=0,\ B=b=d=I\), with unchanged \(z,m,d_0,\rho\). The equation at V follows since \(V+E\) projects onto one at F and e, and these angles are distinct. The two constructions coincide. switch in bcheck.py verifies increasing signs, zero brackets and contraction-box inclusion as before.

## Modes 20 and 21 in original length units

Here switch to the unscaled vectors in high.md. Use \(r=1/k,\ R_*=k+r\). To avoid dependence on earlier results, the verification covers both modes. Mode 21 uses the shape in round3/slope.md. In upper.py and ucheck.py the mode numbers are 2 and 0 respectively.

Let the cosine-sine pairs of \(\lambda,\alpha,\beta,\gamma\) be \((L,l),(A,a),(B,b),(G,g)\), and let
\[
 \delta=2t+\lambda,\quad (C,S_2)=(\cos\delta,\sin\delta),\quad \tau=2e-\alpha .
\]
In these two modes p is a mass in original units. Use
\[
 p=2s\sin(t+\lambda),\quad G=k(a-kp-l),\quad b-rB=a-rcJ,\quad Y=k(A-B)-(b-a).
\]
In 21 put \(J=f=0\). Define
\[
 D=c^2[sb+nB-k(nb-sB)],\quad H=c^2[k(sb+nB)+nb-sB],\quad x=HG/g.
\]
With \(O=(0,0)\), set
\[
 I=(x,H),\quad V=(X,h)=I+d(C,S_2),\quad T=(T_x,U)=V+y(L,-l),
 \quad K=T+f e_\tau,\quad E=(x+D,0).
\]
Impose
\[
 l=rp+Y+sJ-g,\qquad L=G+p+A,
\]
\[
 T_x+rU=c,\qquad yL+rh+kU+f(\cos\tau-k\sin\tau)=1,
\]
\[
 I+(-kH,-kD)+s n_\alpha-m e_\alpha=K .
\]
In 20 also impose \(p=2c\sin(\alpha-e),\ D/s+H/c=1\).
Use the root enclosure with variables \(l,A,n,d,y,m\), appending \(f,J\) in 20. The answer is
\[
 \boxed{p+cG+qJ+s(\beta-\alpha).}
\]

### Escape

Join O,I,V,T,K, then take the tangent at \(\alpha\) to the arc \(I+(-kH,-kD)+s n_v,\ \alpha\le v\le\beta\), then its tangent at \(\beta\) to E. Indeed solving the latter vector equation with tangent length n gives precisely D,H above. The angles are acute with \(\lambda<t<\delta<e<\gamma<\alpha<\beta\), and \(t<\tau<e\) when present. The code checks these and positive lengths. At 0 use K,V,E giving one. At \(\pi+t\) use O,E,T for one. At \(\pi/2+t\) use O,E,I for \(D/s+H/c\ge1\). At \(t+v\) use E,arc,I giving one by substitution. checkU in ucheck.py verifies the other events by the vertex and fixed triple checks.

### Lower bound

The early bound from insert.md applies. Otherwise put masses \(p,cG,qJ\) at \(0,\pi+t,\pi/2+t\) and density s at \(t+v,\ \alpha\le v\le\beta\). Split the down force as \(g,Z=R_*p+rG+sJ-g=b-k(A-B)\). The ordered left and right forces are
\[
\begin{aligned}
 &(p,rp),\ J n_e,\ (A-cJ,Y),\ (G,0),\ (0,-g),\\
 &(G,rG),\ (p,kp),\ (A-B,b-a),\ (cJ,0),\ k(b-a,B-A),\ (0,-Z).
\end{aligned}
\]
The integrated left row is from \((\sin v+k\cos v,k\sin v-\cos v)\) at \(\pi-t-v\), between e and \(\gamma\) by \(\gamma+\alpha+t>\pi\). The two right arc rows have respective angles v and \(\pi/2+v\). The formulas use \(B=k(b-a)+cJ\).

Full sums are \((L,l),(L,-l)\). Removing the first left entry gives \(e_\delta\) by the p formula. Removing J as well gives squared norm \(1+J(J-2\sin(e-\delta))\le1\). The suffix after removing the band is \(e_\gamma\). In between, the speed and acceleration magnitude are \(1/c\), and \(c+(\beta-\alpha)/2<1\) gives convexity of squared norm as before. Only the downward term remains after deleting the horizontal.

Removing the first right entry gives \((p+A,kp-a)\). In 20 this is \(e_\tau\), in 21 it has norm at most one since \(p\le2c\sin(\alpha-e)\). The next suffix is \(e_\alpha\), and it follows the unit tangents to \(e_\beta\). Further deletions decrease absolute components. Without down omit the first entry, bounding horizontal and vertical magnitudes by \(G+A,Y+sJ\) on the left and \(p+A,kp+b-a\) on the right (use \(p>A\)). The program verifies these bounds. For equality take V as the common end. The force at e and the band on the left act at I, the e force on the right at K. Thus each positive length piece has cumulative force its unit tangent, proving equality as before.

## The two changes of path

For 19 to 20 the two increasing quantities are \(\cos B-\cos F\) in 19 and \(2\sin(e-\delta)-J\) in 20. At \(B=F\) in 19 the angular forces solve the angular system of 20, with
\[
 \lambda=B_0,\quad \alpha=G_{\rm old},\quad\beta=H_{\rm old},
 \quad \gamma=I_{\rm old},\quad p=q p_{\rm old},\quad J=2z .
\]
Here is a way to verify the identification. The old \(\xi\) band now has only density \(1/c\) on \([b,d]\), changing under \(v\mapsto\pi-t-v\) into density s in original units. Also \(qj_{\rm old}=c\cos I\). Thus the very same force rows apply, with the same down split \(g=\sin I\). The right suffix at the end of the arc is \(e_\beta\), giving \(B=cJ+k(b-a)\). Before the arc it is \(e_\alpha\), and including e yields \(e_{2e-\alpha}\), giving the p formula of 20. After deleting the first left force one has \(e_{A_{\rm old}}\), so the full sum \((L,l)\) gives \(p=2s\sin(t+\lambda),\ A_{\rm old}=\delta\) by subtracting the unit vectors. The full sums now give the remaining angular equations, including \(G=k(a-kp-l)\). Finally \(J=2\sin(e-A_{\rm old})\). The new path need not have the old segment lengths.

For 20 to 21 use the two **decreasing** quantities J in 20 and \(p-2c\sin(\alpha-e)\) in 21. At \(J=0\) the angular equations in 21 already hold. In both switches the angular solution at the zero is common and hence gives the same mass. To verify this last uniqueness statement, bcheck.switch takes the interval hull of the incoming angular coordinates and the mapped outgoing ones. It checks a nonzero interval determinant of the three angular residuals (indices 0,1,6) of 20 with respect to \(l,A,J\). Similarly ucheck.switch uses indices 0,1 in 21 with variables \(l,A\). These equations are independent of all other variables. The integral of the angular Jacobian on the segment between any two roots belongs to the interval matrix and is invertible, forcing equality. Thus the sign, derivative and contraction checks in the switch windows justify both changes. This finishes the direct proof.

