# Direct motions from .4564164 through .5100242

Continue from mode 11 in middle.md. Use the same units and the same angular conventions. This part introduces simultaneous densities on the two sides. A unit arc on one side can coexist with a corresponding arc of radius \(1-s\) on the other. More precisely the normal angles on the two arcs sum to W and their centers obey (4) of middle.md.

|Enter|Start of bracket of width \(10^{-9}\)|Change|
|---|---:|---|
|12|.456416557|A unit arc interrupts the left arc of radius \(1/s\).|
|13|.468592032|A right corner splits into two.|
|14|.468981974|The intervening segment develops an arc of radius \(1-s\).|
|15|.473964466|The lower left arc of radius \(1/s\) disappears.|
|16|.485237014|The right unit arc disappears.|
|17|.487251767|The last left arc of radius \(1/s\) disappears.|
|18|.507226518|The arc of radius \(1-s\) disappears.|

## Equations for the answer

Continue the top segment, T, \(T_r,B_0,\rho\), initial left segment to \(V=T+(m/s)e_A\), and final right segment from \(Y=(x,0)-d_0e_G\) of mode 11. Keep its formulas for \(x-y,h,A,F,p,C,v_0\) and the unit length condition on the top direction. Keep \(cx+V\cdot n_e=1\). The new equation for G is given below. Write \(O=(-y,0),\ E=(x,0)\) and put
\[
 {\cal B}(U)=-s\Phi U-B_y,\qquad
 B_*={\cal B}(-E)=(s^2x-c^2y,q(x+y)).
\]
Use a left circle of radius one about \(-E\) in local coordinates, on angles \([r_1,r_2]\). Define
\[
 L=W-r_2,\quad R=W-r_1,\quad P=W-I,\quad a_0=W-F,
\]
where I is the last left tangent angle. For right angles use D at the first tangent from \(T_r\), C at the last tangent to Y. In the tables below a gap \((D',a',b',C')\) satisfies (1) of middle.md. Use \(Z_1,Z_2\) for the angles Zr,Z2 of insert.py.

* Mode 12 has a single right corner \(K_0=K_1\) between D and X. Take \(X=a_0+2\arctan u\). Impose
\[
 e_D-e_X=(e_P-e_L+e_R-e_{a_0})/s .
\]
* Modes 13,14 have a gap \((D,P,L,Z_1)\), with \(u_0=\tan((P-D)/2)\). From 15 take \(P=L\le D=Z_1\).
* In 13–16 impose a gap \((Z_2,R,a_0,X)\), with parameter u. In 13 take \(Z_2=Z_1\). In 16 take \(X=C\).
* In 17 and 18 use \(Z_2=C\le R=a_0,\ u=\tan((R-C)/2)\). In 18 take \(D=C\).

Use two measures. In the following prescriptions intervals not called for in that mode contribute zero.
\[
\begin{aligned}
 d\mu(v)&=\left(s^{-1}{\bf1}_{[P,L]}+s^{-1}{\bf1}_{[R,a_0]}
       +{\bf1}_{[Z_1,Z_2]}+{\bf1}_{[X,C]}\right)dv,\\
 d\xi(v)&=\left({\bf1}_{[r_1,r_2]}-s{\bf1}_{[W-Z_2,W-Z_1]}\right)dv .
\end{aligned}
\]
Use the Z terms only in 14–17, the X term only through 15. The short interval in the second line is contained in the longer one. Set
\[
 (M_1,M_2)=\int n_{v-t}\,d\mu,\quad (n_x,n_y)=\int n_v\,d\xi .
\]
The scalar equations are
\[
 \cos G=cJ+n_x,\quad sj=\cos I-cM_1,\quad Z=\sin I-cM_2,
 \qquad p+sJ+cj-Z+n_y=\sin G .
\]
Use (3) of middle.md with \(X_1=C\) through 15. From 16 simply use \(z=z_2,\ J=2z\). The answer is
\[
 \boxed{q(p+j+J+|\mu|+|\xi|)}
\]
where vertical bars give mass.

## Path equations

Finish specifying the left side from V to its endpoint as follows.

* Through 16 take the tangent at F of length \(u/s\) (in 16, \(v_2/s\) instead), the arc of radius \(1/s\) centered at \(U_3\) from F to \(r_1\), then the common tangent to the unit arc at \(r_1\). In 17,18 take the tangent at \(F=r_1\) of length \(v_2/s\) directly to the unit arc.
* After the unit arc, through 14 take the common tangent at \(r_2\) to an arc of radius \(1/s\) centered at \(U_2\) from \(r_2\) to I. Finish at \((y,0)\) by tangent of length \(v_2/s\). From 15 go directly from the unit arc to the endpoint by tangent at \(I=r_2\), so \((x+y)\sin I=1\). In 15 set the otherwise unused \(v_2=s(x+y)\cos I\).

Tangency of circles means equality of the normal projections at the indicated angle. In particular the common tangent lengths at \(r_2,r_1\) are respectively
\[
 b_2=(U_2+E)\cdot e_{r_2},\qquad b_1=-(U_3+E)\cdot e_{r_1}.
\]
In 12 use the same center for both,
\[
 U_2=U_3=-E-\frac{1/s-1}{\cos((r_2-r_1)/2)}n_{(r_1+r_2)/2}.
\]
Then both tangent lengths equal \((1/s-1)\tan((r_2-r_1)/2)\). In 14 take \(sb_2=(1-s)u_0\). In 14–16 take \(sb_1=(1-s)u\).

For the right side use \(K_0={\cal B}(U_2)\) through 14 and \(K_1={\cal B}(U_3)\) through 16. From 15 use \(K_0=B_*+(1-s)n_D\), and from 17 use \(K_1=B_*+(1-s)n_C\), both auxiliary only in 18.

1. Through 17 take the tangent at D from \(T_r\) to \(K_0\). In 13 take a straight segment from \(K_0\) to \(K_1\) at \(Z_1\). In 14–17 join them via the arc centered at \(B_*\) of radius \(1-s\) on \([Z_1,Z_2]\), with tangents at the ends. The initial tangent has length \((1-s)u_0\) in 14 and zero thereafter. The final tangent has length \((1-s)u\) through 16 and zero in 17. Indeed
\[
 K_0=B_*+(1-s)n_L+sb_2 e_L,\qquad
 K_1=B_*+(1-s)n_R-sb_1 e_R
\]
whenever the corresponding common tangent exists. Apply the half-angle identities.
2. Through 15 go from \(K_1\) by a tangent of length u at X to the unit arc centered at \({\cal B}(V)\) from X to C, then by tangent to Y. As in middle.md this follows from \(K_1={\cal B}(V)+n_{a_0}+u e_{a_0}\). In 16,17 go from \(K_1\) directly to Y along \(e_C\). In 18 go straight from \(T_r\) to Y along \(e_C\).

The equations here include all the stated tangencies. Equivalently take the final residual list f in runI, using variables
\[
 z,m,d_0,x+y,u,z_2,J,\rho,v_2,\cos D,\cos P,\cos((r_1+r_2)/2),\sin((r_2-r_1)/2).
\]
The code computes some preliminary expressions before replacing them in later modes. Only the final residuals matter.

## Escape

The angular checks in icheck.test, with the gap relations, put the path in convex order after adding the bottom chord. The top angle is between 0 and t. All right angles D through C and the left initial A lie between t and e. F through I and G lie between e and \(\pi/2\). The permitted zero lengths and angle coincidences are exactly the limiting constructions above. The checks include all length signs, directly or via the formulas for lengths. The three bottom events use the same points as in middle.md.

At \(\pi-v\) for \(F\le v\le I\) use the right endpoint twice and the left path at v. This requires support \(1-E\cdot n_v\), attained on the unit arc. The adjacent arcs also suffice. Their excess over this requirement starting from either common tangent and moving distance h in angle away from the unit arc is
\((1/s-1)(1-\cos h)+b_i\sin h\).

For the tests at \(\pi+v\) use (4) of middle.md. Equality on every band of \(\mu\) follows by the center relations. The two \(1/s\) bands use \(K_0,K_1\) respectively. The band \([Z_1,Z_2]\) uses the simultaneous arcs about \(B_*\) and \(-E\), since \(1-s+s=1\). The band \([X,C]\) uses V. At remaining events in these angular ranges use the following checks.

* Through 14, at D use \(K_0=O+n_P-v_2 e_P\) and the left endpoint. This suffices since \(v_2\ge\tan((P-D)/2)\).
* In 13, at \(Z_1\) use \(K_0\) and the left unit arc, giving \(s+(1-s)\cos(Z_1-L)+sb_2\sin(Z_1-L)\). This is enough by \(sb_2\ge(1-s)u_0\).
* From 15, at P use \(T_r\) and the left unit arc. Through 17 this gives \(s+(1-s)\cos(D-P)+((K_0-T_r)\cdot e_D)\sin(D-P)\), checked by the half-angle bound. In 18 the direct check is \(s+(T_r-B_*)\cdot n_P>1\). Also at \(D=C\) in 18 the same points work since \((T_r-K_0)\cdot n_D\ge0\).
* In 16, at C use \(K_1,V\), giving \(\cos(C-a_0)+v_2\sin(C-a_0)\ge1\) by \(v_2\ge u\). From 17 at \(a_0\) use Y and the unit arc. The bound is \(s+(1-s)\cos(a_0-C)+((Y-K_1)\cdot e_C)\sin(a_0-C)\), with nonnegative extra normal excess times \(\cos(a_0-C)\) in 18. The code checks \((Y-K_1)\cdot e_C>(1-s)u\).

The other events use band in icheck.py. These are all rotations at the top segment and at \(-A,G\), Q on the negative F to I band, and Q,P on the positive D to C band. The one exception in 18 is Q at G. Use the two right endpoints of the support choices (the same right endpoint twice) and the left endpoint, giving \((x+y)\sin(\pi-t-G)\ge1\) since \(I\le\pi-t-G<\pi/2\). Fixed triples and sine interpolation complete the check.


## Projection proof

For both t late add to the masses from middle.md the measure \(\xi\) on rotations \(\pi-v\), replacing \(\mu\) by the new one. This adds \(n_v\) to the left per unit mass, and on the right adds
\[
 c n_{\pi-t-v},\qquad s n_{\pi+e-v}.
\]
Their sum is \((\sin v,-\cos v)\). The first is at or after G since \(t+G+r_2\le\pi\), and the second lies strictly after the horizontal because \(e<v<\pi/2\).

On the left the suffix at I is \(e_I\), followed on deletion by just horizontal and downward forces, by j and Z. From F to I the combined density is one. In particular, opposite \([Z_1,Z_2]\) the reflected s and the direct \(1-s\) add to one. Between A and F the same midpoint argument as in middle.md applies, with no reflected band after 15. Thus \(e_A\) occurs and the top sum has norm one. On the right after e the sum is \(e_G\) by the two new component equations. When removing the first part of the \(\xi\) contributions the density is at most c. The midpoint argument extends to a density at most one. In fact the resulting vector is \(e_G-\int_G^{b} f(v)n_v\,dv\) with \(0\le f\le1\). If \(m=\int f\), the projection of the integral on \(e_G\) is at least \(\int_0^m\sin r\,dr\). For the exact norm bound, differentiate the squared norm of the resulting vector in b. The dot product with \(n_b\) is
\[
 \sin(b-G)-\int_G^b f(v)\cos(b-v)\,dv\ge0,
\]
since all spans here are below \(\pi/2\). Thus the norm cannot increase. Remaining deletions reduce coordinate magnitudes.

Adding e on the right gives \(e_C\). Back to D one has unit density on arcs and (1) across gaps, as in middle.md. In 12 alone check the vector in the gap of zero density \([L,R]\). It is \(e_D-(e_P-e_L)/s\). Squaring gives norm at most one exactly when
\[
 (1-s\cos(P-D))\sin(L-P)
 \le s\sin(P-D)(1+\cos(L-P)).
\]
This is crit for 13. On each adjacent \(1/s\) band the squared norm is convex as before. Indeed each such band reflects into the interval from F to I, and \(F>e,\ I<\pi/2\) gives length below .5, which suffices. This yields \(e_D\) by the equation of 12. Full sums agree in norm. Without down omit t and use
\[
 \cos A,\quad[\ Z-\sin I,\ \sin I-\sin A\ ],\qquad
 \cos D,\quad[-s(r_2-r_1),\ \sin G-\sin D+c(r_2-r_1)]
\]
as horizontal bounds and vertical intervals, respectively. The checks use their squared norms. All weighted supports in the construction act on the indicated arcs, the opposite corners or the terminal endpoints, as in the escape checks. In particular on each common tangent the cumulative vector agrees with its unit direction, since the left total density there is one on both sides. The projection identity proves equality.

### Early orders here and for the remaining direct modes

The routine other in round3/slope.py is rerun with the indicated targets. Here is its independent justification in original units. With \(r=1/k,R_*=k+r,\ c_0=\cos(t/2),s_0=\sin(t/2)\), choose masses \(p_1,w,A_1,B_1,V_1\) at
\(0,\pi,t,\pi+t,\pi+t/2\), with left down split H. Rotation gives the arrays
\[
\begin{aligned}
 &(p_1,rp_1),\ (B_1/c,0),\ (V_1c_0/c,-V_1s_0/c),\
 (w,-kw),\ (A_1/c,-A_1/s),\ (0,-H),\\
 &(V_1s_0R_*,V_1c_0R_*),\ (B_1/c,B_1/s),\ (p_1,kp_1),\
 (A_1/c,0),\ (w,-rw),\ (V_1s_0/s,-V_1c_0/s),\
 (0,H-R_*p_1-B_1/s).
\end{aligned}
\]
They are ordered by local angles, beginning on the left with t and on the right with \(t/2,t\). The four weight rows in the log handle both t early, right t late only, left t late only with right \(t/2\) early, and left t late only with right \(t/2\) late. The first two give \(V_1=0\). Thus with down require all entries at and after the first angle known to be early. Without down exclude every entry through the last known late angle. In particular with right t early, the start index of a suffix on that side is at most 1, or 0 when \(t/2\) is required early. Enumerating all permitted intervals verifies their norms times the target are below the mass. irun.py uses \(2.14q\) on [.456,.512], covering through 19. ucheck.py uses .869 on [.51129,.51134]. The respective later-order values are certified smaller than these bounds.

## Switches

Use the same contraction checks as in middle.md. The following quantities increase through zero in the stated windows. Write \(c_v=\cos v\).

|Enter|Outgoing|Incoming|
|---|---|---|
|12|\(\|U_2+E\|^2-(1/s-1)^2\)|\(\sin((r_2-r_1)/2)\)|
|13|Left side minus right side of the gap inequality|\((K_1-K_0)\cdot e_{Z_1}\)|
|14|\((1-s)u_0-sb_2\)|\(c_{Z_1}-c_{Z_2}\)|
|15|\(c_P-c_D\)|same|
|16|\(c_C-c_X\)|\(v_2-u\)|
|17|\(-u\)|u|
|18|\(c_C-c_D\)|\((T_r-K_0)\cdot n_D\)|

At 12 take the zero span with \(n_{r_1}=-(U_2+E)/(1/s-1)\). At 13 the gap equality is (1) for the first gap with \(Z_1=L+P-D\). The second chord equation follows by subtraction. It forces the other gap to satisfy (1) too, since its midpoint follows from the vector direction and its length from the magnitude. Here both spans are strictly positive and below \(\pi/2\), and \(X-a_0=2\arctan u\).

At 14 the representation of \(K_0\) gives its projection on \(n_{Z_1}\) equal to \(B_*\cdot n_{Z_1}+1-s\). The tangency of \(K_1-K_0\) forces \(sb_1=(1-s)u\) by the other representation, since \(u>0\). At 15 the first gap vanishes and \(b_2=0\), so the unit circle is tangent at I to the terminal line and \(v_2=s(x+y)\cos I\). At 16 replace this auxiliary variable by u and combine the tangents at C. Equation (3) now says \(z=z_2,\ J=2z\) by resolving along \(e_e,n_e\). At 17 the second gap vanishes and \(b_1=0\). At 18 join the two tangents at C. These substitutions, checked for box inclusion in switchI, prove common switches. The window omissions in test are the signs and equivalent conditions at the corresponding switches.

