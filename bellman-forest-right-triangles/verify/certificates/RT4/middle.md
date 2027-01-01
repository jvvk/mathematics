# Direct motions, continuation from .34695 to .4564164

Use the conventions of direct.md, including the scale \(q=sc\). The new switches have brackets of width \(10^{-7}\) starting at the entries in this table. Start with mode 5.

|Enter|Start|Change|
|---|---:|---|
|6|.3469502|A unit arc opens near the top on the right.|
|7|.3567654|A second left arc of radius \(1/s\) opens.|
|8|.3653307|A second unit arc opens on the right.|
|9|.4195069|The upper left arc disappears.|
|10|.4250244|A top segment opens.|
|11|.4439978|The initial right arc disappears.|

The final cutoff is a certified endpoint only. The equations below, together with root selection by the contraction boxes of nrun.py, are an exact formula. The code uses runD for 6 and runN for 7–11. Each switch is the common zero within its bracket described below.

## Geometry and equations

Again \(e=\pi/2-t,\ W=\pi/2+t\), and angle pairs have entries cosine and sine. The following conventions give a common description for these modes. Use the bases \((y,0)\) on the left in local coordinates and \((x,0)\) on the right. Denote the global left endpoint by \(O=(-y,0)\). The top on the left is \(T=(0,h)\). Choose angles
\[
 A=e-\arcsin z,\quad F=e+\arcsin z_2,\quad
 G=\arccos(cJ),\qquad C=2e-G.
\]
In 6 and 7 take \(z_2=z,\ J=2z\). Set \(v_0=\sin(G-e),\ p=2v_0/s\).
Through 9 the right top \(T_r=T\). From 10 use
\[
 (\cos B_0,\sin B_0)=(\cos A+qp,c^2p-\sin A),
 \quad T_r=T+\rho e_{B_0}.
\]
Impose unit norm on this pair. With \((d_x,d_y)=T_r-T\), require
\[
 x-y=k/(1+c)-d_0v_0/c+d_x+d_y/k,\qquad
 h=(1-s(y+d_x))/c-d_y.
\]
The right last segment goes from \(Y=(x,0)-d_0e_G\) to the right endpoint.

A recurring angular relation for \(D',a',b',C'\) and a parameter u is
\[
 a'-D'=C'-b'=\delta=2\arctan u,\qquad
 \tan((b'-a')/2)=s\sin\delta/(1-s\cos\delta).
\tag{1}
\]
It implies \(u=(1-s)\tan((C'-a')/2)/(1+s)\) by tangent addition.

**Upper left.** Set \(a=W-A\). Through 8 use (1) on \((X_1,a,b,C)\) with parameter \(u_1\) and put \(H=W-b\). Start from T with length \(m/s\) at angle H, continue on the tangent arc \(U+n_v/s,\ H\le v\le A\), then length l at A to V. Here and below lengths at v are along \(e_v\). Put
\[
 B_y=(c^2y,-qy),\qquad K=-s\Phi U-B_y,\qquad
 \Phi(X,Y)=(sX+cY,cX-sY).
\]
Equivalently \(K=M+n_b+m e_b\) as in direct.md. From 9 instead put \(H=A,\ b=a,\ X_1=C,\ u_1=0\). Go from T directly length \(m/s\) at A to V and put \(K=-s\Phi V-B_y+n_C\).
In all cases impose
\[
 cx+V\cdot n_e=1,\qquad (Y-K)\cdot n_C=0 .
\tag{2}
\]

**Mode 6.** Put \(D=X=X_1,\ I=F\). Go straight from V to the left endpoint at F, length d. Thus \(x+y=(1-dz)/c\) by (2). The equation for tangency at A is \((V-U)\cdot n_A=1/s\). Require \((K-O)\cdot n_D=1\).

**Modes 7–11.** Put \(a_0=W-F\) (aa in code), use (1) on \((D,P,a_0,X)\) with parameter u and set \(I=W-P\). Go length \(l_2\) from V at F, then by the tangent arc \(U_2+n_v/s,\ F\le v\le I\), then length \(v_2/s\) at I to the left endpoint. Take \(v_2=u\) through mode 10. Thus
\[
 U_2=(y,0)-(v_2e_I+n_I)/s,\quad
 (V-U_2)\cdot n_F=1/s,\quad l_2=(U_2-V)\cdot e_F.
\]
Define
\[
 K_0=-s\Phi U_2-B_y=O+n_P-v_2 e_P,\qquad B_V=-s\Phi V-B_y .
\]
In 7 put \(X=X_1\) and impose \((K-K_0)\cdot n_X=0\).
In 8 take \(sl=u_1,\ sl_2=u\). From 9 require just \(sl_2=u\).

**Right half.** Through 10 take the initial tangent from \(T_r\) to the unit circle centered at O at angle S (start in code). Thus \((T_r-O)\cdot n_S=1,\ (T_r-O)\cdot e_S<0\). Follow the arc up to D. Finish this part by tangent at D to K in 6 or to \(K_0\) in 7–10. This works since \(n_P-u e_P=n_D+u e_D\). In 11 put \(S=D\) and go straight from \(T_r\) to \(K_0\), imposing \((K_0-T_r)\cdot n_D=0\).

In 7 go from \(K_0\) to K at X. From 8 use the tangent from \(K_0\) of length u at X, the arc \(B_V+n_v,\ X\le v\le X_1\), then the tangent of length \(u_1\) at \(X_1\) to K. Indeed
\[
 K_0=B_V+n_{a_0}+sl_2 e_{a_0},\quad
 K=B_V+n_a-sl e_a\quad\text{in the latter identity through 8}.
\]
The half-angle identity gives both tangencies. In all modes go from K to Y at C, then finish at angle G.

## Weights and value

Use the measure
\[
 d\mu(v)=\big[{\bf1}_{[S,D]}+{\bf1}_{[X,X_1]}+
 s^{-1}({\bf1}_{[P,a_0]}+{\bf1}_{[a,b]})\big]\,dv,
\]
omitting the P band in 6. Set
\[
 (I_1,I_2)=\int_S^D n_{v-t}\,dv,\quad
 (M_1,M_2)=\int n_{v-t}\,d\mu(v).
\]
The remaining equations are
\[
 sj=\cos I-cM_1-sI_2,\qquad Z=\sin I-cM_2+sI_1,
 \quad p+sJ+cj-Z=\sin G,
\]
\[
 e_A-e_F=J n_e+s(e_{W-X_1}-e_{W-X}).
\tag{3}
\]
The last equation is automatic in 6,7. The answer is
\[
 \boxed{q(p+j+J+\mu(\mathbb R)).}
\]
In 6 the variables are as in 5, with u in direct.py denoting \(u_1\). In 7 use \(z,m,d_0,x+y,l\). In 8 insert \(u,z_2,J\) before l. In 9 drop l. Append \(\rho\) in 10 and \(v_2\) in 11. The expressions overwritten in runN for later modes are unused. For example the preliminary value of l from solving (2) is replaced by an independent variable in 7,8 and is irrelevant thereafter.

## Escape proof

ncheck.testN checks signs and angular orders, using (1) for the internal angles. In particular \(t<S\le D\le X\le X_1\le C<e<G<\pi/2\), \(t<H\le A<e<F\le I<\pi/2\), with \(0<B_0<t\) when used. In 6, \(D+F\le W\). The named lengths are positive, allowing zero at a change. Thus these pieces give a convex boundary upon adding the bottom chord. At 0 use Y,T,bottom and at \(\pi+t\) use O,bottom,\(T_r\), obtaining one by the x,y,h equations. At \(\pi/2+t\) use bottom, right endpoint,V to get one by (2).

At \(\pi+v\) use a point R on the right, a left point L in local coordinates and O for Q. The resulting expression is
\[
 (R+s\Phi L+B_y)\cdot n_v.
\tag{4}
\]
It covers both N at v and P at \(-(W-v)\). On \([S,D]\) take L to be the left endpoint and R on the initial arc. In 11, at D use \(K_0\) instead. This yields \(\cos\delta+v_2\sin\delta\ge1\) by \(v_2\ge u\). In 6, P at \(-F\) uses K and the left endpoint, giving \(\cos r+((K-O)\cdot e_D)\sin r\) for \(r=W-F-D\), sufficient by slack.

In 7–11 use \(K_0\) and the \(U_2\) arc over \([P,a_0]\) to get one. At X in 7 take \(K_0,V\), giving \(\cos\delta+sl_2\sin\delta\ge1\) by \(sl_2\ge u\). From 8 take the middle right arc and V throughout \([X,X_1]\), giving one. Through 8 take K and the U arc on \([a,b]\), giving one. At C through 8 take K and T, giving \(\cos(2\arctan u_1)+m\sin(2\arctan u_1)\ge1\). From 9 the P event at \(-A\) uses Y,V, giving \(\cos(a-C)+((Y-K)\cdot e_C)\sin(a-C)\ge1\) by side.

For N at signed angles \(-H\) to \(-A\) through 8 use the L circle comparison of direct.md, with both coefficient signs checked in L. For N on \(-F\) to \(-I\) in 11 use the right endpoint twice and the left arc. This gives
\[
 1/s+(U_2+(x,0))\cdot n_v\ge1,\quad F\le v\le I,
\]
by the norm check bot. All remaining events are checked by band in ncheck.py with actual points on the path, using a single triple at both ends of each tested interval and the interpolation lemma of high.md. This includes the three top segment events. The bottom events were checked first.


## Lower bound

The early cases use the four tests of overlap.md with weights recomputed in drun.py and nrun.py, giving 2.18. Otherwise place masses \(p,j,J\) and measure \(\mu\) exactly as in direct.md. Use the same split \(Z,p+sJ+cj-Z\). The four respective rows of the force table there still apply.

On the right the suffix after e is \(e_G\), by the equations for G and Z. Including e gives \(e_C\) since \(sp=2v_0\). Deleting later forces only shrinks coordinate magnitudes. Moving back from C towards S, unit bands give \(e_v\). Across either instance of (1) we have
\[
 (e_{a'}-e_{b'})/s=e_{D'}-e_{C'}
\]
by the midpoint and sine identities in direct.md. The intermediate vectors have norm at most one by convexity of squared norm as there, using \(u,u_1<.1\) and \(s<.42\). Thus all tangents occur with equality, beginning at \(e_S\).

On the left the suffix following I (excluding the e atom in the sense that the atom has already been deleted) consists of density s on \([W-D,W-S]\), the horizontal j force, the downward \(\mu\) forces and down. This gives \(e_I\) by j and Z. As \(W-D\ge I\), deleting the s band preserves the norm bound by the midpoint estimate of overlap.md. The remaining horizontal and downward forces again give shrinking coordinate magnitudes. From I back to F the density is one. Between A and F we have just the atom J at e and density s on \([W-X_1,W-X]\subset[A,F]\). The end vectors are \(e_A,e_F\) by (3). Before the atom, delete the part of the s band encountered starting from \(e_A\). After the atom, add the corresponding part backwards starting from \(e_F\). Both cases satisfy the same midpoint estimate, even if the entire band lies on one side of the atom. Finally the unit density between H and A gives \(e_H\) at the first tangent.

The full left sum is \((\cos H+qp,c^2p-\sin H)\), of norm at most one by full or the top equation. The full right sum has the same norm by cancellation. For prefixes without down omit t. On the right all remaining forces are nonnegative in both coordinates, with bounds \(\cos S,\sin G-\sin S\). On the left bound horizontal by \(\cos H\), positive vertical by \(\sin I-\sin H+sI_1\) and negative magnitude by \(\sin I-Z+sI_1\), summing the rows separately. The right and left checks give norm below one.

For equality use the contacts from (4) and the three bottom events. The two t forces act at T and \(T_r\), respectively. In modes 10,11 the full right force is exactly the tangent from T to \(T_r\). The e forces act at V and Y. The s band beyond I acts at the left endpoint and the one between A and F at V. The \(1/s\) bands act at the right corners and give the unit densities on the left arcs. Other assignments are the unit right arcs and the terminal endpoints. Thus all cumulative vectors along positive length pieces equal their unit tangents. Integrating as in high.md proves equality with the proposed mass.

## Switch proof

Use the contraction and derivative proof of overlap.md with encN, with the following outgoing and incoming signs, both increasing through zero in the displayed switch windows. Write \(c_v=\cos v\).

|Enter|Outgoing|Incoming|
|---|---|---|
|6|\(1-(K-O)\cdot n_D\)|\(c_S-c_D\)|
|7|\(-s-\cos(D+F)\)|u|
|8|\(u-sl_2\)|\(c_X-c_{X_1}\)|
|9|\(c_C-c_a\)|\(c_C-c_a\)|
|10|\((c_H+qp)^2+(c^2p-\sin H)^2-1\)|\(\rho\)|
|11|\(c_D-c_S\)|\(v_2-u\)|

In 5, near the first switch use the outgoing sign to handle the N test at D with K and O twice, since the first two vectors sum to the opposite of N. At the zero the incoming tangent from T has \(S=D\). Indeed \((T-O)\cdot e_D<0\) there, checked below. The equations otherwise coincide. At switch 7, \(D=W-F\), set \(P=a_0=X=D,\ u=0,\ I=F\). The old final left segment becomes \(l_2\), and \(K_0=O+n_D\). Append \(l=(V-U)\cdot e_A\) in the new variables. At 8, \(sl_2=u\) implies \(K_0=B_V+n_X-u e_X\). Since \(K-K_0\) is tangent at X, the representation of K gives
\(\cos(a-X)+sl\sin(a-X)=1\), hence \(sl=u_1\) as \(a-X>0\). Equation (3) still holds. At 9 the vanishing \(u_1\) makes \(l=0,\ H=A\), giving the mode 9 equations. At 10 append zero and at 11 append u. In 11 the tangency equation holds since \(S=D\).

nrun.switchN checks image inclusion in the incoming contraction box as well as the signs and derivatives. testN and dcheck.test omit within the windows only checks decided by the switch or by the equivalent zero length conditions. Outside of the windows nrun.py subdivides up to the stated final endpoint.

