# Direct motions on .34336 through .34695

Use the scaled coordinates, normals, projection principle and shorthand for sines, cosines and unit vectors of thin.md. Let \(r=1/k,\ e=\pi/2-t,\ w_0=\pi/2+t\).

## Formula and path

Use variables \(c_a,c_b\) with all angles below acute. Set
\[
 J=2\cos(b+t),\quad c_G=cJ,\quad D=2e-G,\quad F=2e-b,
\quad p=2\cos(D+t)/s,
\]
\[
 w=r(s_b-s_a),\quad z=(c_F-w)/s,\quad Z=p+cz+sJ-s_G,
\qquad (c_C,s_C)=(c_D+w+c_a-c_b,s_D-r(c_a-c_b)+s_b-s_a).
\]
Solve
\[
 c_C^2+s_C^2=1,\qquad s_F=Z+r(c_a-c_b).
\]
My answer is
\[
 \boxed{E_{\rm direct}=q[p+z+J+(b-a)/s].}
\]
The angle order is \(t<a<b<e<F<\pi/2\) and \(t<C<w_0-b<w_0-a<D<e<G<\pi/2\).

From \(T=(0,h)\) take three segments of lengths \(m,n,l\) with directions \(e_C,e_D,e_G\) via \(W=(X,H), V=(U,Y)\) to \(E=(x,0)\). In left outward coordinates join T by a tangent to the circle arc
\[
 (A,K)+n_v/s,\qquad a\le v\le b,\qquad
 (A,K)=(-X-rH,H-r(y+X)).
\]
Continue by a tangent to \((L,B)=(y-dc_F,d s_F)\), then length d in direction \(e_F\) to the left endpoint (actual point \(O=(-y,0)\)). Thus the actual path goes from O to T to E. Determine \(h,y,x,m,n,l,d\) by the two coordinates of the right endpoint equation, plus
\[
 qU+s^2Y+c^2 h=1,\quad sy+ch=1,\quad cx+cL+sB=1,
\]
\[
 (-A,h-K)\cdot n_a=1/s,\qquad (L-A,B-K)\cdot n_b=1/s .
\]
The tangent lengths are positive since the same dot products with \(e_a,e_b\) have signs minus and plus.

## Upper tests

The first three scalar equations give one at \(0,\pi+t,\pi/2+t\) using respectively V, T, bottom in P,Q,N order, then O, bottom, T and finally bottom, E, \((-L,B)\). At \(u=\pi+w_0-v\) take the actual left arc point, O and W. The sum is one by the center formula. These are the P rotations of normals at \(-v\). For the N rotations at the same normals use O, E and the left arc point. The result is
\[
 1/s+D_0\sin v+C_0\cos v,\quad D_0=A+c^2x-s^2y,\quad C_0=K+q(x+y).
\]
Both coefficients are negative, the derivative is negative even at b (the derivative increases), and the value there exceeds one. For Q rotations one triple from the six vertices works throughout, by checking both ends. For each remaining edge normal \(C,D,G,-F\) use the best vertex separately for each support at each of the three rotations. This exhausts the events by the normal rule in middle.md, since closing by the bottom gives a convex boundary.

## Lower tests

When t is late on both lists, take masses p,z,J at the three isolated tests above, and density \(1/s\) in v at the P arc tests. Split the exact downward magnitude as Z on the left and \(s_G\) on the right. In order the local arrays of angle and force are
\[
\begin{array}{c|c@{\qquad}c|c}
\text{left}&&\text{right}&\\
 t&p(q,c^2)&t&z(s,c)\\
 v&n_v&w_0-v&n_{w_0-v}/s\\
 e&J n_e&e&sp n_e\\
 \pi/2&(sz,0)&\pi/2&(cJ,0)\\
 \pi/2+v&r e_v &\pi&(0,-s_G)\\
 \pi&(0,-Z)&&
\end{array}
\]
Variable rows are densities on \([a,b]\) in v. On the right the sum after e is \(e_G\), and including e gives \(e_D\) by the half-angle identity and p. The whole variable row adds \((w+c_a-c_b,-r(c_a-c_b)+s_b-s_a)\), giving \(e_C\). For a partial row the squared norm is convex as in slope.md, since the speed and acceleration magnitude are \(1/s\) and \(s+(b-a)/2<1\). On the left the sum after e is \(e_F\) by z and the second equation. Including e gives \(e_b\) by J. Starting inside the first variable row gives \(e_v\). On either side further deletions from the suffix after e decrease both coordinate magnitudes. The full sums have equal norm, checked on the left at \((c_a+qp,c^2p-s_a)\).

Without down omit the first row. The right coordinates are bounded by \(c_C,s_G-s_C\) in magnitude. On the left horizontal is at most \(c_a\) and vertical lies between \(Z-s_F\) and \(s_F-s_a\). The corresponding squared norms are below one. For equality the right variable row acts at W and the right e row at V. The left first variable row acts on the arc and the e row at \((-L,B)\). On each side the t row acts at T and all rows after e at the bottom endpoint. Thus each segment and arc has its unit tangent as cumulative force, proving the formula by the projection identity. If either t is early use run3.py as in middle.md since scaled mass is below 2.18.

## Verification

Run **python3 -B verifyband.py**. The function fit uses the contraction test of middle.md for the two angular variables with residuals from band.py. It then uses the same test on the seven linear equations geom (code names V,F for Y,K). The Jacobian columns here are the differences of the affine map at each basis vector and zero. Its derivative is constant in the linear variables. All orders, signs, norm and upper tests above are interval checks in test. The endpoints of this range are verification limits.

For the last endpoint refinements also run **python3 -B extend.py**. This applies the same interval tests to the additional closed intervals reported in the log, with endpoints in millionths.
