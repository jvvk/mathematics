# Further reflection intervals

Use the scaled convention and notation of thin.md. The following extends S. The answers are in natural units. This proof uses reflect.py, transitions.py and run3.py. Mode numbers identify formulas in the code.

|k interval|Mode|
|---|---|
|.278 to \(k_{01}\)|0 (same as S)|
|\(k_{01}\) to \(k_{12}\)|1|
|\(k_{12}\) to \(k_{23}\)|2|
|\(k_{23}\) to .35274|3|
|.38026 to \(k_{45}\)|4|
|\(k_{45}\) to \(k_{56}\)|5|
|\(k_{56}\) to \(k_{67}\)|6|
|\(k_{67}\) to \(k_{78}\) (see caps.md)|7|

The transition parameters, each within \(10^{-8}\) of the following numbers, are defined below.
\[
 k_{01}\simeq .27827583,\quad k_{12}\simeq .28625583,\quad
 k_{23}\simeq .34719009,\quad k_{67}\simeq .46789913.
\]

## Modes 0 through 4

Use endpoints \(O=(-x,0), E=(x,0)\) and mirror the right half. Put
\[
 e=\pi/2-t,\quad b=e-\arcsin u,\quad w=\sqrt{1-u^2},
 \quad g=e+\arcsin u\quad(m\ne4).
\]
For mode 4, \(g\) is a separate acute angle. Let
\[
 F=(X,H)=E-n e_g,\quad h=(1-s(cX+sH))/c^2,\quad T=(0,h).
\]
Use the following prescriptions for x and n, with free variables shown. The interval algorithm enc encloses the required roots.
\[
\begin{array}{c|c|c|c}
 m&\text{variables}& n&x\\\hline
0&u&0&1/(2cw)\\
1&u,n&n&(1-2nuw)/(2cw)\\
2&u&u/[w(1+w)]&(1-nu)/(2c)\\
3&u,n&n&(1+n\cos(g+t))/(2c)\\
4&u,n,c_g&n&(1+n\cos(g+t))/(2c)
\end{array}
\]
Use L and M of S in thin.md, with y=x, except in mode 4 replace M by
\[
 M=(-cD-s^2X,sD-qX),\quad D=cx+sH.
\]
Use the first tangent angle d from T to M as before. In 0,1,2 use the same switch a as in S. In 3,4 put \(a=b\). From T take the tangent, then M on \([d,a]\), the common tangent and L on \([a,b]\) if \(a<b\), then the tangent from the last circle to F and the segment FE. Both radii are one. Denote the last center by C, equal to L for modes 0–2 and M for 3–4 (use L at the 2–3 boundary for mode 2). The terminal tangency equation is
\[
 (F-C)\cdot n_b=1.\tag{1}
\]
In 0–2 this holds by the table, since its left side is \(2cxw+2nuw\). The signs of the tangent lengths and all angle orders are checked, including \(t<d\le a\le b<e<g<\pi/2\). At zero final length in mode 0, g is unused.

Define
\[
 U=\cos(d-t)-\cos(a-t),\qquad V=\sin(a-t)-\sin(d-t),
\]
\[
 Y=cU+\cos(a+2t)-\cos(b+2t),\quad
 p=(\sin a-cV+\iota sU)/c^2,\quad
 J=(\cos b-qp-Y-\iota sV)/(2c),
\]
where \(\iota=1\) in mode 4 and 0 otherwise. Use the following equations.
* Mode 0 requires \(J=0\).
* Mode 1 requires \(J=0\) and \(J=2u-sp\).
* Mode 2 requires \(J=2u-sp\).
* Mode 3 requires \(J=2u-sp\) and (1).
* Mode 4 requires (1), \(c_g=cJ+cU\), and \(s_g=p+sJ+cV\).

The exact answer is
\[
 \boxed{E_{\rm both}=2q(p+J+b-d).}
\]

### Upper tests

At 0 use F,T,O to give one. At \(t+\pi/2\) use E,E and the mirror of F to give \(cx+cX+sH\), equal to one in 2–4, greater in 0 and at least one in 1. Use the circle table in thin.md for \([d,b]\). In mode 4 change the P point at \(\pi+v\) to the mirror of F, giving exactly the new center M. All arc tests of Q and N follow by dominance of the appropriate circle projections. Specifically in 0–2 this is as in S. In 3, M dominates L by the checks at d,b and sine interpolation, so the same argument works. In 4, M dominates L and both Q circles by the endpoint tests in assess and sine interpolation. These evaluations give equality on each active arc.

Here and in modes 6–7 the remaining verification uses the following elementary rule. Closing the path by the bottom edge gives a convex boundary since the upper graph has decreasing slopes. A normal at clockwise angle v from up occurs for N,Q,P respectively at
\[
 \pi+v,\quad t+v,\quad t-\pi/2+v.
\]
One need only check these rotations for edges and arc normals, since in gaps the supports are fixed vertices. Gaps are shorter than \(\pi\) already from the bottom normal. Besides the cases above, check \(\pi+t\) and all three rotations for \(v=\pm g\) when the final segment exists. For both arc signs check P rotations over the entire interval. The function assess uses the best of the displayed vertices (T, the pair F and its mirror, and both endpoints) for each support at isolated tests. On each remaining arc interval a single triple from those vertices suffices at both ends, by enumeration. Sine interpolation completes each interval. Reflection symmetry gives both sets of tests.

### Sharp forces when both t late

Use masses p at zero, J at \(t+\pi/2\), and unit densities on the M and L tests (respectively \(\pi+v\) and \(\pi-v\) over the stated spans). Include all their mirrors. Split exact down equally as \(p+sJ\) on each side. The identical arrays on each list consist of
* \(p(q,c^2)\) at t,
* \(s(c_{v-t},s_{v-t})\) for \(d\le v\le a\), at local angle \(\pi/2+t-v\),
* \(n_v\) on \([d,b]\),
* \((sp+J)n_e\) at e, then \((cJ,0)\) at \(\pi/2\),
* the three downward densities from S, then exact down.

The second row precedes the third in 0–3 since \(2d>\pi/2+t\). In 4 it comes between the third row and e since \(2b<\pi/2+t\) and \(d>2t\) (the latter check is added in assess). The sum strictly after b is \(e_b\), by the equations defining p and J, using the integrals from thin.md. Along the third row the suffix is therefore \(e_v\). In 1–3 deleting the row at e from \(e_b\) gives \(e_g\) because \(sp+J=2u\). In 0 it gives a norm at most one by \(sp\le2u\). In 4 after deleting the intervening second row and the row at e one obtains \(e_g\) by the two g equations. After this the horizontal and absolute vertical coordinates are nonincreasing as more terms are deleted.

For partial inclusion of the second row in 0–3 add a vector of length \(2s\sin(l/2)\) to \(e_d\), where l is the angular span added starting at v=d. Its angle from up is \(\pi/2+t-d-l/2\), so the bound follows as in D1. In 4 partial deletion of this row from \(e_b\) subtracts a vector of this same length at local angle \(\pi/2+t-b+l/2\). Its projection along \(e_b\) is its length times \(\sin(\pi/2+t-2b+l/2)\), at least its length times \(s\sin(l/2)\), again sufficient. The full sum is horizontal by symmetry and has length \(c_d+qp+(1-\iota)sV<1\).

Without down bound horizontal by \(c_d+(1-\iota)sV\), positive vertical by \(s_b-s_d+sU+s^2p+sJ\), and negative magnitude by \(s_b-c^2p+sU\), by summing rows other than the first. The code checks both squared norms. For equality the second row acts at T in 0–3 and F in 4. The row at e acts at F. All later rows act at E on the right, with the mirrored assignments on the left. Thus there are unit backward tangents on all pieces as in thin.md, proving the length identity.

## Modes 6 and 7

Now F lies above the arc. Take top corners \((\pm z,h)\), coincident in mode 6, connected horizontally in mode 7. From the right corner travel distance r along \(e_d\) to \(F=(X,H)\), take the tangent of length l to the arc
\[
 (-X-kH,H-kD)+n_v/c,\qquad a\le v\le b,
\]
and the final tangent of length n to \(E=(x,0)\). Mirror for the left half. Choose the following parameters, with unknowns \(c_b,c_d\) in 6 and \(c_b\) alone in 7, where \(d=2t\). All angles are acute.
\[
 p=s_d/c^2,\quad c_a=(c_d-qp)/2,\quad J=(c_b-k(s_b-s_a))/c,
\]
\[
 n=\frac{c_b}{c(1+s_b)},\quad H=c^2(k/c-n),\quad D=1/c-kH,\quad
 l=(kD-c_a/c)/s_a,\quad X=(s_a/c-lc_a-kH)/2,\quad x=D-X,
\]
\[
 r=(1-2qX-H)/(c^2s_d-qc_d),\quad z=X-rc_d,\quad h=H+rs_d.
\]
Require \(p+sJ+k(c_a-c_b)=s_b\), and in mode 6 require \(z=0\). Then
\[
 \boxed{E_{\rm both}=2q(p+J+(b-a)/c).}
\]
The displacements to and from the circle are verified directly by substitution. The test at zero uses F, the left top corner and a bottom endpoint. At \(t+\pi/2\) use E,E and the mirror of F. Both give one. At \(t+v\) over the arc use E, the arc point and the mirror of F, giving one identically. Use the same remaining normal checks as above for \(\pi+t\), edge angles \(\pm d\), also 0 in mode 7, and both signs of the arcs excluding the already covered Q row. The six vertices used are both endpoints, top corners and the two F points.

Use the same masses p and J as in the preceding proof, with density \(1/c\) at \(t+v\) on the arc instead of the other bands. Include mirrors. Split exact down equally. The identical ordered arrays are now
\[
\begin{array}{c|c}
 t&p(q,c^2)\\
 e&(sp+J)n_e\\
 \pi-t-v&(\sin v+k\cos v,k\sin v-\cos v)\\
 v&n_v\\
 \pi/2&(cJ,0)\\
 \pi/2+v&k(c_v,-s_v)\\
 \pi&(0,-p-sJ).
\end{array}
\]
The order follows from \(2a+t>\pi\) and \(e<a<b<\pi/2\). After the fourth row the sum is \(e_b\), reducing in both coordinate magnitudes if terms are further removed. Starting within the fourth row gives \(e_v\). Adding the third row to \(e_a\) gives
\[
 (2c_a-cJ,-s_a+Y),\qquad Y=k(c_a-c_b)-(s_b-s_a),
\]
of norm less than one. A partial addition from a through \(a+l'\) gives norm at most one iff
\[
 \sin(l'/2)\le c\sin(2a+t-\pi+l'/2)
\]
by integrating the rotating vector and squaring. For \(l'>0\) divide by \(\sin(l'/2)\). The right side then decreases with \(l'\), so the full row check suffices. Adding the second row yields \(e_d\). The full sum is horizontal of magnitude \(c_d+qp\), at most one in 6 and one in 7. Without down the first row is absent. Horizontal is at most \(c_d\), vertical between \(-k(c_a-c_b)\) and \(s^2p+sJ+Y+s_b-s_a\), giving the two checked inequalities. For equality the first row acts at the top corner, the next two at F, then the arc and endpoint forces as above. This proves the length.

## Finite details and switches

As in thin.md all remaining orders are covered by orders.py, here with 2.18 in place of 2.3 on \([.28,.47]\). On the overlap with \([0,.28]\) one may use the earlier 2.3 bound. The stated scaled lengths are less than 2.18 by assess.

Run **python3 -B run3.py**. It verifies all boxes, including the small transition windows. In reflect.py, fun returns the residuals listed in the formulas (K denotes \(2u-sp\)). The sign checks and norm bounds are in assess. For existence, enc chooses a floating center and inverse matrix rounded to the integer scale. Denote them by y and M. It bounds \(-Mf(k,y)\) by evaluation at the midpoint plus the interval derivative times the displacement in k. Take box radius twice the maximum component bound plus \(10^{-11}\). On this box \(B=I-Mf_v\) has every absolute row sum below 1/2, as verified. Hence the iteration \(v\mapsto v-Mf(k,v)\) contracts and maps the box into its interior. Invertibility of M follows from the same norm test, giving a true zero in the returned image enclosure. Jet here applies ordinary chain rules, with one independent coordinate at a time. Any choice satisfying the checks suffices by the two bounds.

For each window in transitions.py, one contraction on the whole window for each of its two modes gives continuous roots there. Differentiating, \(v'=-Mf_k+Bv'\). Start with the cube of twice the bound on the first term and refine six times by this equation. The signs in parameter are checked strictly decreasing in the first mode and strictly increasing in the next. The endpoint roots used for sign tests are enclosed inside the corresponding window boxes. The only inequalities deferred to these signs are the following pairs.
* 0 to 1 uses \(2u-sp\) and n. At zero of the first, mode 1 holds with \(n=0\). The final corner starts when the suffix omitting the e row reaches norm one.
* 1 to 2 uses \(2cx+nu-1\) and J. The test with P down becomes tight. Solving the first equality with (1) gives \(n=u/[w(1+w)]\), as in mode 2.
* 2 to 3 uses \(c_a-c_b\) and \((M-L)\cdot n_b\). The L arc shrinks to zero. At the common tangent the center projections agree, so (1) still holds with M.
* 6 to 7 uses \(1-c_d-qp\) and z. The first equality forces \(d=2t\) since \(qp=k\sin d\), so the top segment can start.

In each case the code checks that the transferred root lies in the next contraction box. Thus the two sign changes coincide. On either side the inequalities just proved select the valid construction. No shape transition is claimed at the outer limits of the verified intervals.

## Filling .404 to .4069 with two arcs of different radii

Extend mode 4 to \(k_{45}\), then use mode 5 through \(k_{56}\), and extend mode 6 down to \(k_{56}\). The switch brackets are
\[
 .404206922<k_{45}<.404206924,\qquad
 .406680922<k_{56}<.406680924.
\]
Run **python3 -B fill.py**. Function combined in combined.py uses acute a,b for the **lower** arc and d,j for the **upper** arc (j has cosine and sine ce,se in the code).

Use variables \(c_a,c_b\). Take exactly the mode 6 formulas for \(n,H,D,l,X,x\), hence the same lower arc from F to E with its two tangents. Put \(h=(1-s(cX+sH))/c^2\) and take M of mode 4. The upper half from T to F consists of tangents to M and its unit arc on \([d,j]\). Impose the tangent equation with negative derivative for T and positive for F, so both tangent lengths are positive. Put
\[
 U=\cos(d-t)-\cos(j-t),\quad V=\sin(j-t)-\sin(d-t),
\quad p=(s_j-cV+sU)/c^2,\quad J=(c_b-k(s_b-s_a)-cU)/c .
\]
Solve
\[
 p+sJ+k(c_a-c_b)+cV=s_b,\qquad qp+2c_a+sV=c_j+cU.
\]
Then the answer is
\[
 \boxed{E_{\rm both}=2q[p+J+j-d+(b-a)/c].}
\]

Both isolated active tests are as in mode 6. Apply the upper arc checks of mode 4 and the lower arc checks of mode 6, with no intervening edges except those whose normals are arc endpoints. For both t late use the p and J tests as before, unit density for M and density \(1/c\) for the lower Q arc, with mirrors. The arrays simply combine. In order they are the t row, \(n_v\) on \([d,j]\), the P density from M with total \((sV,sU)\), the e row, then the mode 6 rows after e, with additional downward Q contribution \(c(s_{v-t},-c_{v-t})\) for \(d\le v\le j\). This order uses \(2j<\pi/2+t, d>2t,2a+t>\pi\).

After the lower \(n_v\) band the sum is \(e_b\) by the first equation and J. The next calculation going backwards, through the lower band and its N contribution, is as in mode 6. Here \(c\sin(2a+t-\pi)>b-a\) certifies the partial-band inequality directly (\(2a+t-\pi+(b-a)/2<t\)). Adding e and the P contribution from M gives \(e_j\) by the second equation and p. Partial removals of that P contribution are as in mode 4. The upper band takes the suffix to \(e_d\) and the full sum is horizontal. Without down use horizontal bound \(c_d\), positive vertical bound \(s_j-s_d+sU+s^2p+sJ+k(c_a-c_b)\) and negative magnitude \(s_b-p-sJ\). This proves the norm bounds. The equality assignments are the same as for the two separate arc constructions; in particular all contributions between the upper band and the lower band act at F.

For the first switch, the deferred test in 4 is Q at g with N at the mirror of F and P at E. Its excess is \(c[(2X+kH)\sin g+k(X+x)\cos g]-1\). It decreases through zero as \(c_a-c_b\) increases through zero in 5. When \(a=b\) mode 5 has a straight FE of length \(l+n\), and setting \(g=a,u=\cos(j+t)\) gives exactly mode 4 (use the two lower suffix equations to recover the g equations). For the second switch \(c_d-c_j\) decreases through zero in 5. The deferred test in 6 is N at d with P at the mirror of F and Q at O. Its excess is \((T-M)\cdot n_d-1\), increasing through zero. At \(d=j\) mode 5 has a straight TF along \(e_d\). Then \(U=V=0\) and its equations are precisely those of mode 6. As before fill.py checks endpoint signs, derivatives, and inclusion of the transferred roots. For the receiving system it also verifies contraction with the same center and 100 times the original radius, to make room for the interval evaluation of the transfer. This contains the smaller contraction box. Thus the two checks at each change have the same zero.

For the last endpoint refinements also run **python3 -B extend.py**. This applies the same interval tests to the additional closed intervals reported in the log, with endpoints in millionths.
