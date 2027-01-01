# Reflected tests at the two ends of the round 2 cap

Here I extend the cap calculation a short way on either side. The following proves all results used on the new intervals. Use natural coordinates and the normals of slope.md. Write \(r=1/k,R=k+r\).

## Common prescription

On \([.627,.66156]\) take \(d=0\). On the tiny lower extension \([k_{78},.46822]\) use \(d>0\), with \(.46821319246<k_{78}<.46821319247\) defined below. Put \(C=\cos(2t), S=\sin(2t)\) and
\[
 x=(1-Rh-d(C-kS))/2,\qquad w=c-rh-2x,\quad
 X=x+dC,\quad H=h-dS,\quad D=X+x+w .
\]
Use top corners \((\pm x,h)\) joined horizontally. Go distance d from the right corner to \(F=(X,H)\). Take the upper tangent of length m to the circle arc
\[
 (-X-kH,H-kD)+s(\sin v,\cos v),\qquad a\le v\le b
\]
and the lower tangent of length n to \(E=(x+w,0)\). Mirror the half for the other side. The geometry requires
\[
 (2X+kH,kD)=s(\sin a,\cos a)-m(\cos a,-\sin a),\quad
 (D+kH,kD-H)=s(\sin b,\cos b)+n(\cos b,-\sin b).
\]
Write \(p=1/2-\cos a,A=\cos b-k(\sin b-\sin a)\), and require
\[
 Rp+rA+k(\cos a-\cos b)=\sin b.\tag{1}
\]
The answer is
\[
 \boxed{E_{\rm both}=2[p+cA+s(b-a)].}
\]

For \(d=0\) solve (1) in h. The two vectors on the left above simplify to \((1-rh,s-h),(c+(k-r)h,s-2h)\). Take m as the positive square root of the first squared norm minus \(s^2\) and \(n=c-Rh\) (squaring verifies the second identity for n). Function fun in cap3.py solves the vector equations by inversion. For each interval solve brackets a root by opposite signs with the mean value theorem in k. The domain is verified over the bracket. Take any of the certified roots. The negative h derivative of the residual on the bracket is certified by the positive denominator in the expression for dh. This also allows the implicit derivative there. The mean value check on the length uses the midpoint h bracket inside the full bracket and
\[
 L'=2[p'+cA'-kc^3A+c^3(b-a)+s((\cos a)'/\sin a-(\cos b)'/\sin b)].
\]
It verifies \(L<B(k)=.95139+.39(k-.662)\).

For the lower extension require \(p+A=2s^2\). Together with (1) this gives
\[
 \sin b+k\cos b=S+k/2,\qquad
 \cos a-k\sin a=\cos b-k\sin b+1/2-2s^2 .
\]
Take \(\pi/2-t<a<b<\pi/2\); the left sides are strictly decreasing there. Function form in edge.py solves by angle addition and positive square roots. Solve the normal components of the two vector equations for h,d. Explicitly,
\[
 (r\sin a+\cos a)h-C(\sin a+k\cos a)d=\sin a+s\cos a-s,
\]
\[
 [(r-k)\sin b+2\cos b]h-[(C-kS)\sin b+(kC+S)\cos b]d=c\sin b+s\cos b-s .
\]
The tangential components determine m,n. The code verifies the nonzero determinant and all strict length, mass and angle tests except for A at its threshold.

## Verification

The test at zero uses F, the left top corner and a bottom endpoint. At \(\pi+t\) use the left endpoint, a bottom endpoint, and the right top corner. The values are \(2x+Rh+d(C-kS)=1\) and \((2x+w)/c+h/s=1\). At \(t+v\) on the arc use E, the arc point and the mirror of F. Substitution gives one. The upper graph is concave since \(2t<\pi/2-t<a<b<\pi/2\) here (on the upper extension only \(\pi/2-t<a\) is needed). Use the normal tests of middle.md. Check the remaining rotations for normals \(0,\pi\), also \(\pm2t\) if d is positive, and both signs of the arcs except the active Q tests. This is the vertex and fixed-triple enumeration at the end of each verifier.

For both t late use masses \(p,cA\) at \(0,\pi+t\) and density s at \(t+v\) over the arc, together with mirrors. Split down equally. Set \(D_1=\cos a-\cos b,D_2=\sin b-\sin a, Y=kD_1-D_2\). The two identical local arrays are
\[
 (p+A,r(p+A)),\ (p,kp),\ (D_1+kD_2,Y),\
 (D_1,D_2),\ (A,0),\ k(D_2,-D_1),\ (0,-Rp-rA).
\]
The angles are \(t,\pi/2-t,\pi-t-v,v,\pi/2,\pi/2+v,\pi\), in order by \(2a+t>\pi\). The third and fourth rows have the same densities as those in modes 6 and 7. The full sum is \((1,0)\). Omitting the first gives squared norm \(1-2(p+A)+(p+A)^2/s^2\le1\), with vector \((C,-S)\) when d is positive. Omitting the next too gives \((\cos a+D_1+kD_2,-\sin a+Y)\), of norm below one. After the third row one gets \(e_a\) by (1). Partial additions of the third row are controlled by the same integrated sine inequality proved in middle.md. In the fourth row one gets \(e_v\) and after it \(e_b\); subsequent omissions reduce both coordinate magnitudes. Without down bound horizontal by \(1-p-A\) and absolute vertical by \(kp+Y+D_2\), since \(kD_1<kp\). Both codes check the squared bound. For equality the first force acts at the top corner, rows two and three at F, row four on the arc, and the rest at the endpoint. With common list end at the top midpoint the cumulative sums are precisely the unit outward tangents. The projection identity proves the length.

For the lower extension any t early is handled by run3.py as the scaled length is below 2.18. The switch \(k_{78}\) from mode 7 of middle.md is where its J vanishes, equivalently where the present A vanishes. In fact the angle equations in mode 7 with J zero give the displayed pair above, since its normalized p times \(sc\) is \(2s^2\). Their roots are unique in the stated domain. On the small transition box edge.py checks that J decreases through zero by the derivative enclosure of middle.md, and A increases through zero by direct differentiation. Hence the signs select the two constructions, whose values agree at the switch. The active isolated test changes from P down to Q down. The check uses no assumption of continuity of the minimizing paths.

For the upper extension any t early is handled by the **middle f array** in high.md, with these changes. Mirror so the smaller early infimum is on the left. Use its tangent f up to .18432. For larger f use .18432 in the array. On this last boundary the z weight is zero by verification, and both near-up directions are late. The first left angle that must be present with down is now t, the third entry. Since the second is zero, the same interval enumeration applies. Use near.py --cap, with cap3.json. The rectangle is \([.627,.66156]\times[0,.18432]\). Replace the second factor \(\sqrt{1+k^2/9}\) in the Bernstein norm bound by \(1/B(k)\). Its lower bound is \((2B(k_0)-B(k))/B(k_0)^2\), with denominator rounded up. In the code L is \(10^8 B\), so the factor is bounded below by g divided by \(10^6 d\). Degrees, positive signs, and rounding protection are unchanged. The 22 accepted rectangles prove a strict bound above the cap length for these orders.

Run **python3 -B cap3.py**, **python3 -B near.py --cap**, and **python3 -B edge.py**. The upper-root formulas and the two edge enumerations in these programs adapt round 2's capverify.py and slverify.py.
