# A shortest escape path with reflections allowed

For $497/1000\le k=\tan t\le627/1000$ I obtain the following exact answer. The only numerical work used in the proof is the interval certificate [capverify.py](capverify.py). Notation and the common lower-bound lemma are in [direct.md](direct.md). In particular $R=r+k=1/(sc)$.

## Formula

Use the parameter $h$ and set
$$
 x=(1-Rh)/2,\quad w=c-1+kh,\quad D=2x+w=c-rh,
 \qquad m=\sqrt{(1-rh)^2+(s-h)^2-s^2},\quad n=c-Rh .
$$
Take acute $a,b$ given by
$$
 (1-rh,s-h)=s(\sin a,\cos a)-m(\cos a,-\sin a),
$$
$$
 (D+kh,s-2h)=s(\sin b,\cos b)+n(\cos b,-\sin b).
$$
For the second equality note that the squared norm on the left is $s^2+n^2$. Write
$$
 p=1/2-\cos a,\qquad A=\cos b-k(\sin b-\sin a).
$$
Choose $h$ so that
$$
 Rp+rA+k(\cos a-\cos b)=\sin b,\qquad 0<h<c/R,\quad m>0. \tag{1}
$$
Then
$$
 \boxed{E_{\rm both}=2[x+m+s(b-a)+n]=2[p+cA+s(b-a)].}
$$

Here is a root justification. The signed tangency equations imply
$(1-rh)\sin a+(s-h)\cos a=s$ and $(D+kh)\sin b+(s-2h)\cos b=s$. Differentiating, the coefficients of $a',b'$ are $-m,n$ respectively. Thus $a'<0,b'>0$ for acute angles, since $r>k$. The residual in (1) is $R/2-r\cos a+(r-k)\cos b+\sin a-2\sin b$, strictly decreasing, since every term decreases when $a'<0<b'$ and $r>k$. (Corrected 31 December 2026 after the referee review; the first version printed $R/2-(R+k)\cos a+R\cos b+\sin a-2\sin b$, which differs by $2k(\cos b-\cos a)$. Only the printed formula was wrong: the independent check, `verify/independent/rt2b_cons.py`, solves with the correct residual.) The domain for $m>0$ is an initial interval within $(0,c/R)$ since both $1-rh$ and $s-h$ are positive decreasing there. There the angle $a$ is $\arctan((1-rh)/(s-h))+\arccos(s/\sqrt{s^2+m^2})$, with cosine positive exactly when $1-rh<s$ (equivalently $m<s-h$). This condition cuts out an interval. For $b$ the angle is $\operatorname{atan2}(D+kh,s-2h)-\arctan(n/s)$, lying in $(-\pi/2,\pi)$ as $D+kh>0$. At either acute boundary, its derivative is strictly positive by the same differentiated equation. Thus it can enter and leave the acute interval only once. The program brackets a root in this domain with $0<\cos b<\cos a<s,\ x,w,p,A>0,\ 2a+t>\pi$.

## Construction and upper bound

Use the two upper vertices $(\pm x,h)$ joined by a horizontal segment and lower endpoints $(\pm(x+w),0)$. From the upper right vertex $T$ to the lower right endpoint $E$ the path is the tangent of length $m$, then the circular arc
$$
 C(v)= E+(-D-kh,h-kD)+s(\sin v,\cos v),\qquad a\le v\le b,
$$
then the tangent of length $n$. Indeed the two defining vector identities give $C(a)-T=m(\cos a,-\sin a)$ and $E-C(b)=n(\cos b,-\sin b)$. The other side is the vertical mirror of this piece. Traversal starts at the lower left and ends at the lower right. Its length is the first expression above. Closing by the bottom edge gives a convex boundary, as its tangent angle turns monotonically through a full turn with all corners of turn less than $\pi$. Equivalently the upper graph has nonincreasing slopes from left to right.

Reflection symmetry reduces escape to the ordinary tests $G$. At zero the two top corners and a bottom point give $2x+Rh=1$. At $\pi+t$ use the left bottom endpoint, a bottom point and $T$ respectively to give $D/c+h/s=1$. For $u=t+v,\ a\le v\le b$, evaluate $P,Q,N$ at $E,C(v),(-x,h)$. Relative to $E$ the $Q$ vector is $(\sin v,\cos v)/s$ and $N$ is $(-\sin(t+v),-\cos(t+v))/(sc)$. Substitution gives one.

For a complete check, the only outward normal angles measured clockwise from up for edges or smooth arcs are $v=0,\pi$ and $v\in[a,b]\cup[-b,-a]$. The three possible rotations with a given such normal are
$$
 u=\pi+v,\quad t+v,\quad t-\pi/2+v
$$
modulo $2\pi$. For $v=0,\pi$ the four outstanding tests use a maximum over the four vertices for each support. On each of the five outstanding intervals the code exhibits by enumeration a single choice of the three vertices from those four which gives greater than one at both ends. Sine interpolation covers each interval. Between all these events only fixed vertices support, so $G$ is sinusoidal and its endpoint values suffice. Gaps are shorter than $\pi$ already from the angles for $v=0,\pi$.

## Lower bound

Use the two lists from the common lemma. First suppose $t$ is late on both. For each of the two handednesses use mass $p$ at zero, mass $cA$ at $\pi+t$ and density $s\,dv$ at $t+v,\ a\le v\le b$. Split down equally. Both lists have the same array. Put $d_1=\cos a-\cos b$, $d_2=\sin b-\sin a$, $X=d_1+kd_2$, $Y=kd_1-d_2$. The rows in increasing order are
$$
\begin{array}{c|c}
\text{local angle}&\text{integrated vector}\\\hline
 t&(p+A,r(p+A))\\
 \pi/2-t&(p,kp)\\
 \pi-t-v&(X,Y)\\
 v&(d_1,d_2)\\
 \pi/2&(A,0)\\
 \pi/2+v&k(d_2,-d_1)\\
 \pi&(0,-Rp-rA).
\end{array}
$$
This follows from the rotated normals. In particular row 3 has density $(\sin v+k\cos v,k\sin v-\cos v)$ and row 4 density $(\sin v,\cos v)$. Their order follows from $2a+t>\pi$, and all terms above the horizontal row have positive vertical components.

For a prefix containing down the sum is a suffix of this table. The full sum is $(1,0)$ by definition of $p,A$. Omitting the first row gives norm squared $1-2(p+A)+(p+A)^2/s^2<1$. Omitting the first two gives $(\cos a+X,-\sin a+Y)$ of norm less than one by certification. Omitting the first three gives $(\cos a,-\sin a)$ by (1). A partial row 3 interpolates along a circle of radius $1/c$, as its density is a rotating vector of that norm. Its norm is less than $1/c$ everywhere since the starting norm is at most one and $c+(b-a)<1$. It cannot have an interior maximum above one, since at a stationary point of squared norm the second derivative with angle as parameter is at least $2/c^2-2|\text{sum}|/c>0$. A suffix beginning in row 4 gives exactly $(\cos v,-\sin v)$ by integration. With row 4 fully omitted the sum is $(\cos b,-\sin b)$. Removing row 5 and any initial part of row 6 can only decrease the horizontal coordinate and the absolute vertical coordinate, both strictly bounded by or equal to those at $b$, by (1) and $A>0$.

Without down the first row cannot occur. Thus horizontal component is at most $1-p-A$ and absolute vertical component at most $kp+Y+d_2$, since the only negative contribution has magnitude at most $kd_1<kp$. The sum of squares of these bounds is certified less than one.

This proves length at least total mass. For equality apply the projection sum directly to the constructed path, with common list end at the midpoint of the horizontal top. Use exactly the evaluations from the upper bound and their mirrors. Down is split between the endpoints. On each list the cumulative vectors are $(\cos b,-\sin b)$ on the lower tangent, $(\cos v,-\sin v)$ on the arc, $(\cos a,-\sin a)$ on the upper tangent and $(1,0)$ on top. They are the unit backward tangents in outward coordinates. Hence the weighted sum is both length and total mass. This also verifies the second length expression without needing a limiting argument.

If $t$ is early on at least one side, call that side left, permissible because both handednesses are tested. Use masses $p_0,q_0$ at zero and $\pi$ and $u_0,v_0$ on their mirrors. In the table [capweights.json](capweights.json), indices 0,1,7,8 are these masses, the last entry is the left down split $T$, and all remaining entries are zero. Units are $10^{-7}$, with linear interpolation on $.495,.500,\ldots,.630$. Use the first row of each pair if $t$ is early on the right, the second otherwise. For the left list set $(a_0,b_0,d_0,e_0,J)=(p_0,u_0,q_0,v_0,T)$, for the right $(u_0,p_0,v_0,q_0,R(p_0+u_0)-T)$. The vectors are
$$
 (a_0,ra_0), (b_0,kb_0),(d_0,-kd_0),(e_0,-re_0),(0,-J)
$$
at $t,\pi/2-t,\pi/2+t,\pi-t,\pi$. If $t$ is early, any interval containing down starts at the first entry. If late, an interval containing the first entry must include down. The code checks all remaining intervals have norm strictly less than the sum of the four masses divided by the claimed length. This completes all orders.

## Reproduction

Run **python3 -B capverify.py**. See [cap.log](cap.log) for the accepted box counts by thousandth. Arithmetic and adaptive subdivision are as described in [direct.md](direct.md). In the code the name A denotes $A$ (the mass at $\pi+t$ is $cA$). For root brackets the interval operations on the entire bracket ensure all radicands and denominators used are valid there and that the angles are acute. The endpoint signs are checked by exact interval comparisons.


## Extension below $k=.497$

A further exact interval is $.46822\le k\le.497$. Define $k_s$ by $d=0$ in the following sloping construction. The verified bounds are
$$
 .49649901103<k_s<.49649901105.
$$
Use the first formula of this report unchanged from $k_s$ up to .627. From .46822 to $k_s$ use the following modification.

Put $C=\cos(2t),S_2=\sin(2t)$. First determine $a,b$ by
$$
 \sin b+k\cos b=S_2+k/2,\qquad
 \cos a-k\sin a=\cos b-k\sin b+1/2-2s^2,
 \qquad \pi/2-t<a<b<\pi/2. \tag{2}
$$
Indeed the left sides are strictly decreasing here. Explicitly, if $v=c(S_2+k/2)$, use $(\sin(b+t),\cos(b+t))=(v,-\sqrt{1-v^2})$. For $a+t$ take its cosine to be $c$ times the second right side and its sine positive. The code verifies the angles. These equations are equivalent to the same equation (1) as before together with $p+A=2s^2$, using the same definitions of $p,A$.

Find $h,d$ from the two linear equations
$$
 (1-rh+dC)\sin a+(s-h+kdC)\cos a=s,
$$
$$
 [c+(k-r)h+d(C-kS_2)]\sin b+
 [s-2h+d(kC+S_2)]\cos b=s .
$$
Now set
$$
 x=(1-Rh-d(C-kS_2))/2,\quad
 w=c-rh-2x,\quad X=x+dC,\quad H=h-dS_2,\quad D=X+x+w .
$$
Join the top corner $(x,h)$ to $(X,H)$ by a segment of length $d$ inclined at $-2t$. From $(X,H)$ use the same arc construction as before with endpoint $E=(x+w,0)$, replacing $h$ in the circle center by $H$ and using the new $D$. Its tangent lengths are
$$
 m=-(2X+kH)\cos a+kD\sin a,\quad
 n=(D+kH)\cos b-(kD-H)\sin b.
$$
The linear equations are the normal components of the two tangencies, and the displayed lengths give the tangential components. Mirror the construction across the vertical axis and join by the top segment. Then
$$
 \boxed{E_{\rm both}=2[x+d+m+s(b-a)+n]=2[p+cA+s(b-a)].}
$$

### Proof of the extension

Run **python3 -B slverify.py**. The functions **form** and **checksl** in [slverify.py](slverify.py) certify on $[.46822,.497]$ that the linear system is nonsingular (division by a positive interval), $x,h,w,H,m,n,p,A$ are positive, and all the stated angle inequalities and $2a+t>\pi$ hold. Using pairs of intervals for value and derivative, **Jet** implements the sum, product, quotient and square root rules. It proves $d'<0$. The signs at the bracket endpoints are checked, so use the construction precisely on the side where $d\ge0$.

The upper graph is concave because $2t<\pi/2-t<a$. At zero use $(X,H),(-x,h)$ and a bottom point to get $2x+Rh+d(C-kS_2)=1$. At $\pi+t$ use the left bottom endpoint, a bottom point and $(x,h)$ to get one. At $t+v$ on the arc use $E,C(v),(-X,H)$ where $C(v)$ here denotes the point on the modified circle. The calculation is unchanged. The same endpoint checks as above now use the six vertices, adding $(\pm X,H)$, and the six extra rotations from the two new normals $v=\pm2t$. The code tests them all.

For both $t$ late use exactly the previous measure, now with $p+A=2s^2$. This makes the suffix skipping row 1 equal to $(C,-S_2)$, of norm one as required on the new segment. The remaining bounds use the same calculations. For row 3 use distance to the nearer endpoint of the circle piece, so the weaker check $c+(b-a)/2<1$ suffices. The active tests assign the row 2 and 3 forces to the new lower corner on each side, the row 1 forces to the upper one. Hence the weighted equality again verifies the length. For at least one $t$ early replace the two auxiliary rows $(p_0,q_0,u_0,v_0,T)$ by $(291,163,291,163,745)/1000$ and $(314,0,292,269,720)/1000$ in the same order. These pass the identical interval enumeration.

Finally on $[.496,.497]$ the original construction and all its checks except the sign of $2s^2-p-A$ are verified by the **bridge** call. Its parameters vary continuously by the strict derivative of (1). If that sign vanishes for the original construction, (2) must hold, and the two linear equations then have the solution with $d=0$. Hence the sign cannot vanish above $k_s$. It is positive at .497 by the first certificate, so the original lower bound works down to $k_s$ by continuity. At the crossing the sloping solution with $d=0$ has the original tangencies and satisfies (1), so the constructions agree. This proves the extension. Box counts and transition output are in [sl.log](sl.log).


The final extension from .469 down to .46822 uses exactly the same checks, called by **ends.py**. See [ends.log](ends.log).
