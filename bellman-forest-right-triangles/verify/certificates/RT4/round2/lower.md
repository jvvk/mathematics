# Direct escape below 30 degrees

Use the notation, ordering lemma, normal convention, and integer intervals in [direct.md](direct.md). This proof establishes the interval $.5203\le k\le 1/\sqrt3$. There is one crossing $k_c$ with
$$
 .558464244842528<k_c<.558464248657226 .
$$
The smaller-angle branch is asymmetric. The larger-angle branch is a centrally symmetric polygonal zigzag. All finite tests are in [asym.py](asym.py), [asrun.py](asrun.py), [crossover.py](crossover.py), and [round1/near30.py](../round1/near30.py).

## The asymmetric branch

For $.5203\le k\le .564$ define $C_k$ as follows. Use four acute angles $\gamma,\lambda,\alpha,\beta$ and abbreviate their cosines by $G,L,A,B$ and their sines by $g,l,a,b$, respectively. The other six unknowns are $p,h,D,m,n,y$. Set $x=hG/g$. Solve
$$
 B=k(b-a),\quad L=G+p+A,\quad
 l=rp+k(A-B)-(b-a)-g,\quad l=a-kp-rG,
$$
$$
 x+yL+r(h-yl)=c,\quad yL+rh+k(h-yl)=1,
$$
$$
 -kh+sa-mA=yL,\quad -kD+sA+ma=-yl,\quad
 D+kh=sb+nB,\quad h-kD=nb-sB. \tag{1}
$$
Take the solution certified in **enclose**, or any solution satisfying all the strict tests of **cap**. The tests are justified below and the value is independent of such a choice. In particular $0<B<A<G<s,\ 0<l<s,\ h>yl,\ n,m,p,D,y>0$, and $\gamma+\alpha+t>\pi$. Then
$$
 C_k=p+cG+s(\beta-\alpha).
$$

From the origin go straight to $V=(x,h)$, then to $T=V+y(L,-l)$. Put $E=(x+D,0)$ and
$$
 U(v)=E+(-D-kh,h-kD)+s(\sin v,\cos v).
$$
Go from $T$ to $U(\alpha)$ by a tangent of length $m$, follow the arc to $U(\beta)$, then the tangent of length $n$ to $E$. These displacements follow from the last four equations of (1). The upper chain is concave as a graph since its tangent slopes decrease. Close by the bottom edge to see all supporting directions.

At zero use $T,V,E$ in $P,Q,N$ order. At $\pi+t$ use the origin, $E,T$. Both tests give one by the middle two equations. For $u=t+v$ with $\alpha\le v\le\beta$, use $E,U(v),V$, giving one by substitution. The remaining edge and arc normal angles clockwise from up are covered by $v=\pi,-\gamma,\lambda$ and $[\alpha,\beta]$. Each needs the three rotations $\pi+v,t+v,t-\pi/2+v$. At $t+\pi/2$ use the origin, $E,V$, giving $D/s+h/c>1$. For the other isolated tests **cap** maximizes each support over the four vertices $0,V,T,E$ and verifies a strict lower bound. For each of the two remaining arc intervals a single triple from those vertices gives greater than one at both ends, as checked by enumeration. Sine interpolation finishes, both there and on the intervening intervals of fixed supports. Gaps are less than $\pi$ already from the three bottom tests.

### Lower bound if both lists have $t$ late

Use masses $p,cG$ at zero and $\pi+t$ and density $s\,dv$ at $t+v,\alpha\le v\le\beta$. Split down into $g$ on the left and $Z=Rp+rG-g=b-k(A-B)$ on the right (by (1)). The array in increasing local angle on the left is
$$
 (p,rp),\quad (A,Y),\quad (G,0),\quad(0,-g),\qquad
 Y=k(A-B)-(b-a).
$$
The angles are $t,\pi-t-v,\pi/2,\pi$. The second row has density $(\sin v+k\cos v,k\sin v-\cos v)$, integrating horizontally to $A-B+k(b-a)=A$. The right array is
$$
 (G,rG),\quad(p,kp),\quad(A-B,b-a),\quad
 k(b-a,B-A),\quad(0,-Z)
$$
at $t,\pi/2-t,v,\pi/2+v,\pi$. The first entry of each list is forbidden without down. Thus without down the two squared norms are at most
$$
 (G+A)^2+Y^2,\qquad (p+A)^2+(pk+b-a)^2,
$$
using $kA<pk$. Both bounds are strictly below one.

With down, the full left and right sums are $(L,l)$ and $(L,-l)$. On the left omit the first row to get $(G+A,Y-g)$ of norm less than one. Omitting also the band gives $(G,-g)$. Between these two sums we trace part of a circle of radius $1/c$ by integrating the rotating density. All points have norm less than $1/c$ by distance to the nearer endpoint since $c+(\beta-\alpha)/2<1$. Squared norm along this circle has second derivative at least $2/c^2-2|\text{sum}|/c>0$ in the angle parameter. Thus the endpoints suffice. Down alone is also admissible.

On the right omit the first row to get $(p+A,pk-a)$ of norm less than one. Omit the second as well for $(A,-a)$. Beginning inside the third row gives $(\cos v,-\sin v)$ by direct integration up to $\beta$. Starting later reduces both horizontal and absolute vertical coordinates from those at $\beta$, since $Z>0$. This proves the bound $C_k$ in this order class.

The length of the construction is exactly $C_k$. Use $V$ as list end. The listed evaluations of the active tests put vectors at points of the constructed path in the order just given, splitting down between the endpoints. On the left the cumulative vector is $(G,-g)$ along the single edge. On the right it runs through $(B,-b)$ on the lower tangent, $(\cos v,-\sin v)$ along the arc, $(A,-a)$ on the upper tangent, and $(L,-l)$ on the top segment. These are unit backward tangents. Summation by parts gives the length. Moreover, the same comparison applies between any two solutions obeying the strict tests. The weighted lower bound of one applies to the other's chain directly, since the chain with left and right endpoints at down and common vertex $V$ has the suffix property. Thus their values agree.

### Certifying the system

The coordinates used in **system** are $G,l,A,B,p,h,D,m,n,y$ and the remaining trigonometric coordinates are positive square roots. Let $F$ be the ten residuals in the order shown, taking the ninth residual as $-D-kh+sb+nB$. The code gives the Jacobian by termwise differentiation. With a floating proposal rounded to an exact center $z_0$ and matrix $M$, **enclose** uses a box of radius $\rho=25\,\mathrm{width}(k)+10^{-11}$ in maximum norm. On that box, it checks every absolute row sum $e_i$ of $I-MF_z$ is less than $1/2$ and
$$
 |(MF(k,z_0))_i|+e_i\rho<\rho.
$$
Hence $z\mapsto z-MF(k,z)$ is a contraction mapping the box strictly into itself. The Jacobian product is invertible by the row bound so $M$ is invertible. Iterating gives a unique zero in the box, and the checked displacement intervals enclose it. All of this uses exact interval arithmetic including on the proposed center and matrix.

For $k\ge .556$ the derivative satisfies $z'=-MF_k+(I-MF_z)z'$. Interval evaluation on the cube $[-10,10]^{10}$ maps this cube inside itself, so the resulting intervals enclose the unique solution. Differentiating $p+cG+s(\beta-\alpha)$ gives the test at the end of **enclose** proving $C_k'>2/5$. This is valid on every closed parameter box separately, by local implicit differentiation. At shared endpoints the equal-value observation above proves continuity across boxes.

## The polygonal branch

For $.556\le k\le1/\sqrt3$ use new notation
$$
 y=1-c,\quad X=1-rz,\quad m=X-2y,\quad b=\arctan(z/y),\quad a=\arctan(z/m).
$$
Solve $2\sin b+\sin a=r\cos a$ for $z>0,m>0$. The left side minus right side is strictly increasing from a negative to a positive value, since both angles increase. Put
$$
 V_k=2\sqrt{y^2+z^2}+\sqrt{m^2+z^2}.
$$
Join $(0,0),(y,-z),(X-y,0),(X,-z)$. Its parallelogram hull has generators $(X-y,0),(y,-z)$. Each generator contributes to $G$ half the sum of the absolute projections (center the hull), equal to the largest absolute projection since their signed sum is zero. A minimum occurs at a projection zero by sine interpolation. Modulo $\pi$, these are $0,t,t+\pi/2,b,t+b,t+\pi/2+b$. At zero get at least $X+rz=1$, at $t$ at least $(X-y)/c+z/s=1$. At the remaining four the lower bounds are respectively
$$
 X/s,\quad (X-y)R\sin b+\sqrt{y^2+z^2},\quad
 (X-y)R\sin(t+b),\quad ((X-y)\cos b+\sqrt{y^2+z^2})/s,
$$
all checked greater than one.

Write $s_i,c_i$ for sine and cosine. Let
$$
 H=c_a-c_b,\quad P=c_b-H,\quad e=s_b-rP,\quad
 T=s_a+s_b-rH.
$$
Then $V_k=P+2cH$ by projecting each segment on its own direction and substituting $2s_b+s_a=rc_a$. On $[.556,.564]$ the length has derivative $2kc^3(c_b-c_a)+c_a z r^2<2/5$ by certification (the $z'$ term vanishes by the root equation).

### Lower bound for $t$ early on the left, late on the right

First let $e\le0$. Use masses $p=P+e/R,q=-e/R,cH,cH$ at $0,\pi,t,\pi+t$ and split left down by $T=rH-e$. The arrays in increasing local angle are
$$
 +:\ (p,rp),(H,0),(q,-kq),(H,-rH),(0,-T),
$$
$$
 -:\ (H,rH),(p,kp),(H,0),(q,-rq),(0,-R(p-q)).
$$
On each list the first angle is $t$. Left prefixes with down must contain everything. Right intervals starting at the first entry must include down. Numbering from one, the left sums 1–3, 1–5 and right sum 2–5 are $(c_b,s_b),(c_a,-s_a),(c_b,-s_b)$. Left 1–4 and right 1–5 are $(c_a,\pm(s_b-rH))$, within the unit disk. For $.556\le k\le.564$ this last fact follows from **zig**, which also checks all other norms, using $2(c_b-ks_b)>q(1+k^2)$ for left 1–2, whose sum is $(c_b-q,s_b+kq)$. For $.564\le k\le1/\sqrt3$ the code **sharp** in [round1/near30.py](../round1/near30.py) checks $e<0$, all other norms and $s_b-rH>-s_a$. To see $s_b-rH\le s_a$, observe $(s_b-s_a)/H=\cot((a+b)/2)$. The code differentiates the root equation and checks $a',b'<0$ there. At $30^\circ$ substitution gives $a=15^\circ,b=45^\circ,z=y=(2-\sqrt3)/2$, so $(a+b)/2\ge t$ as required.

### Repair when $e\ge0$

This is needed only in $[.556,.564]$. If $\delta=\arctan(.015)$ is late on the left, use the auxiliary case described below. Otherwise let $\eta\in[0,\delta]$ be the infimum of the early left angles. Put
$$
 f=\tan\eta,\quad U=1/5,\quad M=(e+U)f,\quad d=ef,
 \quad A=H+9M/20,\quad B=H-d,\quad J=T+3M/20.
$$
Use masses $P,c(A-k(e+U)),cB$ at $0,t,\pi+t$ and mass $s(e+U)/\cos\eta$ at $t-\eta$. The latter mass is understood as two tests approaching that rotation. The portion proportional to $U$ has its left $Q$ just late and that proportional to $e$ just early. Take one-sided limits for the fixed finite polygon. The support functions are continuous, and passing to a subsequence fixes the assignments of the finitely many vectors. The limiting arrays with left split $J$ are
$$
\begin{aligned}
+:\ &(Uf,U),(d,e),(P,rP),(B,0),(A-k(e+U),-rA+e+U),\\
    & (k(e+U)-M,-e-U-kM),(0,-J),\\
-:\ &(B,rB),(P,kP),(k(e+U),kM),(A-k(e+U),0),(0,-Z),
 \qquad Z=RP+rB-J.
\end{aligned}
$$
When splitting the approaching tests their other vectors can be assigned together at the limiting angle, even in a tie, since each choice of a supporting vertex gives the same dot product. At $\eta=0$ put the portion proportional to $U$ at up, assigned to $V$, not on the list. Then the first row on the left is deleted. For the $e$ portion use the limit through early directions. Coalescing simultaneous other angles only removes possible intervals. This use of limiting assignments preserves the interval property by taking the normal order with ties resolved in the indicated order.

The total mass is at least $V_k+c(9M/20-d)\ge V_k$. On the left the first entry cannot occur without down. With down one must start at the first or second entry. The sum from the second through fourth entries is $(c_b,s_b)$, and starting at the third only decreases both coordinates. The sum from the second through down is
$$
 (c_a-11M/20,-s_a-(k+9r/20+3/20)M).
$$
On the right one cannot start at the first entry without down. The sum from the second through down is
$$
 (c_b+9M/20,-s_b+(k+3/20)M+rd).
$$
Both squared norms are at most one by expansion, using the two inequalities in **zig** immediately after the comment on critical sums. For the right inequality one may drop $rd$ since the vertical coordinate remains negative. The code enumerates every other permitted sum with strict slack, subdividing $0\le f\le .015$ into three closed intervals.

## Exhaustion of the orders and the transition

For $.5203\le k\le .564$, code each side 0 if $t/2$ is early, 1 if $t/2$ is late but $t$ early, 2 if $t$ late. Index a pair by three times the left code plus the right code. Case 8 has the asymmetric lower bound. The other cases use **aux** in [asym.py](asym.py) with the corresponding rows in [dweights.json](dweights.json), in units of $10^{-7}$ linearly interpolated between knots $.520,.522,\ldots,.570$. The masses are at $0,\pi,t,\pi+t,t/2,\pi+t/2,\pi/2+t$ followed by the left down split. The local angle arrays are
$$
+:\ t/2,t,\pi/2-t,\pi/2,\pi/2+t/2,\pi/2+t,\pi-t,\pi-t/2,\pi,
$$
$$
-:\ t/2,t,\pi/2-t,\pi/2-t/2,\pi/2,\pi-t,\pi-t/2,\pi.
$$
Enumerate consecutive intervals subject to the early and late rules. The test is squared norm times target length squared strictly less than total mass squared. Up to $.556$ the target is $C_k$ for every pair except 8. From $.556$ to $.564$ use $V_k$ except in cases 8 and 2. Case 2 uses the polygonal bound just proved. Its auxiliary subcase $\delta$ late uses **last**, [lateweights.json](lateweights.json), in the same units at knots $.556,.557,\ldots,.564$, masses at $0,\pi,t,\pi+t,t-\delta$ and left split. The middle two zero slots at $\pi,t$ can be suppressed. Without down neither list can include its first entry (left $\delta$, right $t$). With down the left cannot skip its second entry at $t$.

For $.564\le k\le1/\sqrt3$, use the polygonal lower bound for pairs 2 and 5. For the other pairs **others** in [round1/near30.py](../round1/near30.py) uses the very same two local angle arrays and enumeration, with left codes 0,1 grouped as $t$ early. Its weights are interpolated from $.564$ to $.578$ in units of $10^{-6}$. Thus in this interval every case gives $V_k$ or better.

Consequently the answer is $C_k$ up to $.556$, $\min(C_k,V_k)$ from $.556$ to $.564$, and $V_k$ thereafter to $30^\circ$. The opposite strict derivative bounds and the signs at the certified crossover enclosure prove exactly one change. Run **python3 -B asrun.py** for the adaptive cover, **python3 -B crossover.py** for the crossing and examples, and **cd ../round1** followed by **python3 -B near30.py** for the last part. The values in the crossing bracket are output as integers in units of $10^{-15}$. The first and last accepted parameter boxes for each subinterval include the boundaries.


For the small end interval $[.5203,.521]$ the same asymmetric and comparison checks are called separately by **ends.py**. See [ends.log](ends.log).
