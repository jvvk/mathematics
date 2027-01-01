# Direct escape from 30 degrees up to the equal zigzag

All lengths are for hypotenuse one. Write $s=\sin t,c=\cos t,k=\tan t,r=1/k,R=r+k$. Angles in formulas are radians. The forest is the convex hull of $(0,0),(c,0),(0,s)$. Mirror all constructions when mirroring the forest.

## A common lower-bound lemma for both reports

Use clockwise rotation by $u$ of the vectors
$$P=(1,k),\quad Q=(-1,r),\quad N=(0,-R).$$
For a compact set $K$, put $H(v)=\max_{x\in K}v\cdot x$ and
$G(u)=H(P_u)+H(Q_u)+H(N_u)$. Direct escape means $\min G\ge1$.
Indeed, at $u=t$ the vectors are $(1/c,0),(0,1/s),(-1/c,-1/s)$, so the open inequalities with bounds $0,0,1$ describe the negative of the forest interior. Rotation gives every direct orientation. A translation makes all inequalities strict precisely when the sum of the slacks is positive. Necessity follows by adding since the vectors sum to zero. For sufficiency translate to equalize the first two slacks to one third the sum, possible by independence. For both conventions together, include the tests mirrored in the vertical axis as well.

Here is the ordering and projection argument in full. Given finitely many noncollinear sample points of a curve, choose a shortest open tour of the vertices of their convex hull, each once. Its length is at most the curve length by shortcutting. Edges cannot cross, since reversing the part between two crossing edges gives a strict saving by the triangle inequality. Thus the next vertex is a neighbor of the current one in the hull of the current and unvisited vertices. Otherwise a diagonal separates remaining vertices and the tour must subsequently cross it. It follows inductively that each prefix is a cyclic block ending at one of the block boundaries. This also holds in reverse.

Vertex normal cones cut the unit circle into consecutive closed arcs of length less than $\pi$, meeting only at shared endpoints. Grow the prefix until its combined arc first has length at least $\pi$, and call the last vertex added $V$. There are vertices before and after it. The unchanged end of the previous arc is a normal of a hull edge from an earlier vertex to a later vertex. Its antipode belongs to the arc of $V$. Rotate this antipode to up and reverse traversal if needed so the earlier vertices support on the left. The crossing edge just found is the bottom hull edge. This choice uses only direct motions and path reversal.

Use two lists running from the two ends toward $V$, including $V$ at the end of each. On each side measure local normal angle from up toward down through that side. Assign up to $V$, down to the vertex of the bottom edge on that side, and each other angle to a supporting vertex on its list, using the first applicable one in ties. By the block property the angles assigned to a prefix before $V$ form an interval, possibly empty. These intervals grow by inclusion. Call the terminal interval reached at the first visit to the bottom vertex **early**, and its complement **late**. Consequently a prefix missing down can contain only early angles. A prefix containing down contains all early angles.

Take a finite positive measure on orientation tests of total mass $W$. Put each resulting normal vector times its weight at the assigned vertex. Down may be split arbitrarily between the two bottom vertices since their heights agree. For each list translate $V$ to zero and sum by parts, writing $f_i$ for the vector at vertex $x_i$,
$$
 \sum_i f_i\cdot x_i=\sum_{i<n}(f_1+\cdots+f_i)\cdot(x_i-x_{i+1}),\qquad x_n=0.
$$
If the norms of all allowed prefix sums are at most $M$, the minimum test value times $W$ is at most $M$ times the tour length. Throughout, vector coordinates on each list are horizontal **outward** and vertical up. The sums can therefore be checked using just consecutive intervals of local angles.

For a rectifiable curve take finite $\epsilon$-nets of its image, including three noncollinear points if possible. The test values change by at most $(1/c+1/s+R)\epsilon$ uniformly, by the support definition. Apply the argument after the rotations just described, which preserve the minima. Letting $\epsilon$ tend to zero gives length at least $W/M$ if the curve escapes, provided this bound holds in every order. Collinear sets of diameter less than one fit on an interior slice parallel to the hypotenuse. All bounds used here are at most one.

## Formula and construction

This section concerns $1/\sqrt3\le k\le k_*$, where $k_*$ is the root in $(.78497785869,.78497785870)$ of
$$11+3l^2=9(1+l^2)^{3/2},\qquad l=1/(3k).$$
For now take $k\le .7$. Put $h=\tan(a/2)$ and solve
$$
 \sin b=(r\cos a-\sin a)/2,\quad w=\max(0,b-t),\quad
 d=b-2w,\qquad j=\tan(w/2),
$$
$$
 z={1+(k\sin b+1-2\cos w)/\cos b\over R},\quad
 X=1-rz,\qquad y=(k-h)/R,\qquad
 z\cos a=(X-2y)\sin a. \tag{1}
$$
Use acute $a,b$ with $1/8<h<9/50$. Then
$$
 \boxed{E_{\rm direct}=\cos a+
 {2\over R}\left[b-a-\sin b+\sin a-k(\cos a-\cos b)-2(w-\sin w)\right].} \tag{2}
$$

The root is unique. Indeed $b$ decreases with $a$ and $Rz$ increases with $b$, with derivative $(k-\sin b)/\cos^2 b$ below $t$ and $(k+\sin b-2s)/\cos^2 b$ above. Both are positive, and $z>0$ since it vanishes at $b=0$. Thus $z(\cot a+r)-1+2y$ is strictly decreasing with $a$. The whole search interval has $0<\sin b<1$ directly from its endpoints. The certified brackets described below prove existence. They also give $X>2y,\ 0<a<t,\ a\le d\le t,\ b<\pi/2-t$, and
$$ f={k-\sin d-j\cos d\over R\cos b}>0.$$
For the endpoint $a\le d$ near $30^\circ$, at $t=\pi/6$ substitution gives $a=\pi/12,b=\pi/4,d=a$. One can use $\sin a=(\sqrt6-\sqrt2)/4$, $\cos a=(\sqrt6+\sqrt2)/4$, $h=\sin a/(1+\cos a)$ in (1). Implicit differentiation as checked in the code gives $b'<0$ and $(2t-a-b)'>0$ with respect to $k$. Thus $d>a$ above $30^\circ$. The unique change at $b=t$ satisfies
$$.67079057799< k_0 <.67079057800.$$

Let $A=(0,0),B=(y,-z),D=(X-y,0),E=(X,-z)$, and put
$$
 e_v=(\cos v,-\sin v),\qquad C(v)=R^{-1}(k-\sin v,X-kz-\cos v).
$$
From $A$ go straight to $F=f e_b$, then to $C(d)$, follow $C(v)$ from $d$ down to $a$, and go straight to $B$. Join $B$ to $D$ and finish by the half-turn of the first piece around $E/2$ in reverse. The three displacements into $C(d)$, into $B$, and into $D$ are respectively $j e_d/R,h e_a/R,(X-2y,z)$. These follow by substitution, using $\cos(2w)+j\sin(2w)=2\cos w-1$. The point $F$ is also on the tangent at $t$ if $w>0$, since $t-d=w$ and $\cos w+j\sin w=1$. Thus the corner disappears when $w=0$. At $30^\circ$ the arc shrinks to a point. The length is verified by projection below.

## Escape in every orientation

It suffices by half-turn symmetry to check $[0,\pi]$. On $[0,t]$ evaluate $P,Q$ at $E,A$ and use $B$ for $N$ up to $a$, giving $\cos u+h\sin u$, equal to one at both ends. Use $C(u)$ from $a$ to $d$ to obtain one identically. From $d$ to $t$ use $F$, giving one at both endpoints if $w>0$. For $w=0$ use $A$ there, getting one at $b$ and $X/c\ge1$ at $t$ since $z(b)\le z(t)$. Here and below, a sinusoid at least one at both ends of an interval shorter than $\pi$ is at least one throughout, by sine interpolation.

On $[t,t+\pi/4]$ use $(E,D,F)$ in normal order. The left endpoint gives at least one (when $w=0$, $F=C(b)$ can give less at $t$, so in that case use $A$ for the third point throughout this interval). At the right endpoint the test with $F$ gives
$$
 [(X-z)/c+(X-y)/s+Rf(\sin b(c-s)-\cos b(s+c))]/\sqrt2>1.
$$
Replacing $F$ by $A$ increases this value. On $[t+\pi/4,t+\pi/2]$ use $(E,E,A)$, giving $(X-z)(1+r)/(c\sqrt2)>1$ and $X/s+z/c>1$. Finally use $(A,E,A)$ to $\pi$, giving $X/s>1$ and one. The strict inequalities are interval checked.

## Sharp projection weights

Write $s_v=\sin v,c_v=\cos v$ for any angle subscript. Two versions will be needed. In the ordinary version put $\lambda=0$. In the adjusted version $0<\lambda\le\arctan(.04)$ and $|b-t|\le\lambda$ (a limiting choice is explained below). Define
$$
 u=t-\lambda,\quad H=(b-u)_+,\quad v=b-2H,\quad
 \Delta=\tfrac45 s_\lambda s_H,\quad s_e=s_b-\Delta,\quad
 J=(e-t)_+,\quad V'=e-2J.
$$
Here $e$ is acute. Use masses $p,q$ at $0,\pi$, density $dx/R$ on $[a,v]$ and on $\pi+[a,V']$, and atoms $2s_H/R,2s_J/R$ at $u,\pi+t$ respectively. Set
$$
 Q_x=2c s_\lambda s_H,\quad Q_y=2c c_\lambda s_H,\qquad
 T=2s_a+\Delta,\qquad Rq=2s_a-Q_y,
$$
$$
 p+q=c_a-[s_b-s_a+k(c_a-c_b)+s_e-s_a+k(c_a-c_e)]/R.
$$
Allocate down magnitude $T$ on the left and $Z=Rp+r(c_{V'}-c_e)-T$ on the right. All masses and splits are nonnegative by the checks. The total ordinary mass equals (2).

In the ordinary case require that $t-d$ be early on the left, ignoring the endpoint itself, so that all nonzero left bands are early. If $d=t$, this means every positive angle must be early. For the adjusted case require $\lambda$ late, but all angles from $t-v$ on early. The $Q$ vector from the atom at $u$ then has components $(Q_x,Q_y)$ on the left, or is at up in the ordinary case. Omit it temporarily. Write
$$
 I_x=(s_x-s_a)/R,\quad K_x=(c_a-c_x)/R,
$$
$$
 U_x=(I_x-rK_x,rI_x+K_x),\quad
 V_x=(I_x+kK_x,kI_x-K_x),\quad
 F_x=(RK_x,RI_x).
$$
A bar negates the vertical coordinate. The arrays of vectors and integrated bands in increasing local angle are, with $L_1=c_v-c_b=2s_u s_H,\ L_2=c_{V'}-c_e$,
$$
\begin{array}{c|cc}
 &\text{left}&\text{right}\\ \hline
0& U_v &F_{V'}\\
1& (p,rp)&(L_2,rL_2)\\
2& (L_2,0)&(p,kp)\\
3& \overline V_{V'}&V_v\\
4& (q,-kq)&(2s c_\lambda s_H,2s s_\lambda s_H)\\
5& (L_1,-2c_u s_H)&(q,-rq)\\
6& \overline F_v&\overline U_{V'}\\
7& (0,-T)&(0,-Z).
\end{array}
$$
These are obtained by rotating the three normals. For instance the left bands have local angles $t-x,\pi/2+t-x,\pi-x$ respectively, the right bands $x,\pi/2-t+x,\pi-t+x$. Left atoms are at $t,\pi/2,\pi/2+t,\pi-u,\pi$, right atoms at $t,\pi/2-t,\pi/2-\lambda,\pi-t,\pi$. This explains the order including zero-width bands.

Here are useful partial sums. For left indices 0 through 4 the sum is
$(c_b-Q_x,s_b+\Delta)$. Adding index 5 changes $b$ to $v$, and then taking the part of band 6 from $v$ down to $x$ changes $v$ to $x$. The final sum is $(c_a-Q_x,-s_a)$. To check these identities, replacing a density interval $[v,b]$ by the atom at its midpoint $u$ preserves its integrated rotating vector, by integrating sine and cosine. The same holds for $[V',e]$. Thus including the omitted $Q$ vector, the sum before down has horizontal coordinate $p+q+I_b+kK_b+I_e+kK_e=c_a$ and vertical coordinate $rc_a-Rq-s_b-s_e+2s_a=s_a+Q_y+\Delta$ by (1). Subtract the omitted vector and undo the $N$ band to get the claimed sums. The right full sum is $(c_a,-s_a)$ by balance, including up. Starting at index 2 through down instead gives $(c_e,-s_e)$, starting at index 1 gives $(c_{V'},-s_{V'})$, and adding band 0 from $V'$ down to $x$ gives $(c_x,-s_x)$.

These computations verify the constructed length in the ordinary case. Use $V=D$ as the common list end in summation by parts. For tests $0,[a,d],t$ use $(E,A,B),(E,A,C(x)),(E,A,F)$ respectively, the last only when the atom is positive. For tests translated by $\pi$ use the half-turned choices. Down can use either $B$ or $E$ and up either $A$ or $D$. Each evaluation is one. The left cumulative sums along $AF,FC(d)$, the arc, $C(a)B,BD$ are exactly the unit backward tangents in outward coordinates by the preceding identities. The right sums similarly give the unit backward tangents from the right end to $D$. Thus the integrated evaluation equals length and also total mass. The continuous summation identity follows by integrating the negative tangent from each point to the list end and interchanging bounded integrations against finite measures.


## Norm estimates for the sharp weights

For $k\le .615$ assume $t$ is late on the right. For $.615<k\le .652$ assume $3t/4$ is late on the right. For larger $k$ impose no right restriction.

* With down on the left, all entries occur, possibly also the omitted vector when $\lambda>0$. The final sum has norm at most one in either event since $Q_y<2s_a$.
* Without down on the left, the omitted vector is forbidden. With both $p,q$ present the sums are the displayed $(c_x-Q_x,s_x+\Delta)$, possibly minus part of $U_v$. Both coordinates stay nonnegative since $(U_v)_y<s_a$ and all horizontal components are nonnegative. In the ordinary case the unshortened vector has norm one. In the adjusted case, with $m=s_\lambda s_H$, the squared norm minus one is
$$-4c c_x m+\tfrac85 s_x m+Q_x^2+\Delta^2\le0.$$
Indeed $x\le b$, and the checks give $2c c_b>s_b+2(Q_x+\Delta)$. So deleting part of $U_v$ cannot violate the bound.
* With both $p,q$ present on the right, a sum continuing to down is $(c_x,-s_x)$ as above. Stopping earlier removes down and possibly part of $\overline U_{V'}$. The horizontal coordinate decreases weakly and stays nonnegative. The vertical coordinate increases by at least $Z>0$ and at most $Z+(U_{V'})_y$. This is strictly below $2s_x$ by the checks. For the first parameter range a prefix missing down cannot include indices 0 or 1, so $x=e$. In the second range $x\ge\min(3t/4,V')$. In the last range $x\ge a$.
* All remaining intervals omit $p$ or $q$. The function **other** in [verify2.py](verify2.py) checks each by adding the rows and allowing any partial endpoint band to vary componentwise from zero to the full integral. Each component has constant sign. Left intervals with down were already handled. On the right if the first range applies, indices 0 and 1 are forbidden without down. In the second range only the portion $x\ge3t/4$ of band 0 may occur without down. Intervals with down starting in that band already contain both atoms. In every case tested by **other** the bound is strict.

For clarity, the lower bound on $x$ in the second range must allow the isolated atom at $t$ even when $V'<3t/4$. The check uses the smaller of $s_{V'}$ and $\sin(3t/4)$ for that reason.

## How to choose the weights

The following auxiliary cases give strict inequalities. Number them from 0.

|Cases|Left condition|Right alternatives in order|
|---|---|---|
|0,1,2|$t$ late|$t/2$ early, $t/2$ late and $t$ early, $t$ late|
|3|$t$ early and $\delta=\arctan(.04)$ late|any|
|4,5,6,7|$t$ early|first early entry in $t/2,3t/4,7t/8,t$|

Use cases 4–7 only through .615 and cases 4–5 through .652, with none of this last row above .652. Thus if no auxiliary case applies, $t,\delta$ are early on the left and the required right condition holds.

The weights for each auxiliary case are in [weights.json](weights.json), piecewise linearly interpolated on $k=.577,.582,\ldots,.702$, in units $10^{-7}$. Each row gives masses in order at
$$0,\pi,t,\pi+t,t/2,\pi+t/2,\pi/2+t,t-\delta,\pi+3t/4,\pi+7t/8$$
and the left down split. All masses are nonnegative. The function **check** forms the arrays using the local angles
$$
\begin{aligned}
+:\ &\delta,t/2,t,\pi/2-t,\pi/2,\pi/2+t/8,\pi/2+t/4,\pi/2+t/2,\pi/2+t,\pi-t,\pi-t+\delta,\pi-t/2,\pi,\\
-:\ &t/2,3t/4,7t/8,t,\pi/2-t,\pi/2-t/2,\pi/2-\delta,\pi/2,\pi-t,\pi-t/2,\pi-t/4,\pi-t/8,\pi.
\end{aligned}
$$
It enumerates consecutive intervals, skipping only ones missing down but including a known late angle, or including down but missing a known early angle. Their norms are strictly below total mass divided by (2).

Let $\alpha\le\delta$ be the infimum of the early angles on the left. If $\alpha\le t-d=|b-t|$, use the ordinary sharp weights. Otherwise take $\lambda$ just below $\alpha$ with $|b-t|<\lambda<\alpha$. Since $t-v=2\lambda+b-t>\lambda$ and this inequality is strict even at $\alpha$, one can ensure $t-v>\alpha$. Thus the stipulated adjusted order holds. This case can only arise when $|\sin(b-t)|\le .04$, where the code verifies $k\ge .652$ and the adjusted estimates.

The adjusted total mass strictly exceeds (2). To see this, multiply the change by $R$. The change contributed by moving the right endpoint from $b$ to $e$ is the increase of
$$ x-\sin x+k\cos x-2[(x-t)_+-\sin((x-t)_+)] $$
from $b$ to $e$. Its negative derivative with respect to $\sin x$ is at least $(k\sin x+\cos x-1)/\cos x$, which increases on this range since $\sin b<k$. The gain is at least $\Delta(k s_e+c_e-1)/c_e$. The loss from moving the left jump is at most $2\lambda(1-\cos H)$ because $0\le H-w\le\lambda$. This is at most $1.02s_\lambda s_H^2$, by $s_H<.1,\lambda\le\arctan(.04)$ and $\sin\lambda\ge\lambda-\lambda^3/6$. The checked inequality $\tfrac45(k s_e+c_e-1)/c_e>1.02s_H$ suffices. This proves optimality on the entire gap.

## Details of certification

Run **python3 -B batch.py** in this folder with assertions enabled. The log [checked.log](checked.log) records the number of accepted subintervals in each thousandth. The code covers $[.57735,.7]$ by closed boxes, bisecting until every test passes. It uses the integer interval primitives in [round1/verify.py](../round1/verify.py). To justify them, represent each endpoint as an integer divided by $10^{15}$. Addition and subtraction are exact, product extrema are at corners, reciprocal is decreasing on a positive interval, and integer square roots bracket scaled square roots. Rounding is outward. For small arctangents the alternating series through degree 19 has error at most the degree 21 term in absolute value. The uses here are on angles with absolute tangent below one and in $(-\pi/2,\pi/2)$. Floating guesses are followed by strict interval sign checks on (1). The derivative tests use $b_a,b_k$ from differentiating $2\sin b=r\cos a-\sin a$ and the derivatives of $z(\cot a+r)-1+2y$. The positive-part formula for $w$ is used via $\sin w=(\sin(b-t))_+$, and $z$ is continuously differentiable at $w=0$. The code checks the signs at the two rational bounds for $k_0$. In the adjusted tests it encloses $\sin\lambda$ by four closed hundredths from zero to .04, using the positive part of $\sin(b-t+\lambda)$ to cover all applicable choices. Orientation intervals and visiting orders are never sampled in this certificate.


## Completing the larger angles independently

For $.7\le k\le k_*$ use (1) with $w=0,d=b$ and the same (2), this time in the root range $0<h<1/4,\ 0<b<t$. The bracket in [round1/verify.py](../round1/verify.py) locates the root by sign. If validating a bracket with $b$ arbitrarily near a domain edge, the sign checks are used on the continuous formula with $w=0$ and the entire final bracket is checked for $0<b<t$. The monotonicity argument given at (1) proves uniqueness. At $a_0=\arctan(r/3)$ the sine equation gives $b=a_0<t$. Substitution into $z(\cot a+r)-1+2y$ gives
$$
 {11+3l^2-9(1+l^2)^{3/2}\over1+9l^2},\qquad l=r/3.
$$
This identity follows by using $h=l\cos a_0/(1+\cos a_0)$ and is checked symbolically in [round1/table.py](../round1/table.py). The numerator is increasing in $k$ by differentiation and the endpoint signs for $k_*$ are checked in **verify.py**. So $a<a_0<b$ until $k_*$, when all coincide. The same tangent construction and escape verification above work with $F=C(b)$, using $A$ for $N$ on $[b,t+\pi/4]$. The needed strict endpoint inequalities and all the ordinary sharp norm estimates for this regime are independently tested by [extra.py](extra.py). Length is less than one by **arc** in **verify.py**, whose expression for mass equals (2) using $2s_b+s_a=rc_a$.

For left $t-b$ early, ordinary sharp weights suffice (no right restriction). Otherwise if $t$ is early, let $\tan\delta=.07$ for $k<.73$, $.12$ for $k\ge.73$. The test in **verify.py** gives $\delta<t-b$. Use masses $p,q,w'$ at $0,\pi,t-\delta$ with split $T$ from the two tables in that file. These are in units $10^{-5}$ interpolated at successive hundredths starting at $.70$ and $.73$ respectively. In the arrays
$$
 +:\ (p,rp),(q,-kq),(0,-T),\qquad
 -:\ (p,kp),(q,-rq),(0,T-Rp)
 \tag{3}
$$
insert $(w'/s)(\sin\delta,\cos\delta)$ first on the left and $Rw'(\sin(t-\delta),-\cos(t-\delta))$ just before down on the left. Insert $(w'/c)(\cos\delta,\sin\delta)$ between the first two right entries. The first left entry is late and the second early. Finally if $t$ is late on the left use just (3) with
$$
 p=.80260-.614(k-.7),\quad q=.115+.82(k-.7),\quad T=.913-.89(k-.7).
$$
The function **test** enumerates consecutive intervals with these restrictions and gives a strict bound below mass divided by length. This proves the remaining circular regime. In **verify.py** and **extra.py** closed boxes of width $.0001$ go slightly past $k_*$, used only where $a\le b$.

### Equal zigzag for $k_*\le k\le1$

Put $l=r/3,\ y=1/[3(1+l^2)],\ z=ly,\ X=3y$ and use the three straight segments $AB,BD,DE$. At the end of the arc branch these are exactly its points since all three slopes have absolute value $l$ and $X+rz=1$. The length is $1/\sqrt{1+l^2}$. Using the parallelogram test from [lower.md](lower.md), projection zeros are $0,t,t+\pi/2,d,t+d,t+\pi/2+d$ modulo $\pi$, where $d=\arctan l$. At zero obtain one, at $t,t+\pi/2$ use the horizontal projections $X/c,X/s$. At $d$ use $E,A,B$ to get $(11+3l^2)/(9(1+l^2)^{3/2})\ge1$. This is exact there since $d<t$ and $N_d$ is perpendicular to $B$. This is why the equal zigzag fails just below the transition. At the last two use $(X-y)R\sin(t+d)$ and $((X-y)\cos d+|B|)/s$. The strict comparisons at the four noncritical tests are in **upper** of **verify.py**.

Use (3) with $p=1-q,T=2r/3$. If $t$ is early on the left take $q=T/R$, otherwise $q=(k-r/3)/R$. To check all norms, let $x=r^2$, $M^2=1+x/9$. The following are $M^2$ minus squared norms in order of intervals $1,2,3,12,23,123$, where a dash means forbidden by the early rules. Put
$$
 D=9(x+1),\quad A_1=(x-1)(3-x)/(3x),\quad B_1=(x+3)(x-1)/(3x(x+1)).
$$
* Early left gives $4x/D,(x+3)^2/D,-,0,-,0$.
* Early case right gives $(x^3+9x^2+3x-9)/(xD),(-3x^2+10x+9)/D,(5x-3)/(3x),A_1,B_1,0$.
* Late left gives $-,(x+3)(x^2+6x-3)/(xD),(3-x)/3,-,A_1,A_1$.
* Late case right gives $(x-3)^2/D,16x/D,(3-x)/3,0,0,0$.

These follow by squaring the entries of (3) and adding cross terms, with every identity checked by **table.py**. All are nonnegative for $1\le x<3$. Hence length at least $1/M$, as claimed.

## Strict comparison with reflections

For $.5203\le k\le.564$ the strict inequality $E_{\rm direct}<E_{\rm both}$ follows by direct interval comparison of the asymmetric upper bound against the symmetric answer in [both.md](both.md), see **compare** in **extra.py**. At $k=1$ the forest itself has a reflection symmetry, so both values are $3/\sqrt{10}$.

Here is a proof for $.564\le k<1$. Suppose both-handed escapes have lengths tending to the direct value $L_0<1$. Use the finite nets and rotated tours of the common lemma with errors tending to zero. Both systems have all test values at least $1-o(1)$, and the tour lengths tend to $L_0$ by the lower bound. Take a fixed order case along a subsequence. Strict auxiliary cases are impossible. In the straight late case all left bounds are strict for $1<x<3$, so the total length there would tend to zero by the projection identity. This forces the height span to vanish since that list visits bottom and top. Then $G(0)\le L_0+o(1)$, impossible.

In the adjusted arc case the gain in mass must vanish. The proof of the gain shows $s_\lambda s_H\to0$ by strictness of its coefficient at fixed $k$ and compactness. In this case $\lambda\ge|b-t|$ so $H\to0$, and necessarily $b\le t$. The weights converge to ordinary ones. The extra omitted left vector tends to zero. The same norm comparisons apply to limiting intervals, including the requirement that all remaining bands on the left occur with down.

In the remaining cases the following restrictions follow from the unit sums. In left-to-right traversal a tight edge points to the right, with slope between $-\tan b$ and $\tan a$, and on the right list its slope is strictly negative. Here $a,b$ have their local meaning on each branch, using $a=b=\arctan l$ for equal segments. Indeed in the polygonal branch below $30^\circ$ the special sums listed in [lower.md](lower.md) have just those directions, with the extra possible unit directions of absolute inclination $a$. On the arc branch the only possibilities on the left are $(c_x,s_x)$ and $(c_a,-s_a)$ for a backward edge in outward coordinates. Omitting any nonzero $U$ portion strictly decreases the norm. On the right they are $(c_x,-s_x)$. In the equal branch the early table leaves only left 12 or 123 and right 123. Equality requires the edge parallel in the same sense as the appropriate sum by Cauchy–Schwarz.

For rigor, the sums with fixed atom patterns and variable band endpoints range over a compact closure. The strict inequalities and the direction restrictions for equality persist on this closure. Outside any fixed positive angular tolerance from the allowed directions, the projection per unit length therefore falls short of the norm bound by a uniform positive amount. Since the total deficit tends to zero, the total length of such exceptional edges tends to zero. Take the tolerance small enough to retain positive horizontal progress, right-list descent, positive slope below $k$ and absolute negative slope below $r$. All these inequalities have strict margins.

Translate the left endpoint to zero and pass to limits of right endpoint $(U,-Z)$, height extrema and needed support values, possible by bounded length. The right endpoint is at minimum height in the limit since the right list includes a bottom point. The projections on $(1,k)$ and $(1,-r)$ are increasing up to vanishing errors. Each positive atom test tends to one by the weighted sum and the common lower bound on the tests. Thus $G(0)$ gives $U+rZ=1$ and $Z>0$ since $U\le L_0<1$. If $b<t$, the projection on $(1,r)$ also increases, so the mirrored zero test requires $U+kZ\ge1$, impossible. For $b=t$ its limiting maximum is still at the right endpoint, by letting the angular tolerance tend to zero.

When $b>t$ the positive atoms at $\pi,\pi+t$ give, respectively, limiting maximum height zero and $H(1,r)+rZ=c$. For the first use the increasing projections just noted and $G(0)=1$ in the limit. For the second use the minimum horizontal coordinate zero. The mirrored zero test now requires $c+kZ\ge1$, or $Z\ge r(1-c)$. The tour visits bottom, top, bottom in order from an endpoint at limiting height zero. Thus limiting vertical variation is at least $3Z$ in the lower-limit sense. Applying the triangle inequality to absolute coordinate increments gives
$$
 L_0^2\ge (1-rZ)^2+9Z^2.
$$
At $Z=r(1-c)$ the right side is strictly greater than $L_0^2$ and increasing, by **test** in **verify2.py** and **sharp** in **near30.py**. This contradiction completes the comparison.


For the small end interval $[.5203,.521]$ the same asymmetric and comparison checks are called separately by **ends.py**. See [ends.log](ends.log).
