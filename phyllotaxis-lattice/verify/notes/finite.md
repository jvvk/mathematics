> **Working note** (Codex, checked by Claude): proof of Theorem A (finite guarantee), round 1. The paper is the authoritative statement. File names here refer to the proof-round folders; in this release the programs and their outputs are in `verify/certificate/` (`cert.cpp`, `fast.cpp`, `cert3.cpp`; outputs `cert-*.txt`, `fast-*.txt`, `cert3-high.txt` = `proof50hi.txt`, `cert3-low.txt` = `proof50lo.txt`), `verify/phase/` and `verify/drift/`.

# Ordered angles for disk stacking

## Result and conventions

The computations and conjecture of this round are summarised in Section 7 of the paper. The fixed-rate, infinite-stage claim remains open here.

Let $F_1=F_2=1$, $F_{j+2}=F_{j+1}+F_j$. For every integer $N\ge1$, put $L=F_{N+4}$. I get the following sufficient condition for the first $N$ Fibonacci transitions, with no other events except rhombi:
\[
                 0<h=-c<10^{-8}/L.
\]
In particular one can use $10^{-9}$ for two and $7\cdot10^{-10}$ for three. This does **not** give a rate independent of $N$.

I use the seed in the preprint's Definition of $F(\beta,\epsilon)$ with $\epsilon=0$, $0.40\le\beta\le0.52$ radians. The diameter law holds for the seeds too. The initial front is the stack at time zero. I use the preprint's convention at exact triple contact (in its first-transition argument), counting the coincident placement as a triangle on the shallower edge. I allow arbitrary choices among distinct positions tied for lowest. Use the lift to the plane throughout, with all periodic copies. Above the front means above its piecewise linear graph. The argument will give increasing horizontal coordinates for every front.

## A change of geometry

Write $s=\sqrt{1-h^2/4}$ and use planar coordinates $(x,v)=(x,sy)$, with depth $t=sb_0/h-v=sd/h$ below the limiting line. Equip $t>0$ with the half-plane metric $(dx^2+dv^2)/t^2$. The identity
\[
 |\Delta x|^2+|\Delta y|^2-((d_i+d_j)/2)^2
 =|\Delta x|^2+|\Delta v|^2-d_i d_j
\]
and the hyperbolic distance formula $\cosh r=1+(\Delta x^2+\Delta v^2)/(2t_it_j)$ make contact equivalent to $r=\ell=2\operatorname{arsinh}(h/(2s))$, with overlap equivalent to $r<\ell$. The open forbidden region about a vertex is a Euclidean open disk in the scaled coordinates, by completing the square. In particular it is strictly convex. 
For a direct check of the hyperbolic formulas, use $z=x+it$. The map $u=(z-z_0)/(z-\bar z_0)$ sends the metric to $4|du|^2/(1-|u|^2)^2$, by differentiation. Distance from 0 is $2\operatorname{artanh}|u|$ by radial integration (any curve has length at least its radial variation in this metric). This gives the distance formula, and the inverse images of diameters give the orthogonal circular geodesics. Reflection in a diameter is an isometry. With two points $u_1,u_2$ in the disk, substitution in the distance formula gives
\[
 \cosh r_{12}=1+\frac{2|u_1-u_2|^2}{(1-|u_1|^2)(1-|u_2|^2)}.
\]
Putting $|u_i|=\tanh(r_i/2)$ yields the cosine rule $\cosh r_{12}=\cosh r_1\cosh r_2-\sinh r_1\sinh r_2\cos H$ for their angle $H$ at the origin.
 
Use geodesic angles for the local rules, **straight chords** for the front graph and the planar cells filling the region between successive graphs. Let $\theta$ be a chord direction in the scaled coordinates. Geodesics are circular arcs orthogonal to the limiting line or verticals. For an edge of length $\ell$ the initial and final tangent directions are $\theta-w$ and $\theta+w$, where
\[
 \tan w=\frac{\Delta x}{t_i+t_j},\qquad
 \sin w=\frac h2\cos\theta.
\]
Indeed the radius through the chord midpoint is perpendicular to it. In particular $\tan w=\Delta x/(t_i+t_j)$, and the sine formula follows by squaring and using $|\text{chord}|^2=h^2 t_i t_j/s^2$. Thus $|w|\le h$, and $w>0$ for a rightward edge. For a period of any rightward front with $M\le 4L$, set $e=10^{-7}$. Then
\[
 K=2\sum_i w_i\le 2Mh<e,
 \qquad \max t_i/\min t_i\le\exp(M\ell)<1+e.
\]
The same ratio bound holds for chord lengths since each is $(h/s)\sqrt{t_it_j}$. We will only need these estimates in the range $M\le4L$.

Let $\alpha$ be the angle of the hyperbolic equilateral triangle of side $\ell$. The cosine rule gives $\cos\alpha=\cosh\ell/(1+\cosh\ell)$, so $0<\pi/3-\alpha<h^2$. Set $\gamma=\pi-3\alpha>0$. For a notch with upper geodesic hinge $H\in[\alpha,2\alpha]$, complete its two sides to a rhombus by reflecting the bottom vertex across the geodesic diagonal joining its neighbors. Its top angle is $H$, its two side angles are $f$, and
\[
                    \delta=\pi-H-f>0
\]
by the following computation. Put $b$ equal to the neighbor diagonal. In either isosceles half the base angle is $f/2$. The cosine rule gives $\cos(f/2)=\coth\ell\tanh(b/2)$ and $\sinh(b/2)=\sinh\ell\sin(H/2)$. Therefore $\tan(f/2)=\cot(H/2)/\cosh\ell$, strictly less than $\tan((\pi-H)/2)$. Both diagonals have length at least $\ell$. Indeed the neighbor diagonal increases with $H$ by the cosine rule, and the bottom-top diagonal is twice the altitude to the neighbor diagonal. In a right half-triangle its half-length $a$ satisfies $\cosh a=\cosh\ell/\cosh(b/2)$ for neighbor diagonal $b$. At $H=2\alpha$ the rhombus consists of two equilateral triangles sharing the bottom-top edge. Thus the bottom-top diagonal is strictly longer than $\ell$ for $H<2\alpha$. All these rhombi are nondegenerate and depend continuously on $H$.

For clarity, the straight cells have the same convex orientation as the geodesic ones in this range. For geodesic sides or diagonals of length $\le 2\ell$, each endpoint tangent differs from the chord by at most $3h$ by the same midpoint formula. In the two isosceles halves cut by the neighbor diagonal, each base angle is between $29^\circ$ and $61^\circ$ (use $\cos(\text{base angle})=\tanh(b/2)/\tanh\ell$, with $\cosh b=1+(1-\cos H)\sinh^2\ell$). Thus the two chord triangles lie on opposite sides and their union is strictly convex. Triangle cells are convex as well.

## Labels and local moves

Orient the picture at each stage so the smaller count $m$ is down and the larger $n$ is up. At the start of a stage the letters are $D,U$. A split replaces one old $U$ by $X,D$, where $X$ is a new steep up. The second edge of the split joins the $D$ family. When no $U$ remains, reflect horizontally and read in reverse order, making the old $X$ into downs and the downs into ordinary ups. This starts the next stage with $(n,m+n)$ in the new orientation. We initially treat these as formal types and check all signs below.

On the lifted word let $I=0$ for $D$ and $I=1$ for $U,X$. Define, up to a common additive constant,
\[
 z_i=\pi I_i-\theta_i+2\sum_{j<i}w_j+w_i.
\]
The sum uses a fixed finite origin and signed sums to its left. One period adds $K$. At a joint with upper geodesic angle $H=\pi+\theta_i+w_i-\theta_{i+1}+w_{i+1}$,
\[
 z_{i+1}-z_i=H-\pi+\pi(I_{i+1}-I_i).
\]
In particular the difference at a down-up notch is $H$, and at a peak it is minus the lower angle. Put $a_U=z_U$, $a_X=z_X+\alpha$ for comparisons along the up family.

The invariant on the entire lifted word is as follows.

* The $z_D$ increase along the downs and the $a$ increase along the ups (weak increase suffices).
* For any down to the left of any up, $z_{\rm up}-z_D\ge\alpha$. For any up to the left of any down, $z_{\rm up}-z_D\le2\alpha$.

For the initial word $D U U$, the two up directions agree, so the consecutive up increment is $2w_U$ strictly between zero and $K$. The initial down magnitude in unscaled coordinates is within $10^{-5}$ radians of $\arcsin(2\sin\beta)$. In fact vertical closure gives its sine within $2e$ of $2\sin\beta$ by the ratio bound for the side lengths (also true unscaled from the diameter ratio). The latter sine is at most $0.994$, and the rightward branch is used. The rescaling changes each direction by less than $h^2$. Thus the up-down direction gap is between $74^\circ$ and $114^\circ$ (the endpoints before errors are $74.072\ldots$ and $113.389\ldots$ by monotonicity). At the initial notch the difference is $\pi-(p+q)+w_D+w_U$ for down and up magnitudes $p,q$. At the peak the up label minus the following down label is $\pi-(p+q)-w_U-w_D$. These lie strictly between $\alpha$ and $2\alpha$, giving the cross inequalities globally by family order. Reflection between stages negates the $z$ up to a common constant by the joint formula, reversing order and exchanging types. At that moment all ups have the same adjustment $\alpha$, so the invariant is preserved.

Use this rule at **any** down-up notch.

1. If $H<2\alpha$, use the rhombus, interchanging the two letters.
2. If $H\ge2\alpha$, split the up edge by an equilateral triangle on its upper side. We show below that the up here must be $U$.

These are the exact updates to the labels, fixing the unchanged left part of the word:
\[
\begin{array}{ll}
 R: &(z_D,z_V)\longmapsto(z_V+\delta,z_D+\delta),\qquad
            \text{right tail gains }2\delta,\\
 T: &z_U\longmapsto(z_U-\alpha,z_U-2\alpha),\qquad
            \text{right tail gains }\gamma.
\end{array}
\]
Here $V=U$ or $X$. For the rhombus the two exterior hinges each lose $f$, and the new peak has lower angle $H$. For the triangle the exterior hinges each lose $\alpha$, and the new peak has lower angle $\alpha$. Substitution in the joint formula gives both updates. Equivalently, align the cumulative sums before the block. For a swap the new first chord satisfies
\[
 \theta'_V-w'_V=\theta_V-w_V-2w_D-\delta,
 \qquad
 \theta'_D+w'_D=\theta_D+w_D+2w_V+\delta.
\]
The first equality follows by turning through $f$ at the left parent and the second at the right parent. The total change in $2\sum w$ on the block is $2\delta$ (for a triangle $\gamma$), also obtained by summing the polygon's tangent turns. These formulas take the continuous chord directions near the input directions for a swap, and near $\theta_U\pm\pi/3$ for a split. To see the error bounds directly, the defect of a polygon equals minus the sum of signed geodesic tangent changes along its edges when traversed counterclockwise (total tangent turn $2\pi$). Thus $2\delta\le8h$ and each swapped chord changes by at most $8h$, while a split changes the two directions from $\theta_U\pm\pi/3$ by at most $3h$. This also verifies the angle branches without assuming the new signs.

For a swap the crossed pair satisfies the new upper bound, and every other ordered difference (right minus left) between surviving letters can only increase, apart from the reversal itself. All invariant inequalities have this lower-bound form for ordered differences. For a split the adjusted up label is unchanged. The new down is no smaller than the preceding down by the test $H\ge2\alpha$, and no larger than any following down by the old cross bound. Every up to its left has $z\le z_U$ by adjusted order. Every up to its right has $z\ge z_U-\alpha+\gamma$ after the update. The new $X$ is at least $\alpha$ above every preceding down, and the upper bound with following downs is inherited. This proves the invariant. Formally, for comparisons involving many periodic copies apply the substitution on finitely many disjoint blocks containing the two letters and all intervening blocks. Each test is unchanged by updates on other blocks, which translate both labels equally. This yields exactly the required differences. In particular $K$ increases by $2\delta$ or $\gamma$ per move on the cylinder.

## Numerical margins for the directions

Here are details closing the induction on the signs and the rule. All chord directions are in scaled coordinates. At any step one can first use the rough bounds $8^\circ<|\theta|<89^\circ$ with the designated signs, then improve them as below. The seed satisfies the rough bounds. A swap from the improved bounds stays in the rough bounds by the $8h$ estimate. The estimates before a split will show that it too gives the rough bounds. This reasoning applies as long as the words in use have length $\le4L$.

Write $-p$ for any representative down direction, $q$ for an ordinary up direction, and $\Delta=p+q$. Within one period any two $z_D$ differ by at most $K$ by order and periodicity. The same holds for $a$. Removing the cumulative corrections shows that all down directions differ by at most $2e$, and all adjusted up directions $\theta_V-\alpha\mathbf1_{V=X}$ differ by at most $2e$. For any $D$ and any $V$ one can compare their lifts in both orders within a period, with the difference of cumulative corrections bounded by $e$ in either case. Hence
\[
 \alpha-e\le\pi-p-\theta_V\le2\alpha+e.
\]
Here and below estimates with $e$ are in radians.

In a pure phase (no $X$), $59.99^\circ<\Delta<120.01^\circ$. In the very first pure phase we can use $\Delta\le114^\circ$. Indeed the unique down direction increases and the passing up direction decreases in each swap by the two tangent equations, since $\theta\mapsto\theta\pm w(\theta)$ are increasing (differentiate the displayed formula for $\sin w$, giving $|w'|<2h$). Thus the initial maximum gap suffices.

Whenever a split is called for in a pure phase, the hinge formula and lower bound on $\Delta$ give $|\Delta-\pi/3|<10e$ for all choices of representatives. In a mixed phase (both $U$ and $X$), use the cross bound with $X$ for an upper bound on $\Delta$, and with $U$ for a lower bound. Again $|\Delta-\pi/3|<10e$, and $|\theta_X-q-\pi/3|<3e$. In particular a $D X$ notch has $H<2\alpha$ and cannot call for a split.

For an explicit closure check put $r=n/m$ and
\[
 q_0(\Delta,r)=\arg(r+\exp(i\Delta)),\qquad p_0=\Delta-q_0.
\]
In the pure phase vertical closure divided by a representative length gives $|m\sin p-n\sin q|\le3e(m+n)$ by the direction and length estimates. With $k$ splits in a mixed phase, there are $m+k$ downs, $n-k$ ordinary ups and $k$ steep ups. Match $k$ downs with the steep ups. Each matched sum, divided by the same length, differs from $\exp(iq)$ by less than $20e$, by
$\exp(i(q-\pi/3))+\exp(i(q+\pi/3))=\exp(iq)$ and the preceding estimates. Thus in either phase
\[
 |\sin p-r\sin q|\le 100e.
\]
The left side equals $|r+\exp(i\Delta)|\,|\sin(q_0-q)|$. The modulus exceeds 1, both $q,q_0$ lie in the first quadrant, and $|q-q_0|<0.001^\circ$.

For reference, loose outward bounds in degrees are given below. In the last row the $q$ column also applies at a pure-phase split.
 
| regime | $p$ | $q$ | $\lvert p-q\rvert$ upper bound |
|---|---|---|---|
| first pure, $r=2$ | $(40,85)$ | $(19,31)$ | 56 |
| later pure, $3/2\le r\le5/3$ | $(36,84)$ | $(21,42)$ | 48 |
| mixed or about to split | $(36,42)$ | $(19,24)$ | 24 |

To check the table, $q_0$ decreases with $r$, and its derivative in $\Delta$ is $(1+r\cos\Delta)/(1+2r\cos\Delta+r^2)$, between zero and one on the stated pure ranges. Use the range $[59.99,60.01]$ for the last row, and $p_0-q_0=2\arctan(((r-1)/(r+1))\tan(\Delta/2))$. The later ratio range follows by iterating $r\mapsto1+1/r$ starting from 2. For a mixed front $78^\circ<\theta_X<85^\circ$, and at a split the two outputs have directions within $3h$ of $q\pm\pi/3$. This closes the induction, including the reflection after the last split. In particular all cells are above the replaced chain, with their top strictly higher than both parents. In a triangle move the top is also higher than the left neighbor of the notch bottom, since $\sin(78^\circ)> (1+e)\sin(42^\circ)$. For every notch the magnitudes of its two slopes in angular units differ by less than $57^\circ$. The whole front lies in a direction sector of width less than $121^\circ$ by the cross bounds, including the new front after each update.

## Local moves clear the entire past

A front satisfying these estimates has no overlap, including between lifts. For a two-edge subchain with opposite signs, the angle on the shorter side is at least $\alpha$ at a notch by the invariant. At a peak one also needs the lower angle to be at least $\alpha$. This holds by history: initial peaks have that property, new peaks have angle $H$ or $\alpha$, and an old peak that stays a peak has unchanged edges (at an exterior joint of a swap or split the changed edge changes sign, except at the left of a split, which is a notch). Reflection preserves the lower angle. Two edges of like sign have included angle greater than $\alpha$ by the direction bounds. The cosine rule proves the two-edge claim. For three or more edges, projection onto the sector bisector gives at least $3\cos(60.5^\circ)$ times the minimum chord length, greater than $(h/s)\max t_i$. This proves the claim for any number of periods as well.

Apply this to the proposed new front. In a swap the removed bottom is also clear by the diagonal estimate. Every earlier vertex strictly below the old graph is clear by a crossing argument. If its segment to the proposed vertex meets an old graph edge of length $\ell$ in the hyperbolic metric, use the **straight** segments in the scaled plane. The following details avoid comparing geodesic crossings to chord crossings.

Suppose the proposed vertex $Q$ and earlier vertex $O$ are at hyperbolic distance at most $\ell$. Let $A,B$ be the endpoints of the crossed edge, $P$ the intersection, and use Euclidean lengths in scaled coordinates. Set $u=(h/s)\min(t_O,t_Q,t_A,t_B)$. All four depths have ratio less than $1.01$: each segment's depth ratio is at most $\exp(\ell)$ and both contain $P$. Thus $|OQ|,|AB|\le1.01u$ and the four cross distances are at least $u$ by old and new clearance. Pick the endpoint $Z$ of $OQ$ nearer $P$, so $|ZP|\le0.505u$. A weighted average of $|ZA|^2,|ZB|^2$, with weights interpolating $A,B$ to $P$, equals $|ZP|^2+|AP||PB|\le2(0.505u)^2<u^2$, impossible. Earlier vertices removed in previous moves are strictly below the graph because a rhombus is strictly convex and later graphs only rise. This proves clearance by induction.

With the stated tie convention no extra contact changes the classification. Indeed a new apex can touch a vertex two edges away along the new front only at an exterior joint with shorter angle $\alpha$. For a swap each new exterior notch has label difference strictly greater than $\alpha$ by the positive $\delta$ added to the old cross difference, and a same-sign joint is harmless. For a split the right exterior notch, if present, has difference at least $\alpha+\gamma$. The left one has difference $H-\alpha$, giving precisely the possible triple at $H=2\alpha$. The removed bottom of a swap is strictly clear since $H<2\alpha$.

## Why the lowest placement follows the rule

This step handles even candidates on distant pairs. At a given front of length $M\le L$ make the local proposal above at each notch. Denote the smallest proposed height by $W$ in the scaled coordinates. Proposals exist because both signs occur, and each is clear as just proved.

Initially $W$ exceeds every seed height since the one notch includes the highest seed. If a move at $W$ is taken, every surviving unchanged notch keeps its proposal (the criterion and construction depend only on its two edges, also under a change of stage as detailed below). Every newly created notch includes the new vertex and its proposal lies strictly higher than that vertex by the direction estimates. Here the vertices of a notch include the two neighbors of its bottom. To check this directly, a swap replaces a down-up pair by up-down, so new notches can only use an output edge. A split replaces the up by up-down, leaving the original bottom with a new right edge and possibly creating another notch at the right. At a stage change, just before the last split there is only one ordinary up, hence any unaffected notch uses a steep up and is a rhombus proposal. Its reflection has the same hinge below $2\alpha$. Thus $W$ is nondecreasing under least-proposal moves and all already placed vertices have height at most the current $W$.

To prove the global minimum assertion, temporarily continue the graph until it is everywhere at least $W$ high. While its minimum is below $W$, choose a minimum vertex, necessarily a notch bottom, and apply the local rule there. If this is a split, immediately apply the rhombus at that same bottom. Indeed its new hinge $H-\alpha$ lies in $[\alpha,2\alpha)$ by the split bounds, even if the stage has changed. This removes the bottom. All added vertices have height at least $W$: an untouched proposal has that property, and a fresh proposal is higher than the new vertex it involves. In particular each added vertex of height exactly $W$ is an original proposal. Each iteration removes one original vertex below $W$, and creates at most one extra edge net. Hence at most $M$ iterations suffice and lengths stay at most $2M$, within our slack. This temporary continuation need not follow height order. The local geometry and the invariant were proved for any notch.

The added straight cells fill the strip from the original to the temporary graph. Call original vertices old and added vertices future. We check that in each cell **every point of height at most $W$ is strictly inside an old forbidden disk, except possibly future vertices at $W$**. In this check a chord between two points of a closed forbidden disk lies strictly inside it except possibly at its endpoints, by strict convexity.

* In a triangle let $P$ be the bottom endpoint of the split edge, $B$ its higher endpoint, $Q$ the apex. Here $P$ is old (we split only at a minimum below $W$). The closed forbidden disk of $P$ contains the triangle and misses strict containment only at $B,Q$. An old vertex is inside its own forbidden disk.
* In a rhombus write $P$ for the old bottom, $A,B$ for the side vertices and $Q$ for the top. Triangle $PAB$ is covered as before by $P$. If both sides are old, the midpoint of $AB$ is strictly inside the forbidden disks of both $A,B$. Indeed $|AB|$ is at most $2\sin(61^\circ)$ times the larger side length, with an additional allowance of $e$ times that length for unequal lengths, by the angle at $P$ and $|w|\le h$. Half of this is less than $(h/s)$ times the minimum cell depth. Splitting $ABQ$ at that midpoint proves the assertion using the disks of $A,B$. If both sides are future, triangle $ABQ$ lies at or above $W$, and only points of $AB$ can matter.
* In the remaining case let $A$ be old, $B$ future, so $v_A\le W\le v_B<v_Q$. Reflect horizontally if needed to have $B$ on the right of $P$. Let $C$ be the point of $AQ$ at height $v_B$. The part of $ABQ$ below or at that height is triangle $ABC$ (possibly degenerate). Reflect $B$ across the vertical through $P$ to $E$. The point $E$ is on the forbidden circle of $P$ and strictly inside the forbidden disk of $A$: the geodesic angle $APE$ is below $57^\circ+2h<\alpha$ by the bound on the two angular magnitudes and vertical reflection symmetry. The cosine rule gives the strict claim. Also $C$ is in the closed disk of $A$, strictly since $C\ne Q$. If $C$ lies between $E$ and $B$, triangle $ABC$ is covered by the disk of $P$ except possibly the vertices, with $C$ covered strictly by $A$. Otherwise $E$ lies between $C$ and $B$ (the convex cell has $C$ on the left). Split at $E$, using the disk of $A$ on $ACE$ and that of $P$ on $AEB$, with $E$ strictly covered by $A$.

This proves the strip assertion. A point above the original front at or below $W$ is in this strip. Thus every lowest admissible position is one of our original minimum proposals. This proves the required induction on the actual placements, including any ties at distinct locations.

## Termination and limitation

For fixed $h>0$ the continuous rhombus defect $2\delta$ has positive minimum on $[\alpha,2\alpha]$, and $\gamma>0$. Since each move increases $K$ by one of these amounts, infinitely many steps with length bounded by $L$ are impossible. Every move either passes a pair or splits exactly one as yet unsplit ordinary up of the stage. The stage changes therefore occur in finite time and have the claimed counts. Starting with length 3 the length at the end of stage $N$ is $F_{N+4}$, so all estimates apply through that stage.

The order inequalities are exact, but the direction estimates used their total variation over a period, $K$. The bound $K\le2Mh$ loses uniformity. In fact if the directions retain a fixed margin from vertical then the formula for $w$ gives $K\ge c_*Mh$ with a positive constant depending only on the margin. Thus bounding that total independently of length is not a plausible way to finish. One would need cancellation between the label increments and the cumulative $w$ terms in recovering the physical bearings, or a different argument for the directions and synchronization of the splits.

## Supplement for the common-diameter convention in the supplied scripts

The same finite bound applies if the initial three disks are given a common diameter, with the law anchored at the highest seed as in the companion paper ([phyllotaxis-irregularity](../../../phyllotaxis-irregularity)). Here are details since two seeds are then off the law. Work in the original Euclidean coordinates, with lengths divided by the seed diameter and the highest seed at the origin. Put $b=\sin\beta$, $p=\arcsin(2b)$, $U=\exp(i\beta)$, $D=\exp(-ip)$, $\Delta=p+\beta$. The seed vertices are
\[
 A=0,\quad B=D,\quad C=D+U,\quad A'=D+2U
\]
where $A'$ is a translate of $A$. The new diameter is $1-hy$. Propose two successive rhombi with tops $Q_1=U+v_1$ on $A,C$ and $Q_2=2U+v_2$ on $Q_1,A'$.

For explicit error control use the four rows of the linear operator
\[
 T(v_1,v_2)=(U\cdot v_1,-D\cdot v_1,U\cdot(v_2-v_1),-D\cdot v_2).
\]
In each row write $a$ for the vector after the dot, and $Y$ for the sum of heights entering the diameter law for the corresponding contact, with seed heights counted as zero. In order these sums are $y_1,y_1,y_1+y_2,y_2$ for $y_j=jb+\operatorname{Im}v_j$. The squared contact equations are exactly
\[
 T(v)_i=-hY_i/2+h^2Y_i^2/8-|a_i|^2/2.
\]
With the maximum of the two Euclidean norms on the input and maximum absolute entry on the output, $\|T^{-1}\|\le4$: solving for a vector from projections on $U,-D$ costs at most the sum of absolute projections divided by $\sin\Delta>0.91$, and the third row needs only the first projection already known. On $\|v\|\le10h$, $|a_i|\le20h$, $|Y_i|<2$. Applying $T^{-1}$ to the right side maps that ball into itself with Lipschitz constant at most $4(h+h^2+40h)<1$. The fixed point has each row within $212h^2$ of its right side evaluated to first order at zero. Consequently,
\[
 U\cdot(v_2-2v_1)=-bh+\rho_1,\qquad
 D\cdot(v_2-2v_1)=\rho_2,\qquad
 |\rho_i|\le 636h^2.
\]
Since $D=\cos\Delta\,U-\sin\Delta\,iU$, the difference of up bearings on $Q_1Q_2$ and $AQ_1$ is $-bh\cot\Delta$ with error below $3000h^2$, including the vertical rescaling. Indeed $|\arg(U+a)-\beta-iU\cdot a|\le |a|^2$ for $|a|\le20h$ by the log series (here $iU\cdot a$ denotes the real scalar product). Thus the absolute difference is below $0.24h$ since $74^\circ<\Delta<114^\circ$. Both up corrections $w$ exceed $0.4h$ by the formula above. The two cyclic up increments of $z$ are therefore positive: one is $w_1+w_2$ minus the bearing difference, the other is $w_1+w_2+2w_D$ plus that difference. All three directions are within $50h$ of the corresponding original ones, so the initial cross bounds, peak bound and gap below $114^\circ$ still hold. This is a law-consistent seed for the rest of the proof.

For completeness the first two proposals really are forced. In the initial and next two fronts, the directions are within $50h$ of $-p,\beta$ according to type and lengths within $20h$ of 1 (use the displacements just bounded). The projection of any two or more edges onto the sector bisector exceeds $2(1-20h)\cos(57.01^\circ)>1.08$. This gives strict clearance for all nonadjacent pairs. In either move the removed bottom is separated from the new top by at least $3b-20h>1.16$ vertically. The second top clears the first removed bottom by even more. The two straight quadrilaterals are convex and above their bases: the angles at zero rate are between $66^\circ$ and $114^\circ$, and the direction errors above preserve convexity and signs. Both tops are successively higher than all previous vertices.

The strip check for the first minimum $W=y_1$ can use these same two quadrilaterals. After the two moves the only vertex still below $W$ per period is $A$. Fill there by the law-consistent notch proposal, higher than $Q_2$ since the one notch includes $Q_2$, and remove the bottom as in the main proof. For the second minimum $W=y_2$ use the second quadrilateral and the ordinary temporary extension starting at the consistent front, whose minimum proposal is higher than $Q_2$. The old forbidden sets in the original coordinates are given by $|Z-P|+h y_Z/2<(1+d_P)/2$. They are strictly convex (equality in norm convexity requires a common ray from $P$, with only one boundary point per ray). The same strip arguments apply to the two initial quadrilaterals: when both sides are old, the neighbor diagonal is shorter than $1.8$ by the angle and length bounds, putting its midpoint strictly inside both forbidden disks. In the mixed case of the second quadrilateral for $W=y_1$, reflect the future side vertex across the vertical at the bottom as before. The reflected point stays on the bottom's forbidden circle and lies within $2\sin(28^\circ)+40h<0.95$ of the old side vertex, since the angular magnitudes differ by less than $56^\circ$ by the first row of the direction table applied at zero rate and the $50h$ errors. All required contact radii here exceed $0.99$. This proves both minimum claims. Later placements all exceed $y_2$ and hence clear both off-law seeds vertically by at least $3b-10h>1$. No use of the hyperbolic contact formula for off-law disks is needed.

## A sufficient condition for the uniform theorem (conditional)

There is a way to remove the factor $M$ from **all but one hypothesis**. This also specifies an experiment to pursue. Run just the local angle rule, always choosing a minimum proposal, with no search over other pairs. Stop if a sign or hinge goes out of the permitted range, including an attempt to split an $X$. For $h<10^{-10}$ suppose that at every front reached, including the one at which any such failure is tested,
\[
 \operatorname{range}_{D}\theta\le10^{-8},\qquad
 \operatorname{range}_{U,X}(\theta-\alpha\mathbf1_{X})\le10^{-8}
 \tag{*}
\]
in radians. Use the formal types even when testing a possible sign failure. Under this hypothesis the process never stops and it gives a true infinite stacking trajectory. For a statement about every tie resolution assume (*) on each branch. The constants here allow reuse of the direction calculations without optimizing them. **I have not proved (*) uniformly.** This only asks for absolute smallness, not an $O(h)$ bound.

Here is the reduction. On a least-proposal trajectory the range of $-\log t$ on each front is at most $2\ell$. Initially use the two steps of the seed. Inductively, the old minimum-height vertex is a notch bottom with proposal at distance at most $2\ell$ from it, so the chosen height is at most that far above the minimum in log coordinates. The new top lies above the notch bottom and at least as high as the old maximum by the nondecreasing-proposal argument. Thus the range estimate holds on arrival at the new front, before improving its rough bounds. More precisely, to pass from one front to the next we use the already established proposal comparison at the former. On arrival, first prove the direction bounds below, then compare the fresh proposals to the last height as in the minimum argument. With common-diameter seeds start this argument at $A,Q_1,Q_2$.

Consequently the ratio of depths is less than $1+e$ independently of length. In the rough sign bounds, each edge contributes at least $0.13h$ in absolute log depth change: the exact magnitude is $2\operatorname{arsinh}((h/(2s))|\sin\theta|)$. Thus a run of like signs has fewer than 20 edges. For any up, use the nearest downs on each side in the cross inequalities. Their cumulative corrections differ from that of the up by at most $40h$. Replacing those downs by any representative down costs at most $10^{-8}$ by (*). This gives the same cross bounds with error $e$ as in the finite proof, and (*) itself supplies the two family bounds there. All direction and clearance arguments now go through for the chosen moves. In particular the incoming rough bounds follow from the preceding improved bounds, so no failure can be the first. For an unchosen proposal only its height above the three vertices of its notch is needed, which follows directly from the current direction bounds and the one-move error estimates. Thus the local process continues and produces a nonoverlapping stack. It has infinitely many stages by the defect argument with any fixed length cap.

For the global minimum comparison use the actual continuation of this local process in place of the temporary extension. It eventually lifts the whole graph to at least $W$. Otherwise the log heights of inserted vertices remain bounded above by the log height corresponding to $W$ plus $2\ell$, and infinitely many nonoverlapping disks of diameters bounded below lie in a bounded height interval on the cylinder, impossible by area. Until the graph reaches $W$, the same strip proof applies. A cell with future bottom can intersect the region at or below $W$ only at that bottom. All added vertices at $W$ are still original proposals by strict increase at newly created notches. This proves the conditional assertion.
