# Escape from a unit rhombus

## Result and computations

I get an exact answer for **every angle from 9.75° through 60°**, including both endpoints. The proof is computer-assisted. For smaller angles I give two-sided bounds. The cutoff 9.75° is a limit of this proof. I have not shown it is a transition of the optimum.

The answer is identical with and without reflections. Indeed, composing an orientation-reversing placement with a reflection symmetry of the rhombus gives an orientation-preserving placement with the same containment property.

My first computations optimized symmetric broken lines with one or two segments in each half. For a polygonal path with vertices $p_i$, I took all $p_i-p_j$ and their rotations by $\alpha$. The least support of this union over unit normals gives the largest strip width for which this path escapes, by the width test below. One can test all pair normals since they include the edge normals of the convex hull. I used differential evolution on a path of fixed length and rescaled. These are experiments only. See [explore.py](explore.py) and [exploration.txt](exploration.txt). Some results in units of strip width are

| angle | one segment per half | two per half | earlier arc formula continued |
|---:|---:|---:|---:|
| 45° | 2.070552 | 2.056292 | 2.054421 |
| 40° | 2.087706 | 2.071507 | 2.069693 |
| 38° | 2.095146 | 2.076347 | 2.076396 |
| 36° | 2.102924 | 2.081069 | 2.083448 |
| 30° | 2.070552 | 2.070552 | 2.106752 |
| 20° | 2.128356 | 2.128356 | 2.153162 |
| 5° | 2.254764 | 2.241825 | 2.242557 |

At 36° the two directions on the rising half were about 62.27° and 45.73°. On the positive side the measured widths fell below one between about 24.87° and 36°, then again above 72°. This suggested allowing an extra gap, imposing exact contact at 36° and 72°, and inserting an arc only when the intermediate widths start to fail. At 20° and 30° the numerical candidate was an equilateral V. These conjectures lead to the following theorem. I used the supplied earlier report for the arc and projection ideas and give the arguments here including the changes needed at smaller angles.

### Exact formula

Use radians in all formulas, with a degree symbol indicating conversion. Put
$$
 h=\alpha/2,\quad b=\pi/2-h,\quad p=b-\alpha,\quad
 S=\sin b,\quad C=\cos b,\quad l=\pi/6-h.
$$
For a side-one rhombus the answer is
$$
 \boxed{E(R_\alpha)=\sin\alpha\ M(\alpha)}.
$$

* **9.75° to 30°**. Take $M=2\sec l$.
* **30° to $\alpha_1$**. Define
$$
 d=\arctan\frac{-\cos(b+p)}{2\sin\alpha+\sin(b+p)},\qquad
 x=p-d,\quad y=p+d,\quad a=y.
$$
To define the endpoint $\alpha_1$, use these parameters on $[30°,37°]$ and solve
$$
 \begin{pmatrix}
 \sin(p+x)&2\sin y\cos p\\
 \sin(b+x)&\sin(b+y)
 \end{pmatrix}
 \binom{L}{R}=\binom{1}{1}.
 \tag{1}
$$
Set $\Delta=2(L\sin x+R\sin y)$ and $Y=2\cos d-\Delta\cos x$. Then $\alpha_1$ is the unique root of $Y=1$ in $(36°,37°)$.
* **$\alpha_1$ to 60°**. For $0\le x\le\pi/6$ set
$$
 \begin{split}
 d&=(p-x)_+,\quad y=x+2d,\quad a=b-\arccos(2S\sin x),\\
 \Delta&=(2\cos d-1)/\cos x,\quad q=\tan((b-a)/2),\\
 X&=C+Sq,\qquad F(x)=2X-\Delta .
 \end{split}\tag{2}
$$
Use the **largest** $x$ with $F(x)\ge0$.

In both regimes starting at 30° the formula is
$$
 \boxed{M=2\left(2\sin d+a-y+\frac{\cos a}{S}\right)}.\tag{3}
$$
The transitions, rounded, are

| angle | change as the angle increases |
|---:|---|
| 30° | each arm of the V splits into two segments |
| $\alpha_1=36.374099323568°$ | circular arcs appear |
| $\alpha_2=40.955197931277°$ | $p=x$, the extra corner disappears |
| $\alpha_3=45.942754469527°$ | $x=30°$, a horizontal join starts to grow |

Here $\alpha_2$ solves $F(p)=0$ in $(40°,41°)$ and $\alpha_3$ solves $F(30°)=0$ in $(45°,46°)$. In particular **the earlier 45°–60° claim holds**. Its formula with $s=\sin x$ is exactly (2)–(3) with $d=0$, valid down to $\alpha_2$. Indeed $q=\sqrt{(1-2Ss)/(1+2Ss)}$ and $\Delta=1/\sqrt{1-s^2}$ there.

| angle | $E$ in side-one units |
|---:|---:|
| 9.75° | 0.374094472089 |
| 10° | 0.383199129812 |
| 20° | 0.727940468532 |
| 30° | 1.035276180410 |
| 35° | 1.194342923248 |
| 38° | 1.278047867540 |
| 40° | 1.330361755346 |
| 45° | 1.452695351850 |
| 46° | 1.475809550598 |
| 50° | 1.562377438849 |
| 60° | 1.732050807569 |

At 30° this gives $\sec15°=\sqrt6-\sqrt2$. At 60° it gives $\sqrt3$.

## Widths and a projection inequality

Write $u_t=(\cos t,\sin t)$, $v_t=(-\sin t,\cos t)$. Divide lengths by $\sin\alpha$ throughout the proof. The rhombus becomes the intersection of two unit-width strips with normals separated by $\alpha$. The offsets of their midlines can be independently prescribed by translating, since the normals are independent. Thus a compact path fits in the open rhombus in some orientation exactly when its widths
$$
 w(t)=\max_r \gamma(r)\cdot u_t-\min_r \gamma(r)\cdot u_t
$$
are both below one at some $t,t+\alpha$. This tests every rotation. Width is continuous and $\pi$-periodic. Call a direction good when $w\ge1$ and bad otherwise. For escape no two bad directions can differ by $\alpha$ modulo $\pi$. In particular every bad component has length at most $\alpha$.

For any competitor parametrized by arc length, let $D$ be its displacement. When $D\cdot u_t\ge0$,
$$
 w(t)\le\int(\gamma'(r)\cdot u_t)_+\,dr .\tag{4}
$$
Indeed the positive variation of the absolutely continuous projection dominates its negative variation. One of these two variations dominates the range by the order of a maximum and a minimum.

Take the horizontal axis along $D$ (arbitrary if zero). If the vertical direction is good put $B=\pi/2$, $g=0$. Otherwise recenter angles so the bad component containing the vertical becomes $(B,\pi-B)$ of length $g=\pi-2B$. This changes the axis by at most $g/2$. Thus $b\le B\le\pi/2$, the endpoints $\pm B$ are good, and (4) applies on $[-B,B]$. For $g>0$, translating that component by $\pm\alpha$ and using closedness forces
$$
 \pm[B-\alpha,B-\alpha+g]\quad\text{good}.\tag{5}
$$
These intervals are inside $[-B,B]$ since $g\le\alpha$.

For a positive finite measure $\mu$ on good angles in this range put
$$
 K(e)=\int(e\cdot u_t)_+\,d\mu(t),\quad |e|=1.
$$
By (4) and integration the path length is at least $\|\mu\|/\sup K$, where $\|\mu\|$ denotes total mass. Two useful facts follow.

1. The supremum is the supremum of $|\int_J u_t\,d\mu|$ over subsets $J$. For fixed $e$ one selects positive scalar products and then interchanges the suprema. Consequently moving the directions so all pairwise distances weakly increase within $[0,\pi]$ cannot increase $\sup K$. Square each subset norm and integrate the cosine of pairwise distances, retaining the original point labels.
2. For ordered atoms spanning at most $\pi$ it suffices to bound every prefix and suffix vector sum, including the total. An open semicircle selects such a set up to points with zero scalar product. Indeed two distinct interior boundaries would be $\pi$ apart.

## Verification of the parameters for 30°–60°

The checks of the parameters in this section use [verify.py](verify.py). The checking method and outputs are given at the end.

On $[30°,37°]$ the first check for (1) encloses the determinant strictly below zero and $L,x,d$ strictly above zero. It checks
$$
 x'<0,\qquad R'>0,\qquad (\Delta\cos h)'>0,\qquad Y'<0,
 \qquad M<2.09 .
$$
At 30° direct substitution gives $d=15°$, $x=30°$, $y=60°$, $L=\sec15°$, $R=0$, $\Delta\cos h=1$. The signs of $Y-1$ at 36° and 37° are respectively positive and negative. This proves all the sign and uniqueness claims needed for (1). The numerator of $\tan d$ decreases and its positive denominator increases on this band, so $d\le15°<\alpha$ and $y<b$.

For (2) on $[36°,60°]$, $F$ is strictly decreasing in $x$ with $F(0)>0$. Indeed $X$ decreases and $\Delta$ increases, as $0\le d\le36°$ decreases and $\cos x$ decreases. Also $a\le b-h=90°-\alpha$. At fixed $x$, $X$ increases strictly with $\alpha$, because $q$ increases weakly and $-S+Cq<0$ for changing $b$ at fixed $q$. This proves the claimed uniqueness for $F(30°)=0$ when $p\le30°$. For $F(p)$ one has $d=0$ and $p$ decreases, giving strict increase as well. The signs at the indicated brackets are certified. For $\alpha<40°$ one already has $p>30°$.

To check the meeting of (1) and (2), denote the parameters of (1) by subscripts 0. Throughout $[30°,37°]$ one has
$$
 2S\sin x_0=\cos(b-y_0).
 \tag{6}
$$
Expanding $2S\sin(p-d)=\cos(\alpha-d)$ gives exactly the defining tangent of $d$. Work on $[36°,37°]$. Let $P=(-\Delta_0/2,0)$, $Q=-P$, $H=Q+L v_{x_0}$ and $T=H+R v_{y_0}$. Then $T$ is on the vertical axis. Equations (1) give
$$
 (H-P)\cdot u_p=1,\qquad (T-P)\cdot u_b=1.
$$
Since $u_{x_0}+u_{y_0}=2\cos d_0\,u_p$, we have $(T-P)\cdot u_{y_0}=Y$. Resolving $T-P$ in the $u_b,v_b$ basis therefore gives
$$
 \Delta_0/2=C+S\frac{Y-\cos(b-y_0)}{\sin(b-y_0)}.
$$
At $x_0$ the arc formula gives $a=y_0$ by (6). Hence
$$
 F(x_0)=(1-Y)\left(\frac{2S}{\sin(b-y_0)}+\frac1{\cos x_0}\right).
$$
At the transition both formulas agree. From there to 37°, $F(x_0)\ge0$, so the chosen $x\ge x_0$. Since $x\le30°<p$ here, $y=2p-x$ decreases and $a$ increases with $x$, giving $a\ge y$.

The arc check on $[36°,60°]$ gives $x>27°$, $d<9°$, $a>0$ and $M<2.09$ up to 45°, $M<2.06$ from 45° on. It verifies $a>y$ on $[37°,42°]$, $p<x$ on $[42°,60°]$, and $\Delta\cos h>1$, $F(30°)<0$ on $[36°,42°]$. When $d=0$, $y=x$ and $a\ge x$ follows from $2S\sin x\ge\cos(b-x)$, equivalent to $x\ge h$. This last inequality follows up to 46° from $x>27°$, and thereafter from $x=30°$. In this case $\Delta\cos x=1$.

## The paths and the matching projection measure for 30°–60°

Use $P=(-\Delta/2,0)$ and $Q=-P$. Describe the path from $Q$ towards $P$, finishing by vertical-axis reflection and reversal of its first half. Scale all coordinates by $\sin\alpha$ for the original forest.

**Two segments per half.** Take $H=Q+L v_x$, $T=H+R v_y$ as above. Then $H-P$ projects to one at $p$, and $T-P$ to one at $b$. Both $H-P$ and $T-P$ project to $Y\ge1$ at $y$. Hence $[p,b]$ is good. Here we used that a vector projecting to at least one at two angles less than $\pi$ apart does so throughout the interval, by the cosine formula. The endpoints give good widths through $[0,h]$.

**With arcs.** Use
$$
 H=P+u_y-\tan(d/2)v_y,\qquad
 T=P+u_a+qv_a=P+u_b-qv_b .
$$
Go from $Q$ to $H$, then to $P+u_y$, along $P+u_t$ from $y$ to $a$, and straight to $T$. Join $T$ horizontally to its reflection and finish as above. The half-angle identity proves the equality for $T$. Its horizontal coordinate is $X-\Delta/2\ge0$, positive only if $x=30°$. Also
$$
 (H-P)\cdot u_x=\cos(2d)+\tan(d/2)\sin(2d)=2\cos d-1.
$$
Thus $H-Q$ is a positive multiple of $v_x$ since its vertical component is $\sin(y-d/2)/\cos(d/2)>0$. The other tangent directions are $v_y$ and $v_a$.

For $d>0$, $H-P$ projects to one at both $p$ and $y$. The arc supplies unit projections over $[y,a]$, and $T-P$ at $a,b$. This proves goodness on $[p,b]$, with $[0,h]$ supplied by the endpoints. For $d=0$ the endpoints supply $[0,x]$, so all of $[0,b]$ is good. In each construction reflection gives the negative angles. Besides the vertical gap $(b,\pi-b)$ the only possible bad directions lie in $\pm(h,p)$ if $p>h$. Each such interval has length $90°-2\alpha\le\alpha$, the two are separated across zero by $2h=\alpha$, and their distance to the vertical gap is $b-p=\alpha$. All endpoints are good, proving escape.

**The measure.** Define $m=2\sin d$ and $k=\cos a/S$. Use mass $m$ at each of $\pm p$, mass $k$ at each of $\pm b$, and ordinary angular measure on $\pm[y,a]$. Its mass is (3). Both (6) and (2) give
$$
 \sin a+kC=2\sin x,\quad kS=\cos a.
$$
The vector integral over the positive angles is $(\sin x,\cos x)$. Indeed $m\cos p=\sin y-\sin x$ and $m\sin p=\cos x-\cos y$ when $d>0$, and both identities hold for $d=0$.

By symmetry in the horizontal axis and nonnegative horizontal components we need only test $e=u_{\pi/2-z}$, $0\le z\le\pi/2$. Positive angles contribute $\cos(z-x)$. For $d>0$ the atom at $-p$ adds $m\sin(z-p)$ when $z\ge p$, changing the sum to $\cos(z-y)$. When $d=0$ it already equals $\cos(z-y)$. Starting at $y$ the negative interval contributes $1-\cos(z-y)$, less $1-\cos(z-a)$ once $z\ge a$. Finally all terms contribute when $z\ge b$. The kernel is therefore
$$
 \begin{cases}
 \cos(z-x)&0\le z\le p\quad(d>0),\\
 \cos(z-y)&p\le z\le y\quad(0\le z\le y\text{ if }d=0),\\
 1&y\le z\le a,\\
 \cos(z-a)&a\le z\le b,\\
 2\sin x\sin z&b\le z\le\pi/2 .
 \end{cases}
$$
In particular it never exceeds one.

This calculation also verifies the exact lengths. Traverse the constructed curve from $P$ to $Q$. Its tangent angle decreases from $\pi/2-x$ to $-\pi/2+x$, with possible jumps, by the listed directions and reflection. For each positive angle of the measure the projection first increases then decreases (allowing constant portions), since its derivative changes from nonnegative to nonpositive at tangent angle $t-\pi/2$. Its positive variation equals the projection from $P$ to its maximum. This is one at $p$ when $m>0$ (maximum at $H$), at $t\in[y,a]$ (maximum on the arc), and at $b$ (maximum at $T$). In the two-segment case $[y,a]$ has zero measure. Reflection and reversal give the same positive variation for the negative angles. Every tangent used has kernel one, by the formula at $z=x$, $z\in[y,a]$, and, if the horizontal join has positive length, $z=\pi/2$ with $x=30°$. Integrating in either order gives path length exactly $M$.

### Why these directions suffice for every competitor

We now use the gap $g$ of the arbitrary competitor, without assuming any symmetry of its curve.

* For $g>0$ shift every positive direction of the measure by $B-b$ and every negative one by $-(B-b)$. Distances weakly increase. The outer atoms land at $\pm B$ and the inner atoms at $\pm(B-\alpha)$, good by (5). In the two-segment case this finishes the bound. For the arc case $y\ge p$ and $a-p\le\alpha/2$ since $a\le90°-\alpha$. Thus $g\ge\alpha/2$ suffices to place the entire interval in (5).
* For the remaining arc case $0<g<\alpha/2$, use $\pm t,\pm B$ where $t=B-\alpha$, with masses $r,1-r$ respectively on each side. For $36°\le\alpha\le45°$ take $r=34/100$, $H_*=2.09$, and for $45°\le\alpha\le60°$ take $r=15/100$, $H_*=2.06$. Write $s=1-r$. For a test vector in the first quadrant the possible contributing sets are the positive pair, that pair plus $-t$, or all four. Their vector norms squared are
$$
 r^2+s^2+2rs\cos\alpha,\qquad
 4r^2\cos^2t+s^2+4rs\cos t\cos B,\qquad
 (2r\cos t+2s\cos B)^2 .
$$
The first is largest at the left endpoint. Bound the others by substituting $B=90°-\alpha/4$ and $t=90°-5\alpha/4$ at the right endpoint, since these are lower bounds on both angles. The four endpoint checks in the script (two bands, two endpoints each) give norms below $2/H_*$. Hence the length exceeds $H_*\ge M$.
* For $g=0$ and a good horizontal, horizontal variation is at least one and vertical variation at least two since vertical displacement vanishes. Integrating the vector of absolute derivatives gives length at least $\sqrt5$. Otherwise $\pm\alpha$ are good. Use masses one at $\pm\alpha$ and two at $\pm90°$. The same three squared norms are $5+4\sin\alpha$, $4+4\cos^2\alpha$, $4\cos^2\alpha$. The last two are at most seven. The first is at most $5+4\cos45°$ up to 45°, and $5+4\cos30°$ thereafter. These give lengths greater than $2.09$ and $2.06$ respectively, by the checked comparisons to $6/H_*$.

This proves the theorem on $[30°,60°]$.

## The equilateral V for 9.75°–30°

For every $0<\alpha\le30°$ take two successive sides of an equilateral triangle of side $\sec l$ with the missing side horizontal. Projections onto the three side directions give width at least one within angular distance $l$ of $0,60°,120°$ modulo $180°$. The complementary open gaps have length $\alpha$ and are separated by $60°-\alpha\ge\alpha$, so this is an escape path. Its normalized length is $2\sec l$. No smaller equilateral V works because the width at angle $t$ is exactly the arm length times the largest absolute cosine relative to the three side directions. Shorter arms enlarge a bad interval beyond $\alpha$.

The following lemma supplies extra directions even when the path has no symmetry.

**Pair lemma.** For any $c$ there is a $v\in[c-\alpha,c]$ with both $v$ and $v+\alpha$ good. Indeed the closed sets where the first and second angles are respectively good cover this connected interval. If both are nonempty they intersect. If one is empty the other covers the interval, so its two endpoint angles give a good pair (and in fact contradict emptiness).

Apply the lemma also to the reflected set of directions. Use $c=28°$ for $[9.75°,10°]$, $c=28.5°$ for $[10°,15°]$ and $c=30°$ for $[15°,30°]$. Thus for some independent $v,w\in[c-\alpha,c]$, with $u=v+\alpha$ and $z=w+\alpha$, all of
$$
 -B,\quad -z,\quad -w,\quad v,\quad u,\quad B
$$
are good. These angles are ordered in $[-B,B]$, since $0\le v,w$ and $u,z\le60°<b$. By the distance inequality it is enough to prove a bound on the kernel with $B$ replaced by $b$ and then move the two outer atoms outwards. This includes $g=0$.

### Six-direction inequality

For the listed ranges, the six angles $(-b,-z,-w,v,u,b)$ admit nonnegative masses of sum at least $2\sec l$ with kernel at most one. Here is the proof with a finite certificate [pairs.py](pairs.py). There are two tests, the first handling the equality cases and the second certifying strict inequalities on boxes.

**Equal masses within each pair.** Use masses $(j,s,s,r,r,k)$. Require the vector sum of the last four atoms to be $u_{60°}$ and the sum of the first four to be $u_{-60°}$. Taking determinants against the outer directions gives
$$
 Ar+Bs=\sin l,\qquad Cr+Es=\sin l,
$$
where, locally in this test only,
$$
 A=\sin(b-v)+\sin(b-u),\quad B=\sin(b+w),\quad
 C=\sin(b+v),\quad E=\sin(b-w)+\sin(b-z).
$$
The remaining $j,k$ are uniquely fixed by the vertical components, e.g.
$$
 k\sin b=\sin60°-r(\sin v+\sin u)+s\sin w.
$$
The test requires $A>C>0$, $E>B>0$ and
$$
 0<r=\sin l\frac{E/B-1}{A(E/B)-C}
 <\min\{1/4,2\sin(30°-v),2\sin(u-30°)\},
 \tag{7}
$$
and the corresponding conditions for $s$ by exchange $(A,C,v,u)\leftrightarrow(E,B,w,z)$. Positivity of $B,C$ follows from the angle ranges. For interval evaluation the fraction increases with $E/B$ since $A>C$, decreases with $A$, and increases with $C$. These checks also give $j,k>0$ by the vertical equations.

The first four atoms sum to a unit vector. Deleting the fourth gives squared norm $1+r^2-2r\sin(30°-v)\le1$. Adding the fifth to the first four gives $1+r^2-2r\sin(u-30°)\le1$. The shorter prefixes have norm at most that of the first three since their angles are on one side in a quadrant. The suffix bounds follow by exchange. The full vector is $(1,0)-R_0$ with $R_0=r u_v+s u_{-w}$, since the middle two atoms were counted twice. Here $|R_0|\le r+s<1/2$ and $(R_0)_x\ge (r+s)\cos30°$, so its subtraction leaves norm at most one. This proves the kernel bound.

Taking scalar products of the two prescribed unit sums with their own directions and adding gives
$$
 2=(j+k)\cos l+r[\cos v+\cos(60°-u)]
                  +s[\cos w+\cos(60°-z)].
$$
Each bracket is at most $2\cos l$ by the cosine sum identity, so the total mass is at least $2\sec l$.

**Interpolation test.** In each angle band use the cube with coordinates $a_0,t_0,q_0\in[0,1]$ where $\alpha$ varies linearly from the lower to the upper limit with $a_0$, and $v=c-t_0\alpha$, $w=c-q_0\alpha$. Every angle is affine separately in each variable. Its extrema on any subbox occur at corners, also justifying the hull used in (7).

At each corner of a box use six integer weights from the accompanying files divided by $10^9$. The checker verifies their nonnegativity and sum two. For each prefix and suffix $I$, form
$$
 V_I=\sum_{i\in I} f_i u_{\theta_i}
$$
with weights $f_i$ and the six angles $\theta_i$. The corner margin is $\cos l-\max_I|V_I|$. Let $m_*$ be the smallest such margin over the eight corners. Extend the weights by multilinear interpolation, retaining nonnegativity and sum two.

For each coordinate $j$ rescaled to $[0,1]$ in this box, let $D_{ij}$ and $J_{ij}$ be the largest absolute edge changes parallel to $j$ of angle $\theta_i$ in radians and weight $f_i$, respectively. Let $W_i$ be the maximum corner weight. The changes also bound the corresponding partial derivatives throughout the box by separate affinity. Twice differentiating $f_i u_{\theta_i}$ in that variable gives a norm bound $2J_{ij}D_{ij}+W_iD_{ij}^2$. Thus every $V_I$ differs from the multilinear interpolant of its corner vectors by at most
$$
 \epsilon=\tfrac18\sum_{i,j}(2J_{ij}D_{ij}+W_iD_{ij}^2).
$$
Indeed the one-variable linear interpolation error is bounded by $s(1-s)\sup|f''|/2$ at $s$, by the scalar interpolation remainder applied to each unit projection. Apply this in each variable in turn and telescope, using that interpolation takes convex combinations and cannot increase the uniform error.

The test accepts when $\epsilon<m_*$. The interpolated corner norms are bounded by the interpolated $\cos l$ minus $m_*$, and $\cos l$ is concave here as a function of $a_0$. Hence $|V_I|\le\cos l$ throughout. Scaling all weights by $\sec l$ proves the assertion.

The checker starts with the whole cube, accepts a box only by (7) or the interpolation test, and otherwise bisects it into two closed boxes. The choice of splitting axis only affects efficiency. The checked counts of accepted boxes were

| band | equal masses | interpolation |
|---|---:|---:|
| 9.75°–10° | 96 | 2224 |
| 10°–15° | 265 | 4034 |
| 15°–30° | 81 | 334 |

This finishes the six-direction inequality. Applying (4) proves the lower bound for the V without restricting the competitor to polygonal, convex or symmetric paths.

## Smaller angles and the remaining gap

For $0<\alpha<9.75°$ let $U$ be the value (2)–(3) **forcing $d=0$** for every trial $x$, so $y=x$. Let
$$
 n=\left\lfloor\frac{a-x+\alpha}{2\alpha}\right\rfloor.
$$
I get the rigorous bounds
$$
 \boxed{U\cos h\ \le\ \frac{E(R_\alpha)}{\sin\alpha}\ \le\
 \min\{2\sec l,\ U-2n(\alpha-2\sin h)\}.}
$$
Here $F$ is again strictly decreasing and positive at zero, and $F(30°)<0$ follows from its sign at 10° by monotonicity in $\alpha$ with $d=0$. The small-angle check gives $x>16°$, $x+\alpha<a<38°$ throughout. The same arc construction and measure therefore apply for a prescribed good interval $[-b,b]$.

For the upper bound on each arc replace the pieces on $[x+2i\alpha,x+(2i+1)\alpha]$, $0\le i<n$, by their chords. All earlier witnesses of goodness remain except possibly inside the open intervals replaced and their negatives. Those gaps have length $\alpha$, separation at least $\alpha$, and are farther than $\alpha$ from the vertical gap and across zero. The lengths saved give the formula. The V is also available.

For the lower bound first move the two outer atoms of the arc measure to $\pm B$. This preserves the kernel bound by the distance inequality. The continuous density is at most one. On every remaining bad component $(r,r+g')$ inside $[-B,B]$, transfer the measure at $r+t$ to the good endpoints with coefficients
$$
 \frac{\sin(g'-t)}{\sin g'},\qquad \frac{\sin t}{\sin g'}.
$$
These preserve the vector exactly by the sine rule, so total mass cannot decrease. The coefficients sum to at most $\sec(g'/2)\le\sec h$ so the transfer is finite even for countably many gaps. For a fixed test vector the positive-part kernel is unchanged unless the scalar product changes sign within the gap. At most one open gap can contain such a zero since the whole interval has length at most $\pi$. The pointwise increase is nonnegative by subadditivity, so it is bounded after integration by using unit density throughout this gap. With a positive portion of length $z$ the increase for unit density is
$$
 \tan(g'/2)\sin z-(1-\cos z)
 \le\sec(g'/2)-1.
$$
Indeed the transferred weight at either endpoint is $\int_0^{g'}\sin t\,dt/\sin g'=\tan(g'/2)$ and the positive endpoint projects to $\sin z$. This proves the new kernel is at most $\sec h$ and gives the lower bound.

### A four-segment improvement and where the V fails

The equilateral V with arm length $\sec l$ is **strictly suboptimal for every $0<\alpha\le9.62°$**. The following path gives a further upper bound, useful in particular near 9°. Write
$$
 e=4°-\alpha/5,\quad v=l+e,\quad u=v+\alpha,\quad
 q_*=\tan(l-e/2),\qquad
 (X_*,Y_*)=u_b-q_*v_b.
$$
These letters are local to this construction. Put
$$
 x_*=\arccos\big(1/(2X_*)\big),\qquad
 r=\tan x_*+\tan((v-x_*)/2).
$$
Use $P=(-X_*,0)$, $Q=-P$, $T=(0,Y_*)$, $H=Q+r v_{x_*}$. Take $Q,H,T$, the reflection of $H$ across the vertical axis, and $P$, in that order.

The interval check below ensures $0<x_*<v$. The endpoints cover $[0,x_*]$. The vector $H-P$ projects to one at $x_*$ and at $v$ since
$$
 2X_*\cos v + r\sin(v-x_*)=1
$$
by expansion using $2X_*=\sec x_*$. Thus it covers $[x_*,v]$. Since $b-u=2l-e$, the vector $T-P$ projects to one at $u,b$ and covers $[u,b]$. The possible gaps are $(v,u)$, its negative and the vertical gap. Each has length $\alpha$ and the separations $2v$ and $b-u$ are at least $\alpha$ on this range. This proves escape. Its normalized length is
$$
 W=2\left(r+\sqrt{(X_*-r\sin x_*)^2+(Y_*-r\cos x_*)^2}\right).
$$
The function `polygon` in [verify.py](verify.py) checks $0<x_*<v$ and $(W-2\sec l)'>0$ on 962 closed intervals of width $0.01°$ covering $[0°,9.62°]$. At 9.62° the difference lies between $-0.00001710$ and $-0.00001709$, proving the strict comparison throughout. This leaves the optimality of the V unresolved only on $(9.62°,9.75°)$ within the tested range up to 30°. I do not claim optimality of this four-segment construction.

Some outward-rounded normalized bounds, using the best of the available upper bounds, are

| angle | lower | upper |
|---|---:|---:|
| 1° | 2.2708008928 | 2.2708833739 |
| 5° | 2.2404229829 | 2.2424466493 |
| 8° | 2.2171997209 | 2.2214708719 |
| 9° | 2.2093740587 | 2.2144570188 |

The bounds have relative gap at most $\sec h-1$ and recover the normalized strip limit $U(0)=2.27829164144\ldots$ by continuity of the unique root. The value at zero here refers to the limit only.

**Unresolved.** I did not obtain a matching measure and curve below 9.75°. When a gap is moved through the continuous part of the measure the transfer estimate pays for the largest possible kernel increase. It does not optimize the relative positions of several gaps. I would next keep the gap endpoints as variables, solve for the tangent directions that saturate the kernel between consecutive endpoints, and test when a second pair of gaps improves a single pair. I have no proof that an optimum there is symmetric or has a prescribed number of gaps.

## Reproduction and scope of the finite checks

Run from this directory with Python and python-flint (tested with 0.9.0), assertions enabled.

```
python3 -B verify.py
python3 -B pairs.py
```

The full outputs are [verify.txt](verify.txt) and [pairs.txt](pairs.txt). No floating optimizer is required for verification. [weights-9.75.txt](weights-9.75.txt), [weights-10.txt](weights-10.txt) and [weights-15.txt](weights-15.txt) have three integer grid coordinates (denominator $2^{14}$), followed by six integer weights. Optional regeneration with NumPy and SciPy via `python3 -B pairs.py --generate` overwrites those three files. The numerical search only proposes weights. [explore.py](explore.py) is likewise optional and uses NumPy and SciPy.

Both proof programs use Arb enclosing arithmetic at 150 bits. The coefficient of degree one in a truncated series with input $t+\varepsilon$ encloses the derivative at every $t$ in the input ball. In [verify.py](verify.py) the 700 intervals of width $0.01°$ for (1), the 2400 intervals of width $0.01°$ for (2), and the 100 intervals of width $0.1°$ for the small-angle bound are closed and cover their stated ranges. For a parameter box, two bisections enclose the clipped root of (2). The lower bracket moves up only for certainly positive $F$ and the upper bracket moves down only for certainly negative $F$. Thus an ambiguous sign never excludes a possible root. For the three transition angles ordinary bisection requires a certified sign at every step. Checks depending on a bound for $M$ evaluate (3) on the entire parameter and root boxes.

In [pairs.py](pairs.py), all angle, norm, and error comparisons for acceptance use enclosing arithmetic, including all edges of every accepted interpolation box. Approximate conversion for selecting the subdivision axis cannot certify a box. No tolerance on a failed inequality is allowed. The full proof for the exact interval uses these finite checks, while the optimization experiments and proposed future directions carry no proof weight.

VERDICT: PARTIAL
