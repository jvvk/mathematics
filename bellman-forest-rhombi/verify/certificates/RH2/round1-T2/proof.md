# Escape from the 45° rhombus

The result below covers all side-one rhombi with acute angle
$\pi/4\le\alpha\le\pi/3$. Angles in formulas are in radians. Write
$u_t=(\cos t,\sin t)$ and $v_t=(-\sin t,\cos t)$.

## Exploration and conjecture

I divided all lengths by $\sin\alpha$, making the strip width one.
For vertices $p_i$ of a polygonal path, put
$D=\{p_i-p_j\}_{i,j}$. The support function of
$\operatorname{conv}(D\cup R_\alpha D)$ at $u_t$ is
$\max(w(t),w(t-\alpha))$, where $w$ is path width.
The minimum support can be computed using normals to lines through pairs
of points in the union, since these include all edge normals. Thus for a
path of unit length the reciprocal minimum is the normalized length
needed to escape. I optimized this numerically with differential evolution
in [explore.py](explore.py). Floating-point results for $45^\circ$ were

| Segments | Normalized length | Original length |
|---:|---:|---:|
| 1 (exact straight-path formula) | $\sec(3\pi/8)$ | 1.8477590650 |
| 2 | 2.0705523616 | 1.4641016157 |
| 3 | 2.0662812825 | 1.4610815067 |
| 4 | 2.0562917300 | 1.4540178264 |

For the segment the interval of directions with width below one has
length $2\arcsin(1/L)$ for normalized length $L\ge1$. It must have
length at most $\alpha$. The other rows are experimental, without any
claim of optimality among paths of the indicated complexity.

The four segment lengths in normalized units were approximately
$0.707412,0.320734,0.320737,0.707408$. After centering the chord
horizontally, the widths touched one near $31.17^\circ$, $42.87^\circ$
and $67.5^\circ$ and their negatives. This suggested replacing the two
intermediate contacts on each side by an arc of contacts. My conjecture
was that the shortest path consists of straight pieces tangent to two
unit circles centered at opposite endpoints, with arcs along the circles.
I also tested discrete positive-projection bounds in [lp.py](lp.py).
The proof below uses continuous projection bounds and does not rely
on any optimizer.

As a separate floating-point check, [check_geometry.py](check_geometry.py)
constructed a polygonal approximation, sampled widths and checked the
projection kernel at every integer angle from 45 to 60 degrees. Selected
outputs in side-one units were

| Angle | Length | Central straight segment |
|---:|---:|---:|
| 45° | 1.452695352 | 0 |
| 46° | 1.475809551 | 0.000949080 |
| 50° | 1.562377439 | 0.070769624 |
| 56° | 1.672593741 | 0.186143563 |
| 60° | 1.732050808 | 0.267949192 |

## The value

Set
$$
 A=\pi/2-\alpha,\qquad \beta=\pi/2-\alpha/2,\qquad
 S=\sin\beta,\quad C=\cos\beta.
$$
For $0\le s\le 1/2$ define
$$
 z=2sS,\quad q=\sqrt{\frac{1-z}{1+z}},\quad
 X=C+Sq,\quad d=\frac{1}{2\sqrt{1-s^2}}.
$$
Choose $s$ as the largest number in this interval with $X\ge d$.
At these chosen values set
$$
 c=\arcsin s,\quad a=\beta-\arccos z,\quad
 k=\cos a/S,\qquad M=2(a-c+k).
$$
Then the answer is
$$
 \boxed{E(F_\alpha)=\sin\alpha\ M.}
$$
For $45^\circ$ take $S=\sqrt{2+\sqrt2}/2$,
$C=\sqrt{2-\sqrt2}/2$. Here $s$ is the unique root of $X=d$
in the specified interval, so this is an exact expression using an
algebraic number and inverse trigonometric functions. Numerically
$$
 s\approx0.495891522553665,\qquad
 c\approx29.72855554^\circ,\quad a\approx43.88931542^\circ,
 \qquad E(F_{\pi/4})\approx1.4526953518501118.
$$

### Checks on the parameters

$X-d$ is continuous and strictly decreasing in $s$, positive at zero.
At fixed $s$, as $\beta$ increases from $\pi/3$ to $3\pi/8$, $q$
decreases weakly and $C+Sq$ decreases strictly since $-S+Cq<0$
with $q$ held fixed. Thus $s$ is smallest at $45^\circ$. There,
direct rational bounds give
$$
 0.49589152255366476831850708 < s < 0.49589152255366476831850709,
 \qquad 2.05442146858278334<M<2.05442146858278335.
$$
Details are in the numerical certificate below. In particular, throughout
the range
$$
 \sin c>.495,\qquad \cos c<.869,\qquad
 \cos(\pi/4+c)<.265,\qquad c\le\pi/6.
$$
Also $a\le A$ because $z\le S$ and $\arccos S=\alpha/2$.
If $s=1/2$
then $a=A\ge c$. Otherwise $X=d$ and
$z> .99\sqrt3/2>\cos(\pi/4)$, so $0<a<\beta$.
Since $q=\tan((\beta-a)/2)$, we have
$$
 X=\cos a-q\sin a,\qquad
 k-q=\frac{X\cos(\beta-a)}{S}=2sX.                 \tag{1}
$$
The first identity follows by expressing $X$ as
$\cos((a+\beta)/2)/\cos((\beta-a)/2)$. For the second, use
$\cos a=C\cos(\beta-a)+S\sin(\beta-a)$ and
$\sin(\beta-a)=q(1+\cos(\beta-a))$.
To see $a\ge c$ also in the root case, if $a\le c\le\pi/6$
then $X\ge\cos c-q\sin c$. Here $q<1/3$ since
$z>.99\sqrt3/2>.8$. This gives $X>\sqrt3/2-1/6>1/\sqrt3\ge d$,
a contradiction. Hence $c\le a\le A\le\pi/4$.

## The path

The rhombus is the intersection of two strips of width $\sin\alpha$
whose normals differ by $\alpha$. After normalization, define
$w(t)=\max_r \gamma(r)\cdot u_t-\min_r \gamma(r)\cdot u_t$.
The two strip normals are linearly independent, so translating the
intersection can prescribe both strip offsets arbitrarily. A compact
curve fits in the open intersection in a given orientation if and only
if both widths are strictly less than one. Thus, on the circle of directions modulo
$\pi$, the open set of **bad** directions $w(t)<1$ must be disjoint
from its translate by $\alpha$ for an escape path. Call $w(t)\ge1$
good. In particular an interval of bad directions has length at most
$\alpha$, and having all of $[-\beta,\beta]$ good suffices to escape.

Work with strip width one. Let $P=(-d,0)$ and $Q=(d,0)$.
Starting at $Q$, take the segment to $P+u_c$, the circular arc
$P+u_t$ for $c\le t\le a$, and the tangent segment to
$$
 T=P+u_a+qv_a=P+u_\beta-qv_\beta.
$$
The last equality follows by the half-angle formula. Join $T$ to its
reflection in the vertical axis and then follow the reflected pieces
backwards to $P$. At $45^\circ$ the join has zero length. Multiply
every coordinate by $\sin\alpha$ for the original rhombus.

In $[0,c]$ the endpoints give width at least $2d\cos c=1$.
In $[c,a]$ the arc and $P$ give width at least one. In $[a,\beta]$,
$T-P$ points along the angular bisector and has length
$\sec((\beta-a)/2)$, so its projection is at least one.
Reflection gives the negative angles. This proves escape.

The first segment has displacement $\tan c\,v_c$ and the join has
length $2(X-d)$. The half-length is
$$
 \tan c+a-c+q+X-d=a-c+k
$$
by (1), $\tan c=2sd$ and $(1-2s)(X-d)=0$.

## Projection bounds

Parametrize any competitor by arc length on $[0,L]$ and let $D$
be its displacement. For $D\cdot u_t\ge0$,
$$
 w(t)\le\int_0^L (\gamma'(r)\cdot u_t)_+\,dr.                \tag{2}
$$
Indeed, positive variation of this absolutely continuous projection
dominates negative variation because the net displacement is
nonnegative. One of the two variations bounds the range by considering
the order of a maximum and a minimum. Therefore if a positive measure
$\mu$ on good oriented directions with these displacement signs satisfies
$$
 K_\mu(v)=\int(v\cdot u_t)_+\,d\mu(t)\le H\quad (|v|=1),
$$
then $L\ge\mu(\mathbb R)/H$ by integration.

A useful observation is that $\sup_{|v|=1}K_\mu(v)$ equals the supremum
over measurable subsets of the norm of their vector integral
$\int u_t\,d\mu(t)$. This follows by choosing the positive projections
for fixed $v$ and then interchanging the two suprema. Moving directions
so that all pairwise angular distances increase weakly within $[0,\pi]$
can only decrease the supremum. For each subset, the squared norm is
the double integral of the cosines of those distances. One can retain
the original point labels when moving the directions.

### The sharp bound

Suppose the directions $\pm[c,a]$ and $\pm B$, where
$\beta\le B\le\pi/2$, are good and have the required displacement signs.
Use Lebesgue measure on both intervals and atoms of mass $k$ at
$\pm B$. The total mass is $M$. It suffices to prove $K\le1$
for $B=\beta$, since moving both atoms out increases the pairwise
distances weakly.

By symmetry in the horizontal axis and because all directions have
nonnegative horizontal component, we need only test
$v=u_{\pi/2-x}$, $0\le x\le\pi/2$. The kernel is
$$
 \int_c^a [\sin(x+t)+(\sin(x-t))_+]\,dt
 +k[\sin(x+\beta)+(\sin(x-\beta))_+].
$$
Using $kS=\cos a$ and $\sin a+kC=\cos(\beta-a)/S=2\sin c$,
the terms with plus signs inside the sines sum to $\cos(x-c)$.
The remaining terms add $1-\cos(x-c)$ for $x\ge c$, subtract
$1-\cos(x-a)$ for $x\ge a$, and add $k\sin(x-\beta)$ for
$x\ge\beta$. Thus the kernel equals
$$
 \begin{cases}
 \cos(x-c)&0\le x\le c,\\
 1&c\le x\le a,\\
 \cos(x-a)&a\le x\le\beta,\\
 2\sin c\sin x&\beta\le x\le\pi/2.
 \end{cases}
$$
All four expressions are at most one. Hence $L\ge M$.

In particular $M\le M_{45}<2.055$ for the whole stated range.
Apply this sharp bound with $B=\beta$ to the normalized $45^\circ$
construction traversed from left to right. It has every required width
since $\beta\le3\pi/8$.

### A four-direction bound

Suppose $\pm p,\pm B$ are good with the displacement signs in (2), and
$$
 \pi/6\le p<B\le\pi/2,\quad B\ge\pi/4+c,\quad
 B-p\ge c,\quad B+p\ge\pi/2+c.
$$
Use atoms of mass one at $\pm p$ and two at $\pm B$. As above, restrict
$v$ to the first quadrant. Its positive projections include the two
positive angles (allowing zero projections), followed possibly by
$-p$ and then $-B$. For the two-angle subset the squared norm is
$$
 5+4\cos(B-p)\le5+4(.869)=8.476.
$$
For three angles the squared norm is
$$
 4(1+\cos^2p+\cos(B+p)+\cos(B-p))
 \le4(1+.75-.495+.869)=8.496.
$$
For four angles the norm is $2\cos p+4\cos B\le\sqrt3+4(.265)$.
All norms are below $2.916$ since $2.916^2=8.503056$. Consequently
$L\ge6/2.916>2.055>M$.

## Why these cases suffice

Take the horizontal direction along $D$, choosing any horizontal if
$D=0$. First suppose the vertical direction is good. If the horizontal
is also good then horizontal total variation is at least one and
vertical total variation is at least two because vertical displacement
is zero. The triangle inequality applied to the vector of absolute
derivatives gives $L\ge\sqrt5$. Otherwise $\pm\alpha$ are good,
and the four-direction bound applies with $p=\alpha$, $B=\pi/2$
since $\pi/2-\alpha\ge\pi/6\ge c$.

If the vertical is bad, take the component containing it, of length
$0<g\le\alpha$. Rotate coordinates so that this component is
$(\pi/2-g/2,\pi/2+g/2)$, taking the rotation of magnitude at most
$g/2$. In this frame the displacement direction is within $g/2$
of horizontal when nonzero. Hence (2) holds throughout $[-B,B]$
for $B=\pi/2-g/2\ge\beta$. The boundary angles $\pm B$ are good
by continuity and periodicity. Translating the bad interval by
$\pm\alpha$ forces the two closed intervals
$$
 \pm[A-g/2,A+g/2]
$$
to be good, including their endpoints by continuity. These lie in
$[-B,B]$ since $g\le\alpha$.

If $g/2\ge A-c$, these intervals contain $\pm[c,a]$ because
$c\le a\le A$. The sharp bound applies. Otherwise
$B>\alpha+c$. Choose $p=A$. We have $B\ge\pi/4+c$,
$B+p>\pi/2+c$, and $B-p>2\alpha-\pi/2+c\ge c$.
The four-direction bound applies. This exhausts all competitors
and proves the formula.

## Numerical certificate and scope

Run `python3 certify.py`. The script uses rational interval arithmetic.
Each square root is enclosed by integer square roots on a grid of
spacing $10^{-40}$. The signs of $X-d$ at the two displayed endpoints
for $s$ are respectively positive and negative. For the length it uses
$\cos a=Cz+S\sqrt{1-z^2}$, $\sin a=Sz-C\sqrt{1-z^2}$ and
the alternating series for $\arctan(\tan(a-c))$, bounded between
the 20- and 21-term sums. Its output is

```
1e-26 < X-d at lower endpoint < 3e-26
-1e-26 < X-d at upper endpoint < -1e-27
-0.011 < X-d at 1/2 < -0.010
0.868 < cos(c) < 0.869
0.263 < cos(pi/4+c) < 0.265
0.24715188442361626 < a-c < 0.24715188442361627
2.05442146858278334 < normalized length < 2.05442146858278335
1.45269535185011180 < escape length < 1.45269535185011181
```

There is no unproved step for $45^\circ\le\alpha\le60^\circ$.
The argument does not settle the full interval below $45^\circ$.
In particular the estimate $B-p>2\alpha-\pi/2+c$ no longer
ensures $B-p\ge c$. I would next optimize the four atom masses and
use additional good directions forced by the other bad components.
