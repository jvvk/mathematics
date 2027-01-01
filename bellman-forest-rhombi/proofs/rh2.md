> **Correction note (added at release, 1 January 2027; the report below is unchanged as delivered).** The
> independent check (`verify/independent/cert_rh2.py`, `rh2_analytic.py`) found two slips in the text, neither in the
> code or the certificates. (1) Section 5, "reflecting one list": the certificate files reflect the *second* row of
> each pair, and the atoms are read in the order: -b, the second row's atoms descending and negated, the first row's
> atoms ascending, then b. (2) The printed Jacobian of the arc system has (3,3) entry 2L cos x + j; it should be
> 2LS cos x + j, since dW/dx = 2S cos x. The round-2 code uses the correct entry.

# Escape from thin unit rhombi

## Results and record of discovery

I obtain an exact answer for **$8.05^\circ\le\alpha\le9.75^\circ$**. There are two transitions in this interval. I also get the asymptotic expansion through second order after division by the width, with a rigorous cubic error. I do **not** have the exact answer on $(0,8.05^\circ)$. All statements hold with either convention for reflections. The supplied round-one work motivated the projection method. I give the arguments needed here, without assuming the correctness of either report. I did not find a conflict with their claimed values at or above $9.75^\circ$ and did not audit the entire larger-angle proof.

My first small cases used the continuous strip construction of §7 and the equilateral V. In width units the respective lengths at $1^\circ,5^\circ,9^\circ,9.62^\circ$ were approximately $(2.2708874,2.2979111)$, $(2.2425574,2.2547639)$, $(2.2162059,2.2158571)$, $(2.2122920,2.2101857)$. Then I optimized projection weights on two independent pairs of directions and the two outside directions. The six directions alone gave weak bounds near a pair starting around $27^\circ$. Additional good directions near $19.5^\circ$ mattered. Optimizing a four-segment path gave a crossover at $9.62780656^\circ$, but the two slopes failed a reflection condition. Inserting a short arc to restore it gave a slightly shorter path and the new conjecture below. At $9.62^\circ$ the normalized improvements over the V were $0.0000171081$ and $0.0000181245$ respectively. Continuing the equations downwards suggested a second corner when $v-\alpha$ crosses $x$.

The floating exploratory scripts and outputs are in [experiments](experiments). In particular see [path.txt](experiments/path.txt), [arc.txt](experiments/arc.txt), [extra.txt](experiments/extra.txt) and [search.txt](experiments/search.txt). Run the scripts from this report's directory. The trial files include deliberately relaxed tests, some of which failed. The search uses the supplied round-one floating weight optimizer. None of these experiments certify a bound. The proof uses only the five checkers listed in §8, with their certificates.

## 1. Exact formula

Use radians in all formulas, converting numbers marked by degrees. Put $a=\alpha$, $b=\pi/2-a/2$, $S=\sin b$, $C=\cos b$, $l=\pi/6-a/2$, and $M=E(R_a)/\sin a$. Use the following functions of $t,d,x$ at fixed $a$.

$$
\begin{aligned}
 q&=\tan((b-t-a)/2), & L&=-(1+q^2)/2,\\
 T=(X,Y)&=(C+Sq,S-Cq), & y&=t+d,\\
 U&=\cos(a-d)-q\sin(a-d), & W&=2S\sin x-\cos(b-y),\\
 e&=\max(0,t-a-x),\\
 F(t,d,x)&=t-d-x+2\sin d+X(2\sin x-\sin y)+Y\cos y-2(e-\sin e).
\end{aligned}
$$

For $8.05^\circ\le a\le9.651^\circ$ define $(v,d,x)$ as the root at $t=v$ of
$$
 2X\cos x+1-2\cos e=0,\qquad
 2\cos d-1-U=0,\qquad
 1+LW-U-2(1-\cos e)=0.                                      \tag{1}
$$
For precision the root is the unique one within $0.01^\circ$ in each coordinate of the following predictor, in degrees with $A=a/(1^\circ)$.

* Below $9.1^\circ$ put $z=A-8.7$, $m=\min(z,0)^2$. Use
$(28.0131-.796z+.087m,\ 6.9238+.65z-.015z^2,\ 19.24655+.303z-.04m)$.
* From $9.1^\circ$ put $z=A-9.63$. Use
$(27.2751-.794z,\ 7.5182+.635z,\ 19.5279+.303z)$.

Let $F_*=F(v,d,x)$. My result is
$$
\boxed{E(R_a)=2\sin a\begin{cases}
 F_* &8.05^\circ\le a\le a_2,\\
 \sec l & a_2\le a\le9.75^\circ .
\end{cases}}
$$

* $a_1$ is the unique zero of $v-a-x$ in the root range, in $(8.73171960^\circ,8.73171961^\circ)$. Below it $e>0$ and each half of the path has an extra corner before the arc. Above it $e=0$.
* $a_2$ is the unique zero of $F_*-\sec l$ there, in $(9.62821864^\circ,9.62821865^\circ)$. Here a different path, the equilateral V, ties the arc path and takes over. The V is strictly suboptimal all the way down to zero, excluding zero and $a_2$.

Some values rounded from the certified output in [analytic.txt](analytic.txt) are

| $a$ | $v$ in degrees | $d$ in degrees | $x$ in degrees | $M$ |
|---:|---:|---:|---:|---:|
|8.05°|28.567477|6.495077|19.032366|2.2209638468|
|8.1°|28.522141|6.528490|19.050076|2.2206209581|
|8.5°|28.175951|6.793182|19.184189|2.2178704536|
|9.1°|27.695744|7.181945|19.367490|2.2137405157|
|9.4°|27.457676|7.373080|19.458245|2.2116784887|
|9.6°|27.298917|7.499359|19.518786|2.2103048643|

## 2. Width and projection tests

Work in units of $\sin a$. Write $u_t=(\cos t,\sin t)$ and $n_t=(-\sin t,\cos t)$. For a compact rectifiable path call $t$ good if the length of its projection on $u_t$ is at least one. The good set is closed and $\pi$-periodic by continuity and reversal of the normal. The normalized rhombus is the intersection of two unit-width strips whose normals differ by $a$. Their offsets can be independently chosen by translating since the normals are independent. Thus escape is equivalent to **no two bad directions differing by $a$**. In particular each bad component has length at most $a$, and shifting any such open component by either $a$ or $-a$ gives good directions, including the limit points. A reflection symmetry of the rhombus converts any orientation-reversing fitting into an orientation-preserving fitting. This proves the convention claim.

Parametrize by arclength, with endpoint displacement $D$. When $D\cdot u_t\ge0$ the positive variation
$$
 H(t)=\int(\gamma'(s)\cdot u_t)_+\,ds
$$
dominates the width. Indeed the range of the absolutely continuous projection is bounded by the greater of its two variations by the order of the extrema, and positive variation is the greater one here.

Take $D$ horizontal to the right, with arbitrary axis if it vanishes. If the vertical is good set $B=\pi/2$. Otherwise rotate angular coordinates to center the bad component containing the vertical on $\pi/2$. Its endpoints in the new coordinates are $B,\pi-B$, with $b\le B\le\pi/2$. The axis moves by at most $\pi/2-B$. Consequently $D\cdot u_t\ge0$ on $[-B,B]$, and $\pm B$ are good.

For a positive measure on good angles in this interval put
$$
 K(f)=\int(f\cdot u_t)_+\,d\mu(t),\qquad |f|=1.
$$
If $\sup K\le1$, integration of $H$ against the measure gives length at least its mass. The supremum equals the supremum of the norms of vector integrals of $u_t$ over all subsets, by taking the positive scalar products and interchanging suprema. Spreading directions apart in $[-B,B]$ so no pairwise distance decreases cannot increase this bound. Indeed the square of each subset norm is a double integral of the cosine of angular distance. Use the original labels even if atoms coincide. Thus we may build measures with formal outside atoms at $\pm b$ and move those two to $\pm B$. For ordered atoms in a range of length at most $\pi$ it suffices to test every prefix and suffix, including the total, since a positive semicircle selects such a set up to zero products.

## 3. Upper bounds

The V consists of two successive sides of an equilateral triangle of side $\sec l$, missing side horizontal. The three chords give good angles within $l$ of multiples of $60^\circ$. The open gaps have length $a$ and separations at least $a$ throughout our range. This is the shortest escaping equilateral V. Indeed its width is the maximum absolute projection of those three chords, so shortening the arms creates a bad interval longer than $a$.

For the other path evaluate §1 at $t=v$. Put $r=v-d$, $y=v+d$, $z=x+e$, $s=x+2e$. Use coordinates relative to the left endpoint $P=(0,0)$ with right endpoint $Q=(2X,0)$. Go from $Q$ to
$$
 J=u_s-\tan(e/2)n_s,
$$
then to $u_s$, around the unit circle to $u_r$, then to
$$
 H_0=u_r+\tan(d/2)n_r,
$$
then to $T$. Use straight lines except for the specified arc. Complete by reversal and reflection in the line with horizontal coordinate $X$. The checks of §6 give $0<x\le s<r<v<y<v+a<b$, and $Y$ exceeds the height of $H_0$.

Here $J\cdot u_x=2\cos e-1=Q\cdot u_x$ by (1) and the double-angle formulas. Thus $J-Q$ points along $n_x$ since $J$ has positive height. Also $H_0\cdot u_y=2\cos d-1=T\cdot u_y$ since $T=u_b-qn_b=u_{v+a}+qn_{v+a}$. Thus $T-H_0$ points along $n_y$. The first two segments have combined length
$$
 2X\sin x+\sin(2e)+(1-\cos(2e))\tan(e/2)=2X\sin x+2\sin e.
$$
The analogous last two have combined length $T\cdot n_y+2\sin d$. Adding $r-s$ gives $F_*$.

A chord projecting to one at two angles less than $\pi$ apart covers every intermediate direction by the cosine formula. Relative to $P$, the points $J,H_0,T$ cover respectively $[z,s],[r,v],[v+a,b]$. The arc covers $[s,r]$. If $e=0$ the base covers $[0,x]$. If $e>0$ the base covers $[0,17^\circ]$ by §6 and $z=v-a$ with $z-17^\circ<a$. Thus possible positive gaps before $b$ are $(v,v+a)$ and, only for $e>0$, $(17^\circ,v-a)$. They have length at most $a$ and separation at least $a$. The reflected gaps are separated across zero by at least $a$ and the vertical gap $(b,\pi-b)$ is at least $a$ from the others since $b-v-a>a$. This proves escape.

## 4. The matching measure near the arc solution

Keep $d,x$ at their root values. The two sides of the measure can use **independent** contacts $t$. In this section suppose on each side, with signs reversed on the negative side, that the following hold.

1. For $8.05^\circ\le a\le9.1^\circ$, $27.1^\circ\le t\le20.5^\circ+a$ (use $20.58^\circ+a$ for $8.05^\circ$ to $8.1^\circ$, and allow $20.6^\circ+a$ from $8.1^\circ$ to $8.6^\circ$). Put $e=(t-a-x)_+$. Require $t,t+a$ and $[\max(x,t-a),t-d]$ good.
2. Alternatively, for $9.1^\circ\le a\le9.651^\circ$, $27.12^\circ\le t\le28.55^\circ$. Set $e=0$ in this section even for trial contacts away from $v$. Require $t,t+a$ and $[x,t-d]$ good.

Use the same regime on both sides. In regime 2 the change to $e$ leaves the root formula and first derivatives at $v$ unchanged. In either case denote the corresponding expression in §1 by $F$.

Let $r=t-d$, $y=t+d$, $u=t+a$. The positive side has the following masses
$$
\begin{array}{c|c}
 x+e &2\sin e\\
 [x+2e,r]&\text{ordinary angular measure}\\
 t &2\sin d\\
 u &m=W/\sin(b-u)\\
 b &k=(\cos(u-y)-2\sin x\sin u)/\sin(b-u).
\end{array}
$$
The checks of §6 give $x+2e<r$, $y<u$, $0<m<2\sin(u-y)$ and $k>0$. The first three entries integrate $u_\theta$ exactly as the interval $[x,y]$ does, because a centered interval of half-length $h$ has vector integral $2\sin h$ times its midpoint normal. The last two entries have vector sum $(2\sin x-\sin y,\cos y)$ by resolving along the two normals. The whole side therefore sums to $(\sin x,\cos x)$. Dotting the last two entries with $T$ gives $m+k=X(2\sin x-\sin y)+Y\cos y$. The mass of this side is $F(t,d,x)$.

For the kernel, negative horizontal components need not be tested since flipping them only increases products. For $f=u_{\pi/2-p}$ with $0\le p\le\pi/2$ the whole positive side contributes. The negative side adds the reflected prefix up to $p$. Use the parameters of that latter side. Before adding anything the sum vector is $n_{-x}$, namely $(\sin x,\cos x)$. Adding the reflected vector integral of $[x,j]$ changes it to $(\sin j,\cos j)$. Thus through the first three entries every prefix ends at a unit vector, including partial progress through the continuous interval. After the atom at $u$ the squared norm is $1+m^2-2m\sin(u-y)\le1$. Finally the total is $(2\sin x,0)$ of norm below one since $x<30^\circ$. For the lower quadrant exchange the sides. This proves the kernel bound.

At fixed $a$ equation (1) is exactly stationarity of $F$ in $x,d,t$ respectively. For example $T_t=L(S,-C)$ and $T\cdot u_y=U$, giving $F_t=1+LW-U-2(1-\cos e)$. Its derivative at fixed $d,x$ is
$$
 F_{tt}=-qLW-L\sin(b-y)+L\sin(a-d)-2\sin e>0,
$$
as checked in §6. The root $v$ belongs to the tested interval. Hence each side has mass at least $F_*$, proving the required bound in these cases.

## 5. Exhausting the possible sets of good directions

These arguments use the actual good set on either side, independently. In the following tables angular numbers are in degrees, and $a$ is also expressed in degrees when added to a degree number. Include the outside atom $b$ in each list as explained in §2. All inside angles used are below $b$.

At any endpoint approached by bad directions, if the endpoint itself is good, both its shifts by $a$ are good by closedness. We also use a pair observation. On any $[c-a,c]$ there exists a $t$ with $t,t+a$ both good. The two closed subsets where the first or the second is good cover the interval. If both are nonempty they meet by connectedness. If one covers everything then its two endpoint angles themselves yield a good pair.

### Upper band, $9.1^\circ$ to $9.75^\circ$

Put $q_0=35.35$, $Q_0=q_0-a$. At least one row is available.

|row|range of $t$|good directions|additional information|
|---|---|---|---|
|A|$[Q_0,19.65+a]$|$19.65,20.45,t,t+a$|$[19.36,Q_0]$ good|
|B|$[Q_0,q_0]$|$t-a,t,q_0,t+a$| |
|C|$[21,Q_0]$|$t,t+a$| |
|D|$[19.36,21]$|$t,21,Q_0,t+a$| |

If $Q_0$ is bad, take the first good $t$ to its right, which exists since $q_0$ is good. This is B. Otherwise if any bad directions occur in $[19.36,Q_0]$, take their supremum $t$. The entire $[t,Q_0]$ is good and $t+a$ is good, giving C or D. If that interval starting at $19.36$ was all good, take a pair by the observation with $c=19.65+a$. According to $t$ use D, C or A. This proves exhaustion.

### Lower band, $8.1^\circ$ to $9.1^\circ$

Here $Q_0=26$, $q_0=26+a$. Use the following rows. In rows E and C write $z=t-a$.

|row|range|good directions|
|---|---|---|
|A|$26\le t\le18.95+a$|$19.5,20.6,t,t+a$|
|B|$26\le t\le26+a$|$t-a,t,26+a,t+a$|
|C|$20.5\le z\le26$|$z,t,t+a$|
|F|fixed|$26,26+a$|
|E|$18.95\le z\le20.5$|$z,z+.8,z+1.6,t,t+a$|

In A, C and E we additionally have the whole interval $[\max(18.95,t-a),26]$ good. If $26$ is bad use B as before. Suppose $26$ is good. If there is any bad angle in $[18.95,26]$, let $s$ be the supremum of these bad angles. Then $[s,26]$ and $s+a$ are good. Begin at $p=s+a>26$. If there were no bad angles there, begin at $p=26$. In either case $p$ is good. If a bad angle occurs in $[p,26+a]$, take $t$ to be the infimum of such angles. Both $t-a$ and $t+a$ are good, and the additional interval is good by the choice of $p$. This gives A, E or C. If the whole $[p,26+a]$ is good, then $26,26+a$ are good. This gives F.

### Last band, $8.05^\circ$ to $8.1^\circ$

Use the preceding lower-band table and argument with every $26$ replaced by $25.85$ and the split $20.5$ replaced by $20.58$. The same reasoning applies since $18.95+a>25.85$ and $20.58+1.6<25.85$.

### Projection checks for all pairs of rows

The aim is a measure of kernel at most one and mass at least the stated $M$. The proof uses three tests in order. Exchanging the two rows reflects all angles, so only unordered row pairs need checking.

**Arc test.** For AA in the upper band with the bounds of §4 regime 2, the two required intervals are good since $Q_0\ge25.6^\circ$ and $t-d<25.5^\circ$. For AA, AE, EE or CE in the lower band apply regime 1 whenever the contact ranges there hold. For CE the checker uses this only with $a<8.6^\circ$ and the C contact below $20.6^\circ+a$. Here $x>18.95^\circ$, so the additional information suffices. In the last band use regime 1 for AA, AE or EE with both contacts above $27.1^\circ$. These tests give mass at least $2F_*$.

**V test.** For BB, BC, CC in the upper band use just the pair starting at $t-a$ in B or $t$ in C. Denote the two starts by $p,w$ and put $u=p+a$, $j=w+a$. These starts are positive and at most $30^\circ$. In order $(-b,-j,-w,p,u,b)$ assign weights $(J,s,s,r,r,K)$. Require the first four to sum vectorially to $u_{-60^\circ}$ and the last four to $u_{60^\circ}$. Taking determinants with the two outer directions yields
$$
 Ar+Bs=\sin l,\qquad Cr+Es=\sin l,
$$
where in this test only
$$
 A=\sin(b-p)+\sin(b-u),\ B=\sin(b+w),\
 C=\sin(b+p),\ E=\sin(b-w)+\sin(b-j).
$$
Check $A>C>0$, $E>B>0$ and
$$
 0<r=\sin l\,\frac{E/B-1}{A(E/B)-C}
 <\min(1/4,2\sin(30^\circ-p),2\sin(u-30^\circ))
$$
and the analogous conditions for $s$ by swapping the starts. The checker bounds the fraction using its increase with $E/B$ and $C$, and decrease with $A$. Positivity of $B,C$ follows from the angles. The outside weights are positive by the vertical equations, for instance $K\sin b=\sin60^\circ-r(\sin p+\sin u)+s\sin w$.

The prefix of four has norm one. Removing its fourth or adding the fifth changes the squared norm by $r^2-2r\sin(30^\circ-p)$ or $r^2-2r\sin(u-30^\circ)$ respectively. Shorter prefixes have no greater norm than the first three since their vectors lie in a quadrant. Suffixes follow by exchange. The total is $(1,0)-R$ where $R=r u_p+s u_{-w}$, $|R|<1/2$ and $R_x\ge|R|\cos30^\circ$, so its norm is at most one. Dot the two unit sums with their respective directions and add. This gives
$$
 2=(J+K)\cos l +r(\cos p+\cos(60^\circ-u))
                    +s(\cos w+\cos(60^\circ-j)).
$$
Each bracket is at most $2\cos l$ by the cosine sum formula. Thus the measure has mass at least $2\sec l$.

**Interpolation test.** In each pair of rows take three coordinates in $[0,1]$. The first interpolates $A=a/(1^\circ)$ across a band. The other two independently interpolate the row parameters in their tabulated ranges, using $z$ in lower and last C and E and ignoring the dummy parameter in F. Every angle is separately affine in the three coordinates, hence its range on each subbox is bounded by its corner values. Use all tabulated atoms and the two outside angles, reflecting one list. Each list is ordered throughout. Define a target $c$ by the following table with $Z=A-9$ and $P=.90316755+.0028056 Z+.00000415Z^2$.

|file suffix|degree range|$c$|
|---|---|---|
|1|$[9.6282,9.75]$|$\cos l$|
|0|$[9.1,9.6282]$|$P$|
|2|$[8.1,9.1]$|$P+.000010(8.7-A)_+^3$|
|3|$[8.05,8.1]$|$.90057942+.0027810(A-8.075)$|

Always $c\le 2/M_{\rm candidate}$ since the V is available and §6 checks $c\le1/F_*$ on bands 0, 2 and 3. At each corner of a subbox take the integer weights in [certs](certs) divided by $10^{10}$. The first three integers on each line are coordinates with denominator $2^{17}$. Check that weights are nonnegative and sum to two. For each prefix or suffix $I$ write $V_I=\sum_{i\in I}f_i u_{\theta_i}$ and take the smallest margin $c-|V_I|$ over corners and lists $I$.

Interpolate the weights multilinearly, preserving their sum and signs. Rescale each subbox coordinate to $[0,1]$. For atom $i$ and coordinate $j$, let $D_{ij},J_{ij}$ be the maximum absolute edge changes parallel to $j$ of angle in radians and weight respectively. These bound their partial derivatives by separate affinity. Let $W_i$ be the largest corner weight. The second derivative of one weighted vector along this coordinate has norm bounded by $2J_{ij}D_{ij}+W_iD_{ij}^2$. The difference between any $V_I$ and the interpolation of its corner vectors is therefore bounded by
$$
 \epsilon=\tfrac18\sum_{i,j}(2J_{ij}D_{ij}+W_iD_{ij}^2).
$$
Indeed one-variable interpolation has error at most $1/8$ times the supremum second derivative, by the scalar linear interpolation remainder on every unit projection. Telescope the three interpolation operators, each a contraction in supremum norm.

The interpolated $c$ cannot exceed $c$ in band 1 by concavity. In bands 0 and 2 add to $\epsilon$ respectively $.00000415$ or $.000023$ times the squared degree span of the subbox divided by four. These constants bound half the second derivative with respect to $A$ (in band 2 use $.00000415+.000030\cdot .6$). Band 3 has affine target, and the code conservatively includes the same allowance as in band 2. Accept only if the margin exceeds the resulting error. The triangle inequality then gives every prefix and suffix norm at most $c$ throughout. Dividing the weights by $c$ proves the required mass and kernel bounds.

The programs start with full cubes, accept only by these tests, and otherwise bisect into two closed subboxes. The axis choice affects only efficiency. The totals from [boxes.txt](boxes.txt), [extend.txt](extend.txt) and [last.txt](last.txt) are 819 arc boxes, 657 V boxes and 39,917 interpolation boxes. No assumption about symmetry or polygonality of a competing curve entered any test.

## 6. Checking the equations

Here are details for auditing [analytic.py](analytic.py). All interval tests use enclosing Arb arithmetic. With variables ordered $(t,d,x)$ let $G$ be the three left sides in (1). They are continuously differentiable even at $e=0$ since the derivative of $1-\cos e$ vanishes there. With $V=-L\sin(a-d)$, $R=\sin(a-d)+q\cos(a-d)$, $f=-L\sin(b-y)$, $j=2\sin e$, their Jacobian is
$$
 J=\begin{pmatrix}
 2SL\cos x+j&0&-2X\sin x-j\\
 -V&-2\sin d-R&0\\
 -qLW+f-V-j&f-R&2L\cos x+j
 \end{pmatrix}.
$$

Use 1601 closed intervals of $0.001^\circ$ spanning $8.05^\circ$ to $9.651^\circ$. For each let $m$ be the predictor at its midpoint. On each predictor branch all component slopes have magnitude below one by inspection. Enlarge the $0.01^\circ$ box about $m$ by the parameter radius in every coordinate to form $P_0$. With $H$ a point approximation to the inverse of $J(m)$ check $\det H\ne0$ and $\|I-HJ(P_0)\|_\infty<1$ using maximum absolute row sum. Check
$$
 m-HG(m)+(I-HJ(P_0))(P_0-m)
$$
inside the $0.01^\circ$ box about $m$ **shrunk** by the parameter radius. This encloses the image of $P_0$ under $p\mapsto p-HG(p)$ by the mean value formula. Thus for every parameter there is a unique zero by contraction, in the required predictor box and interior to it. Further iterations of the enclosure formula with updated midpoint and inverse retain the zero. At $9.1^\circ$ the checker encloses the root in the interior of the other predictor box as well. Invertibility and local uniqueness give a continuously differentiable branch by the implicit function theorem.

The checker verifies the inequalities used for the path, including $2X\cos17^\circ>1$, $v-a-17^\circ<a$, and $x+2e<v-d$. For the measure it subdivides the trial $t$ interval into twelve equal parts at each parameter. It verifies the bounds in §4 including strict convexity. For the lower band, $t-a-x<a-d$ together with $x<t-d$ implies $x+2e<t-d$.

For transition uniqueness the derivative vector is $-J^{-1}G_a$. The code checks $v'-1-x'<0$. Since $F$ is stationary, $F_*'=F_a$ at the root. Holding the three variables fixed gives
$$
 q_a=-3(1+q^2)/4,\quad X_a=Y/2+Sq_a,\quad Y_a=-X/2-Cq_a,\quad
 F_a=X_a(2\sin x-\sin y)+Y_a\cos y+2(1-\cos e).
$$
The code verifies $F_*'>(\sec l)'$ and the endpoint signs at both stated brackets. Finally it bounds $1/F_*-c$ at each midpoint of the polynomial tests and checks that this exceeds the supremum absolute derivative times the radius. The same target checks are made across the whole root band using the band 0 polynomial from $9.1^\circ$ on. Thus the interpolation targets used in §5 are valid. The finite checks use no rounding assumptions on floating optimizers.

## 7. Small angles and the strip

For $0\le a\le8.1^\circ$ here use fresh letters. Put $h=a/2$ and
$$
 y=b-\arccos(2S\sin x),\quad q=\tan((b-y)/2),\quad
 X=C+Sq,\quad 2X\cos x=1,\quad
 L=y-x,\quad U=2(L+\cos y/S).
$$
Use the unique root in $(16^\circ,21^\circ)$. Indeed $y$ increases with $x$, hence $X\cos x$ decreases there. The endpoint signs and $x+a<y<38^\circ$ are checked even at $a=0$ by [small.py](small.py). The root is smooth by the implicit function theorem. For $a>0$ my asymptotic result is
$$
 \boxed{M=U-\frac{L(0)}{12}a^2+O(a^3).}                       \tag{2}
$$
Here $U$ depends on $a$. In particular $U(0)\approx2.27829164144043754$ is the strip constant and $L(0)/12$ is about $0.0265739589281564$. All error orders use radians.

**Continuous construction.** Use $P=(0,0)$, $Q=(2X,0)$ and $T=u_b-qn_b=u_y+qn_y$. Travel from $Q$ to $u_x$ along $n_x$, around the arc to $u_y$, then to $T$, and reflect as before. This covers $[-b,b]$ by the base, arc and top. Its length is $2(\tan x+L+q)=U$ since $2X\sin x=\tan x$ and $\cos(b-y)=2S\sin x$. The corresponding measure is ordinary angular measure on $\pm[x,y]$ with masses $\cos y/S$ at $\pm b$. Its positive side sums to $(\sin x,\cos x)$ by the same identity. The prefix calculation in §4, now just a continuous interval and the final atom, proves $\sup K\le1$. At zero, a unit-width strip requires every direction good. These constructions directly prove the stated strip constant. The rhombus at zero is not being treated as a forest of positive width.

**Upper bounds.** One may replace any disjoint arc intervals of length $a$ at spacings $2a$ by their chords, keeping their endpoints. This loses only the interiors of those intervals as possible witnesses. They are separated by at least $a$ from one another, from their reflections and from the vertical gap. With $n=\lfloor(L/a-1)/2\rfloor$ we can fit $n+1$ such intervals, giving
$$
 M\le U-2(n+1)(a-2\sin h).
$$
A more efficient replacement for long arcs uses the first $(2n+1)a$ units of arc on each side. Between the two endpoints use, in order, the points
$$
 (\sec h)u_{x+h+2ia},\qquad i=0,\ldots,n.
$$
The first and last links have length $\tan h$ and the $n$ intermediate links length $2\sec h\sin a=4\sin h$. Each point covers the interval of radius $h$ around its direction. The possible gaps again have length $a$ and separation at least $a$. Hence
$$
 M\le U+2\big[2\tan h+4n\sin h-(2n+1)a\big]
     =U-2L(1-\sin h/h)+O(a^3).                                 \tag{3}
$$
For the equality in order, $0\le L-(2n+1)a<2a$ and $\tan h-\sin h=O(a^3)$.

For a simple bound strictly beating the V, take $v=34^\circ-7a/10$, $q=\tan((b-v-a)/2)$, $(X,Y)=u_b-qn_b$, $x=\arccos(1/(2X))$ and $r=\tan x+\tan((v-x)/2)$. With the same base go $Q,Q+r n_x,(X,Y)$ and reflect. The intermediate point is $u_x+\tan((v-x)/2)n_x$ and covers $[x,v]$, the top covers $[v+a,b]$. The base covers through $x$, giving escape as in §3. The checker verifies $0<x<v$ and a positive derivative of
$$
 2\left(r+\sqrt{(X-r\sin x)^2+(Y-r\cos x)^2}\right)-2\sec l
$$
over 810 closed intervals of $0.01^\circ$, and a negative sign at $8.1^\circ$. This independently verifies the needed part of the earlier polygon comparison.

**A general lower bound.** Move the outer atoms to $\pm B$ as in §2. For each remaining bad component $(r,r+g)$ on this angular domain, move any density at $r+t$ to the good endpoints using coefficients $\sin(g-t)/\sin g$ and $\sin t/\sin g$ respectively. This preserves the vector and weakly increases mass by the sine addition formula. The coefficients sum to at most $\sec h$, ensuring finiteness for countably many components. For any fixed test vector, the kernel can increase only in an open gap containing a sign change, of which there is at most one since the total angular span is at most $\pi$. The pointwise increase is nonnegative by subadditivity. Thus unit density throughout that gap bounds the increase. For a positive part of angular length $z$ in the gap it gives
$$
 \tan(g/2)\sin z-(1-\cos z)\le\sec(g/2)-1,
$$
since the integrated weight at each endpoint is $\tan(g/2)$. This proves $M\ge U\cos h$.

**Sharper lower bound for (2).** Here we use intervals with good midpoints. This avoids paying the maximum possible kernel increase everywhere. Define $H$ as in §2 for the competitor. It is continuous. On any interval $[m-d,m+d]\subset[-B,B]$ with $m$ good,
$$
 \int_{m-d}^{m+d}H(t)\,dt\ \ge\ 2\sin d\,H(m)\ \ge\ 2\sin d.     \tag{4}
$$
Indeed integrating the scalar product before taking its positive part only decreases the result. Write $\rho=\sin h/h$. For $0\le d\le h$ (4) gives at least $\rho$ times interval length.

First, **any** interval of length in $[2a,4a]$ can be partitioned into intervals with good midpoints. For length $2a$ starting at $p$ use a pair $m,m+a$ with $p\le m\le p+a$, splitting at $2m-p$. For length $2a+s$, $0\le s\le2a$, try length $s$ first, then $2a$. If $p+s/2$ is bad, the entire interval has good midpoint $p+s/2+a$. Zero lengths can be omitted. Since $2d-2\sin d\le d^3/3$, the integral on any such block is at least its length minus $8a^3/3$ by summing cubes.

Consider either side of the continuous measure, reversing the angle coordinate for the negative side. Suppose $L>8a$. On $[x,y]$ call a point $w$ reached if
$$
 \int_x^w H(t)\,dt\ \ge\ \rho(w-x)-8a^3/3.
$$
The reached set is closed. The initial $[x+2a,x+4a]$ is reached, and a step of length at most $2h$ from a reached point with good midpoint reaches its end by (4). We prove there is a reached point in $[y-4a,y-2a]$.

Maintain a reached interval $[p,R]$ of length at least $2h$, extending it to the right as far as possible by closedness, initially with $p=x+2a$. If the desired interval has been met, stop. Otherwise $R<y-4a$. If there is a good $m$ in $(R-h,R]$, all sufficiently close points $R+\delta$ to its right are reached by stepping from $2m-R-\delta\in[p,R]$ across $m$. This contradicts maximality. So $(R-h,R]$ lies in one bad gap $(c,b_0)$ of length $g>h$, with $g\le2h$. We need $c-h\ge p$. Initially this follows from $R-p\ge4h$ and $c\ge R-2h$. After a restart below it follows because $[p,p+h]$ is good and $R\ge p+2h$.

From $c-(g-h)\in[p,R]$ reflect about $c$ and then about $b_0$. The two half-lengths are $g-h$ and $h$, and the destination is $p'=b_0+h$. This is a forward move from $R$ of at most $2h$, since $c\le R-h$. The translate $[c+2h,b_0+2h]$ is good, so $[p',p'+h]$ is good. Every point up to $p'+2h$ from $p'$ is reached by one step. Restart there with left end $p'$. This interval lies within $[x,y]$ and cannot have skipped the entire target interval. Each restart advances the right end by at least $2h$, proving termination.

Apply the block bound once more from the reached point in $[y-4a,y-2a]$ to $y$. Thus the integral on each side is at least $\rho L-16a^3/3$. In the **original continuous measure** with outside atoms moved to $\pm B$, the kernel remains at most one and the outside atoms still have $H\ge1$. Integrating $H$ against it now gives
$$
 M\ge U-2L(1-\rho)-32a^3/3.
$$
Together with (3), smoothness of $L$ and $1-\rho=a^2/24+O(a^4)$, this proves (2).

**Explicit coefficients.** At the strip root write $x_0=x(0)$ and similarly for other symbols. Then
$$
 \begin{aligned}
 x'_0&=\frac{1}{2X_0(\tan x_0+2\cos x_0/\cos^2 y_0)},\\
 M&=U_0+(2\sin x_0-1)a+
 (\cos x_0\,x'_0-X_0\sin x_0/2-L_0/12)a^2+O(a^3)\\
 &\approx 2.27829164144044-0.428006731683797a+0.190596075806945a^2.
 \end{aligned}
$$
For the derivative of $x$ differentiate $2X\cos x=1$ using $q=\sqrt{(1-2S\sin x)/(1+2S\sin x)}$, $S'_0=0$ and $C'_0=1/2$. For $U$, put $Y=S-Cq$ and regard
$$
 y-x+2X\sin x+T\cdot n_y
$$
as a function of $a,x,y$. This equals $U/2$ on the solution and is stationary there in $x,y$. Indeed $2X\cos x=1$, $T\cdot u_y=1$, and $(S,-C)\cdot(2\sin x-\sin y,\cos y)=0$. Thus variation of $q$ drops out. Differentiating gives $U'=2Y\sin x-1$. Use $Y_0=1$ and $Y'_0=-X_0/2$ to obtain the claimed coefficients.

Some outward-rounded bounds in width units from [small.txt](small.txt) are

|degrees|lower|upper|
|---:|---:|---:|
|0.01|2.278216945922|2.278216945982|
|0.1|2.277545152382|2.277545211138|
|1|2.270822597330|2.270881158647|
|5|2.240422982958|2.242446649219|
|8|2.217199720902|2.221470871875|

## 8. Reproduction and open part

From this directory with Python and python-flint (tested with 0.9.0), assertions on, run

    python3 -B analytic.py
    python3 -B boxes.py
    python3 -B extend.py
    python3 -B last.py
    python3 -B small.py

The five matching text files contain the outputs. The projection logs give row pair and band, counts by the three tests, then number of distinct checked corners. The certificate weights were proposed by numerical optimization, but no optimizer is needed to check them. The optional flag --generate on the three projection programs overwrites their corresponding weights and requires NumPy and SciPy. The other checks use Arb interval bisection, matrices or first-order truncated series. For the strip root, two bisections move a lower bound up only at certainly positive signs and an upper bound down only at certainly negative signs. Thus ambiguity never loses a root. For the polygon derivative, the coefficient of degree one on input $a+\varepsilon$ encloses the derivative throughout the parameter ball.

**Remaining gap.** The exact value for every $0<a<8.05^\circ$ remains unresolved here. The lower cutoff is a certificate boundary. In the exploratory continuation the angular length $v-d-x-2e$ of the arc is about $0.1994^\circ$ at $8.1^\circ$ and becomes negative by $8^\circ$. The continuation there is invalid. I would next allow a variable length of the preceding bad interval, solve for consecutive reflection steps with no intervening arc, and check the two independent sides before imposing symmetry. In the limit the midpoint argument controls the interior to the right order, but the two end blocks still have an unmatched cost of order $a^3$. I have no proof of a global pattern of gaps or a finite list of transitions below the certified range.

VERDICT: PARTIAL
