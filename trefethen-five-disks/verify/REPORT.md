# Sequential disks in a circular container

I obtain **0.0531564565 to ten places** by a computer-assisted proof. More precisely, $0.05315645653918<p<0.05315645653939$, giving **0.053156456539 to twelve places**. The last section gives the output and reproduction instructions. No earlier numerical bound is used.

## First calculations and conjecture

I halved the center coordinates, so the boundary and all exclusion circles have radius one. With only one point at radius $r$, the area still available ranges from 0 as $r\to0$ to $\pi/3+\sqrt3/2$ at $r=1$, by subtracting a lens. After two there is always a free boundary arc, apart from null configurations. After three, even two points far apart on the boundary can leave the third point decisive.

I tested symmetric triples in `sample.py` (full results in `sample.log`). Use the radial parameters below, let the big angular gap be $\pi+a+b+t$ and put the third point midway around the other side in the equal-endpoint case. For $a=b=.01$ I got the following distances from the third point to the relevant intersection of the two endpoint circles, to three places.

| $c$ | $t=0$ | $t=.25$ | $t=.50$ |
|---:|---:|---:|---:|
|0|1.176|1.096|1.061|
|.1|.998|.918|.883|
|.2|.812|.732|.697|

The transition at distance one suggested integrating a correction over the disk about the intersection. In fact its domain becomes a circular sector with a simple radial cutoff. My numerical conjecture, also suggested by the supplied estimates, was $p\simeq0.053156456539$. I first checked the geometry and the change of variables, then used rigorous quadrature. The direct numerical tests at the end are independent of the error calculation.

## Coordinates and the stopping rule

Write $H=\pi/3,\ T=H/2$. For a point indexed by $a$ set
$$
0\le a<T,\quad h_a=H+a,\quad v_a=T-a,\quad
r_a=2\cos h_a=2\sin v_a,\quad w_a=2\sin(2v_a).
$$
Then $r_a|dr_a|=w_a\,da$. Put
$$
E(d)=\arcsin(d/2)+d\sqrt{4-d^2}/4,\qquad e_a=E(r_a)=v_a+\sin v_a\cos v_a.
$$
The one-point area is $2e_a$, since the lens of two unit disks at distance $d$ has area $\pi-2E(d)$ (two sectors less their triangles). Also $E'(d)=\sqrt{4-d^2}/2$.

If $r_a+r_b>1$ the required angular separation in either direction is
$$
f_{ab}=\arccos\frac{r_a^2+r_b^2-1}{2r_a r_b}.
$$
Otherwise take $f=\pi$ for zero usable angular length. We need
$$
f_{a0}=h_a,\qquad f_{ab}\ge H+a+b,\qquad
a+b\le T\ \Longrightarrow\ f_{ab}\le h_a+h_b.
$$
For the lower bound, with $r=r_a,s=r_b$,
$\partial_a f=\sin h_a(r^2+1-s^2)/(r^2s\sin f)$.
As $s$ increases to one the numerator decreases and $(s\sin f)^2=s^2-(r^2+s^2-1)^2/(4r^2)$ increases. The derivative at $s=1$ is one, as also follows by differentiating $f_{a0}=h_a$. Integrate from $a=0$ and use symmetry. The sentinel satisfies the same bound. For the upper bound use points $1+e^{2ih_a},1+e^{-2ih_b}$ of the indicated radii. Their separation is $2\sin(h_a+h_b)\ge1$ at that angle. The inequality is strict in distance when $a+b<T$.

Each exclusion disk contains the origin, hence cuts out an initial interval on each ray. On the unit circumference it excludes the arc of half-angle $h_a$. For two or more points a consecutive gap $g$ is open exactly when $g>h_a+h_b$ for its endpoints. The candidate arc inside it is obtained by removing those two end lengths. No other point can cut that arc, since the path to it either way already includes an end length and at least one more separation $H$, hence at least $2H>\pi/2$. For a pair the other route to each endpoint also suffices since the complementary gap is at least $H$. The same argument for a single point just removes one arc. With two points the sum of the two excluded lengths is less than $2\pi$.

All statements about the process ignore events of probability zero. Conditional on an open arc there is a region of positive area by continuity and the next point has a density. Zero radii, boundary radii, equalities of angles or distances in the tests, and solitary feasible tangencies can be discarded successively by this density (for fixed radii the gap equalities fix an angle). Six positive radii would force every consecutive separation to equal $H$, an event of probability zero. Thus success means that the fourth placement leaves an open gap.

## Two-circle area and the switch

Use capital letters for point vectors. For a legal pair $A,B$ and an open counterclockwise gap $g$ from $A$ to $B$, let $F_{ab}(g)$ be its available area against that pair. With $d=|A-B|$ and $A\times B=r_a r_b\sin g$,
$$
F_{ab}(g)=e_a+e_b-E(d)-\tfrac12 A\times B. \tag{1}
$$
A closed gap contributes zero. Write $P_{ab}(g)$ for the sum of the two gap areas. If both are open this is $2(e_a+e_b-E(d))$.

Here are details of the arc choices in (1). Rotate $A$ to angle zero. The free outer arc runs from $U$ at $h_a$ to $V$ at $g-h_b$. On its rays the larger of the two radial exits starts with circle $A$ and ends with circle $B$. There is exactly one crossing, since two distinct circles have at most two intersections and both are transversal if encountered (the origin is interior to both disks, and $0<d<2$). The switch $Q$ is to the right of directed $AB$. Indeed the radial derivative of the squared distance to each center at exit is positive. At the crossing the exit of $B$ increases relative to that of $A$ as the angle increases. In fact, with $n=Q/|Q|$ and $n^\perp$ its positive quarter turn, the exit derivative for $A$ is $-|Q|(Q-A)\cdot n^\perp/((Q-A)\cdot n)$ and similarly for $B$. Comparing the derivatives gives $(Q-A)\times(Q-B)=(B-A)\times(Q-A)<0$.

The positive boundary goes $U,V,Q,U$, with the last two circular arcs clockwise. Let their total angular length be $\phi$ and put $\ell=g-h_a-h_b$. The exterior turns at $U,V,Q$ are $2h_a,2h_b,2\arcsin(d/2)$ respectively, from the angles between radii at the three intersections and the choice of the free side. The simple boundary has total turn $2\pi$, so $\ell-\phi=2\pi-2h_a-2h_b-2\arcsin(d/2)$. Integrating $X\times dX$ gives twice the area as
$$
\ell-\phi+B\times(Q-V)+A\times(U-Q).
$$
Use $A\times U=\sin(2h_a)$, $-B\times V=\sin(2h_b)$ and $(B-A)\times Q=-A\times B-d\sqrt{4-d^2}/2$ to get (1). Limiting cases follow by continuity within the indicated open-gap formula.

For a triple in cyclic order $A,B,C$ write $x$ for the gap $AB$, $z$ for $BC$, $y$ for $CA$. Suppose $x$ is open and the other two are closed. Set $F=F_{ab}(x)$ and let $V_3$ denote the actual free area. Then
$$
V_3=\begin{cases}
 F,& |C-Q|\ge1,\\
 P_{ac}(y)+P_{bc}(z)-2e_c,& |C-Q|<1 .
\end{cases} \tag{2}
$$
To see this, angles outside disk $C$ on the circumference run from $L=-y+h_c$ to $R=x+z-h_c$ with $L<0<x<R$ since $y\ge f_{ac}>h_c,\ z\ge f_{bc}>h_c$ in the interior. The open pair arc for $A,C$ runs from $h_a$ to $R$, and that for $C,B$ from $L$ to $x-h_b$. On each of these the radial exit switches once as proved above. If $Q$ lies outside disk $C$, the exit of $A$ dominates that of $C$ from $h_a$ up to the ray of $Q$, and $B$ dominates it from there to $x-h_b$. If $Q$ is inside, the exit of $C$ dominates $B$ from $L$ to that ray and $A$ from there to $R$. In the latter case no part outside disk $C$ is covered by both other disks. Inclusion-exclusion on that outside region proves the second formula.

## Reduction to four integrals

At most two triple gaps can be open, since each would have to exceed $2H$.

* **A.** Two open gaps guarantee success. The fourth point goes into one and leaves the other open. Relabel so $CA$ is the unique closed gap. The gaps $(y,z,x)$ have respective lower limits $(f_{ac},h_b+h_c,h_a+h_b)$. Add nonnegative slacks summing to $D=2\pi$ minus the sum of these limits.
* **B.** With only one open gap $x$ a successful fourth point must leave an open subgap. A fourth parameter $s$ requires on one side at least $f_{as}\ge h_a+s$ and on the other $h_b+h_s$, or the analogous bounds in reverse. Thus take the lower limits of $(x,y,z)$ to be $(h_a+h_b+H,f_{ac},f_{bc})$, again with slacks summing to $D$.

In both cases $D\le H-2(a+b+c)$, so all the open-gap lower limits suffice for pair legality by the upper bound on $f$. A complementary path of two gaps includes at least the two required endpoint $h$'s, so no further constraints are needed. In A the closed gap is at most $2H$. In B, $x\ge\pi$, each remaining gap is at most $2H$, and $x\le 4H$. All pairs corresponding to an open gap here have their complementary gap open against the pair as well, by the same complementary-path bound, strict in the interior. The cases are disjoint.

In B put $x=\pi+a+b+t$. The successful area for the fourth point is
$$
W=F_{a0}(x-h_b)+F_{b0}(x-h_a). \tag{3}
$$
For instance leaving the $B$ side open requires the angle from $A$ to be between $f_{as}$ and $x-h_b-h_s$. This is exactly the first area, with a fictitious boundary endpoint since $f_{0s}=h_s$ and $x-h_b\le\pi$. Necessarily $2s\le t$, whence $a+b+c+s\le T$. The separation from $B$ follows from $f_{bs}\le h_b+h_s$. Both paths to $C$ include at least $h_s+h_c$, and complementary paths to $A,B$ likewise suffice. The two success regions cannot overlap in positive area since $h_a+h_b+2h_s\ge4H$. This also gives $W\le t^2$ by integrating $2(t-2s)$ on $[0,t/2]$ for each side, using $w_s\le2$.

Use the density with respect to three radial parameters and two angles
$$
w_aw_bw_c\sum_{\{i,j\}}\frac{1/e_i+1/e_j}{P_{ij}}. \tag{4}
$$
Indeed the first density $1/\pi$ times the rotation integral $2\pi$ cancels the 2 in the second area's $2e_i$. The third density is $1/P_{ij}$. Each case has one distinguished oriented gap, fixing the labels. Summing over the six arrival orders gives (4), with no cyclic or reflection multiplier. Any two gap slacks give angular coordinates with absolute Jacobian one. The integrand multiplier is one in A and $W/V_3$ in B. We first use $W/F$ everywhere in B and add the correction $W(1/V_3-1/F)$ on the second branch of (2).

### A common radial substitution

In cases A and B take $c$ first and write $v=T-c$. Replace $a$ by $m=f_{ac}+a-h_c$. This increases at rate at least two, starts at zero, and reaches at least $2v$ by $a=v$ (using continuous extension at a saturated endpoint if needed). On $0<m<2v$ one thus has a unique solution with $a\le m/2$ and unsaturated $f$. Let $j_a=da/dm$. Put
$$
 k=c+2v-m,\quad r=r_c,\quad R^2=1+r^2+2r\cos k,\quad G=\sqrt{4-R^2},\quad
 \psi=\arctan\frac{r\sin k}{1+r\cos k}.
$$
Then
$$
 v_a=\frac{\psi+\arctan(G/R)}2,\qquad
 j_a=\frac r2\left(\frac{\cos k+r}{R^2}+\frac{\sin k}{RG}\right).
$$
Indeed $f_{ac}+h_a=\pi-k$. Place $A=1-e^{-2iv_a}$ and $C=-r e^{-ik}$, making the intervening angle $f_{ac}$. Unit distance gives $\cos(2v_a-\psi)=R/2$. The plus branch for $2v_a=\psi+\arccos(R/2)$ holds at $m=0$ since $2T>\psi$ ($\psi\le k/2$), and cannot switch for $R<2$. Differentiation gives the Jacobian. A numerically helpful second expression is
$$
\tan a=\frac{2r\sin(m/2)\cos(v-m/2)}{\sin H+r\sin(H-k)+RG/2}.
$$
Use $(\cos u-\cos w)/(\sin u+\sin w)=\tan((w-u)/2)$ for $u=2v_a-\psi,w=H-\psi$, multiplying top and bottom by $R$. Here $\cos(H-k)-\cos k=\sin(k-T)$ and $r/2=\sin v$. This proves both expressions used in `Sat`. The same substitution with $n$ for $b$ defines $j_b$ in B.

### Integration on unit cubes

In `integrals.h` let $x_i$ denote the independent unit variables, beginning at index zero. Common to modes 0, 1, 2 are
$$
c=T x_0,\quad m=2v x_1,\quad L=2v-m,\quad f=h_c+m-a,\quad
J=T(2v)j_a L,\quad K_{ij}=w_iw_j(1/e_i+1/e_j).
$$
The factor $L$ in $J$ is used once in each of the following changes.

1. **Mode 0, A closed pair.** Here $D=L-2b$. Give the closed gap the slack $L x_2$ and put $R_0=L(1-x_2)$. The other angular variable has length $R_0-2b$. Integrating over $0\le b\le R_0/2$ with weight $w_b$ gives $Y=\sin H-\sin(H-R_0)-R_0/2$ by elementary integration. Also $0\le Y\le R_0^2/2$. The cube integrand is $J K_{ac}Y/P_{ac}(f+Lx_2)$.
2. **Mode 1, A open pairs.** By interchanging $a,c$ their integrals are equal. Take $b=Lx_2/2$, $D=L-2b$, $z=h_b+h_c+D x_3$. Integrating out the remaining angle gives $D(1-x_3)$. The cube integrand is $(J/2) D^2(1-x_3)w_a K_{bc}/(P_{bc}(z)/2)$. The code uses $\pi-z=c+m+b+D(1-x_3)$.
3. **Mode 2, B before correction.** Here $D=L-n$. Write $u=D-t$ and set
$$
 u=Lx_2,\quad l=L-u,\quad n=l x_3,\quad t=l-n,\quad y=f+u x_4 .
$$
The map to $(u,n,y)$ contributes $Llu$. Switching $(t,n)$ to $(u,n)$ has absolute determinant one. By interchanging $a,b$ the two closed-pair contributions integrate equally. The integrand is
$$
 J u l j_b\,\frac W F
 \left(\frac{K_{ab}w_c}{P_{ab}(x)}
       +\frac{2 K_{ac} w_b}{P_{ac}(y)}\right).
$$
The arguments $\pi-(x-h_b)=2c+(m-a)+n+u$ and its counterpart are used in (3). At fixed $x_0,x_1,x_2$, only $P_{ac}(y)$ depends on $x_4$, and it is independent of $x_3$. The optimized sum in `fast.h` uses this factorization.

The function `edge` returns the complement's open area for a closed gap in type 0, the open area at $\pi+t$ in type 1, the half sum at $\pi\pm t$ in type 2, and the area at $\pi-t$ in type 3. All uses have $1\le d\le2$. For type 3 the fictitious pair is legal since the separation is at least $h_a+H$ (or $h_b+H$).

## Mode 3. A separate domain for the obstruction

Use $a,b,t$ from B. Rotate and translate so
$$
 A=(-h,0),\quad B=(h,0),\quad h=d/2=\cos\lambda,\quad s=\sin\lambda,\quad
 Q=(0,-s),\quad O=(X,-Y),
$$
where $O$ is the center of the container in these coordinates. Then
$$
 X=(r_a^2-r_b^2)/(4h),\quad Y=r_a r_b\sin(t+a+b)/(2h).
$$
Indeed the oriented angle from $OA$ to $OB$ is $x\ge\pi$. Thus $Y\ge0$, and $(h+|X|)^2+Y^2\le1$ because $O$ is in both endpoint disks. The point $C$ lies above the chord, since the ray $OC$ is in the minor angular sector and $C$ cannot be between $O$ and the chord. To justify the latter fact, the segment $AB$ lies in the union of the two unit disks, and the segments from $O$ to any of its points do too by convexity of each disk.

In the correction region write $C=(M,Z)=(\rho\sin\beta,\rho\cos\beta-s)$, $\rho\le1$. Then $|\beta|<\pi/2$ and
$$
 d_{ac}^2=1+\rho(\rho-2\sin(\lambda-\beta)),\qquad
 d_{bc}^2=1+\rho(\rho-2\sin(\lambda+\beta)).
$$
Hence $2\sin(\lambda+|\beta|)\le\rho\le1$. As $d\ge1$, $\lambda\le H$ and $\lambda+|\beta|<5\pi/6$. This forces
$$
 d\ge\sqrt3,\qquad |\beta|\le T-\lambda,\qquad
 2\sin(\lambda+|\beta|)\le\rho\le1. \tag{5}
$$

Conversely require $a,b,t\ge0$, $a,b<T$, $0\le t\le H$ and $d\ge\sqrt3$ for $x=\pi+a+b+t$. Since $2-\sqrt3\ge(1-r_a)+(1-r_b)\ge\sqrt3(a+b)$, $a+b<.16$. The distance decreases with the offset $a+b+t$ on $[0,\pi]$. At $t=H-2(a+b)$ the separation is $2\pi-h_a-h_b$ and $d=2\sin(h_a+h_b)\le\sqrt3$, so $t\le H-2(a+b)$. The pair is in the required range, with its smaller gap open apart from equality.

All of (5) now works. Indeed, $Z\ge(\sqrt3/2-1/2)\rho>.36\rho$ and $|M|\le1/2<h$. Both $O,C$ project inside the chord and $OC$ crosses it, putting $C$ in the minor sector. Both separation constraints hold. Moreover
$$
 |X|\le (s^2-Y^2)/(2h)\le (s-Y)\tan\lambda .
$$
Thus $QO$ makes an angle at most $\lambda$ with the upward vertical, and $|QO|\le s/h$. Its angle with $QC$ is at most $T$ and $|QC|\ge2s$, so $|OC|\le |QC|\le1$ by the cosine rule (also immediate if $O=Q$). This proves the domain without an extra cutoff at the container. In particular $y,z\in[H,2H]$ and $1\le d_{ac}^2,d_{bc}^2\le3$ by the cosine rule.

### Limits and integrand

At fixed $t$ take $0\le a\le A_*=\operatorname{cap}(0,t)$, $0\le b\le B_*=\operatorname{cap}(a,t)$, where $\operatorname{cap}(b,t)$ solves $d(a,b,t)=\sqrt3$ for $a$. At $a=b=0$ we have $d\ge\sqrt3$, and increasing either parameter decreases $d$ up to the threshold by the radii and offset formula (the cosine of the offset is positive in the possible range). Beyond $a+b=.16$ the radius sum alone rules it out. For the explicit inverse, put $A=1+e^{2ih_a}$ and $B=r_b e^{-i(H+h_b+t)}$, so that the clockwise angle from the first to the second is $x$ (reflection preserves distance). Write $p+iq=1-B$, $S=p^2+q^2$, $\theta=\arg(p+iq)$. Then
$$
\sqrt S\cos(2h_a-\theta)=1-S/2,\qquad
\tan a=\frac{(S-p)/2+q\sin H-1}{p\sin H+q/2+\sqrt{S-(1-S/2)^2}}.
$$
The second equation follows by the cosine-difference identity used earlier. Here $0\le H-b-t\le H$ by the feasible upper limit on $t$ with the other radial parameter zero. Thus $0\le\theta\le T$, $2h_a-\theta\in(0,\pi)$, and $1.53\le S\le4$ since $r_b\ge\sqrt3-1$ and $\cos(H-b-t)\ge1/2$.

Reflection interchanges $A,B$ and sends $\beta$ to $-\beta$, preserving the integral. Take
$$
 t=Hx_0,\quad a=A_*x_1,\quad b=B_*x_2,\quad U=T-\lambda,\quad
 \beta=U x_3,\quad l=2\sin(\lambda+\beta),\quad \rho=l+(1-l)x_4.
$$
Changing $(c,y)$ to the position of $C$ replaces $w_c\,dc\,dy$ by $\rho\,d\rho\,d\beta$ at fixed endpoints. Also $dx=dt$ at fixed $a,b$. Consequently the cube integrand is
$$
 2 H A_* B_* U(1-l)\rho w_a w_b
 \left(\sum_{\{i,j\}}\frac{1/e_i+1/e_j}{P_{ij}}\right)
 \frac W F\frac{F-V_3}{V_3}. \tag{6}
$$
In `correction.h` and `cfast.h` put $E_a'=E(d_{ac})$, $E_b'=E(d_{bc})$ (here primes label the two new values). Substitution into (1) and (2) gives
$$
\begin{aligned}
P_{ab}/2 &=e_a+e_b-E(2h),& F&=P_{ab}/2+hY,\\
P_{ac}&=e_a+e_c-E_a'+((h+X)Z+Y(h+M))/2,\\
P_{bc}&=e_b+e_c-E_b'+((h-X)Z+Y(h-M))/2,\\
V_3&=e_a+e_b-E_a'-E_b'+h(Z+Y),\\
F-V_3&=E_a'+E_b'-E(2h)-hZ .
\end{aligned}
$$
These cross terms follow by taking determinants relative to $O$. In particular $r_c^2=(X-M)^2+(Y+Z)^2$, $e_c=E(r_c)$. Also $E(2h)=\pi/2-\lambda+hs$.

## Auxiliary bounds used in the computations

For radii $r,s$ and pair distance $d$,
$$
 E(r)+E(s)-E(d)\ \ge\ E(r)+E(s)-E(r+s)\ \ge\ rs(r+s)/8 .
$$
Integrate $-E''(u+v)\ge(u+v)/4$ on $[0,r]\times[0,s]$, taking limits at 2. For a legal pair $r+s\ge1$. In (6), $P_{ac},P_{bc}\ge .39r_c$ by the last inequality and the additional cross term of magnitude at least $(\sqrt3-1)r_c\sin H/2$ with positive sign. Also $.9r\le E(r)\le r$ on $[0,1]$ by concavity and the endpoint value.

For mode 3 the code uses $V_3\ge hY+.15\rho$. Here is a short finite check of the constant. Put $z=\cos(T-\lambda)=h\sqrt3/2+s/2$. By concavity of $u\mapsto E(\sqrt u)$ and $\cos\beta\ge z$,
$$
 V_3-hY \ge
 2E(1)-(2-2h)+h(\rho z-s)-2E(\sqrt{1+\rho^2-2\rho s z}).
$$
We used $r_a+r_b\ge2h$ and $E'\le1$. If $\rho\le1/16$, then $2-2h\le2s^2\le\rho^2/2$ and the last doubled energy exceeds $2E(1)$ by at most $\rho^2$. Since $h\ge\sqrt3/2$ and $\rho z-s\ge.36\rho$, this suffices. Otherwise `lower.cpp` divides $[1/16,1]$ into 960 equal cells and $s/\rho\in[0,1/2]$ into 1024 equal cells. It interval-evaluates this lower bound divided by $\rho$. The minimum lower endpoint was above 0.15999 (`lower.log`).

Other range intersections in the code use the domains already proved, $0\le W\le V_3\le F$, and elementary identities. In particular $1-r_a=4\sin(a/2)\sin(H+a/2)$, and for a pair at $\pi\pm t$,
$$
4-d^2=(2-r-s)(2+r+s)+4rs\sin^2(t/2).
$$
Similarly $4-R^2=(1-r)(3+r)+4r\sin^2(k/2)$ in the radial substitution. Intersecting these alternative enclosures protects precision near tangency.

## Bounds on the omitted ends

In `cert.cpp` the first cube coordinate starts at $2^{-57}$ for each mode. For modes 0 through 2 it stops at $1-2^{-16}$, and for mode 3 it goes to 1. All tail integrands are nonnegative. Here are deliberately loose upper estimates.

We have $w\le2,\ w/e\le2/.9,\ K_{ij}<9,\ 2\sin v\ge1.9v$ by concavity, $J\le.524vL$ and $L\le2v\le1.048$.

* At the low end of modes 0 through 2, $r_c>.99$, $r_a\ge.95L$. In mode 1 $r_b\ge.95D$, and in mode 2 $r_b\ge.95u$, by the angular lower bounds. A closed pair's reciprocal and an open pair's reciprocal **half** area are bounded by $8/(r_i r_j)$. Thus in mode 0 use $10/L$ for the reciprocal, in mode 1 use $10/D$, and in mode 2 use $5/(Lu)$ and $10/L$ respectively for the two reciprocals in the displayed integrand. With $j_b\le1/2$ and $W/F\le1$, each integrand is below 500 by substitution.
* At the high end $r_a,r_b>.99$ since $a,b\le v$, and $r_c\ge1.9v$. For each reciprocal involving $c$ use $5/v$, otherwise use 9. Mode 0 is then at most $.524v L\cdot 9\cdot L^2(5/v)/2$, mode 1 at most $.524v L\cdot L^2\cdot9(5/v)$, mode 2 at most $.524v L^3(18\cdot9+36\cdot5/v)/2$. All are below $1000(1-x_0)^3$.
* In mode 3, $r_a,r_b\ge\sqrt3-1$, $P_{ab}\ge r_a r_b(r_a+r_b)/4>.19$, and $P_{ac},P_{bc}\ge.39r_c$. Hence the parentheses in (6) are at most $34/r_c^2$. Also $d\le 2\cos(t/2)$ by the distance formula since the offset is at least $t$ and at most $H$. Thus $\rho\ge2s\ge2\sin(t/2)\ge.95t$. Use $r_c\ge.36\rho$ and $W(1/V_3-1/F)\le t^2/(.15\rho)$. The full integrand is bounded by $2H(.16)^2T\cdot4\cdot34/(.36^2\cdot.15\cdot.95^2)<500$.

An upper allowance for all omissions together is therefore
$$
 4(500)2^{-57}+3(1000)2^{-64}<1.405\cdot10^{-14}.
$$

## Quadrature certificate

### Error theorem and algorithm

On any box rescale each coordinate affinely from $[0,1]$. For the normalized integral in direction $i$, let $M_{i,k}$ bound the absolute coefficient of order $2k$ in the Taylor expansion in that rescaled coordinate about **every** point in the box. A $k$-node Gauss–Legendre rule has error at most
$$
 \frac{M_{i,k}}{(2k+1)\binom{2k}{k}^2}. \tag{7}
$$
Indeed use Hermite interpolation of values and first derivatives at the nodes. The remainder at a nonnode is the monic node polynomial squared times the $2k$th derivative at an intermediate point divided by $(2k)!$, by repeated Rolle's theorem. The interpolant is integrated exactly. The shifted Legendre polynomial $P_k(2x-1)$ has squared norm $1/(2k+1)$ and leading coefficient $\binom{2k}k$, giving (7).

For clarity, these Gauss facts follow from Rodrigues' formula $P_k(2x-1)=(d/dx)^k[x^k(x-1)^k]/k!$. Integrate by parts $k$ times to see orthogonality to lower degrees and obtain the norm from the leading coefficient and $\int_0^1 x^k(1-x)^k dx=k!^2/(2k+1)!$. Division by the node polynomial proves exactness through degree $2k-1$ for the interpolatory rule. Weights are positive by integrating squared cardinal polynomials and sum to one. The weights for unshifted roots $z$ and the normalized integral are $1/[(1-z^2)P_k'(z)^2]$. One derivation uses the kernel $\sum_{j=0}^{k-1}(2j+1)P_j(z)P_j(t)$ with measure $dt/2$ on $[-1,1]$. Multiplication by $t-z$ and the three-term recurrence telescope to $k P_{k-1}(z)P_k(t)$ at a root $z$. The kernel divided by its value at $t=z$ is the cardinal polynomial, and its integral before division is one. Use $(1-z^2)P_k'(z)=k P_{k-1}(z)$ at the root. The recurrence and derivative identity also follow by expanding Rodrigues' formula.

For the tensor rule, replace the integrals one direction at a time. All other normalized operators have norm one, by positivity, so **add** (7) over the directions and multiply once by box volume. There is no independence or mixed-derivative assumption.

The interval Taylor arithmetic in `iv.h` implements this test. `J<N>` stores value and coefficients through $N$ for a single direction. Start with each value equal to the entire respective interval, first coefficient equal to the selected side length for the chosen coordinate and zero elsewhere. All higher coefficients start zero. Addition and multiplication are coefficient addition and convolution. For division solve $zy=x$ successively, and for square root solve $z^2=x$ with divisor $2z_0$. For composition with $g$ use
$$
 [g(x)]_i=\frac1i\sum_{k=1}^i k x_k [g'(x)]_{i-k}.
$$
The sine and cosine recurrences are coupled this way. The derivatives for arctangent, arcsine and $E$ are respectively $1/(1+x^2),1/\sqrt{1-x^2},\sqrt{4-x^2}/2$. Alternate value formulas and intersections change only coefficient zero. Induction shows the intervals enclose the derivatives divided by factorials at every possible base point. Endpoints of a physical domain only need one-sided limits. When a required positive divisor cannot be certified the box is split or bounded directly by its value interval. Hence no differentiability at the singular corners is presumed.

`run` in `cert.cpp` either encloses the integral by the range times the volume, or tries orders 1 to 8 separately for each direction using (7) through degree 16. A failed test causes bisection. All accepted errors are accumulated explicitly. The choice of splitting direction and the `pow`-based target only affect efficiency. Products in `fast.h` and `cfast.h` regroup the same tensor sum, with exact quadrature weights understood within their intervals. In particular the mode 2 term independent of $x_4$ uses the exact weight sum 1. The numerical result interval already includes the full uncertainty of the range-only leaves.

The starting boxes cover the truncated domains. There are 128 strips along $x_0$ in modes 0 through 2, with the first eight further cut into 16 parts along $x_1$ in mode 2. Mode 3 has 48 strips with common rounded endpoints. Strips 1 to 31 (zero based) have four parts along $x_1$. Strip zero partitions the $(x_1,x_2)$ square by removing its two outer rectangles at each of 18 successive halvings towards $(0,0)$, finally including the square left over. These are disjoint partitions up to shared faces. The code uses differences of the actual shared endpoints.

### Audit of finite arithmetic

This proof assumes the indicated executable semantics, in particular IEEE 754 binary64 with dynamic directed rounding, gradual underflow, correctly rounded basic arithmetic and square root, and correctly rounded MPFR operations. No fast-math flags are used. The proof does not assume correctly rounded system trigonometric functions.

* `gl.py` takes candidate Gauss nodes and weights from mpmath. It checks each node enclosure by exact rational sign changes of the Legendre recurrence at the binary64 candidate plus or minus $2^{-54}$, in disjoint intervals inside $(-1,1)$. It refines by 80 exact bisections, taking an exact zero if encountered. The second derivative of each needed Legendre polynomial on that interval has modulus below $2^{30}$. Indeed, the recurrence bounds the sum of absolute coefficients by $3^n$, by induction, and two differentiations cost at most $n^2$ for $n\le12$. The script therefore encloses the derivative using the midpoint and $2^{30}$ times interval width. It bounds the normalized weight by the formula above and checks inclusion in the binary64 candidate times $1\pm 2^{-52}$. Only orders through 8 are used. The hexadecimal floats in `gauss.txt` transfer these candidates exactly. `gl.h` applies the affine shift and interval padding. Assertions must be enabled.
* `I` stores actual lower and upper endpoints. With upward rounding in each thread the negative of an upward result on the negated expression supplies a downward result. The product cases choose the extremal endpoint products, and division uses a positive reciprocal. For square root the upward lower-end evaluation times $1-2^{-52}$ rounded down is a lower bound. A positive binary64 input has normal square root. The two hex constants enclose $\pi$ (also easily checked by the alternating series for $16\arctan(1/5)-4\arctan(1/239)$, 16 terms of each). Any overflow, invalid operation or division by zero detected in a Taylor test disqualifies it. Direct evaluations check the same exception flags.
* For `sine` use $u=2^{-52}$, valid for either rounding direction. Arguments are zero or have $2^{-450}<|x|\le1.571$ by the check in the code. Wider intervals use the full range. The degree 23 odd Taylor polynomial is evaluated by Horner's method in $x^2$. The coefficient of $x^{2j+1}$ in the rounded expansion incurs at most $5j+3$ relative error factors $1+\delta$, $|\delta|\le u$. This counts $2j+1$ divisions to form the factorial reciprocal, $j$ copies of the rounded square, $j$ multiplies, at most $j+1$ additions and one final multiply. Intermediate terms are normal in this range for nonzero $x$ (even $2^{-900}/23!>2^{-980}$, and the alternating Horner partial sums are bounded away from zero by the leading term less the next). Thus the error divided by $|x|$ is at most
$$
 \frac{u}{1-58u}\sum_{j=0}^{11}(5j+3)\frac{1.571^{2j}}{(2j+1)!}
 +\frac{1.571^{24}}{25!}<2\cdot10^{-15}.
$$
  The allowance $4\cdot10^{-15}|x|$ covers this including its own rounding. Endpoint evaluation includes extrema if the interval may reach $\pm\pi/2$. Cosine is sine at $\pi/2-|x|$ using the absolute-value interval.
* For `arct` the MPFR table at $i/128$ uses 100 bits followed by binary64 conversion, giving absolute error below $3\cdot10^{-16}$. Reduce first by oddness and, for $x\ge4$, the reciprocal formula. For $0\le x<4$, $b=\lfloor128x\rfloor/128$ and $y=(x-b)/(1+xb)$ satisfy $\arctan x=\arctan b+\arctan y$ and $0\le y<1/128$. The subtraction is exact by the factor-of-two property or $b=0$. The product, addition and division change $y$ by at most $4u/128+10^{-300}$, allowing subnormal absolute errors. The alternating polynomial through $y^9$ has truncation error below $10^{-23}$, and rounding error below $25u/127+10^{-300}$ by counting Horner factors as for sine, including coefficient rounding. The last addition costs at most $2u$. The reciprocal reduction adds at most $u/4+10^{-300}$ in argument, $2u$ for the constant and $2u$ for subtraction. All fit within the $5\cdot10^{-15}$ absolute pad. Inverse sine and $E$ use square roots and arctangent identities, using the complementary angle near $d=2$.
* For (7), `gc[k]` computes the reciprocal denominator with an extra factor 1.000001. Even 100 relative roundoff factors (including reciprocal factors) are more than sufficient for the short product computing the binomial coefficient, squaring and dividing. All accepted absolute errors and their products with the upward volume are added upward. Interval arithmetic is used separately on the volume for the quadrature value. Printing is covered in `verify.py` by $10^{-16}$ on each side of each printed sum and $10^{-20}$ on each printed error, from the 16 and 8 significant digits respectively and the observed magnitudes. The thread assignment affects only speed and small differences in summation order.

## Independent checks and obstacles

These are estimates and tests only. I used the supplied round-one scripts as starting points for checks and ran them here. The reductions and the bounds above use none of their outputs.

* `direct.cpp` modifies `round1/smooth.cpp` to compute both branches' contributions by ordinary quadrature in the original radial angles and the two angular slacks, evaluating the switch pointwise. It uses no correction-domain change of variables. For example the inner radial limit solves a contact angle equation by intersecting two unit circles. For given first point $r_i e^{i\theta}$ the other takes the form $1+e^{2ih_j}$, so $2h_j=\arg(r_i e^{i\theta}-1)-\arccos(|r_i e^{i\theta}-1|/2)$ on the same branch as the common substitution. The table is from `direct.log`.
* `round1/polar.py` integrates the area on rays, using each exclusion disk's radial exit $r\cos\alpha+\sqrt{1-r^2\sin^2\alpha}$ at relative angle $\alpha$, and the maximum of those exits. It splits at circle intersections. In this test 225 triples activated the correction. Absolute discrepancies were below $9.89\cdot10^{-15}$ for the triple area, $2.81\cdot10^{-12}$ for a complementary pair gap and $5.00\cdot10^{-16}$ for a numerator gap (`polar.log`).
* `mc.cpp` uses a fresh seed range in the supplied fast rejection sampler. It starts with a uniform point by area, then proposes uniformly on a union of annular sectors, using the free boundary arcs above. A new radius must be at least $1-\min r_i$ by the triangle inequality. For an arc of length $q$ the new parameter must also satisfy $2s\le q$ by the separation lower bound applied at the two ends (valid also with the same center twice for the first gap). These give the radial cutoff in the sampler. Sector probabilities are proportional to area, squared radius is uniform, and every rejection by Cartesian distance restarts the proposal. This samples the conditional placements without using the area formulas. There were 1,725,396 triples, 7,743,717 quadruples and 530,887 quintuples in 10 million trials (`mc.log`). The frequency 0.0530887 differs by about 0.95 nominal standard errors.

| Order | A | B before correction | Correction | Total |
|---:|---:|---:|---:|---:|
|16|0.050114782158370|0.003035512340734|0.000006164163252|0.053156458662356|
|24|0.050114782153058|0.003035512339678|0.000006161946688|0.053156456439423|
|32|0.050114782153019|0.003035512339669|0.000006162029231|0.053156456521919|

The main obstruction to using this direct quadrature was crossing the switch within a quadrature panel. Equation (5) removes it. Bounds by unsigned Taylor coefficients also gave impractical estimates on trial boxes. Signed intervals and a separate bisection policy near the tangencies made the derivative tests feasible. An early implementation of mode 1 included $L$ twice in the Jacobian and gave about 0.029607 for that term. Recomputing the differential $db=(L/2)\,dx_2$ at fixed $c,m$ exposed the duplication with $J$. The reported computation uses the corrected integrand above.

I also compared the elementary interval functions with 180-bit MPFR values on 30,000 sets of inputs, including arguments close to the endpoint $d=2$. All 120,001 comparisons including $\pi$ passed (`mathcheck.cpp` and `mathcheck.log`). This is a diagnostic in addition to the analytic rounding bounds.

## Reproduction and output

The tested machine used arm64 Apple clang 21.0.0 with `-frounding-math -ffp-contract=off`, Homebrew libomp, GMP and MPFR 4.2.2. Python 3 with mpmath 1.3.0 was used for rule generation. The optional ray check uses SciPy. Run from this folder, with assertions enabled.

```sh
sh certify.sh
python3 verify.py
sh checks.sh
```

The first command regenerates the checked Gauss table, builds and runs `lower.cpp` and `cert.cpp`, and calls the decimal check. The second can also be used by itself to add and pad the saved outputs. The third reruns the optional checks. `build` has the local compiler and library paths. The script uses these four integral evaluations.

```sh
./cert 0 3e-15 .19
./cert 1 3e-15 .19
./cert 2 1.5e-14 .2
./cert 3 1.5e-14 .15
```

See `cert0.log` through `cert3.log` for strip results and final totals. The final lines, with elapsed times omitted and value intervals widened for display, give the following bounds **before adding quadrature error and omitted ends**.

| Integral | Lower sum | Upper sum | Error bound from (7) | Leaves |
|---|---:|---:|---:|---:|
| A closed pair | 0.0095852668391749 | 0.0095852668391814 | $1.446\cdot10^{-15}$ | 1,726 |
| A open pairs | 0.0405295153138332 | 0.0405295153138468 | $3.778\cdot10^{-15}$ | 20,911 |
| B before correction | 0.0030355123396510 | 0.0030355123396860 | $2.811\cdot10^{-14}$ | 202,365 |
| B correction | 0.0000061620465892 | 0.0000061620465899 | $2.426\cdot10^{-14}$ | 200,667 |

The decimal check uses the full final lines, with the printing allowances stated above. An earlier calculation at the same cutoffs and tolerances (`fine.cpp` and `fine*.log`) is also available via `python3 verify.py --fine`. The final version adds checks on the floating-point environment, exception flags and sine arguments. Files under `exploration/` are scratch work and are unnecessary for the certificate.


### Certified conclusion

The final output in `summary.log` gives total quadrature error at most $5.7580017\cdot10^{-14}$ and, including range and arithmetic uncertainty and the one-sided tail, implies
$$
\boxed{0.05315645653918<p<0.05315645653939}.
$$
Equivalently, the midpoint $0.053156456539285$ has absolute error less than $1.05\cdot10^{-13}$. In particular the entire interval lies below the ten-place rounding threshold $0.05315645655$ and inside the twelve-place rounding cell for $0.053156456539$.

There is no remaining mathematical step needed for ten places under the computer-assisted proof assumptions above. The enclosure crosses a thirteen-place rounding threshold. To go further I would reduce the arithmetic width by evaluating the near-cancelling area expressions at higher precision and tighten the derivative bounds near $d=2$.

VERDICT: PROVED
