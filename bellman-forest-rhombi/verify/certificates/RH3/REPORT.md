# Thin rhombi, round 3

I get an exact value on **$[5.9^\circ,8.05^\circ]$**. The range $0<\alpha<5.9^\circ$ remains open here. The proof below is computer assisted. It treats arbitrary rectifiable competitors and works with either convention for reflections.

## 1. Numerical investigation and conjecture

I started with the putative two-corner arc branch and found its arc length went through zero near $8.023^\circ$. I tried replacing the two corners and the entire arc between them by the intersection of the two supporting tangents. I varied the point of intersection, then tried making both uncovered angular gaps as long as allowed. Here are exploratory normalized lengths from [record.txt](record.txt), reproduced with `python3 -B record.py` using SciPy. The angle in parentheses is the signed length of one arc in degrees.

|angle|arc expression|stationary polygon|polygon with both gaps full|
|---:|---:|---:|---:|
|8.05|2.2209638468 (+.069812)|2.2209673874|2.2221548088|
|8.028|2.2211146240 (+.012573)|2.2211149213|2.2222664680|
|8.025|2.2211351799 (+.004758)|2.2211350311|2.2222817231|
|8.023|2.2211488832 (−.000453)|2.2211484364|2.2222918971|
|8|2.2213064338 (−.060456)|2.2213025325|2.2224091207|
|7| |2.2278763185|2.2279457727|
|6.68| |2.2299224877|2.2299224916|
|6.4| |2.2316872977|2.2317446417|
|6| |2.2341639952|2.2345085918|

A negative arc length is invalid. The stationary polygon fails the base test below about $6.68235^\circ$. The conjecture was that the shorter feasible path wins, including a switch **before** the arc vanishes. I subsequently varied the spacing between two full gaps (widen.py). That gave another switch. At $5.9^\circ$ this saved about $0.00000202$ in width units. All three switches in §2 are now proved. I conjecture the new wider-spacing branch continues somewhat farther down. I do not conjecture its validity all the way to zero.

I also tested unequal contacts on the two sides, initially with optimized weights on triples of good directions. The files tri.py, mix.py, scan.py, side.py and test.py are exploratory. A triple can give too little near the arc solution. Near the base constraint switch, the missing information concerns the direction one more step back from that triple. The proof handles both problems. No floating optimization is used to verify the answer.

## 2. Theorem

Angles in formulas are radians except where degree units are indicated. Write $D=\pi/180$, $a=\alpha$, $b=\pi/2-a/2$, $S=\sin b$, $C=\cos b$, $u_j=(\cos j,\sin j)$, $n_j=(-\sin j,\cos j)$. At trial contact $t$ write
$$
 q=\tan((b-t-a)/2),\qquad T(t)=(X,Y)=u_b-q n_b=u_{t+a}+q n_{t+a},\qquad Q=(2X,0).
$$
Dependence on $a$ is suppressed. Define
$$
 J(t)=u_{t-a/2}/\cos(a/2),\quad
 P(t)=|J(t)-Q|+|T(t)-J(t)|,\qquad B(t)=2X\cos(t-2a)-1.
$$
Use the following roots. Predictor coordinates are in degrees, $A=a/D$, $Z=A-8$.

* On $6.68\le A\le8.05$, let $p$ solve $P'(p)=0$ within $.01^\circ$ of
$28.7191053-1.02378252 Z+.03216515 Z^2-.00176386 Z^3$.
* On $5.9\le A\le6.683$, let $f$ solve $B(f)=0$ within $.019^\circ$ of $c=30.13966-.14(A-6.6)$.
* On $5.9\le A\le6$, define
$$
 h(t)=t-2a-\arccos(1/(2X)),\qquad
 J_h(t)=u_{t-(a+h)/2}/\cos((a+h)/2),\quad
 W(t)=|J_{h(t)}(t)-Q|+|T(t)-J_{h(t)}(t)|.
$$
Let $p_W$ solve $W'(p_W)=0$ within $.01^\circ$ of $30.219296-.647(A-5.96)$.
* On $7.96\le A\le8.05$, define
$$
 e=t-a-x,\qquad y=t+d,\qquad
 F(t,d,x)= y-x+2(\sin e-e+\sin d-d)+X(2\sin x-\sin y)+Y\cos y .
$$
Let $(v,d_0,w)$ be the stationary point in all three variables within $.01^\circ$ in each coordinate of
$$
(28.613298-.921309Z+.09855 Z^2,\quad
6.46159+.670466Z-.0147Z^2,\quad
19.014432+.360918Z-.04535Z^2).
$$
Put $F_*=F(v,d_0,w)$.

All these local specifications are unique. Define $a_-$ by $W'(f)=0$, $a_0$ by $B(p)=0$ and $a_1$ by $P(p)=F_*$ on the respective common domains. They are unique, with
$$
5.96231165^\circ<a_-<5.96231166^\circ,\qquad 6.68235328^\circ<a_0<6.68235329^\circ,\qquad
8.02600023^\circ<a_1<8.02600024^\circ .
$$
My result is
$$
\boxed{E(R_a)=2\sin a\begin{cases}
 W(p_W)&5.9^\circ\le a\le a_-,\\
 P(f)&a_-\le a\le a_0,\\
 P(p)&a_0\le a\le a_1,\\
 F_*&a_1\le a\le8.05^\circ .
\end{cases}}
$$

At $a_-$ the gaps begin to move farther apart as $a$ decreases. At $a_0$ the same polygon satisfies both equations. At $a_1$ two different paths tie. The optimal arc still has positive length there. I give optimal representatives without claiming uniqueness of the escaping path.

## 3. Escape and the paths

Divide lengths by $\sin a$. Say that direction $j$ is good when the projection range along $u_j$ has length at least one. This is a closed condition and is $\pi$-periodic. The normalized rhombus is the intersection of two strips of width one with normals separated by $a$. The two offsets can be set independently by translation because the normals are independent. Thus escape under direct motions is equivalent to having no two bad directions differing by $a$. If a reflected fitting exists, composing with a reflection symmetry of the rhombus gives a direct fitting. Hence the same criterion and all the values apply when reflections are also allowed.

Each open component of bad directions has length at most $a$. Its two translates by $\pm a$ are good, including their endpoints by closedness. Any good direction approached by bad directions therefore belongs to a **triple** of good angles $t-a,t,t+a$ with itself in the middle.

For both paths go from $Q$ to $T$, then complete by reversal and reflection in the vertical line through $T$, ending at the origin. For the polygon use $Q,J,T$. In the claimed ranges $B(t)\ge0$, so the base chord covers $[0,t-2a]$. The position vectors of $J,T$ from the origin cover $[t-a,t]$ and $[t+a,b]$. Indeed the two endpoint dot products for each are one and the intermediate ones are at least one by the cosine formula. Thus the possible gaps have lengths at most $a$ and separations at least $a$, also across zero by symmetry and from the vertical gap $(b,\pi-b)$ by $t>3a$, $b>t+2a$. The length is $2P(t)$. For the stationary polygon just below $a_0$ the base test fails. In fact on $[t-2a,t-a)$ the projections of $J,T$ are below one, the reflected $J$ has smaller projection, and the origin is the minimum since all coordinates are nonnegative. The base projection decreases there, so if $B<0$ the bad interval extends left of $t-2a$ as well.

On the $W$ branch use the polygon with $J$ replaced by $J_{h(t)}$ at $t=p_W$. Here $h(t)\ge0$ by §9. Its base covers through $t-2a-h(t)$, its corner covers $[t-a-h(t),t]$ and the top covers $[t+a,b]$. This time the gaps are separated by $a+h(t)$ and the same argument applies. In particular the contact widening is feasible.

For the arc set $t=v,d=d_0,x=w$, $s=x+2e$, $r=t-d$. Travel in order through
$$
 Q,\quad U=u_s-\tan(e/2)n_s,\quad u_s,\quad
 u_r,\quad V=u_r+\tan(d/2)n_r,\quad T
$$
using straight links except for the counterclockwise unit circle arc from $u_s$ to $u_r$. The checks in §9 give $0<e$, $0<d<a$, $s<r$ and $Y>V_y$. Stationarity in $x,d$ gives
$$
 Q\cdot u_x=2\cos e-1=U\cdot u_x,\qquad
 T\cdot u_y=2\cos d-1=V\cdot u_y.
$$
The identities for $U,V$ follow from the double angle formulas. Thus the first and last links point along $n_x,n_y$ respectively, since $U$ has positive height and $T$ is above $V$. Dotting with these directions, the first two lengths sum to $2X\sin x+\sin(2e)+(1-\cos(2e))\tan(e/2)=2X\sin x+2\sin e$. The last two sum to $T\cdot n_y+2\sin d$ in the same way. Adding $r-s$ gives $F_*$. Now $U$ covers $[t-a,s]$, the arc covers $[s,r]$, $V$ covers $[r,t]$, and $T$ covers $[t+a,b]$. The base covers through $17^\circ$ and $0<t-a-17^\circ<a$. This proves escape as before.

## 4. The projection bound

For any competitor with displacement $L$, write
$$
 H(j)=\int (\gamma'(s)\cdot u_j)_+\,ds
$$
using arclength. If $L\cdot u_j\ge0$ then positive variation dominates negative variation, hence dominates the range by considering the order of the extrema. Thus $H(j)\ge1$ at good angles with this sign.

Initially orient $L$ horizontally to the right, arbitrarily if zero. If the vertical is good let $b'=\pi/2$. Otherwise recenter the bad interval containing it on the vertical, calling its endpoints $b',\pi-b'$. Then $b\le b'\le\pi/2$, the axis moved at most $\pi/2-b'$, and $L\cdot u_j\ge0$ on $[-b',b']$. Both $\pm b'$ are good.

Use positive measures on good angles here. If every prefix and suffix vector sum (integral of $u_j$) has norm at most one, the mass bounds normalized length from below. Indeed for each unit vector $h$ the positive dot products select a prefix, suffix, whole interval or empty set up to zeros, since the angular span is at most $\pi$. Hence $\int(h\cdot u_j)_+\,d\mu\le1$ and integrating $H$ proves the bound. It suffices to check the two outside atoms formally at $\pm b$ and then move them to $\pm b'$. All pairwise distances weakly increase within $[0,\pi]$, so each squared norm weakly decreases by the cosine formula. All other angles below have absolute value less than $b$.

## 5. A measure with freely chosen contacts on the two sides

Use separate parameters on the positive and negative sides, reversing angle sign on the latter. In formulas for either side write $t,x,y$ for its parameters, $w$ for the other side's $x$, and $u=t+a$. First use the following construction without base atoms. The first group of each side sums to $n_x-n_y$. There are two ways of doing this.

* **Arc.** Let $z=t-a$, $e=z-x$, $d=y-t$ with $e,d>0$ and $y-x\le2a$. Use mass $2\sin e$ at $z$, angular density one on $[2z-x,2t-y]$, and mass $2\sin d$ at $t$. They have the same vector integral as the interval $[x,y]$, since an interval of half-length $h$ integrates to $2\sin h$ times its midpoint vector.
* **Polygon.** Use two atoms at $z,t$ with $x<z<t<y$, now allowing $z\le t-a$. Put $j=t-z$. The weights resolving $n_x-n_y$ are
$$
 A_z=(\cos(t-y)-\cos(t-x))/\sin j,\quad
 A_t=(\cos(z-x)-\cos(z-y))/\sin j.
$$
Require both positive and $y-x\ge2j$.

For the remaining two atoms use
$$
 R=(\sin w+\sin x-\sin y,\cos w-\cos x+\cos y),\quad
 m=\det(R,u_b)/\sin(b-u),\quad k=\det(u_u,R)/\sin(b-u)
$$
at $u,b$, respectively. Their vector sum is $R$. We check $y<u<b$, $0\le m\le2\sin(u-y)$ and $k\ge0$. The side sums to $(\sin w,\cos w)$. Hence when adding this side to the opposite side, the starting vector in this side's coordinates is $-n_x$. In the arc construction each prefix through the first group ends at a vector $-n_j$ of norm one. In the polygon construction the only intermediate check is $A_z\le2\sin(z-x)$. This follows from $\cos(y-t)\le\cos(t-2z+x)$ since $y-t\ge |t-2z+x|$ by $y-x\ge2j$ and $A_t>0$. Both constructions end the group at $-n_y$. Adding $m u_u$ changes squared norm by $m^2-2m\sin(u-y)\le0$. The total has norm below one as checked in the code. Shorter prefixes contained in a single quadrant are bounded by that quadrant's full sum by nonnegative dot products. Exchanging sides checks suffixes.

Since $T\cdot u_u=T\cdot u_b=1$, the side mass is one of
$$
\begin{split}
 G_A(t,x,y,w)&=T\cdot R+y-x+2(\sin e-e+\sin d-d),\\
 G_P(t,x,y,w;z)&=T\cdot R+J_{zt}\cdot(n_x-n_y),\qquad
 J_{zt}=u_{(t+z)/2}/\cos((t-z)/2).
\end{split}
$$
Here $J_{zt}$ has dot product one with $u_z,u_t$. At $z=t-a,y=x+2a$ the formulas coincide since the arc density interval collapses and both vector resolutions agree.

Write $G$ for either formula when specified, defaulting to $z=t-a$. In the symmetric case $w=x$ the arc mass is $F(t,y-t,x)$. The polygon mass is
$$
 (J-Q)\cdot n_x+(T-J)\cdot n_y .
$$
Define $x_P(t),y_P(t)$ by $n_{x_P}$ along $J-Q$ and $n_{y_P}$ along $T-J$, using angles in the first quadrant. At these choices the mass is $P(t)$, the partial derivatives in $x,y$ (moving $w=x$) vanish, and the remaining partial derivative is $P'(t)$.

## 6. Local bounds at the stationary polygon and at the arc switch

The finite tests of §8 leave only the following cases. Parameters on opposite sides are independent.

**$6.68\le A\le7.96$.** Both sides have good triples with contacts $t$ satisfying $|t-p|/D\le r$ for the radii below.
    
|band|$r$|
|---|---:|
|6.68 to 6.85|.103|
|6.85 to 7.25|.223|
|7.25 to 7.96|.413|

Use $x=w=x_P(p)$ and $y=y_P(p)+s(t-p)$ with $s=.8$ up to $7.9^\circ$ and $.44$ above. The checks in verify.py give all conditions for §5 polygon masses and positive second derivative along this line. At $t=p$ the derivative vanishes by §5. Each side therefore has mass at least $P(p)$. This lower bound will be used only for $a\ge a_0$.

**$7.96\le A\le8.05$.** The contacts $t_1,t_2$ satisfy $|t_i-p|\le .483D$ and on either side $[t_i-a,25.5D]$ and $t_i,t_i+a$ are good. Set $j=(t_1+t_2)/2$, $\delta=(t_1-t_2)/2$. First design the parameters at equal contacts $j$. Write $X_0=x_P(p)$ and $Y_0=y_P(p)$, and put
$$
 l=w+2a-d_0,\qquad r=p+(X_0+2a-Y_0)/.8.
$$
These lie in order strictly inside the contact range. Use the following $(x,y)$.

1. For $j\le l$ take $(w,j+d_0)$, arc construction.
2. For $l\le j\le r$ interpolate $x$ affinely from $w$ to $X_0$ and take $y=x+2a$, either construction.
3. For $j\ge r$ take $(X_0,Y_0+.8(j-p))$, polygon construction.

On the first line the mass as a function of $j$ is strictly convex even on the entire contact range using the analytic formula regardless of feasibility. Its derivative at $v$ is zero by stationarity, so on the first piece it is at least $F_*$. The third line works the same way at $p$, giving $P(p)$. On the middle piece the Hessian of $G_A(j,x,x+2a,x)$ in $(j,x)$ is negative definite throughout the enclosing rectangle. Thus the mass on the segment is at least the smaller endpoint mass. The endpoint formulas agree by §5. We have a bound of $\min(F_*,P(p))$ per side at equal contacts.

To allow asymmetry, use on the first side
$$
 t=j+\delta,\quad x_1=x+.6\delta,\quad y_1=y+.6\delta,\quad w_1=x-.6\delta
$$
and on the other side negate $\delta$. This keeps $y_i-x_i$ unchanged. The remaining feasibility inequalities of §5, including $2t-y_i<25.5D$ for the arc, are checked on $|\delta|\le .483D$. The second derivative of the first side mass with respect to $\delta$ is positive there on each piece with $j$ fixed. Consequently adding the two masses gives at least twice the equal-contact bound. This proves the switch bound without presupposing a symmetric competitor.

## 7. Local bound with both gaps full, first range

Here $6.4^\circ\le a\le a_0$. Write $v=f$ locally, $x=x_P(v)$ and $y_0=y_P(v)$. The two sides have good triples centered at $t,t'$ in $[v-r,v+r]$, with $r=.453D$ up to $6.54^\circ$ and $.166D$ from there on (use the appropriate radius at the common endpoint). Set $y=y_0+.54(t-v)$ on this side and analogously on the other. We will use extra atoms near the base.

### Changing the initial vector

In §5 take $w=x$. On the current side precede the two polygon atoms by an atom of weight $s$ at $\theta<x$, and do the same with $s',\theta'$ on the opposite side. Denote reflection in the horizontal axis by an overbar. Change the vector for the last two atoms to
$$
 R_s=R-s u_\theta-s'\overline{u_{\theta'}}.
$$
The total of the opposite side in current coordinates is now $-n_x-s u_\theta$. This has norm at most one when $0\le s\le2\sin(x-\theta)$. After adding the atom at $\theta$ the previous prefix argument applies unchanged with $m,k$ computed from $R_s$. The total has norm at most $2\sin x+s+s'$.

Summing over both sides, regroup the terms in each initial weight. The mass becomes the sum of the following expression and its exchanged version:
$$
 G_P(t,x,y,x;z)+s\,C(t,t',\theta),\quad
 C(t,t',\theta)=1-(T(t)+\overline{T(t')})\cdot u_\theta .
$$
Write $C_0(t,t')=C(t,t',t-2a)$, which vanishes at $(v,v)$ by the base equation. Set
$$
 K=\left.\frac{d}{dt} C_0(t,t)\right|_{v}>0,\qquad
 R_0=-P'(v)/K\ge0 .
$$
Indeed $P'(f)$ is increasing with $a$ and vanishes at $a_0$ by §9.

### The comparison function

Temporarily evaluate both expressions with $s=s'=R_0$, $z=t-a$, $\theta=t-2a$ and exchanged parameters, regardless of goodness at the initial angles. Their sum is stationary at $(v,v)$. By symmetry its two derivatives agree, and varying both arguments together gives derivative $2(P'(v)+R_0K)=0$ there. The Hessian is positive definite throughout the square. Here is the precise test in complete.py. Bound the quadratic Taylor coefficient of $C_0$ on an increment $(h,k)$ by interval coefficients $A h^2+B k^2+C_*hk$ obtained from directions $(1,0),(0,1),(1,1)$ by polarization. Let $g$ enclose half the second derivative of $G_P$ with $z=t-a$ along the chosen line in $y$. The test is
$$
 g+R_0(A+B)>R_0|C_*|.
$$
It suffices by $2|hk|\le h^2+k^2$ after adding the exchanged term. Hence the comparison sum is at least $2P(f)$.

### Making the initial angles good

Put $H=1.1D$. Starting at $t-2a$ search to the left up to distance $H$ for the first good direction. If one is found at distance $h$, take $\theta=t-2a-h$, $s=R_0$, and $z=t-a-h$. If $h=0$ the triple gives goodness at $z$ and otherwise the shifted bad interval and closedness give it. If none is found use $h=H$, $s=0$, $z=t-a-H$ which again is good. Do this independently on each side.

The following inequalities are checked throughout the stated ranges for $0\le h\le H$. First $0<\theta<x<z<t<y<t+a<b$, the polygon tests of §5 hold and $R_0<2\sin(x-\theta)$, $2\sin x+2R_0<1$. The last two weights are feasible even for arbitrary initial weights in $[0,R_0]$. In detail, from the numerator of $m$ for $R$ subtract
$s\sin(b-\theta)+s'\sin(b+\theta')$, with both sines positive. The code bounds the subtraction above using $R_0$ and the whole range of initial angles. It checks positivity after this subtraction and the upper bound without the subtraction. For $k$ the unmodified numerator exceeds $2R_0$.

Next the derivative of the polygon mass with respect to $h$ at fixed $t,y,x$ is
$$
 \lambda=A_z\tan((t-z)/2)=\frac{\cos(t-y)-\cos(t-x)}{1+\cos(t-z)}.
$$
Indeed differentiating $J_{zt}\cdot u_z=J_{zt}\cdot u_t=1$ gives dot products of $dJ_{zt}/dh$ equal to $\tan((t-z)/2)$ and zero respectively. The checks give
$$
 \lambda>R_0 C_\theta(t,t',\theta),\qquad
 H\inf_h\lambda\ge R_0 C_0(t,t').
$$
For the second inequality the bound on $C_0$ can also use $r$ times the sum of its two absolute partial derivative bounds, since $C_0(v,v)=0$. Thus shifting an initial atom left with its accompanying $z$ never decreases the comparison expression. If the initial atom must instead be omitted, the gain at $H$ pays for its entire comparison contribution. This proves the local bound $2P(f)$.

### Extension of the local proof to $5.9^\circ\le a\le6.4^\circ$

The next table specifies the checks in farther.py. Values of $t-v$ and caps $H$ are given in degrees. Use $v=f,h_0=0$ on the $P(f)$ branch and $v=p_W,h_0=h(v)$ on the $W$ branch. Use $x,y_0$ from the two link directions for $J_{h_0}(v)$ and put $y=y_0+\beta(t-v)$.

|band|$A$|$t-v$|$H$|$\beta$|$\sigma$|
|---|---|---|---:|---:|---:|
|6|6.3 to 6.4|$[-.805,.805]$|1.30|.46|0|
|7|6.2 to 6.3|$[-.905,.975]$|1.51|.46|0|
|8|6.1 to 6.2|$[-.558,.608]$|1.58|.46|0|
|9|6 to 6.1|$[-.511,.611]$|1.62|.68|0|
|10|5.96 to 6|$[-.552,.612]$|1.62|.68|.07|
|11|5.9 to 5.96|$[-.562,.497]$|1.62|.68|.07|

The missing-atom case is now handled by additional finite tests in §8. Thus for each side we can find $0\le h\le H$ by searching left from $t-2a$ as above, giving good directions $\theta=t-2a-h$ and $z=t-a-h$. Set
$$
 g(t,h)=G_P(t,x,y,x;t-a-h),\qquad c(t,t',h)=C(t,t',t-2a-h).
$$
At $h=h_0$ the comparison function is the sum of $g(t,h_0)+R_0 c(t,t',h_0)$ and its exchanged version. Here $R_0$ is minus $g_t(v,h_0)$ divided by the derivative of $c(t,t,h_0)$ at $v$. This agrees with the old definition when $h_0=0$. The checks give positive numerator and denominator. The same symmetry argument proves stationarity and the same quadratic test bounds the gain from varying the two contacts. In detail, if the checked lower bound on $g''/2+R_0(A+B)-R_0|C_*|$ is $s_0\ge0$, the gain is at least
$$
 s_0\big((t-v)^2+(t'-v)^2\big)
$$
by integrating the directional second derivative twice along a segment. At the center the comparison sum is twice the desired half-length because $c(v,v,h_0)=0$ and both links have the chosen directions.

Now use the actual $h$ obtained on each side and change its base weight to $s=R_0-\sigma(h-h_0)$. This makes its contribution
$$
 U(t,t',h)=g(t,h)+(R_0-\sigma(h-h_0))c(t,t',h).
$$
The feasibility checks use the whole range of $\theta$ and the bounds $R_0+\sigma(h_0-H)\le s\le R_0+\sigma h_0$. In particular the upper test for $m$ now subtracts the contributions of **both** base atoms, using the minimum weight, since neither is missing. The prefix proof is otherwise unchanged.

For bands 6 through 8 we still have $U_h>0$ throughout by the test on $\lambda$. For band 9 we may lose a little. Here $h_0=0$ and the code verifies $s_0=.105$ is allowed. The derivative $g_h=\lambda$ increases with $h$ since its positive numerator is independent of $h$ and its denominator decreases. At $h=0$ a possible shortfall in $U_h$ is bounded by the positive part of
$$
 R_0 C_\theta(t,t',t-2a)-\inf_{0\le j\le H}\lambda(t,j).
$$
Whenever this bound can be positive, the code checks $R_0 C_{\theta\theta}\ge k>0$ on the interval and the squared shortfall is less than $2k\cdot .105(t-v)^2$. Completing the square in the resulting quadratic lower bound on $U$ shows that the loss is at most $.105(t-v)^2$. Adding the exchanged bound proves the claim.

For bands 10 and 11 write $L(t,t')=U_h(t,t',h_0)$. At the center $L(v,v)\ge0$, with equality whenever $h_0>0$. To see this, vary $t$ on the diagonal with $h=h(t)$ as in §2. Then $c(t,t,h(t))=0$ identically. At $v$ the derivative of $g(t,h(t))$ is $W'(v)$ since the dot products with the link directions are stationary in those directions there. The derivative holding $h$ fixed of $U(t,t,h_0)$ is zero at $v$. Consequently
$$
 W'(v)=L(v,v) h'(v).
$$
Section 9 gives $h'(v)>0$ and the needed sign of $W'(v)$.

The band 10 and 11 checks give $s_0=.12$ and
$$
 |L_t|<.070,\quad |L_{t'}|<.045,\qquad
 U_{hh}/2\ge (R_0+\sigma(h_0-H)) C_{\theta\theta}/2+\sigma C_\theta\ge k,
 \qquad 4\cdot .12 k>.115^2.
$$
Here $C_{\theta\theta}>0$ directly from its formula (also checked), and $g_{hh}\ge0$ as above. Take $k$ as a common lower bound. For $d=(t-v,t'-v)$, the vector of changes of the two $L$ terms has Euclidean norm at most $.115|d|$, by applying the triangle inequality to $.070$ times the vector of absolute increments plus $.045$ times its exchange. Put $e=(h-h_0,h'-h_0)$ for the two widenings, where the prime on $h'$ here denotes the other side. The center linear term is nonnegative by the sign just proved and $h,h'\ge0$. The total gain is thus at least $.12|d|^2-.115|d||e|+k|e|^2\ge0$. This finishes the local proof.

## 8. Exhaustion of good sets and the finite certificates

In this section numbers and angles in tables are in degrees. Include the formal outside atom on both sides in every case. Use the actual good set after the axis choice in §4, reversing signs on the negative side. The two sides can take different rows.

**Band 0, $7.96$ to $8.05$.** Let $p_0=25.5$.

|row|parameter|good directions|
|---|---|---|
|A|$p_0\le t\le18.5+A$|$19,21,23,t,t+A$|
|B|$p_0\le t\le p_0+A$|$t-A,t,p_0+A,t+A$|
|C|$21.5\le z=t-A\le25.5$|$z,t,t+A$|
|E|$18.5\le z=t-A\le21.5$|$z,z+.5,\ldots,z+3,t,t+A$|
|F|fixed|$p_0,p_0+A$|

In E the whole $[z,p_0]$ is good. If $p_0$ is bad, take the first good angle to its right, which exists by $p_0+A$ and gives B. Otherwise take the supremum $s$ of any bad directions in $[18.5,p_0]$. If there are any, $[s,p_0]$ and $s+A$ are good. Start at $s+A$ in that case and at $p_0$ if there were none. If there is a bad angle from this start through $p_0+A$, take their infimum $t$. Then $t,t\pm A$ are good, as is $[\max(18.5,t-A),p_0]$. This gives A, C or E. If there are none use F.

**Bands 1, 2, 3**, respectively $[7.25,7.96],[6.85,7.25],[6.68,6.85]$. On $[23.7,23.7+A]$ take either a good triple centered at $t$ in this interval (row T) or the two endpoints (F). Indeed if any bad direction occurs there is a boundary point in the interval, since an entire closed interval of length $A$ cannot be bad. A boundary point yields a triple.

The checker finite.py invokes §6 only for EE in band 0 or TT in the other bands when **both** contacts are within respectively $.48,.41,.22,.10$ degrees of the predictor for $p$. Its error is checked below $.002$ degrees. All remaining boxes use the interpolation test below.

**Bands 4 and 5**, respectively $[6.54,6.683]$ and $[6.4,6.54]$. Use these only through $a_0$ for the theorem. Let $c$ be the degree predictor for $f$. Take constants as follows.

|band|$i$|$j$|$k$|$\tau$|
|---|---:|---:|---:|---:|
|4|.065|.165|.1|.19|
|5|.1|.45|.45|0|

Put $L=c-A+i$, $U=c+j$. Either $L,U$ are good (F), or take a good triple with center $t\in[L,U]$ as before since $U-L>A$. Use T for $L\le t\le c-k$, N for $c-k\le t\le c+.001$ and D or W for $c+.001\le t\le U$. In this last interval put $h=c+\tau(t-c)$. If $h-2A$ is good use D with $h-2A,t-A,t,t+A$. Otherwise $h-A$ is good and use W with $h-A,t,t+A$. The original triple is still available.

Use extra_boxes.py and more.py for all pairs containing F or T. For every other pair both centers are in the range of §7 by the certified predictor errors $.0005$ and $.002$ degrees respectively. This completes the case division.

**Bands 6 through 11.** Here are the additional finite tests for the extension in §7. Use the same predictor $c$, $L=c-A+i$, $U=c+j$ and the following numbers.

|band|program|$i$|$j$|$k$|$\tau$|$m$|
|---|---|---:|---:|---:|---:|---:|
|6|deep.py|.12|.8|.8|0| |
|7|nextband.py|.04|.97|.9|.38| |
|8|eighth.py|.55|.6|.55|.25|1|
|9|ninth.py|.55|.6|.5|0|1.3|
|10|tenth.py|.55|.6|.54|−.12|1.3|
|11|eleventh.py|.47|.475|.54| |1.65|

If a bad angle occurs in $[L,U]$, use a triple at a boundary point $t$ there. As above, use T up to $c-k$. Otherwise $c-k\le t\le U$ is called a local contact. If all of $[L,U]$ is good, in bands 6 and 7 use F as before. In bands 8 through 11, if all of $[c-A-m,L]$ is good as well use F with $c-A-m,U$. Otherwise take a boundary $l$ in $[c-A-m,L]$, which exists since $L$ is good, giving row L with $l-A,l,U$.

All pairs containing F, L or T use interpolation. In bands 6 through 10 an opposite local contact uses N, D or W exactly as above, with the new table. In band 11 it uses the discretization below.

For two local contacts, enlarge the contact offsets on each side by the predictor error to get the ranges in §7. Specifically the errors in degrees for the selected center are bounded by $.005,.005,.008,.011,.012,.022$ in order. If both base searches succeed apply the extension directly. If a search fails, on that side the triple center $t$ gives row G with $t-A-H,t,t+A$ by shifting the bad interval. In bands 6 through 8 the opposite side uses its full triple (row H). In bands 9 and 10 it uses N, D or W, changing $\tau$ in band 10 only to $-.45$ for this test. These pairs all use interpolation.

In band 11 discretize an opposite local contact whenever needed for a finite test. For $j=0,\ldots,9$ in order try the direction $t-2A-.18j$. At the first good one use row $j$ with directions
$$
 t-2A-.18j,\quad t-A-.18\max(j-1,0),\quad t,\quad t+A.
$$
The second is good by the triple for $j=0$ and by shifting the preceding failed test otherwise. If all fail, row G is available by shifting the last one. This also covers GG. The finite tests with a G side apply for its whole local contact range, independently of how G was obtained.

### Interpolation test

Use $Z=A-8$ and $u=A-6.6$. Define targets $c_*$ as follows.
$$
\begin{array}{ll}
0\text{ through }3&.90037260+.002714533Z+.0000542415Z^2-.000003569Z^3,\\
4&.89668645+.002588622u-.000218518u^2+.000015095u^3,\\
5\text{ through }11&c_0+.002588622u-.000218518u^2+.000015095u^3 .
\end{array}
$$
In order from 5 through 11 the constants $c_0$ are $.89668637,.8966862,.8966860,.8966859,.8966855,.8966860,.8966857$. The targets are positive and at most the reciprocal of the claimed half-length in width units. For bands 0 through 3 we even check against $1/P(p)$ throughout. For the remaining bands we check against $1/P(f)$, sufficient since $W(p_W)\le P(f)$ wherever the wider branch is used.

Map a unit cube to a band and a pair of rows, using linear interpolation first for $A$, then independently for each parameter in its listed range at $A$, ignoring dummy coordinates for fixed rows. The resulting ordered angles in radians are separately affine, including the two outside angles and reflection of one list. Subdivide into closed boxes. At each corner read the integer weights from weights/ with the row letters and band number as file name. The first three integers on each line are coordinates with denominator $2^{18}$, the rest are the ordered weights with denominator $10^{12}$. Check nonnegativity, sum two and the smallest margin $c_*-|V|$ for all prefix and suffix vector sums $V$ at the corners.

Interpolate weights multilinearly within each box. For angle $i$ and coordinate $j$ let $D_{ij},J_{ij}$ be maximum absolute edge changes in that direction of the angle and weight respectively and $W_i$ the largest corner weight. Scaling each box coordinate to $[0,1]$, these bound first derivatives and weights by separate affinity. The second derivative norm of one weighted unit vector along $j$ is at most $2D_{ij}J_{ij}+W_iD_{ij}^2$. The error between any prefix or suffix sum and the interpolation of its corner sums is therefore at most
$$
 \tfrac18\sum_{i,j}(2D_{ij}J_{ij}+W_iD_{ij}^2).
$$
Indeed the scalar linear interpolation remainder gives the factor $1/8$ on every unit projection. Telescope the coordinate interpolation operators, each a contraction in the supremum norm. The targets in bands 4 through 11 are concave. In the others add $.000070$ times the squared degree span of the box divided by four to the error, bounding any excess of the interpolated target over the actual one by the same remainder theorem. Here $.000070$ bounds half the second derivative.

Require the minimum margin to exceed the entire error. The triangle inequality then bounds the norms by $c_*$ everywhere. Dividing all weights by $c_*$ proves the required mass bound by §4. Each checker starts with the entire cube and otherwise bisects a coordinate, covering both closed halves. Only unordered pairs are needed by reflection. The weights were found using numerical optimization, but the verifier uses only the supplied integers and interval checks.

## 9. Details of the interval proof and reproduction

From this folder use Python with python-flint (tested with 0.9.0), assertions enabled.

    sh check.sh

This runs verify.py, complete.py, switch.py, farther.py and family.py for the analytic inequalities, then finite.py and the additional band programs named in §8. The same stems with .txt are the outputs. The final run checked 49,144 interpolation boxes with 93,722 corner records across 164 certificate files. The finite programs read the integer certificates in weights/. Their output is the pair and band, number of local boxes, number of interpolation boxes, and number of distinct corners read. From band 4 onward the local cases are handled separately before the finite tests. Optional `--generate` on finite programs replaces certificates using SciPy and NumPy. It is unnecessary for verification. The code adapts round 2's finite checker and imports its arc equations and interval root routine with a new predictor. All proof obligations used here are given above or below. I did not re-audit unrelated earlier ranges.

Here are details connecting the computations to the proof.

* In verify.py each band is covered by closed parameter intervals of width $.0005^\circ$. For $p$ use the midpoint predictor $m$, enlarging the predictor box on either side by twice the parameter radius, since the predictor slope has magnitude below two. For $g=P_t$ the code verifies $g_t>0$ on that box $I$ and encloses $m-g(m)/g_t(I)$ strictly inside the predictor box shrunk by twice the radius. This implies existence by opposite signs at the endpoints, by the mean value theorem, and uniqueness by monotonicity. The quotient encloses the root. Further iterations retain it. For $f$ use $g=B$, with negative derivative, a $.025^\circ$ test radius and $(1/60)^\circ$ inner radius about the midpoint predictor on intervals of width $.0001^\circ$. The $.019^\circ$ box of §2 is between these boxes. Both procedures give differentiable branches by local uniqueness and the implicit function theorem.
* In switch.py the same argument for $W_t=0$ uses the predictor for $p_W$, slope magnitude below one, and $.01^\circ$ radius on $.0001^\circ$ parameter intervals. It also checks the derivative of $W_t(a,f)$, namely $W_{at}+W_{tt} f'$, strictly positive throughout and the bracket signs at $a_-$. Between $p_W$ and $f$ it checks $W_{tt}>0$ and $h'(t)>0$ on five equal subdivisions. Since $h(f)=0$, for $a<a_-$ we have $p_W>f$, $h(p_W)>0$ and $W(p_W)<W(f)=P(f)$. Equality holds at the switch, while for $a>a_-$ the stationary widening is negative. These checks prove the remaining branch and sign claims.
* For clarity on the arc root, use $L=-(1+q^2)/2$, $W=2S\sin x-\cos(b-y)$, $U=\cos(a-d)-q\sin(a-d)$ and $E=2(1-\cos e)$. Then $T_t=L(S,-C)$, $T\cdot u_y=U$, and direct differentiation gives
$$
 G=(F_x,F_d,F_t)=(2X\cos x-1+E,\ 2\cos d-1-U,\ 1+LW-U-E).
$$
Write $V=-L\sin(a-d)$, $R=\sin(a-d)+q\cos(a-d)$, $f_1=-L\sin(b-y)$, $j=2\sin e$. The Jacobian in $(t,d,x)$ is
$$
 \begin{pmatrix}
 2SL\cos x+j&0&-2X\sin x-j\\
 -V&-2\sin d-R&0\\
 -qLW+f_1-V-j&f_1-R&2LS\cos x+j
 \end{pmatrix}.
$$
These are the equations in round2/analytic.py. Its positive-part operation on $e$ is immaterial since $e>0$ throughout the predictor boxes by the displayed predictors. All arc predictor slopes have magnitude below one. For the box $I$ with $.01^\circ$ radius enlarged by the parameter radius about midpoint predictor $m$, the code checks for a point matrix $H$ that $\det H\ne0$, $\|I_3-HG'(I)\|_\infty<1$ in maximum row sum norm, and
$$
 m-HG(m)+(I_3-HG'(I))(I-m)
$$
lies strictly inside the predictor box shrunk by the parameter radius. This encloses the image of the enlarged box by the contraction $z\mapsto z-HG(z)$. Thus there is a unique root within the required box. Enclosure updates retain it and invertibility gives a differentiable branch.
* In Taylor checks `jet(t,k)` denotes $t+k\epsilon$. Coefficients one and two enclose the directional derivative and half the directional second derivative. Subtracting the two pure quadratic coefficients from the simultaneous one gives the mixed derivative. In proot the numerator $P_t(a,m)$ is bounded by expanding in $a$ from its midpoint with the mixed derivative bound. Likewise basic expands $P_a$ in both coordinates. These are mean value enclosures. The same rules give $p'=-P_{at}/P_{tt}$ and $f'=-B_a/B_t$. The program verifies that $B(p)$ is strictly increasing and $P(p)-F_*$ is strictly increasing on the respective domains, using stationarity to drop derivatives of stationary arguments. The printed bracket signs prove both assertions of uniqueness. At $a_0$, $p$ is within the predictor box for $f$ by direct substitution of the bracket in the two predictors, so $p=f$. In complete.py the derivative $P_{at}+P_{tt} f'$ of $P_t(a,f)$ is checked positive. Thus $R_0$ in §7 is nonnegative, and the bound with the positive part in the code contains it on all relevant parameter intervals. Below $6.4^\circ$ farther.py checks $P_t(a,f)<0$ directly. It checks both local constructions over the entire $.0001^\circ$ cell containing $a_-$, using each only on its proper side.
* To check a target, the programs compare the excess of the reciprocal half-length over the target at the midpoint to the parameter radius times an upper bound on the absolute derivative of that difference. For nonstationary $f$ this uses $P_a+P_t f'$. The local curvature and weight tests use direct interval substitution, with contact ranges partitioned by `subdiv`. In §6 the middle Hessian uses the same polarization identity. In §7 the denominator of $\lambda$ uses $\sin j/\tan(j/2)=1+\cos j$. The tests use the full contact boxes including independent opposite parameters. Reusing an interval as two arguments in ordinary interval evaluation allows all pairs of values in it.

For example the rigorous checks give $2(P(p)-F_*)$ between $-1.362\cdot10^{-12}$ and $-1.361\cdot10^{-12}$ at $8.02600023^\circ$ and between $1.25\cdot10^{-13}$ and $1.27\cdot10^{-13}$ at $8.02600024^\circ$. At $6.4^\circ$ the certified $2P(f)$ is $2.23174464168916$ within $9\cdot10^{-16}$.

The check in switch.txt at $5.9^\circ$ gives $p_W/D=30.25811030495$ within $4\cdot10^{-12}$ and $h(p_W)/D=.1523136068974$ within $5\cdot10^{-14}$. The resulting normalized length is $2.235228716798$ within $5\cdot10^{-13}$.

## 10. A family of upper bounds with infinitely many changes

Here is an additional construction for **every** remaining angle. The changes described here are for the construction alone. I have no matching lower bound for this family.

For $0\le a\le5.9^\circ$ define $x$ by
$$
 y=b-2\arctan\left(\frac{1/(2\cos x)-C}{S}\right),\qquad
 2S\sin x=\cos(b-y),\qquad 16^\circ<x<19^\circ .
$$
Write $L=y-x$. This is the continuous strip-based choice of end directions. The checks in family.py prove uniqueness, $L'<0$, $x>a$, $y+a<b$, $y<40^\circ$, and $3a<L<5a$ at $5.9^\circ$. To reproduce the tests, the function called equation is the second equality's left side minus its right. On each of 590 closed intervals of width $.01^\circ$ its endpoint signs in $x$ are opposite and its $x$ derivative is positive on $[12^\circ,20^\circ]$. The mean value enclosure of §9 then narrows the root interval. The test for $L'$ uses implicit differentiation.

For $a>0$ put
$$
 n=\left\lfloor\frac{L/a+1}{2}\right\rfloor\ge2,\quad
 g=\frac{L-na}{n-1}\ge a,\qquad
 J_i=\frac{u_{x+a+g/2+i(a+g)}}{\cos(g/2)}\quad (0\le i\le n-2).
$$
Use $T=T(y-a)$, so $X=1/(2\cos x)$ by the equation for $y$. Go through $Q,J_0,\ldots,J_{n-2},T$ and complete as in §3. The base covers through $x$, each $J_i$ covers the interval of length $g$ about its direction and $T$ covers $[y,b]$. The $n$ possible gaps have length $a$ and intervening separations $g\ge a$. The reflected side and the vertical gap obey the same escape test. Computing the chords gives
$$
 \frac{E(R_a)}{\sin a}\le
 2\left(|Q-J_0|+\frac{2(n-2)\sin((a+g)/2)}{\cos(g/2)}+|T-J_{n-2}|\right).
$$
For each integer $k\ge3$ there is exactly one entry into $n=k$ as $a$ decreases, at $L(a)=(2k-1)a$. Indeed $L/a$ is continuous and strictly decreasing in $a$, below five at the upper endpoint and diverging at zero. These thresholds tend to zero. Sample certified upper bounds, rounded upward from family.txt, are $2.241844947330$ at $5^\circ$, $2.270875166516$ at $1^\circ$ and $2.277545205367$ at $.1^\circ$. The program verifies each selected integer by inequalities after proposing it in floating point.

## 11. Remaining work

The proof leaves $0<a<5.9^\circ$ open. The endpoint at $5.9^\circ$ is a certificate cutoff. I found no inconsistency with the earlier work in the parts checked. In particular the loss of feasibility of the old arc expression was real, but it happens after a different path has won as $a$ decreases.

The initial weight constraint $s\le2\sin(x-\theta)$ in §7 becomes restrictive as $t$ moves right and $h$ approaches zero. The center of the optimal widening moves away from that part of the contact range. Reducing the range of the local calculation forces the finite tests to work closer to equality. I would next adapt the band 11 discretization to cover the part with large $t$ and small $h$ separately, and vary the initial direction $x$ with the two contacts. For much smaller angles I would try several successive tangent intersections and a corresponding sequence of prefix constraints. I have neither a proof of such a general pattern nor a classification of the remaining transitions.
