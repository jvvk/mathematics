# Bellman's problem for thin rhombi, round 5

**Partial result.** I obtain the exact value and an optimal polygon for
$4.823^\circ\le a\le5.9^\circ$, where $a=\alpha$. My proof is computer assisted.
The remaining range here is $0<a<4.823^\circ$. I use both conventions for
reflections throughout. I found no error in the preceding results I used for
motivation. I did not audit their proofs. The argument below includes its own
proofs and certificates for the whole stated interval.

## 1. Computations and conjectures

I started with symmetric polygons, fixing the direction $r$ through which
the base covers and optimizing it numerically. In width units the lengths for
two full gaps per side came out as follows (discover.py, discover.txt).

|degrees|$r$ in degrees|length|$y-x-2(t-r-a)$ in degrees|
|---:|---:|---:|---:|
|5.9|18.3058|2.2352287168|3.5093|
|5.5|18.3872|2.2381363713|2.2537|
|5|18.4898|2.2418253280|0.6912|
|4.9|18.5105|2.2425703597|0.3797|
|4.7|18.5519|2.2440676554|−0.2425|

The last column measures whether the two middle atoms in the lower bound can
be used without exceeding a unit vector norm. I conjectured that the widening
of round 3 continues until a switch near $4.8^\circ$. To test asymmetric
competitors my main experiment was to **hold the vector sum of each side's
measure fixed** and let the first atom run all the way to the unit circle.
At $5^\circ$, for instance, the numerical diagonal second derivatives of the
resulting mass were 0.337 and 0.552, and the second derivative along $(1,1)$
was 0.775 (exp.py, exp.txt). This suggested a proof by convexity near the
chosen pair of contacts, then independent searches on the two sides away
from the pair. The proof verifies this conjecture through $4.823^\circ$.

I also tested an arc in place of the single corner and variable spacings with
more corners. I conjecture an arc wins for at least part of the remaining
range and a three-gap polygon with unequal spacings wins near $3.5^\circ$.
Neither conjecture is proved. Section 8 gives rigorous comparisons.

## 2. Exact formula

Put $D=\pi/180$, $A=a/D$, $b=\pi/2-a/2$, $u_j=(\cos j,\sin j)$,
$n_j=(-\sin j,\cos j)$. For a trial $r$ put
$$
 X=\frac1{2\cos r},\qquad c=\frac{X-\cos b}{\sin b},\qquad
 t=b-2\arctan c-a,\qquad Q=(2X,0),\quad T=u_b-c n_b=(X,Y).
$$
Write
$$
 I(z,q)=u_q-\tan((q-z)/2)n_q
       =u_z+\tan((q-z)/2)n_z,\qquad
 J=I(r+a,t),\qquad F(a,r)=|J-Q|+|T-J|.
$$
In particular $T=I(t+a,b)$. Choose the unique solution of
$$
 F_r(a,r)=0,\qquad
 |r/D-(18.305+.205(5.9-A))|<.012 .
$$
With this choice, $f=F(a,r)$, my result is
$$
 \boxed{E(R_a)=2\sin(a)\, f,\qquad 4.823\le A\le5.9.}
$$
The path in width units goes from $Q$ to $J$ to $T$ and then follows
the reflection of that half in the vertical through $T$ in reverse order,
ending at zero. Multiply coordinates by $\sin a$ for the actual rhombus.
No uniqueness of paths is asserted.

Here are values with error below $10^{-12}$ from checks.txt.

|degrees|$2f$|$E$|
|---:|---:|---:|
|4.823|2.243145677138547|0.188598875754775|
|4.824|2.243138196322547|0.188637258278902|
|4.9|2.242570359650134|0.191553460040374|
|5|2.241825327954551|0.195387951568391|
|5.25|2.239973303676442|0.204961183049203|
|5.5|2.238136371263471|0.214515864746631|
|5.9|2.235228716797556|0.229764830099323|

## 3. Escape and a lower bound that separates the sides

Normalize lengths by dividing by $\sin a$. Call $j$ good if the range of
projection on $u_j$ is at least one. This is a closed, $\pi$-periodic set.
A unit-side rhombus in these units is the intersection of two strips of
width one whose normals differ by $a$. Their offsets can be set independently
by translation because the normals are linearly independent. Thus the path
escapes under direct motions exactly when no two bad directions differ by $a$.
The strict inequalities for both ranges are precisely what allows a fit
in the interior. Since a reflection of the rhombus in a diagonal preserves it,
a fit by a reversed motion would give a direct fit as well.

The checks of §7 give $r>a$, $t>r+2a$, $t+2a<b$.
The base chord covers $[-r,r]$. A vector $I(z,q)$ covers $[z,q]$ since
its dot product there is $\cos(j-(z+q)/2)/\cos((q-z)/2)\ge1$.
Use chords from the origin to $J,T$ and their reflected chords.
The possible gaps on the positive side are $(r,r+a),(t,t+a)$.
There are also their negatives and the vertical gap $(b,\pi-b)$ modulo
$\pi$. All these open gaps have length $a$ and the intervening closed
intervals have length at least $a$, proving escape.

Now consider any escaping rectifiable path, with displacement $L$.
In arclength coordinates set $H(j)=\int (\gamma'\cdot u_j)_+\,ds$.
Whenever $L\cdot u_j\ge0$ positive variation dominates negative variation,
so dominates the range by considering both orders of the two extrema.
In particular $H(j)\ge1$ at good angles with this sign.

First orient $L$ horizontally to the right, choosing the axis arbitrarily
for zero displacement. If the vertical is good put $b'=\pi/2$.
Otherwise recenter the bad component containing the vertical on the
vertical, so its endpoints become $b',\pi-b'$. A bad interval has length
at most $a$, hence $b'\ge b$ and the rotation is by at most $\pi/2-b'$.
Therefore $L\cdot u_j\ge0$ on $[-b',b']$ and both outside angles
$\pm b'$ are good.

For nonnegative weights on good directions there, suppose every prefix and
suffix vector sum in increasing angular order has norm at most $C$.
Then length is at least total mass divided by $C$. Indeed for any unit
velocity the positive dot products select a prefix, suffix, everything
or nothing up to zeros, since the span is at most $\pi$. Their weighted
sum is at most $C$. Integrate and use $H\ge1$. We may do the vector
tests with outside angles formally at $\pm b$ before moving them to
$\pm b'$. All other angles used are strictly inside $(-b,b)$, so this
weakly increases pairwise distances within $[0,\pi]$ and weakly decreases
all squared norms by the cosine formula.

Use local positive coordinates for either side, reflecting the negative
side in the horizontal axis. Write $\bar V$ for that reflection. Fix a
vector $K$ in the first quadrant with $|K|<1$. The following sufficient
test will be used with the **same** $K$ on both sides. For each side
let $S$ be its total vector, $m$ its mass, and $P$ any prefix vector
starting at the low positive angles. Require for some $e\ge0$
$$
 |S-K|\le e,\qquad |\bar K+P|\le1+e,\qquad m\ge f+2.26e.       \tag{1}
$$
Indeed a prefix or suffix of the entire list either lies in one quadrant,
where its norm is at most $|S|$ by nonnegative dot products, or consists
of a whole side and a prefix of the other. Thus $C=1+e_1+e_2$ suffices.
Since $2f<2.26$ by §7, (1) proves the desired bound $2f$. The two
sides can use different constructions and errors.

## 4. The fixed vector and the local construction

At the solution in §2 let $n_x,n_y$ be the directions of $J-Q,T-J$,
respectively, with $0<x,y<\pi/2$. The coordinate checks in §7 justify
these angle choices. Define
$$
 s=\frac{\cos(t-y)-\cos(t-x)}{(1+\cos(t-r-a))\tan r},\qquad
 K=(k,l)=(\sin x-s\cos r,\cos x+s\sin r).
$$
Thus $\bar K+s u_r=-n_x$. We verify $s,k,l>0$ and
$\Delta=1-|K|^2=s(2\sin(x-r)-s)>0$.

Suppose $p,p+a,q,q+a$ are good and $p,q$ are close to $r,t$.
Put $z=p+a$, $j=q-z$, $B=I(z,q)$, $V=I(q+a,b)$, and $Q_q=(2V_x,0)$.
Start the prefix test at $\bar K$ and use the following atoms.

* At $p$ take weight $S_0=R-d$, where
  $d=\bar K\cdot u_p=\sin(x-p)-s\cos(p-r)$, $R=\sqrt{\Delta+d^2}$.
  This takes the vector to $-n_\xi$ with $\xi=p+\arcsin R$.
  Indeed its norm is one and its dot product with $u_p$ is $R$,
  while its dot product with $n_p$ is negative.
* Take $n_\eta$ along $V-B$ with $0<\eta<\pi/2$.
  At $z,q$ resolve $n_\xi-n_\eta$ with respective weights
  $$
  A_z=\frac{\cos(q-\eta)-\cos(q-\xi)}{\sin j},\qquad
  A_q=\frac{\cos(z-\xi)-\cos(z-\eta)}{\sin j}.
  $$
  These follow by taking determinants. They are positive, and
  $\xi<z<q<\eta<q+a<b$, $\eta-\xi>2j$, by §7. The intermediate
  norm is at most one since $A_z\le2\sin(z-\xi)$.
  To see this, $\eta-q\ge |q-2z+\xi|$ by the spacing inequality
  and $A_q>0$. Compare cosines and subtract $\cos(q-\xi)$.
  The vector now equals $-n_\eta$.
* At $q+a,b$ resolve $(2k,0)+n_\eta$ by determinants. The first
  weight is $m_0=(2k\sin b-\cos(b-\eta))/\sin(b-q-a)$ and the
  second is $[\cos(q+a)\cos\eta-(2k-\sin\eta)\sin(q+a)]/\sin(b-q-a)$.
  Both are positive and $m_0<2\sin(q+a-\eta)$ by §7, so the
  intermediate norm is at most one. The final vector is $(2k,0)$,
  of norm below one. Thus the side sum itself is $K$.

The mass equals
$$
 G=S_0+B\cdot(n_\xi-n_\eta)+V\cdot((2k,0)+n_\eta)
   =(B-Q_q)\cdot n_\xi+(V-B)\cdot n_\eta+S_0(1-Q_q\cdot u_p).
$$
The first equality uses the two dot products equal to one at each
intersection. The second follows from $n_\xi=-\bar K-S_0u_p$.
At $(p,q)=(r,t)$ we recover $S_0=s,\xi=x,\eta=y$ and $G=f$.

Both first derivatives vanish there. For $G_p$, derivatives of the
unit directions drop out by orthogonality to their respective links,
and the coefficient of $S_0'$ vanishes. The result is
$$
 B_p\cdot(n_x-n_y)-sQ\cdot n_r=-A_z\tan(j/2)+s\tan r=0.
$$
Indeed $B_p\cdot u_q=0$ and $B_p\cdot u_z=-B\cdot n_z=-\tan(j/2)$.
For $G_q$, vary $p$ and $q=t(p)$ together with $K$ fixed.
Along this curve the last term of the second formula for $G$ vanishes.
At the center the first two terms have the same derivative as the sum of
the link lengths, again by orthogonality. Hence $G_p+t'(r)G_q=F_r=0$,
and $t'(r)<0$ directly from §2. This proves stationarity.

Section 7 verifies a positive definite Hessian throughout each stated
local rectangle, so integration on the line from the center proves
$G\ge f$. This establishes (1) with zero error locally.

## 5. Finding the contacts for arbitrary competitors

Define predictors and two cuts
$$
 r_0=D(18.307+.205(5.9-A)),\qquad t_0=D(30.258+.648(5.9-A)),
 \qquad L_0=r_0+.555a,\quad H_0=t_0-.555a .
$$
On either side call $w$ a pair start if $w,w+a$ are good.
Every closed interval of length $a$ contains a pair start. Otherwise
each point $w$ would be in exactly one of the disjoint relatively open
sets where $w$ is bad or $w+a$ is bad. Connectedness would make an
entire closed interval of length $a$ bad, which is impossible.

Take the last pair start $p$ in $[L_0-a,L_0]$ and the first $q$ in
$[H_0,H_0+a]$, which exist by closedness. In addition to $p,p+a,q,q+a$
and the formal outside direction $b$, use the following lists.
For $A\ge4.84$ at least one row is available.

|mode|extra angles|
|---:|---|
|0|$p+2a$|
|1|$q-a$|
|2|$L_0+a,H_0$|

In fact on $(p,L_0]$, if nonempty, the same connectedness argument shows
either all the points are bad or all their translates by $a$ are bad.
In the first case $L_0+a$ is good. In the second $L_0$ and $p+2a$
are good by translating and taking limits. If the interval is empty,
$L_0+a$ is good. On $[H_0,q)$ the corresponding alternatives give
either $H_0$ good or both $H_0+a,q-a$ good. This proves the table.
For $4.824\le A\le4.84$ use instead the following refinement, with
$M=26.96D$.

|mode|extra angles|
|---:|---|
|0|$L_0,p+2a$|
|1|$H_0+a,q-a$|
|2|$L_0+a,H_0,M$|
|3|$L_0+a,H_0,M-a,M+a$|

The preceding proof and the dichotomy that $M$ is good or both translates
are good prove this table too. Repeated angles can be used with separate
weights. For $4.823\le A\le4.824$ use the same modes 0 and 1, then
test the three angles $M_i=26.78D,26.90D,27.02D$ in place of $M$.
If all are good use $L_0+a,H_0,M_1,M_2,M_3$ in mode 2. Otherwise
use $L_0+a,H_0,M_i-a,M_i+a$ in mode $2+i$ for any bad $M_i$.
All listed interior angles are positive and less than $b$ by the
displayed ranges (they are between $10D$ and $45D$).

## 6. Global certificates

Map a unit cube to each band and mode by taking $A$ affine on the first
coordinate and setting $p=L_0-a v$, $q=H_0+a w$ for the second and third
coordinates $v,w$. Use this table of local radii in degrees.

|$A$|radius $h$|
|---|---:|
|4.823 to 4.824|.04|
|4.824 to 4.84|.04|
|4.84 to 4.87|.06|
|4.87 to 4.93|.10|
|4.93 to 5.05|.15|
|5.05 to 5.30|.20|
|5.30 to 5.90|.22|

The bounds $|r-r_0|,|t-t_0|<.003D$ are checked in §7.
If $|p-r_0|,|q-t_0|<(h-.003)D$ at all corners of a box, the
corresponding weak inequalities hold throughout by separate affinity.
Apply §4 with $|p-r|,|q-t|\le hD$. In all other cases the procedure
either proves (1) by interpolation or bisects the box. The entire cube is
covered since both closed halves are checked at every bisection.

Here is the precise interpolation proof. Within a box use the angles in
the listed order $p,p+a,q,q+a$, the extras, then $b$. At each corner
take the nonnegative weights in weights/ (coordinates have denominator
$2^{16}$ and weights denominator $10^{13}$). The mass $m$ is checked
below two. Write $S$ for the sum of the weighted vectors and $P_I$ for
the sum on any subset of indices $I$. At each corner bound
$$
 E_c=\max\big( |S-K|,\ \max_I (|\bar K+P_I|-1)\big).
$$
It suffices there to use sorted prefixes, including the empty prefix.
Indeed the checker gives $k+S_x<.7$, $S_y-l<.01$, so a vector
$\bar K+P_I$ with nonnegative second coordinate has norm below one.
Otherwise projecting on its own unit direction selects a prefix for the
positive scalar products since the first coordinate is positive. Replacing
$I$ by this prefix cannot reduce the projection. This subset argument
allows angle crossings within the box. To handle numerical ties in the
corner sort, each successive angle is checked to be increasing or within
$10^{-24}$ of the preceding one. Replacing the angles by their running
maxima changes each by at most $10\cdot10^{-24}$. In the projection
argument the resulting prefix loses at most twice this bound times the
mass by the unit Lipschitz bound for $u_j$. The code deducts $10^{-20}$
from the corner margin $(m-f)/2.26-E_c$ to cover this.

Interpolate weights multilinearly. All angles are separately affine.
Rescale each box coordinate to $[0,1]$. Let $D_{ij},J_{ij}$ be maximum
absolute edge changes of angle and weight of index $i$ in coordinate
$j$, and $W_i$ the maximum weight at a corner. These bound derivatives
and weight throughout the box by separate affinity. Each weighted unit
vector has pure second derivative norm bounded by
$2D_{ij}J_{ij}+W_i D_{ij}^2$. Thus for every subset the discrepancy
between its sum and the interpolation of its corner sums is at most
$$
 B_0=\frac18\sum_{i,j}(2D_{ij}J_{ij}+W_iD_{ij}^2).
$$
For each coordinate this is the linear interpolation remainder applied
to every unit projection. Telescope the three interpolation operators,
each of sup norm at most one, to add the errors.

Similarly, §7 verifies
$|k''|+|l''|+|f''|/2.26<.75$ with derivatives in $a$ in radians along
the root. Hence add $.75(\delta a)^2/8$ for the combined errors from
$K$ and $f/2.26$, where $\delta a$ is the full radian span of the box.
The verifier requires the smallest corner margin to exceed this total
error including $B_0$ (and another $10^{-20}$). By convexity of the
norm and exact multilinear interpolation of the mass this proves (1)
with $e=(m-f)/2.26$ throughout. This finishes the global argument.

## 7. Verification details and reproduction

Run with Python and python-flint (tested with 0.9.0), assertions enabled,
from this directory.

    sh check.sh

The three programs have outputs in checks.txt, finite.txt and extras.txt.
Only the last program concerns the supplementary comparisons of §8.
The last program, obstruction.py, also runs extras.py by import.
The proof uses Arb ball arithmetic at 105 bits. The exploratory SciPy
searches are unnecessary for verification. The optional argument
`--generate` to certify.py overwrites the weights using numerical
optimization. The saved integers are checked directly without any
assumption about optimality or convergence of that optimization.
The global run used 25 files, 218,521 corner records, 118,256 interpolation
boxes and 1,240 boxes passed to the local argument. In finite.txt the
columns give band and mode, local count, interpolation count and corner
count. Floating choices of a subdivision axis are immaterial to coverage.

Here are details of the interval calculations so that the analytic
conditions being tested can be checked against the code.

* In analytic.py, `jet(u,v,w)` is $u+v\epsilon+w\epsilon^2$ through
  degree three. All square roots and inverse trigonometric functions
  use their principal real branches. For the root take $m$ to be the
  predictor of §2 at the parameter midpoint and $d$ the radian radius
  of the parameter interval (or its upper bound). Enlarge the interval
  of radius $.012D$ about $m$ by $d$ to contain every predictor box.
  With $g=F_r$, check $g_r>0$ on this enlarged interval $P$ and
  enclose $m-g(a,m)/g_r(a,P)$ strictly in the interval of radius
  $.012D-d$ about $m$. Here $g(a,m)$ is bounded by its midpoint value
  plus the mixed derivative times the parameter displacement. The
  mixed derivative comes by subtracting the two pure quadratic
  coefficients from the simultaneous quadratic coefficient. The
  quotient test implies opposite signs at the inner endpoints by the
  mean value theorem, and monotonicity proves uniqueness. The inner
  box lies in every predictor box since the predictor slope has
  magnitude below one. Further iterations keep the root by the same
  theorem. Local uniqueness and the implicit function theorem give a
  smooth branch at all parameter values, also across subdivisions.
* checks.py uses 107,700 closed cells of width $.00001^\circ$ for
  the predictor, mass and derivative checks. For clarity let
  $v=r'=-F_{ar}/F_{rr}$ and $C(u)$ be the cubic coefficient of
  $F(a+\epsilon,r+u\epsilon)$. Then
  $$
  r''/2=-\big((C(v+1)-C(v-1))/2-F_{rrr}/6\big)/F_{rr}.
  $$
  Indeed the expression in parentheses is $C'(v)$, the quadratic
  coefficient of $F_r$ along the linear increment. Substitute the
  resulting quadratic jet for $r$ to get $K''$. For $f''$ the linear
  jet suffices since $F_r=0$.
* For the local inequalities use closed cells of width $.002^\circ$
  in $A$ (one $.001^\circ$ cell on the lowest band) and 16 equal subdivisions of each of the two offsets in
  $[-h,h]$ in degrees, independently. The code checks
  $X<J_x<2X$, $0<J_y<Y$, the escape spacings, the signs in §4,
  $2k<1$, and all the atom and spacing tests there. In local.py the
  variables X,Y inside `proof` denote $\xi,\eta$ and J,H denote
  the coordinates of $B$. For checking the Hessian the equivalent
  expression used is
  $$
  G=S_0(1-\cos a+\tan(j/2)\sin a)-B\cdot\bar K+|V-B|+2kV_x .
  $$
  This follows from $B\cdot u_p=\cos a-\tan(j/2)\sin a$.
  For increment $(i,j_1)$ in $(p,q)$, $d'=
  i(-\cos(x-p)+s\sin(p-r))$, $d''=-i^2d$.
  The derivatives of $S_0$ in $d$ are $-S_0/R,\Delta/R^3$, giving
  the quadratic jet W in the code. Write $A_1,B_1$ for the two
  pure quadratic coefficients and $C_1$ for the coefficient along
  $(1,1)$ minus both pure ones. The tests are $A_1>0$ and
  $4A_1B_1>C_1^2$, exactly positive definiteness.
* All trigonometric arguments for the geometric angle comparisons lie
  in the first quadrant or are differences of such angles, except
  for the intentional reflections. In particular $\xi>p$ by the
  positive square root, and $\eta$ uses the positive ratio
  $(B_x-V_x)/(V_y-B_y)$ with both differences checked positive.
  The displayed formulas and coordinate signs also give $x,y$ in
  the first quadrant.

## 8. Below the theorem

For $4.7^\circ$ the same stationary-root test in §2 gives
$r/D=18.55194723116\ldots$ and normalized polygon length
$2.24406765537689\ldots$. A shorter path takes $r=18.058D$ instead.
Put $z=r+a$, $v=z+3.902D$, $w=t-4.102D$. Use the half
$$
 Q,\ I(z,v),\ u_v,\ u_w,\ I(w,t),\ T
$$
with a counterclockwise unit circle arc between $u_v,u_w$, otherwise
straight segments. Complete as in §2. The code checks $z<v<w<t$ and
the gap spacings. The two intersections and arc cover $[z,t]$,
so §3 proves escape. Its normalized length is
$2.24403976542632\ldots$, saving more than $.000027$.

At $3.5^\circ$ take $r=17.708D$ and compare
$Q,I(r+a,h),I(h+a,t),T$ completed by symmetry for
$h=(r+t)/2$ and for $h=(r+t)/2-.056D$. In both cases
$r+a<h-a$ and $h+a<t-a$, and the other separations hold.
The same dot products give three full gaps per side.
The normalized lengths are $2.25262211069385\ldots$ and
$2.25262203812317\ldots$, respectively. The saving exceeds
$.00000007$ with the same base. This illustrates the need to consider
unequal spacings. These comparisons are certified in extras.py.
They do not show which path is optimal at either angle.

The exploratory scripts discover.py, exp.py, arc.py, many.py, triple.py
and refined.py have matching text outputs. Run each with Python, NumPy
and SciPy. Auxiliary files model.py, cases.py, test.py, scan.py,
scan3.py and refine.py concern floating point searches only. In particular
a positive sample of the projection bound omits most possible contacts.
A negative sample can indicate that the limited list of angles or the
fixed vector is inadequate, without implying a shorter escaping path.

## 9. An obstruction to the fixed vector method

Here is a rigorous reason why a further refinement of the angular
sampling alone cannot take this version of the argument even to
$4.822^\circ$. At that angle use the continued stationary root, $K$ and
$f$ from §§2 and 4. Put $p=r-.079a$, $q=t+.052a$. Consider a good
set on the positive side consisting of exactly
$$
 [0,p]\ \cup\ [p+a,q]\ \cup\ [q+a,b].
$$
Its reflected, periodic completion passes the abstract no-two-bad test
by the checked spacings. I do not assume it is the exact good set of an
optimal path.

For this set no finite nonnegative weights can pass (1). To prove this,
put $z=p+a$, take $\xi$ from §4, $v=2z-\xi$, and choose $w$ as in
obstruction.py. The search for $w$ is only to pick a test value. It
starts with $[0,a]$, bisects 65 times, retaining the upper half if
$T_*\cdot u_{q+h}-2\cos h+1<0$ at the midpoint $h$, otherwise the
lower half, with $T_*=I(q+a,b)$. Take $w=q-h$ using the last midpoint.
Only the final verified inequalities matter. Let $U=I(z,v)$,
$V=I(w,q)$ and
$$
 B=u_p+\frac{U\cdot u_\xi-\cos(\xi-p)}{\sin(\xi-p)}n_p .
$$
Use the chain $B,U,u_v,u_w,V,T_*$ with a circular arc between $u_v,u_w$.
The checks give $B_x>1$ and $z<v<w<q$. The first point covers $[0,p]$
since the two endpoint dot products are at least one (sine interpolation
has nonnegative coefficients summing to at least one). The remaining
points and the arc cover the remaining good intervals in increasing
order. Write $d_*$ for the chain length.

Assign each atom a covering point in order. The total mass is at most
the sum of the weighted vectors dotted with their assigned points.
Summation by parts bounds this by
$$
 S\cdot T_* + \bar K\cdot(T_*-B)+(1+e)d_*
 \ \le\ 2k(T_*)_x-\bar K\cdot B+d_*+e(|T_*|+d_*).
$$
Indeed include zero weights at the chain endpoints if necessary.
Each successive point difference taken backwards is dotted with a
prefix vector $P$, and substituting $P=(P+\bar K)-\bar K$ gives
the first bound by (1) and the triangle inequality. The second uses
$|S-K|\le e$. The interval checks give
$$
 2k(T_*)_x-\bar K\cdot B+d_*-f<-8\cdot10^{-8},\qquad
 |T_*|+d_*<2.26 .
$$
This contradicts the mass requirement of (1). The obstruction is for
this particular choice of $K$ and this independent-side test. It does
not disprove optimality of the polygon at $4.822^\circ$.

The main obstruction to continuing the proof is a second low region of
the one-side mass with $p<r$ and $q>t$. At such contacts the middle
two-atom spacing condition can fail. The extra good direction in the
refined table helps, but the present argument controls no interval below
$4.823^\circ$. That cutoff is not a claimed transition. I would next
allow a common change to the starting vector depending on the pair of
sides, and resolve a continuous interval of intermediate contacts by
unit angular density when the arc is active. For three or more full
gaps, a natural extension is to select more pair starts and resolve
each successive difference of unit normals with two atoms. Controlling
all the intermediate norms and proving a global minimum uniformly in
the number of gaps remain open here.

VERDICT: PARTIAL
