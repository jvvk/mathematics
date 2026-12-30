# Half the area of the disc

Write \(q_n=1-p_n\), \(m=n-1\), and \(w=\pi^2\). I obtain
\[
\boxed{q_n=\frac{n}{2^m}\left[
1+\frac{w}{2m}+\frac{w(w-12)}{8m^2}
+\frac{w(w^2+30w+168)}{48m^3}+O(m^{-4})\right].}
\]
The argument gives every fixed order. The leading term is exactly the probability of a gap at least a semicircle. Below I give a finite integral, certified values covering all integers and a way to refine them.

## 1. Exploration and conjecture

I integrated out the largest gap and sampled only the relative sizes of the other gaps, by normalizing independent mean-one exponentials. Section 3 proves the identity used in this experiment. The Jacobian for the exponentials is the sum to the power \(m-1\), so the normalized vector has constant simplex density. Here is a selection from `explore.txt`, using 100,000 samples per row through 20 and 30,000 above 20. The last column estimates one standard error for the preceding column. These are exploratory, with no role in the proof.

| n | estimated \(q_n2^m/n\) | \(m(q_n2^m/n-1)\) | SE |
|---:|---:|---:|---:|
| 4 | 1.7473887 | 2.24217 | 0.00306 |
| 5 | 1.9496651 | 3.79866 | 0.00588 |
| 6 | 1.9832797 | 4.91640 | 0.01005 |
| 10 | 1.6626996 | 5.96430 | 0.02395 |
| 20 | 1.2700833 | 5.13158 | 0.02111 |
| 50 | 1.1003643 | 4.91785 | 0.01264 |
| 100 | 1.0495844 | 4.90886 | 0.00872 |
| 500 | 1.0098684 | 4.92431 | 0.00397 |

I conjectured that the ratio tends to 1 with first correction \(\pi^2/(2m)\). The size of that correction comes from the cubic term in the sine expansion and the third moment of a spacing.

## 2. An elementary finite integral

Start at one **labelled** point and rotate it to angle zero. The other angles are independent uniforms. Sorting gives constant density \((n-1)!/(2\pi)^{n-1}\), and differencing gives the same density on the first \(n-1\) gaps, the last being determined. This convention avoids length bias in the gap crossing a fixed origin. The shoelace formula gives twice the area as the sum of the sines, including the signed contribution of a large gap.

For \(n=1,2\) the area vanishes. If any gap is at least \(\pi\), its sine is nonpositive and the others sum in angle to at most \(\pi\), so success is impossible. Otherwise concavity gives the triangle bound \(3\sqrt3/2<\pi\) on twice its area. Thus \(p_1=p_2=p_3=0\).

For all \(n\ge4\), put \(t=2\pi-\sum_{i=1}^{n-2}x_i\), \(B=\sum_{i=1}^{n-2}\sin x_i\), and \([z]_{-1}^1=\max(-1,\min(1,z))\). Then
\[
\boxed{p_n=\frac{(n-1)!}{(2\pi)^{n-1}}\!
 \int_{x_i\ge0,\ t>0}
 \min\left\{t,\ 2\arccos\!\left[\frac{\pi-B}{2\sin(t/2)}\right]_{-1}^1\right\}\,d^{n-2}x.}
\]
Set the integrand to zero at \(t=2\pi\), a null set. Indeed, for the last two gaps \(u,t-u\) their contribution is \(2\sin(t/2)\cos(u-t/2)\). On \([0,t]\) the length satisfying the strict inequality is exactly the integrand, since \(|u-t/2|\le\pi\).

## 3. A largest-gap identity and a uniform bound

Designate one gap as largest, of size \(T=\pi(2-r)\). Write the others as \(\pi r X_i\), with \(\sum_{i=1}^m X_i=1\), and set \(Z=\max_i X_i\). Before restricting to this largest-gap event, \(X\) is uniform on its simplex, independent of \(r\), with density of \(r\) equal to \(mr^{m-1}/2^m\) for \(0<r<2\). This follows by scaling the other \(m-1\) free coordinates by \(\pi r\).

The designated gap is largest precisely when \(r\le b=2/(1+Z)\). Failure holds up to \(r=1\). On \([1,b]\) the doubled area
\[
 A(r)=\sum_i\sin(\pi r X_i)-\sin(\pi r)
\]
is increasing. Indeed \(A'(r)/\pi=\sum X_i\cos(\pi r X_i)-\cos T\ge0\) because \(\pi r X_i\le T\le\pi\), strictly in the interior. Let \(R=b\) if \(A(b)\le\pi\), otherwise take the unique root \(A(R)=\pi\) in this interval. Ties have measure zero. Integrating and summing over the \(n\) choices gives
\[
 \boxed{q_n=\frac n{2^m}\,\mathbb E R^m.}
\]

Here is the key estimate. Whenever \(r=1+s\in[1,R]\), one has
\[
 0\le s<2/5,\qquad s\le r^3 Z^2,\qquad r(1-Z)\le1-Z/4. \tag{1}
\]
First, \(\sin x/x\) decreases on \((0,\pi]\), since \(\sin x-x\cos x\) has derivative \(x\sin x\) and vanishes at zero. Failure forces \(\sin T/T\le1/2\) by summing over all gaps. But \(\sin(3\pi/5)=\cos(\pi/10)\ge1-\pi^2/200>3\pi/10\). Hence \(T>3\pi/5\).

Write \(D(x)=x-\sin x\), so \(0\le D(x)\le x^3/6\) by integration of \(1-\cos x\le x^2/2\). Failure gives
\[
 2\pi s-\pi^3 s^3/6\le\pi s+\sin(\pi s)
 \le\sum_i D(\pi r X_i)\le(\pi r)^3 Z^2/6.
\]
Thus \((12/\pi^2-s^2)s\le r^3 Z^2\), and the factor exceeds 1 since \(\pi^2<10\). Finally \(s/(rZ)\le\sqrt{sr}<3/4\). This proves (1).

A useful explicit certificate for **every** \(n\ge26\) is
\[
 \boxed{1-12n/2^{n-1}\le p_n\le 1-n/2^{n-1}.} \tag{2}
\]
To prove it, \(\Pr(Z\ge z)\le m(1-z)^{m-1}\) for \(0\le z\le1\) by translation and scaling of each coordinate event. Integrate \(R^m-1\) using (1) with \(Z\ge\sqrt{s/r^3}\). This yields
\[
 \mathbb E R^m-1\le m^2\int_0^{2/5}H(s)^{m-1}\,ds,\qquad
 H(s)=1+s-\sqrt{s/(1+s)}.
\]
For \(s\le1/16\), \(1/\sqrt{1+s}-\sqrt{s}\ge4/\sqrt{17}-1/4>7/10\), whence \(H\le1-0.7\sqrt{s}\). On the remaining interval \(H\) is convex, since \(s/(1+s)\) is concave and square root is increasing and concave. Both endpoints give \(H<0.866\) by squaring. In the first integral use \(y=0.7\sqrt{s}\) and extend to \(y=1\). The result is
\[
 \mathbb E R^m\le1+\frac{200m}{49(m+1)}+\frac{27}{80}m^2(0.866)^{m-1}<12\qquad(m\ge25).
\]
Indeed replacing \(m/(m+1)\) by 1 still gives less than 12 at 25, and the last term decreases by the ratio test. The lower bound on the expectation is 1. In particular \(p_n>0.99999\) throughout this range.

## 4. Asymptotics, with control of the rare configurations

Put \(G=\{Z\le m^{-2/3}\}\). For nonnegative functions of the maximum, the distribution is bounded as a measure by the sum of the marginal distributions, because the maximum is one of the coordinates. Since (1) bounds \(R^m\) by a function of \(Z\),
\[
 \mathbb E[R^m\mathbf1_{G^c}]
 \le(7/5)^2 m(m-1)\int_{m^{-2/3}}^1(1-z/4)^{m-2}\,dz
 =O(m^2e^{-c m^{1/3}})
\]
for some \(c>0\). Here two powers of \(R\) are bounded directly and the others paired with the marginal density factor \((1-z)^{m-2}\). This estimate is smaller than any fixed inverse power.

On \(G\), for large \(m\), \(b>7/5\), so \(R=1+s\) solves the equality. Put \(S_k=\sum X_i^k\). The equation is
\[
 s=\sum_{j\ge1}\frac{(-1)^{j+1}w^j}{2(2j+1)!}
 \left(s^{2j+1}+(1+s)^{2j+1}S_{2j+1}\right). \tag{3}
\]
It follows by expanding \(\pi s+\sin(\pi s)=\sum D(\pi(1+s)X_i)\). Give \(S_{2j+1}\) weight \(j\). The right side has no constant or pure linear term in \(s\), so weights determine the series recursively, starting with
\[
 s_1=\frac{w S_3}{12},\qquad s_2=\frac{w^2 S_3^2}{48}-\frac{w^2 S_5}{240}.
\]

For clarity, the formal computation has the following uniform error justification. Let \(v=Z^2\), so \(S_{2j+1}\le v^j\) and \(s\le(7/5)^3v\). For any fixed \(L\), substituting the weight-\(L\) truncation into (3) leaves residual \(O_L(v^{L+1})\). Terms with \(j\le L\) cancel through weight \(L\), and those with \(j>L\) have this bound in sum by the factorial denominators and \(s=O_L(v)\) for the truncation. The derivative of the right side is \(O_L(v)\) between the exact and truncated solutions by the same bounds. The mean value theorem gives error \(O_L(v^{L+1})\) for \(s\).

Expand \((1+s)^m\) through binomial degree \(L\), substitute this polynomial for \(s\) and keep weights through \(L\). The total uniform error is \(O_L((mv)^{L+1})\). Indeed the binomial tail is bounded by \((m s)^{L+1}e^{ms}\), and for each retained degree \(h\le L\) the discarded part costs \(O_L(m^h v^{L+1})\). On \(G\), \(mv\le m^{-1/3}\). Thus for an expansion through \(m^{-K}\) we may take \(L=3K+3\). The retained polynomial can be averaged over the whole simplex since its magnitude is \(O_L(m^L)\) and the omitted probability is superpolynomially small.

For a product of power sums the exact expectation is
\[
 \mathbb E\prod_{i=1}^h S_{k_i}=
 \frac{\displaystyle\sum_{\mathcal P}m^{\underline{|\mathcal P|}}
 \prod_{B\in\mathcal P}\left(\sum_{i\in B}k_i\right)!}
 {m^{\overline{\sum_i k_i}}}. \tag{4}
\]
The sum runs over set partitions of the factor positions. Falling and rising products are denoted by underlines and overlines. Indeed equal coordinate indices form the blocks, which can be assigned distinct coordinates in the indicated number of ways. The integral of a coordinate monomial with integer powers \(a_i\) is \(\prod a_i!/m^{\overline{\sum a_i}}\) under the uniform probability law, by successive beta integrations. Formula (4) is \(O(m^{-2d})\) at total weight \(d\) for odd powers \(k_i=2j_i+1\). Binomial degree \(h'\) is at most \(d\), so only \(2d-h'\le K\) needs to be computed.

For example \(\mathbb E S_3=6/((m+1)(m+2))\), \(\mathbb E S_5=120m/m^{\overline5}\), \(\mathbb E S_3^2=(720m+36m(m-1))/m^{\overline6}\), and \(\mathbb E S_3^3=216m^{-6}+O(m^{-7})\). Through order three the terms are
\[
 1+m\mathbb E(s_1+s_2)+\binom m2\mathbb E s_1^2+\binom m3\mathbb E s_1^3+O(m^{-4}).
\]
Substitution gives the boxed result. The exact symbolic calculation in `asymptotic.py` implements (3) and (4). Its output through order five is in `coefficients.txt`, where S1, S2, … denote \(S_3,S_5,\ldots\).

## 5. A separate high-precision certificate for the quadrilateral

Use gaps \(a+b,a-b,\pi-a+c,\pi-a-c\), and set \(x=a-\pi/2\), \(b=u+v\), \(c=u-v\). The absolute Jacobian to the first three gaps is \(2\cdot2=4\). Twice the area becomes \(4\cos x\cos u\cos v\). The gap constraints imply \(|x|,|u|,|v|\le\pi/2\), because \(|b|\le a\), \(|c|\le\pi-a\). Conversely within that cube, a product exceeding \(\pi/4\) forces
\[
 |x|+|u|+|v|<\pi/2.
\]
Otherwise concavity of log cosine on \([0,\pi/2)\) bounds the product by \(\cos^3(\pi/6)=3\sqrt3/8<\pi/4\). This strict sum bound implies both gap constraints. Thus we can take eight copies of the positive octant and substitute \(t=-\log\cos x\) and likewise for the other coordinates. With \(L=\log(4/\pi)<1/4\),
\[
 p_4=\frac{24}{\pi^3}\int_{t_i\ge0,\ \sum_{i=1}^3 t_i<L}
 \prod_{i=1}^3 \frac{h(t_i)}{\sqrt{2t_i}}\,d^3t,
 \qquad h(t)=\left(\frac{e^{2t}-1}{2t}\right)^{-1/2}.
\]
For complex \(|t|\le1/2\), the series for \(g=h^{-2}\) gives \(|g-1|\le e-2<3/4\). Thus the branch with \(h(0)=1\) is analytic and bounded by 2. Cauchy's coefficient bound gives \(|h_j|\le2\cdot2^j\), so the truncation through degree \(N\) has uniform error at most \(\epsilon=2(2L)^{N+1}/(1-2L)\) on \([0,L]\). (The Lean file `Cauchy.lean` proves the earlier, coarser bound \(2^{1-N}\), which suffices for its 14-place interval.) Since \(0<h\le1\) there, product error is at most \((1+\epsilon)^3-1\).

Write \(h_j\) for the Taylor coefficients and \(P(z)=\sum_{j=0}^N h_j(1/2)^{\overline j}z^j\). Successive beta integrals give the value for the truncated product as
\[
 C\sum_{j=0}^{3N}\frac{[z^j]P(z)^3}{(5/2)^{\overline j}}L^j,\qquad
 C=\frac{24}{\pi^3}\frac{4\pi}{3}(L/2)^{3/2}.
\]
Indeed each monomial adds a gamma ratio for each coordinate, and the residual simplex slack has exponent zero. The absolute truncation error is bounded by \(C((1+\epsilon)^3-1)\). With \(N=160\), `quadrilateral.py` computes the polynomial over the rationals using \(2gh'+g'h=0\), verifies \(gh^2=1\) through this degree and evaluates with 300-bit Arb balls. Its output includes truncation and arithmetic errors.

\[
 \boxed{p_4=0.126493723960229563174324314039927184784534718569
 \ \pm\ 2.5\cdot10^{-49}.}
\]

## 6. Numerical certificates for the general problem

The following are outward-rounded intervals from `checks.txt`. The endpoints with more digits and the work counts are in `table.txt`. The two bounds at each n need not have the same rounded digits.

| n | lower | upper |
|---:|---:|---:|
| 5 | 0.390158 | 0.390162 |
| 6 | 0.627612 | 0.627707 |
| 7 | 0.788385 | 0.788634 |
| 8 | 0.884273 | 0.884682 |
| 9 | 0.937941 | 0.938449 |
| 10 | 0.967024 | 0.967533 |
| 11 | 0.982524 | 0.982979 |
| 12 | 0.990686 | 0.991107 |
| 13 | 0.995057 | 0.995358 |
| 14 | 0.997365 | 0.997580 |
| 15 | 0.998585 | 0.998740 |
| 16 | 0.999240 | 0.999345 |
| 17 | 0.999590 | 0.999659 |
| 18 | 0.999779 | 0.999823 |
| 19 | 0.999880 | 0.999909 |
| 20 | 0.999934 | 0.999953 |
| 21 | 0.999964 | 0.999976 |
| 22 | 0.999980 | 0.999988 |
| 23 | 0.999989 | 0.999994 |
| 24 | 0.999993 | 0.999997 |
| 25 | 0.999996 | 0.999999 |

Together with (2), the quadrilateral and the three zero cases, these give numerical bounds for every positive integer.

### Simplex geometry and volume

Use units of \(\pi\) and restrict by symmetry to \(x_1\ge\cdots\ge x_n\ge0\), \(\sum x_i=2\). This is one simplex with vertex \(v_j\) having its first \(j\) entries \(2/j\), the rest zero. Indeed the barycentric coordinates are \(j(x_j-x_{j+1})/2\) with \(x_{n+1}=0\). The desired probability is the volume fraction in this simplex. Define
\[
 f(t)=\begin{cases}\sin(\pi t)&0\le t\le1,\\ \pi(1-t)&t\ge1,\end{cases}
 \qquad F(x)=\sum f(x_i)-\pi .
\]
The extension is concave and continuously differentiable, with derivative Lipschitz constant \(\pi^2\). It preserves the event \(F>0\), since a gap at least a semicircle precludes success for either definition.

On any subsimplex with vertices \(y_i\), the affine interpolant of \(F(y_i)\) is a lower bound by concavity, and a tangent plane at any point is an upper bound. Outward enclosures of these affine functions at the vertices suffice. To find the positive fraction of an affine function with sorted vertex values \(a_1\le\cdots\le a_n\), let \(V(i,j)\) be that fraction on vertices \(i,\ldots,j\). It is zero if \(a_j\le0\), one if \(a_i>0\), and otherwise
\[
 V(i,j)=\frac{a_j V(i+1,j)-a_i V(i,j-1)}{a_j-a_i}.
\]
To see this, split edge \(ij\) at its zero. The simplex keeping \(j\) has volume share \(a_j/(a_j-a_i)\). Its new vertex has value zero, so the sign depends only on the relative weights on the other vertices, uniform on their face by scaling each parallel slice. The other simplex gives the second term. This covers repeated and zero values. Both codes evaluate the recurrence in place, decreasing the left index and increasing the right index over the intervals straddling zero.

Bisect a chosen edge at the midpoint, replacing first one endpoint then the other. Average the two bounds with equal weights. Regions proved wholly successful or wholly unsuccessful require no further work.

### Arbitrary accuracy

`arbitrary.py` uses exact rational coordinates and longest-edge bisection. At depth budget \(d\) put \(M=2^{d+20}\). Arb encloses each scaled ordinate, and the code explicitly checks containment in \((j-1,j+2)\) for an integer \(j\), retrying with higher precision if needed. The affine fractions are evaluated exactly for the resulting integer bounds. Rounding them and each average outward costs at most \((d+1)/M\) per endpoint.

Along a branch, the diameter shrinks by a factor at most \(\sqrt3/2\) every \(\binom n2\) splits. Indeed if the current diameter is \(D\), the squared distance from the midpoint of a longest edge to any old vertex is at most \(D^2-D^2/4\) by the median identity. Thus no new edge longer than \(\sqrt3/2\) times the initial diameter of the block is created, and each split eliminates a longest one. The tangent and chord gap tends uniformly to zero, by Taylor's inequality with gradient Lipschitz constant \(\pi^2\), giving at most \(\pi^2 D^2/2\) for a centroid tangent at the vertices, plus \(6/M\) for the enclosures.

The set \(F=0\) has measure zero. For example, from the regular vertex \(v_n\), where \(F=n\sin(2\pi/n)-\pi>0\) for \(n\ge4\) by decreasing sinc, each ray has at most one zero by concavity. Polar integration within the affine span proves the claim. Hence the volume of the band where the bounds could disagree tends to zero. This proves convergence of `target(n,eps)` for any positive rational tolerance (use a FLINT fmpq for eps). Computational cost can be exponential.

### Error accounting for the fast table

`certify.cpp` chooses edges by a curvature-weighted squared distance. Any edge gives valid bounds, so that choice needs no accuracy assumption. It uses binary64 round to nearest with contraction and fast math disabled. The reported table uses \(n\le25\), depth at most 34. The following bounds allow \(n\le32\) and depth up to 80 for the arithmetic. The counters in these runs are far below signed 64-bit limits. All estimates below are absolute unless stated otherwise.

* Take unit roundoff \(u=2^{-53}\). Each stored midpoint coordinate accumulates at most \(3u\) additional error by averaging numbers in \([0,2]\), and the initial division costs at most \(3u\). For a centroid the additional error is at most \(70\cdot3u\) since the sum is at most \(2n\) and is divided by \(n\). Thus coordinate errors are below \(6\cdot10^{-14}\).
* At a stored argument in \([0,1]\), reflection gives a reduced angle \(z\le\pi/2\). Subtraction from 1 for the upper half is exact in binary. The stored pi error is below \(3\cdot10^{-16}\). The computed angle has error below \(2\cdot10^{-15}\), and its square below \(10^{-14}\), by the product rule. The nested polynomials are the Taylor polynomials of degrees 20 and 21 for cosine and sine. The omitted first terms are less than \(10^{-16}\) using \(z<1.571\), with alternating tails. For a nested step \(1-z^2 c/D\), \(D\ge j(j-1)\), the exact inner value has magnitude at most 2 by backward induction (for \(j\ge4\), the multiplier is at most \(2.5/12\)). The error starting from zero is bounded at each step by
\[
 e_{\rm new}\le (2.5e_{\rm old}+2\cdot10^{-14})/(j(j-1))+10u
 \qquad(j=20,18,\ldots,2).
\]
  Indeed the product magnitude is below 5.1, the quotient below 2.6, and the rounded operations together contribute at most \(10u\) after division and subtraction. This gives \(e<3\cdot10^{-14}\). Including the final factors \(z\) or \(\pi\), the approximation error at the stored coordinate is below \(2\cdot10^{-13}\). The linear branch satisfies the same bound directly. Since \(|f'|\le\pi\) and \(f'\) is 10-Lipschitz even across the join, the total errors in each summand and derivative are below \(10^{-12}\).
* The sum for \(F\) has error below \(32(10^{-12}+110u)\) including the initial constant (each summand has magnitude at most \(\pi\)). For each term of a tangent add at most \(3\cdot10^{-12}+4\cdot12\cdot10^{-14}+400u\) for derivative error, coordinate differences and rounding. Here each difference is at most 2 in magnitude up to coordinate errors, and all partial sums have magnitude below 320. Including the rounding of the final padding operation this is below \(10^{-9}\), the chosen vertex padding. The early exits use the same margin.
* The volume recurrence is a convex combination computed with nonnegative terms and no cancellation. For exact inputs to one step in \([0,2]\) the local absolute error is below \(10^{-14}\), since each term traverses at most four relative roundings including the denominator and final division, each with error at most \(u\). For the subnormal exception, a nonzero padded ordinate has magnitude at least \(2^{-83}\), since near \(10^{-9}\) the binary64 spacing is \(2^{-82}\), and subtraction of close doubles is exact. Thus even an added absolute error of \(10^{-300}\) per operation in underflow is negligible after division. Convexity propagates the maximum earlier absolute error, so the total is at most \(32\cdot10^{-14}\), also justifying the bound 2 by induction. At most 80 further levels of averaging cost at most \(80\cdot4u\). The final \(10^{-10}\) padding exceeds all these errors including the sub-picounit rounding in scaling and printing outward at 12 decimal places.

The constant inequalities are checked in `check.py`. The file also compares both codes with the independent quadrilateral interval and checks all table rows against lower-depth enclosures. Overlap is a consistency test. The actual certificates follow from the bounding argument.

## 7. Reproduction and limitations

Run `sh reproduce.sh` in this directory with clang++, Python 3, NumPy, SymPy and python-flint. The scripts use no web data. The files `explore.txt`, `coefficients.txt`, `table.txt` and `checks.txt` record the outputs. The columns of `table.txt` give n, depth, lower endpoint, upper endpoint, visited nodes and unresolved leaves at the depth limit. For example, `./certify 6 30` produced the interval \([0.627612008436,0.627706319556]\). The slower reference implementation is available as `python3 -B arbitrary.py 6 14` with n and depth as arguments.

There is no unproved step needed for the finite integral or asymptotic expansion. The numerical bottleneck is the cost of resolving a curved boundary in increasing dimension. The table gives enclosures of varying width. For more precision at moderate n, I would next investigate integrating several gaps analytically before subdivision.

VERDICT: PROVED
