# The pentagram probability is strictly less than one half

This is a computer-assisted proof. It uses the petal area formula (Lemma 2 of the note; Lean `Pentagram.petal_area`), an analytic bound on quadrature error proved below, and the finite interval calculation in certify.cpp. Only the finite calculation needs to be run. The smaller run with argument 22 already decides the question.

## 1. A slice with one crossing

Divide the half-gaps by $\pi$, and call them $(a,b,c,d,e)$ in order, with sum 1. Write $s(z)=\sin(\pi z)$. Rotate a randomly marked vertex $P_0$ to angle zero. Sorting the other four independent uniform positions measured in turns gives density $4!=24$, and the change to gaps has unit absolute determinant.

For completeness, on the unit circle the area of $P_0P_2P_3$ is $2s(a+b)s(d+e)s(c)$ by the chord lengths and inscribed angle theorem. The intersection with $P_1P_4$ occurs on $P_0P_2$ at the fraction
$$
 \frac{[P_0P_1P_4]}{[P_0P_1P_4]+[P_2P_1P_4]}
 =\frac{s(a)s(e)}{s(a)s(e)+s(b)s(c+d)}
 =\frac{s(a)s(e)}{s(a+b)s(b+e)}
$$
from $P_0$. Here brackets are unsigned areas, proportional to distance from the common base, and the last equality is the sine addition formula with $s(c+d)=s(a+b+e)$. Reversing the order gives the fraction $s(a)s(e)/(s(d+e)s(a+d))$ on $P_0P_3$. Multiplying the large area by both fractions gives $A_0=2s(a)^2s(e)^2s(c)/(s(b+e)s(a+d))$. Rotate the gaps for $A_1,A_2$.

Write $u=a+c$, $r=u+d$, $t=b+e=1-r$. Set
$$
 C=\frac{s(u)}{s(d)},\qquad D=\frac{s(a)s(u)}{s(t)s(a+d)},\qquad q=\frac{s(e)}{s(b)}.
$$
Then
$$
 R=\frac{s(a)^2 s(e)^3 s(u)^2 s(b+d)}
 {s(b)^4 s(d)s(t)s(a+d)^2}=D^2q^3(q+C).
$$
Indeed $s(b+d)/s(b)=[s(t+d)+q s(d)]/s(t)$ by the addition formula, and $s(t+d)=s(u)$.

With $a,c,d$ fixed, $q$ increases from zero to infinity as $e$ runs from 0 to $t$, since $dq/de=\pi s(t)/s(b)^2$. Thus the allowed length in $e$ is
$$
 E=\pi^{-1}\arg(1+q_* \exp(i\pi t)),\qquad
 D^2q_*^3(q_*+C)=1,\quad q_*>0 .
$$
The root exists and is unique by strict increase. Multiplying the number inside the argument by $\exp(-i\pi e)$ gives zero imaginary part and positive real part $s(t)/s(b)$ at the crossing. This checks the branch and gives $0<E<t$.

Use $v=u/r$, $y=a/u$. Then
$$
 a=rvy,\quad c=rv(1-y),\quad d=r(1-v),\quad
 \boxed{p=24\int_0^1 r^2\,dr\int_0^1 v\,dv\int_0^1 E\,dy.}
$$
The normalized simplex has density 24 in $(a,c,d,e)$, and the absolute Jacobian for $(a,c,d)$ is $ru=r^2v$. Faces of the simplex and equality at the crossing have measure zero.

## 2. Exploratory computation

The script trial.py uses ordinary Gauss-Legendre products in $(u,a/u,d/(1-u))$, where the Jacobian for $(a,c,d)$ is $u(1-u)$. It applies $z\mapsto z^k/(z^k+(1-z)^k)$ on each axis. Selected outputs, rounded, are

| order | k = 1 | k = 2 | k = 3 |
|---:|---:|---:|---:|
|4|0.504328075|0.504881841|0.263050505|
|16|0.499953001|0.499949553|0.499868815|
|32|0.499951827|0.499945263|0.499945730|
|64|0.499947297|0.499946298|0.499946171|
|128|0.499946481|0.499946293|0.499946293|

This suggested $p\simeq0.499946293$. Those digits are experimental. The certification uses different coordinates and quadrature.

## 3. Complex extension for one variable at a time

Change each variable $r,v,y$ to $\ell(z)=e^z/(1+e^z)$ on its own copy of the real line. Allow one $z$ at a time to be complex. The following strip half-widths work, including their boundaries.
$$
 h_r=1/2,\qquad h_v=\min(1/2,r),\qquad
 h_y=\min(5/4,15r/4).
$$
For the inner two strips $r$ is real. Let $r_0$ denote $r$ at the real part of the varying coordinate, so $r_0=r$ on the inner strips. We will prove that $E$ extends holomorphically and
$$
 |E|\le 2-\log r_0. \tag{1}
$$

### Sine phases

By conjugation we can use $0\le\eta=\Im z\le h$. Write $w=\ell(z)$, $P=\arg w$, $-N=\arg(1-w)$. Then $P,N\ge0$, $P+N=\eta$, as $1+e^z$ has argument between 0 and $\eta$. In particular $0<\Re w<1$. For $\lambda\in[0,1]$,
$|\;1+\lambda(e^{i\eta}-1)\;|\ge\cos(\eta/2)$ by squaring. Hence
$$
 |w|\le \ell(\Re z)\sec(h/2),\qquad
 |1-w|\le(1-\ell(\Re z))\sec(h/2).
 \tag{2}
$$
Also $|w|\ge\ell(\Re z)$ by the triangle inequality.

For $0<\Re W<1$, $s(W)$ has positive real part, and its phase lies between those of $W$ and $1-W$. To see this, take $W=X+iY$ with $Y\ge0$. For $X\le1/2$ the tangent of the phase is $\cot(\pi X)\tanh(\pi Y)$ between 0 and $Y/X$. For $X>1/2$ apply the first case and conjugation to $1-W$. Conjugation also handles $Y<0$.

Take logs of $C,D$ by adding and subtracting principal logs of their individual sine factors, using $s(r)$ for $s(t)$. Denote the imaginary parts by $\alpha,\beta$, respectively. All sine inputs have real parts strictly between 0 and 1. Here are bounds on the phases.

* For varying $r$, each sine argument has the form $kr$, $0<k\le1$. Its sine phase is in $[-N,P]$ since $1-kr=(1-k)+k(1-r)$. Thus $|\alpha|\le h_r$, $|\beta|\le2h_r$.
* For varying $v$, the sines at $u,a$ have phases in $[-N,P]$. Those at $d,a+d$ have phases in $[-P,N]$ since the arguments are $r(1-kv)$ with $k=1,1-y$. This follows by taking positive linear combinations of $1,1-v$ for the argument and of $1,v$ for its complement. Hence $|\alpha|\le2h_v$, $|\beta|\le3h_v$.
* For varying $y$, only $a,a+d$ vary. Both are of the form $A+B y$ with $A\ge0$, $B>0$, $A+B\le1$, and their sine phases lie in $[-N,P]$. Thus $\alpha=0$, $|\beta|\le h_y$.

### The quartic root

Put $W=-2\log D-4\log C$, so $|\Im W|\le7$ in all three strips. Solve
$$
  G(Z)=3Z+\operatorname{Log}(1+e^Z)=W,\qquad |\Im Z|<5\pi/6 .
$$
Here and below $\operatorname{Log}$ is principal. In this strip $|e^Z/(1+e^Z)|\le2$ since the distance from $-1$ to any ray of angle at most $5\pi/6$ in absolute value is at least $1/2$ (apply this to $e^{-Z}$). Thus $\Re G'\ge1$, which gives injectivity by integrating along each straight segment.

For real $W$ the real solution exists by monotonicity and the two infinite limits. Continue it vertically to any $|\Im W|<5\pi/2$. The imaginary part of $\operatorname{Log}(1+e^Z)$ is between 0 and $\Im Z$ in either order, so $|\Im Z|\le|\Im W|/3$. Also $\Re G$ tends uniformly to $\pm\infty$ at the respective horizontal ends, from $G(Z)=3Z+o(1)$ on the left and $G(Z)=4Z+o(1)$ on the right. Thus preimages along the segment stay in a compact subset of the strip. The inverse function theorem and compactness make the set of reachable segment parameters open and closed, proving existence. Injectivity gives a holomorphic inverse.

Consequently $q_*=\exp(\log C+Z)$ continues the positive root. For some $3\le k\le4$ we have $\Im W=k\Im Z$. Hence the phase $\phi=\Im(\log C+Z)$ satisfies
$$
 \phi=(1-4/k)\alpha-2\beta/k,\qquad
 |\phi|\le (|\alpha|+2|\beta|)/3 .
$$
We claim $|\phi|\le(5/2)X$ where $X=\Re r$. For $v,y$ this follows from the chosen widths and the preceding bounds. For varying $r$ these bounds give $5/6$, sufficient for $X\ge1/3$.

If $X<1/3$, then $|\Im r|\le X\tan(1/2)<0.55X$. For $0<k\le1$ use
$$
 \frac{s(kr)}{\pi kr}=\int_0^1\cos(\pi kr z)\,dz .
$$
The real part is at least $1-\pi^2X^2/6>0.81$, since the real cosine is positive and the hyperbolic cosine is at least 1. The imaginary parts all have the same weak sign, with magnitudes bounded by
$\pi^2 X|\Im r|\cosh(\pi|\Im r|)/3<2.2 X^2$
using $|\sin u|\le |u|$ for real $u$, $|\sinh u|\le|u|\cosh u$, and $\cosh(0.55\pi/3)<1.2$. Thus all sine phases are within a common interval of length $3X^2$ adjoining $\arg r$. In particular $|\alpha|\le3X^2$, $|\beta|\le6X^2$, giving $|\phi|\le5X^2\le(5/2)X$.

### The angle

Use the continuation
$$
 E=\frac{\operatorname{Log}(1+q_* e^{i\pi(1-r)})
       -\operatorname{Log}(1+q_* e^{-i\pi(1-r)})}{2\pi i}.
$$
The two terms added to 1 have phases of absolute value at most $\pi-(\pi-5/2)X<\pi-0.6X$. Thus both logs are analytic. For each such term $A$, projecting on the angular bisector gives
$$
 (1+|A|)X/6\le (1+|A|)\sin(0.3X)\le |1+A|\le 1+|A|.
$$
The two moduli $|A|$ differ by a factor at most $e^{2\pi|\Im r|}$ in either direction. The absolute difference of the real parts of the logs is at most $2\pi|\Im r|+\log(6/X)$, and that of their imaginary parts at most $2\pi$. Now $X\ge r_0\cos(1/2)>0.87r_0$ by (2) and its lower bound, and $|\Im r|<0.55$. It follows that $|E|\le1+0.55+\log(6/(0.87r_0))/(2\pi)\le 2-\log r_0$, proving (1).

## 4. Error bounds for the nested trapezoidal rules

For a holomorphic function $f$ on a strip of half-width $h$, suppose it decays exponentially at both ends uniformly up to the edges, and each horizontal edge integral of $|f|$ is at most $M$. The whole-line trapezoidal rule of step $\delta$ has error at most
$$
 T(M,h,\delta)=\frac{2M}{\exp(2\pi h/\delta)-1}.
$$
Indeed integrate $f(z)/(1-e^{-2\pi i z/\delta})$ around rectangles with vertical sides at $\pm(n+1/2)\delta$, oriented counterclockwise. The residues give $\delta\sum_{j=-n}^n f(j\delta)$ after multiplication by $2\pi i$. The vertical sides vanish in the limit. On the lower edge the multiplier differs from 1 by at most $1/(e^{2\pi h/\delta}-1)$, and on the upper edge its modulus has that same bound. The integral of $f$ along the lower edge equals its real-line integral by contour shifting. This proves the estimate. One may first use slightly smaller widths and pass to the limit.

Apply this separately to the three coordinates. The transformed weights, including the derivatives of $\ell$, are
$$
 24r^3(1-r),\qquad v^2(1-v),\qquad y(1-y).
$$
The edge bounds follow from (1) and (2). The same estimates give exponential decay, as the logarithmic factor grows at most linearly in the real coordinate. These estimates hold pointwise for fixed real inner variables, so one may bound the outer errors before integrating over the remaining real variables.

* The $r$ error, integrated with $v\,dv\,dy$, uses
$$
 M_r\le12\sec^4(1/4)\int_0^1 r_0^2(2-\log r_0)\,dr_0
 =12\sec^4(1/4)\cdot7/9 <20 .
$$
* At $r=\ell(i\delta_r)$ for integer index $i$, use $H=3+\max(0,-i)\delta_r\ge2-\log r$. The $v$ error after integration in $y$ uses $M_v\le H\sec^3(1/4)/2\le H$. The $y$ error uses $M_y\le H\sec^2(5/8)\le2H$.

If the cutoff is $n$ steps on one side, an envelope $e^{-k|z|}$ there contributes at most
$$
 U(\delta,n,k)=e^{-kn\delta}/k
$$
to the omitted sum, by the integral test on the decreasing exponential. On the real line $E\le 1-r$, $\ell(z)\le e^z$ and $1-\ell(z)\le e^{-z}$. Hence the negative and positive tail envelopes for the outer weighted integrand after inner integration are $12e^{3z}$ and $12e^{-2z}$. For $v$ they are $(1-r)e^{2z}$ and $(1-r)e^{-z}$, and for $y$ they are $(1-r)e^{-|z|}$.

Specifically, using the variable names in certify.cpp, the absolute outer error is bounded by
$$
 \text{outer}=T(20,1/2,dr)+12[U(dr,nr,3)+U(dr,pr,2)].
$$
At each retained outer node put $b'=1-r$ (the code calls this b), and use
$$
\begin{aligned}
 ev&=T(H,h_v,dv)+b'[U(dv,nv,2)+U(dv,pv,1)],\\
 ey&=T(2H,h_y,dy)+2b'U(dy,ny,1).
\end{aligned}
$$
Here the widths in the code may be rounded down. The error bound for the remaining two rules combined is
$$
 \text{inner}=\sum_{i=-nr}^{pr} 24\,dr\,r^3(1-r)
 \left(ev+\left[\sum_{j=-nv}^{pv}dv\,v^2(1-v)\right]ey\right).
$$
This follows by replacing one integral at a time, from the outside in, and using positivity of all retained real weights. The inner steps and cutoffs depend on the outer index. The final error is at most outer + inner.

## 5. Arithmetic certificate

Compile in this directory, with assertions enabled, using IEEE 754 binary64 round-to-nearest, gradual underflow, no fused contractions, and no reassociation. The runs here used Apple clang 21 on arm64.

    clang++ -std=c++20 -O3 -fno-fast-math -ffp-contract=off certify.cpp -o check
    ./check 22
    ./check 26

The following details specify how to audit the finite calculation.

* A grid step is defined to be the actual stored positive double. The chosen counts are the actual integers. The error estimates hold for any such choices, so the use of log and ceil in their selection needs no accuracy assumption. In particular no rounded quotient is assumed to choose a mathematically exact ceiling. The half-widths used in the estimate are lower bounds from the interval for $r$.
* I stores closed intervals. The functions up and dn take the adjacent representable value in the indicated direction by binary64 bit order, treating zero separately. Every interval addition, subtraction, product (four corners) and reciprocal of a positive interval expands its rounded endpoints this way. Unary negation is exact. The function smaller uses monotonicity of min in both arguments. The hexadecimal constant for $\pi$ is enclosed by its two neighbors. This last check can also be made with rational arithmetic using $\pi=16\arctan(1/5)-4\arctan(1/239)$ and the first 16 terms of each alternating series with first-omitted-term errors. The identity follows from the tangent addition formula with the angle in the first quadrant before multiplication by 4.
* Exponentials use a degree-20 Taylor polynomial after division by 64, with $|x/64|\le0.625$. The remainder is below $2(0.625)^{21}/21!<10^{-19}$ before six squarings. Sines use the smaller of a normalized gap and its complement, multiplied by $\pi$. Cosines use either this argument or the reflected argument with a minus sign. The polynomials for $\sin x/x$ and $\cos x$ through degree 24 have errors at most $1.6^{26}/26!<10^{-20}$ for the arguments used. Arctangents use odd symmetry, $\arctan x=\pi/2-\arctan(1/x)$ for positive $x$, and $\arctan x=\pi/4+\arctan((x-1)/(x+1))$ for positive $x$. The degree-51 series on $|x|\le0.51$ has error at most $0.51^{53}/53<10^{-16}$ by alternating terms. The code checks the argument ranges. The small outward margins in these estimates comfortably cover rounding of the decimal constants.
* The unvalidated Newton iteration, including cbrt and sqrt, only proposes a positive floating-point $q$. Compute $F=D^2q^3(q+C)$ by intervals with result $[F_l,F_h]$. Since $F(q)/q$ increases for $q>0$, the exact root is in
$$
 [q/\max(1,F_h),\,q/\min(1,F_l)] .
$$
In fact if $F(q)\ge1$ then $q/F(q)\le q_*\le q$, and if $F(q)\le1$ then $q\le q_*\le q/F(q)$. The code then uses
$$
 E=1/2-\pi^{-1}\arctan\frac{1-q_*\cos(\pi r)}{q_*\sin(\pi r)}
$$
with a positive denominator. All quadrature evaluations and the accumulation of errors use the interval operations. The last output pair in hexadecimal gives exact endpoints, avoiding any dependence on the last decimal printed.

## 6. Results and conclusion

Raw outputs are in result16.txt, result22.txt and result26.txt. Here are the numerical bounds rounded outwards.

| L | evaluations | enclosure of finite sum | outer error at most | inner error at most |
|---:|---:|---|---:|---:|
|16|1,226,841|[0.499867055327, 0.499867055330]|$1.066\cdot10^{-5}$|$2.106\cdot10^{-4}$|
|22|14,939,525|[0.499945481560, 0.499945481563]|$8.560\cdot10^{-8}$|$2.065\cdot10^{-6}$|
|26|104,909,434|[0.499946256925, 0.499946256928]|$4.478\cdot10^{-9}$|$8.796\cdot10^{-8}$|

Repeating the two finer grids with additional arithmetic assertions gave identical output. The first test was inconclusive. At $L=22$ we get $0.49994333<p<0.49994764$. The $L=26$ run gives
$$
 \boxed{0.49994616<p<0.49994635<1/2.}
$$
Thus the probability rounds to $0.499946$ at six decimal places. The optional script crosscheck.py checks the Machin bounds, Taylor error margins and the conversions from the printed hexadecimal intervals to these decimal bounds using rational arithmetic. It does not replace running the quadrature.

The exact decision follows from either of the two finer grids. No extrapolation or statistical assumption is used. For further digits one could tighten the tail estimates, which currently charge the entire possible length $1-r$ for each omitted inner node.
