# Result

I obtain
\[
\boxed{E(F)=1.4526953518501118\ldots}
\]
for the side-one rhombus with acute angle \(45^\circ\).

The shortest path consists of **four straight segments and two circular arcs**, arranged symmetrically. The proof gives a matching lower bound against every rectifiable curve.

The method also gives an exact solution for \(45^\circ\le\alpha\le60^\circ\). I have not established the full range below \(45^\circ\).

[Complete proof and research record](./proof.md) · [Rational numerical certificate](./certify.py) · [Polygonal experiments](./explore.py) · [Independent geometry checks](./check_geometry.py)

## 1. Computations

I normalized all lengths by dividing by \(\sin\alpha\), making the two defining strips have width one.

For a polygonal path with vertices \(p_i\), form the difference set \(D=\{p_i-p_j\}\). The support function of
\[
\operatorname{conv}(D\cup R_\alpha D)
\]
is precisely \(\max(w(t),w(t-\alpha))\), where \(w\) denotes directional width. This gives a finite computation of the minimum over all orientations, using the edge normals of the convex hull.

Numerical optimization gave the following results for \(45^\circ\).

| Segments | Normalized length | Original length |
|---:|---:|---:|
| 1 | 2.613125930 | 1.847759065 |
| 2 | 2.070552362 | 1.464101616 |
| 3 | 2.066281282 | 1.461081507 |
| 4 | 2.056291730 | 1.454017826 |
| Curved construction | 2.054421469 | **1.452695352** |

The polygonal optimization results are experimental. The curved construction and its optimality are proved below.

The four-segment optimizer had normalized segment lengths approximately
\[
(0.707412,\;0.320734,\;0.320737,\;0.707408).
\]
With its endpoint chord horizontal, its width touched one near the angles
\[
\pm31.17^\circ,\quad \pm42.87^\circ,\quad \pm67.5^\circ.
\]

## 2. Conjecture

These contacts suggested replacing the intermediate polygonal vertices by circular arcs centered at the opposite endpoints.

The resulting conjecture was that a shortest path has width at least one throughout
\[
[-67.5^\circ,67.5^\circ],
\]
and that the shortest way to achieve this uses two circular arcs with tangent straight segments.

The main difficulty was proving that an arbitrary escape path, whose set of narrow directions might be disconnected, cannot do better.

The following argument resolves that difficulty.

## 3. Exact answer and construction

I give the proof for \(45^\circ\) first. All lengths remain normalized until the final rescaling.

Put
\[
\beta=\frac{3\pi}{8},\qquad
S=\sin\beta,\qquad C=\cos\beta.
\]

Let \(s\) be the unique solution in \([0,1/2]\) of
\[
\boxed{
C+S\sqrt{\frac{1-2sS}{1+2sS}}
=\frac{1}{2\sqrt{1-s^2}}.
}\tag{1}
\]

Define
\[
\begin{aligned}
c&=\arcsin s,\\
a&=\beta-\arccos(2sS),\\
q&=\tan\frac{\beta-a}{2},\\
d&=\frac1{2\cos c},\\
k&=\frac{\cos a}{\sin\beta}.
\end{aligned}
\]

Then my exact answer is
\[
\boxed{\displaystyle
E(F)=\sqrt2\left(a-c+\frac{\cos a}{\sin\beta}\right).
}\tag{2}
\]

This expression uses an algebraic number and inverse trigonometric functions.

The left side of (1) decreases strictly with \(s\), while the right side increases strictly. The numerical certificate establishes a sign change and gives
\[
\begin{aligned}
s&=0.4958915225536647683\ldots,\\
c&=29.7285555388\ldots^\circ,\\
a&=43.8893154150\ldots^\circ.
\end{aligned}
\]

In particular,
\[
0<c<a<\frac\pi4,\qquad
\sin c>.495,\quad \cos c<.869,\quad
\cos(\pi/4+c)<.265.
\tag{3}
\]

### Construction

Write
\[
u_t=(\cos t,\sin t),\qquad v_t=(-\sin t,\cos t).
\]

Take endpoints
\[
P=(-d,0),\qquad Q=(d,0).
\]

Starting at \(Q\), follow these pieces.

1. The straight segment to \(P+u_c\).
2. The circular arc \(P+u_t\), for \(c\le t\le a\).
3. The straight tangent segment to
   \[
   T=P+u_a+qv_a.
   \]
4. The reflection of these three pieces across the vertical axis, traversed backwards to \(P\).

Equation (1) and the half-angle identities give
\[
\cos a-q\sin a=C+Sq=d,
\]
so \(T\) lies on the vertical axis. The two halves therefore join.

Finally, multiply every coordinate by \(1/\sqrt2\) to obtain the path for the original side-one rhombus.

### Verification of escape

The rhombus is the intersection of two strips of width \(\sin\alpha\) whose normals differ by \(\alpha\).

Because the normals are linearly independent, translating their intersection allows arbitrary choices of both strip offsets. Hence, after normalization, a path escapes exactly when
\[
\max\{w(t),w(t+\alpha)\}\ge1
\quad\text{for every }t.
\tag{4}
\]

Call a direction **good** if \(w(t)\ge1\), and **bad** otherwise. Directions are considered modulo \(\pi\).

It suffices that every direction in \([-\beta,\beta]\) be good, since the complementary open interval has length \(\alpha\).

For the constructed path:

- If \(0\le t\le c\), its endpoints give
  \[
  w(t)\ge2d\cos t\ge2d\cos c=1.
  \]
- If \(c\le t\le a\), the points \(P\) and \(P+u_t\) give width at least one.
- If \(a\le t\le\beta\), use
  \[
  T-P=u_a+qv_a
  =\sec\frac{\beta-a}{2}\,u_{(a+\beta)/2}.
  \]
  Its projection onto \(u_t\) is at least one.

Reflection supplies the negative angles. This proves escape.

### Length

The first straight segment has displacement \(\tan c\,v_c\). The arc has length \(a-c\), and the last segment has length \(q\).

The definitions give
\[
\cos(\beta-a)=2\sin c\sin\beta
\]
and
\[
k-q
=\frac{d\cos(\beta-a)}{\sin\beta}
=2d\sin c
=\tan c.
\]

Consequently the normalized length is
\[
\boxed{M=2(a-c+k)}.
\tag{5}
\]

It remains to prove that every escape path has length at least \(M\).

## 4. Lower bound for arbitrary rectifiable curves

### Lemma 1. Positive projection variation

Parametrize a competitor by arc length on \([0,L]\), and let
\[
D=\gamma(L)-\gamma(0)
\]
be its endpoint displacement.

For any oriented direction satisfying \(D\cdot u_t\ge0\),
\[
\boxed{
w(t)\le\int_0^L(\gamma'(r)\cdot u_t)_+\,dr,
}\tag{6}
\]
where \(x_+=\max(x,0)\).

**Proof.** The scalar projection is absolutely continuous. Its positive variation dominates its negative variation because its total displacement is nonnegative.

Its range is bounded by one of those two variations, according to whether a minimum or a maximum occurs first. Thus the positive variation always bounds its range. \(\square\)

Now suppose \(\mu\) is a positive measure supported on good directions satisfying these displacement signs. Define
\[
K_\mu(v)=\int(v\cdot u_t)_+\,d\mu(t).
\]

If \(K_\mu(v)\le H\) for every unit vector \(v\), integrating (6) gives
\[
\boxed{L\ge\frac{\mu(\mathbb R)}{H}.}
\tag{7}
\]

This will be our lower-bound mechanism.

### Lemma 2. Spreading the directions

The maximum of \(K_\mu\) over unit vectors equals
\[
\sup_U\left|\int_Uu_t\,d\mu(t)\right|,
\tag{8}
\]
where \(U\) ranges over measurable subsets.

Indeed, for each fixed \(v\), the best subset consists of directions with positive projection onto \(v\). Interchanging the two suprema proves (8).

Consequently, moving the directions so that every pairwise angular distance increases weakly, with distances in \([0,\pi]\), cannot increase this maximum.

To see this, for each fixed subset the squared norm in (8) is the double integral of the cosines of those pairwise distances. Every integrand decreases weakly. \(\square\)

### Lemma 3. The sharp bound

Suppose that, in some coordinate frame, the directions
\[
\pm[c,a],\qquad \pm B,\qquad
\beta\le B\le\pi/2
\]
are all good, with the required displacement signs in (6).

Then
\[
L\ge M.
\]

**Proof.** Use ordinary angular measure on the two intervals and atoms of mass \(k\) at \(B\) and \(-B\).

The total mass is \(2(a-c+k)=M\).

By Lemma 2, it suffices to bound the kernel with \(B=\beta\). Moving the two atoms outwards increases their pairwise angular distances from the other directions.

The measure is symmetric about the horizontal axis, and all its directions have nonnegative horizontal component. Thus it suffices to test
\[
v=u_{\pi/2-x},\qquad 0\le x\le\pi/2.
\]

The kernel becomes
\[
\begin{aligned}
K(x)={}&
\int_c^a\big[\sin(x+t)+(\sin(x-t))_+\big]\,dt\\
&+k\big[\sin(x+\beta)+(\sin(x-\beta))_+\big].
\end{aligned}
\]

Use the two identities
\[
k\sin\beta=\cos a,\qquad
\sin a+k\cos\beta=2\sin c.
\]

The terms without positive-part operators sum to
\[
\begin{aligned}
&\cos(x+c)-\cos(x+a)+k\sin(x+\beta)\\
&=\cos(x+c)+2\sin c\sin x\\
&=\cos(x-c).
\end{aligned}
\]

The remaining terms can be integrated directly, giving
\[
K(x)=
\begin{cases}
\cos(x-c),&0\le x\le c,\\
1,&c\le x\le a,\\
\cos(x-a),&a\le x\le\beta,\\
2\sin c\sin x,&\beta\le x\le\pi/2.
\end{cases}
\]

Every expression is at most one, since \(2\sin c\le1\).

Equation (7) now gives \(L\ge M\). \(\square\)

This is the inequality that matches the curved construction exactly.

### Lemma 4. A four-direction bound

Suppose the directions
\[
\pm\pi/4,\qquad \pm B
\]
are good with the required displacement signs, where
\[
\pi/4+c\le B\le\pi/2.
\]

Then \(L>M\).

**Proof.** Give each direction \(\pm\pi/4\) mass one and each direction \(\pm B\) mass two.

Again it suffices to test vectors in the first quadrant. The directions having positive projections are the two positive angles, possibly followed by \(-\pi/4\) and then \(-B\).

We bound the norm of the corresponding vector sum in each case.

For two angles the squared norm is at most
\[
5+4\cos(B-\pi/4)
\le5+4(.869)=8.476.
\]

For three angles it is
\[
\begin{aligned}
4\big(1+\cos^2(\pi/4)
+\cos(B+\pi/4)+\cos(B-\pi/4)\big)
&\le4(1+.5-.495+.869)\\
&=7.496.
\end{aligned}
\]

For all four angles the norm is at most
\[
\sqrt2+4\cos B
<\sqrt2+4(.265).
\]

Thus the kernel is everywhere below \(2.916\). The total mass is six, so
\[
L\ge\frac6{2.916}
>2.0576
>2.055>M,
\]
where the last bound on \(M\) is certified below. \(\square\)

### Theorem. Every escape path has length at least \(M\)

Choose the horizontal direction along the endpoint displacement \(D\). If \(D=0\), choose any horizontal direction.

There are two main cases.

#### Case I. The vertical direction is good

If the horizontal is also good, horizontal total variation is at least one and vertical total variation is at least two, since vertical displacement is zero.

The triangle inequality applied to the vector of absolute derivatives gives
\[
L\ge\sqrt{1^2+2^2}=\sqrt5>M.
\]

If the horizontal is bad, (4) forces both directions \(\pm\pi/4\) to be good.

Apply Lemma 4 with \(B=\pi/2\). Again \(L>M\).

#### Case II. The vertical direction is bad

Take the connected component of bad directions containing the vertical, and denote its angular length by \(g\).

Equation (4) implies
\[
0<g\le\pi/4.
\]
Indeed, any longer open interval would contain two bad directions separated by \(\pi/4\).

Rotate our coordinate frame so that this component becomes
\[
(\pi/2-g/2,\;\pi/2+g/2).
\]

The coordinate rotation has magnitude at most \(g/2\). Consequently every direction in
\[
[-B,B],\qquad B=\pi/2-g/2
\]
has nonnegative projection of the endpoint displacement. Thus (6) applies throughout this interval.

By continuity, the boundary directions \(\pm B\) are good.

Furthermore, translating the bad interval by \(\pm\pi/4\) and using (4) shows that the two entire closed intervals
\[
\boxed{
\pm[\pi/4-g/2,\;\pi/4+g/2]
}
\tag{9}
\]
are good. Their endpoints follow by continuity.

There are now two exhaustive subcases.

**IIa.** If \(g/2\ge\pi/4-c\), the intervals (9) contain \(\pm[c,a]\), because \(c\le a\le\pi/4\).

Also \(B\ge3\pi/8=\beta\).

Lemma 3 gives \(L\ge M\).

**IIb.** If \(g/2<\pi/4-c\), then
\[
B>\pi/4+c.
\]

The directions \(\pm\pi/4\) are good by (9), so Lemma 4 gives \(L>M\).

These cases exhaust every rectifiable competitor, including closed curves and curves whose bad directions have multiple components.

The construction attains \(M\). Rescaling by \(\sin45^\circ=1/\sqrt2\) proves (2). \(\square\)

## 5. Certified numerical value

I wrote [certify.py](./certify.py) using only integer arithmetic and rational fractions. Square roots are enclosed by integer square-root calculations, and the inverse tangent is bounded using consecutive alternating-series partial sums.

Its output was

```text
1e-26 < X-d at lower endpoint < 3e-26
-1e-26 < X-d at upper endpoint < -1e-27
-0.011 < X-d at 1/2 < -0.010
0.868 < cos(c) < 0.869
0.263 < cos(pi/4+c) < 0.265
0.24715188442361626 < a-c < 0.24715188442361627
2.05442146858278334 < normalized length < 2.05442146858278335
1.45269535185011180 < escape length < 1.45269535185011181
```

Thus the certified enclosure is
\[
\boxed{
1.45269535185011180
<E(F)<
1.45269535185011181.
}
\]

The numerical optimization is unnecessary for the proof.

## 6. Extension to other angles

The [complete proof](./proof.md) establishes the following generalization for \(45^\circ\le\alpha\le60^\circ\).

Set
\[
\beta=\frac{\pi-\alpha}{2},\qquad
S=\sin\beta,\qquad C=\cos\beta.
\]

Choose the largest \(s\in[0,1/2]\) satisfying
\[
C+S\sqrt{\frac{1-2sS}{1+2sS}}
\ge\frac1{2\sqrt{1-s^2}}.
\]

With \(c=\arcsin s\) and \(a=\beta-\arccos(2sS)\), the answer is
\[
\boxed{
E(F_\alpha)=2\sin\alpha
\left(a-c+\frac{\cos a}{\sin\beta}\right).
}
\]

When the inequality is strict at \(s=1/2\), the construction acquires a central horizontal segment joining its two reflected halves.

Independent numerical checks of the construction gave

| Acute angle | Escape length | Central segment length |
|---:|---:|---:|
| 45° | 1.452695352 | 0 |
| 46° | 1.475809551 | 0.000949080 |
| 48° | 1.520344703 | 0.035026579 |
| 50° | 1.562377439 | 0.070769624 |
| 52° | 1.601818826 | 0.107995035 |
| 56° | 1.672593741 | 0.186143563 |
| 58° | 1.703772428 | 0.226685608 |
| 60° | 1.732050808 | 0.267949192 |

At \(60^\circ\), the formula recovers \(\sqrt3\), as required.

## 7. Remaining obstruction

I found no remaining gap in the \(45^\circ\) proof.

For angles below \(45^\circ\), the short-gap argument in Lemma 4 loses its uniform angular separation estimate. In the generalized proof, the relevant estimate is
\[
B-p>2\alpha-\pi/2+c,
\]
which no longer guarantees \(B-p\ge c\).

I would next optimize the four projection weights and exploit extra good directions forced by other components of the bad set. The supplied \(30^\circ\) equilateral construction also suggests that the optimal contact pattern changes somewhere below \(45^\circ\).

The verdict concerns the requested \(45^\circ\) problem, for which both the construction and the universal lower bound have been obtained.

VERDICT: PROVED
