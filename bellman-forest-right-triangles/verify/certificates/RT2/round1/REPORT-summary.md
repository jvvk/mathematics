I obtained a **complete solution on three intervals of angles**, including a transition from a polygonal shortest path to a shortest path containing circular arcs.

The [complete proof](proof.md), [research record](README.md), [verification code](verify.py), [additional interval certificate](near30.py), and [verification outputs](checks.log) are in the working folder.

## 1. The theorem

Normalize the hypotenuse to one. Write
\[
t=\min(\theta,90^\circ-\theta),\qquad
k=\tan t,\qquad r=\cot t,\qquad R=k+r.
\]

For orientation-preserving rigid motions, I obtain the exact escape length throughout
\[
\boxed{\tan t\in[0.564,1/\sqrt3]\ \cup\ [0.7,1].}
\]

Equivalently, the proved intervals for \(\theta\), in degrees, are approximately
\[
[29.423,30],\quad
[34.992,55.008],\quad
[60,60.577].
\]

There are three formulas.

### I. Equal-segment zigzag

For \(38.131129^\circ\lesssim t\le45^\circ\),
\[
\boxed{E(F_\theta)=\frac{3}{\sqrt{9+\cot^2t}}.}
\]

Set
\[
y=\frac{3}{9+r^2},\qquad z=\frac{ry}{3}.
\]
A shortest path joins
\[
(0,0),\quad(y,-z),\quad(2y,0),\quad(3y,-z).
\]

All three segments have equal length.

The exact transition occurs at \(k=k_*\), where \(k_*\) is the unique root of
\[
11+3l^2=9(1+l^2)^{3/2},
\qquad l=\frac1{3k_*}.
\]
The certified enclosure is
\[
0.78497785869<k_*<0.78497785870.
\]

At \(45^\circ\), this gives
\[
\boxed{E=\frac3{\sqrt{10}}=0.948683298\ldots}
\]
in agreement with the known isosceles-right-triangle result from [Movshovich's work on Besicovitch triangles](https://doi.org/10.1007/s10711-011-9648-2).

### II. Zigzag with circular arcs

For \(0.7\le k<k_*\), the shortest path has two circular arcs of radius
\[
\frac1R=\sin t\cos t.
\]

Use radians in the following formulas. Define \(a,b\) by
\[
\sin b=\frac{r\cos a-\sin a}{2},
\]
\[
z=\frac{1+(k\sin b-1)/\cos b}{R},
\quad X=1-rz,\quad
y=\frac{k-\tan(a/2)}R,
\]
and the single algebraic root condition
\[
z\cos a=(X-2y)\sin a.
\]
The specified root has \(0<\tan(a/2)<1/4\) and \(0<a<b<t\).

Then
\[
\boxed{\begin{aligned}
E(F_\theta)={}&\cos b+\frac{2(b-a)}R\\
&-\frac{2(\sin b-\sin a)
 +(k-r)(\cos a-\cos b)}R.
\end{aligned}}
\]

For the construction, put
\[
A=(0,0),\quad B=(y,-z),\quad
D=(X-y,0),\quad E=(X,-z).
\]
Replace \(AB\) by a tangent, a circular arc and another tangent, using the circle
\[
C(u)=\frac1R(k-\sin u,\ X-kz-\cos u),
\qquad a\le u\le b.
\]
Traverse the arc from \(b\) to \(a\), join \(B\) directly to \(D\), and finish with the centrally symmetric copy of the first piece.

**Why the formula changes.** At \(k_*\), the two arc parameters coincide. Below that threshold, the equal-segment zigzag fits inside the triangle in an additional orientation. The circular arcs supply the missing support continuously over a range of orientations.

### III. Unequal-segment zigzag near \(30^\circ\)

For \(0.564\le k\le1/\sqrt3\), set
\[
y=1-\cos t,\quad X=1-rz,\quad m=X-2y.
\]
Choose the unique positive root with \(m>0\) of
\[
\frac{2z}{\sqrt{y^2+z^2}}
+\frac{z-rm}{\sqrt{m^2+z^2}}=0.
\]

Then
\[
\boxed{E(F_\theta)=
2\sqrt{y^2+z^2}+\sqrt{m^2+z^2}.}
\]

The shortest path joins
\[
(0,0),\quad(y,-z),\quad(X-y,0),\quad(X,-z).
\]

At \(30^\circ\), this independently recovers the earlier report's value, adjusted to hypotenuse one:
\[
\boxed{E(F_{30^\circ})=
\frac{3\sqrt2-\sqrt6}{2}
=0.896575472\ldots.}
\]

All constructions use the forest with vertices \((0,0),(\cos t,0),(0,\sin t)\). Reflect the construction together with the forest for the opposite handedness.

## 2. Computations and conjecture

I first optimized polygonal paths using the triangle's exact support-function fitting criterion.

| Angle | Three-edge search | Proved optimum |
|---:|---:|---:|
| 30° | 0.89657547 | 0.89657547 |
| 35° | 0.91007077 | **0.90680452** |
| 36° | — | 0.91061265 |
| 37° | — | 0.91497810 |
| 38° | — | 0.91979047 |
| 40° | 0.92935498 | 0.92935498 |
| 42° | 0.93779951 | 0.93779951 |
| 45° | 0.94868330 | 0.94868330 |

At \(35^\circ\), four segments improved the numerical result to \(0.90881964\). This led me to conjecture that the outer segments should be rounded.

Optimizing the resulting circle-and-tangent construction gave the following pattern.

| Angle | Shallow tangent | Steep tangent | Middle inclination |
|---:|---:|---:|---:|
| 35° | 19.467635° | 30.438490° | 19.467635° |
| 36° | 20.727176° | 27.819608° | 20.727174° |
| 37° | 21.852369° | 25.450901° | 21.852362° |

The coincidence of the shallow tangent and middle inclination led to the equations in regime II.

The raw searches are in [search.log](search.log), [extras.log](extras.log), and [arcs.log](arcs.log). They are experimental evidence. The proof uses independent inequalities.

## 3. Proof and verification

The [full proof](proof.md) establishes the lower bounds against **every rectifiable competitor**. Its main ingredients are:

1. Express containment by a weighted sum of three support functions.
2. Reduce finite competitors to shortest noncrossing paths through their convex-hull vertices.
3. Split the visiting order into two lists whose prefixes correspond to intervals of supporting directions.
4. Choose weighted fitting inequalities whose cumulative normal vectors have bounded norm on every permitted interval.
5. Telescope the weighted projections along the path and pass from finite sets to arbitrary rectifiable curves using uniform support-function approximation.

The circular regime uses a continuous distribution of fitting inequalities. Integrating its normal vectors produces unit vectors along the circular tangents, giving equality for the constructed path.

The finite inequalities were checked using outward-rounded integer interval arithmetic. The verification programs completed successfully.

```text
PASS both straight cases
PASS transition
PASS 850 arc boxes, 2151 straight-piece boxes
PASS 1336 boxes on [0.564,0.57736]
```

Reproduce the checks with:

```bash
python3 verify.py
python3 near30.py
python3 examples.py
python3 table.py
```

The first three programs require only the Python standard library. The last uses SymPy to check algebraic identities.

## 4. Reflections and remaining gaps

I also proved that throughout the stated intervals, except at \(45^\circ\),
\[
\boxed{E_{\mathrm{direct}}<E_{\mathrm{both}}\le1.}
\]

The strictness follows from analyzing the equality conditions of the lower bound using limiting sequences of polygonal competitors. At \(45^\circ\), the reflection symmetry of the forest makes both conventions equivalent.

**Unsolved portions.** I have not determined the exact reflection-allowed escape length away from \(45^\circ\), or the direct-motion formula outside the stated intervals.

The endpoints \(k=0.564\) and \(k=0.7\) are limits of my certificates. I have not established that the optimal path changes type exactly there. The transition at \(k_*\), on the other hand, is proved.

My next approach to the gap between \(30^\circ\) and \(34.992^\circ\) would combine the continuous projection weights with an additional atom at the limiting contact \(b=t\).

Under the requested criterion that a complete solution on one subinterval counts, the result is proved.

VERDICT: PROVED
