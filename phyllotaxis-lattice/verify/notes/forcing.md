> **Working note** (Codex, checked by Claude): forcing lemma, stage certification and error analysis for h = 2/25 and 1/20 (Theorem B), round 2. The paper is the authoritative statement. File names here refer to the proof-round folders; in this release the programs and their outputs are in `verify/certificate/` (`cert.cpp`, `fast.cpp`, `cert3.cpp`; outputs `cert-*.txt`, `fast-*.txt`, `cert3-high.txt` = `proof50hi.txt`, `cert3-low.txt` = `proof50lo.txt`), `verify/phase/` and `verify/drift/`. One digit of a quoted output line was corrected to match the archived output (`...3446`, not `...3448`).

# A finite obstruction from two small parts of a very large front

## Claim

For the diameter-consistent lattice seed in the question, with
\(\beta=9/20\) radians and \(h=-c=1/20\), **700 consecutive Fibonacci transitions from the seed are impossible**. For \(h=2/25\) at this same bearing, 230 are impossible. Both conclusions persist in some open neighborhood of the corresponding parameters.

This is a computer-assisted result. I give the geometric proof, programs, replay commands, outputs, and numerical bounds below. It uses the preprint's definition of a Fibonacci transition (one split per vector of the designated family, interspersed with rhombi). No assertion is made that the first failure is a pentagon. These two rates alone cannot refute the existence of a smaller uniform threshold.

## Geometry and the necessary order of events

Use L6 with \(s=\sqrt{1-h^2/4},\ v=sy,\ t=sd/h,\ k=h/s\). Rescale by a common similarity so the top seed has depth 1. In these units v differs from \(-t\) by a constant. In the metric \((dx^2+dv^2)/t^2\), let
\[
 \ell=2\operatorname{arsinh}(k/2),\quad
 C=\cosh\ell=1+h^2/(2s^2),\quad S=\sinh\ell=h/s^2,
 \quad \alpha=\arccos(C/(1+C)).
\]
A contact chord has Euclidean length \(k\sqrt{t_i t_j}\). Overlap means strictly shorter. The open forbidden region is a Euclidean disk by completing the square. The angle of a geodesic equilateral contact triangle is \(\alpha\), by the cosine law. Below, angles measured at a point are geodesic, and graphs are drawn with straight chords. For both rates \(1.045<\alpha<1.048,\ \ell<.081\).

For clarity, assume the actual orbit makes the indicated number of Fibonacci transitions. This gives the following properties throughout the prefix.

1. Front graphs rise. A rhombus replaces a down-up notch by up-down. A triangle must give one edge of each sign, and its point above the old edge therefore gives up-down too. Hence a new center is at least as high as both parents. The new graph lies over the old one, strictly over any deleted vertex. These facts use the front and move conventions in the input paper, including reading the edges from left to right.
2. The heights of the new centers are nondecreasing. If the next center had lower height, its two parents would be surviving old vertices. It was already clear and above the old graph, contradicting minimality.
3. Attach to each edge the number of the stage in which it is to split. Initially the two ups carry 1 and the down carries 2. A rhombus passes each number to the output of the same sign. At a triangle with number \(j\), in coordinates reflected if necessary so the splitting edge goes up, the output up carries \(j+2\) and the output down carries \(j+1\). This follows directly by alternating the designated families. In particular **all triangles with number j precede every triangle with number j+1**. Labels beyond the prefix can just be formal numbers.

Here is a useful front fact. A clear point above the current graph touching an old center must touch a front center there. Otherwise the contact chord from that old center crosses an edge of the graph. The four endpoints of the two segments have depth ratio at most \(e^{2\ell}<1.18\), since each segment spans a depth factor at most \(e^\ell\) and they intersect. With \(u=k\min t_i\) over these four, both segments have length at most \(1.18u\), and all four cross distances are at least \(u\). Choose the endpoint of the first segment nearer the intersection point. The average of its squared distances to the two ends of the second, with weights interpolating to the intersection, is at most \(2(.59u)^2<u^2\) by the squared distance identity. This is impossible.

## Forcing a point using lower centers alone

The point of the following test is that no assumption is needed about the uncomputed part of the front other than the Fibonacci hypothesis.

Consider a proposed vertex V above the seeds. Suppose two distinct prescribed lower parents are already proved to occur in the prefix. They touch V, one on either side. The two rays from V to them have a downward included angle strictly less than \(2\alpha\). Require each initial tangent to be directed downwards with a strictly positive horizontal component toward its own side. Call the magnitude of the downward angle relative to that horizontal \(p\).

Every point W other than V at or below its height, at hyperbolic distance at most \(\ell\) from V and with ray between the two parent rays, overlaps a parent. In fact a ray at angle less than \(\alpha\) from a parent's ray gives strict overlap at radius \(\ell\), by the cosine law. At any smaller positive radius the same is true by strict convexity of \(C\cosh r-S\sinh r\cos(\text{angle})\) as a function of r, with value C at zero. Rays to lower or equal points are in the lower semicircle, since the geodesic arcs bend toward increasing v along a rightward chord (the initial tangent is below the chord). This also follows directly from the orthogonal semicircles in the half-plane. So for a side with \(p<\alpha\), all exterior rays on that side are handled too.

For a steeper side use one more lower center Z, also already proved to occur. Here is the exact sufficient test used in the programs. Reflect so the steep parent A is on the right. In units \(k t_V\), write
\[
 V=(0,Y),\quad A=(X,0),\quad Z=(x,y),\quad u=t_Z/t_V.
\]
We require
\[
 0<X<.61,\quad Y>.79,\qquad d_{\mathbb H}(V,Z)>\ell,
\]
and the following four strict inequalities
\[
 (j-x)^2+(l-y)^2 < u(1+k(Y-l)),
 \qquad j\in\{2X,1.01\},\qquad l\in\{0,Y\}.
\]
They put the entire rectangle inside the forbidden disk of Z by convexity.

Indeed, an exterior point W escaping the parent test must have initial downward angle at most \(p-\alpha\le\pi/2-\alpha\). Its chord slopes down no more steeply than this initial tangent. Its length in our units is at most \(e^{\ell/2}<1.042\), so its vertical drop is less than .54, putting it above A. Its horizontal coordinate is at most \(1/s<1.01\), by maximizing \(1+kb-b^2\) over vertical drops b in the contact inequality. The disk about A contains the open rectangle \(0<j<2X, 0\le l\le Y\) strictly. At the top the endpoints are on its circle, and at the bottom the horizontal radius is \(t_A/t_V>1>X\). Thus W, on this rightward ray, would have to be in the tested rectangle. This proves coverage on the remaining side.

Consequently **no center other than V and its two parents can occur at or below V within closed contact distance of V**. More precisely, any such other center would overlap a prescribed center already known to occur somewhere in the prefix, regardless of their chronological order. Coincidence with Z is excluded by its distance to V.

If the actual prefix goes strictly above V, this forces V itself to occur, with precisely those parents as earlier contacts. Otherwise, immediately before the first placement higher than V, its lower parents are already present by monotonicity. V is above the graph, clear, and both contacts are on the front by the crossing argument. An edge at exactly V's height passing through V is impossible since the interior of a contact chord is forbidden. The two parents give an admissible lower placement, a contradiction. In applying this argument the period exceeds the diameter needed to clear V's copies. Indeed the two initial up chords alone span more than \(1.7k\) horizontally and \(t_V<1\).

All of this is an induction on dependencies. A required lower center can come from a later step of the computer's construction. Only its occurrence in the actual prefix is used.

## How to certify the stage number

Starting from the seed, construct a list of formal cells, with each base consisting of one or two previously created edges of the lifted chain. At any time the chain can be truncated to a subchain. No new edges are created by truncation. For an R use two edges with bottom angle \(\alpha<H<2\alpha\), and reflect the bottom across the geodesic neighbor diagonal. For a T use the upper equilateral triangle on an up edge. Check the signs of the output chords each time. The apex angle between the parents is H for R and \(\alpha\) for T. For R the parent distance exceeds \(\ell\), and the apex-bottom distance also exceeds \(\ell\). For the latter, the neighbor diagonal length b increases with H and the half other diagonal r satisfies \(\cosh r=C/\cosh(b/2)\) by the right triangle law. At \(H=2\alpha\) two equilateral triangles share the latter diagonal.

Certify a vertex only if both parents and any required Z are certified. Seeds are certified. Every input edge of its cell was created by its higher endpoint or is a seed edge. For R the higher endpoints are the two parents, for T the higher endpoint is one of them. The induction therefore also knows the exact creation and labels of these edges.

* For R the parents are too far apart for a T. The actual intervening bottom must be the other intersection of their contact circles, hence exactly the prescribed bottom. The two input edges have their certified labels. An edge between the same two lifted vertices cannot be created twice, since every created edge has a new endpoint.
* For T the contact edge between the parents was created as specified. While both parents survive, that edge can first stop joining them only by a T on it, which would create V itself by uniqueness of the upper intersection. So the actual move creating V is this T.

Thus actual labels agree at each certified output. This argument also prevents a different ancestry from assigning a different stage to a certified triangle. All comparisons can be made in the lift, including cells across the period cut.

## Construction and replay

Run with assertions enabled, MPFR and GMP. The first pair is sufficient for the smaller rate claim.

```sh
cd ../certificate
CUTOFF=1e-140 sh run_cert.sh fast.cpp depth 669 670 360 40   # runs ./fast 670 ±1 360 40
CUTOFF=1e-44  sh run_cert.sh cert.cpp depth 209 210 350 35   # runs ./cert 210 ±1 350 35
```

The sources are [fast.cpp](../certificate/fast.cpp) for .05 and [cert.cpp](../certificate/cert.cpp) for .08. Do not use the TEST macro for a proof. The two programs have the same logic. Here are details to audit it.

* Edges store endpoint indices and initial tangent in the scaled plane. Cyclic indices represent appropriate copies. At each stage the current downs carry \(j+1\), the ups j. Perform the selected R moves, then all T moves on retained ups. Reverse and reflect the remaining chain, thus restoring the label convention at stage \(j+1\). The criterion for selecting moves is just a search heuristic. **No commutation with the lowest rule is assumed.** The above proof uses only the actual cells in the dependency tree. The sign argument of the executable chooses shallower or deeper subchains by a moving sum. After the first truncation no wrap is used. The programs make an extra stage to find lower neighbors of the last targets.
* If the bottom of the R being constructed is A in a chain V,A,Z, the edge VA points down. This is the place where the program can certify the steep side of V. The vertex Z is clear of V since \(H>\alpha\). The tested side is the original steep output of V, since it is an edge descending from V with that initial angle, and the other output is shallow. Reflection changes which side is right. The angle and rectangle tests are in `guard`. The integer g is -1 for a still missing guard, 0 if none is required (vertex 0 is a seed), and otherwise its index. The recursion `known` requires all the indicated dependencies, with a cycle counting as failure. All dependencies are lower. The formal cells and angles can be computed even when some are never certified.
* Write E(a) for the terminal tangent from initial tangent a. In complex unit-vector notation,
\[
 D(a)=C+S\sin a,\qquad
 e^{iE(a)}=\frac{\cos a+i(C\sin a+S)}{D(a)},\quad
 t_{\rm end}/t_{\rm start}=1/D(a).
\]
In units \(kt_{\rm start}\), displacements are \((\cos a,\sin a+h/2)/(sD(a))\). These follow by using the circle geodesic or substituting \(w=\arcsin((h/2)\cos\theta)\), \(a=\theta-w\), \(E=\theta+w\) and the contact equation. Equivalently \(E=a+2\arctan(h\cos a/(2+h\sin a))\). Seed scaled up chord angle \(q=\arctan(s\tan\beta)\) gives log rise \(I=2\operatorname{arsinh}((k/2)\sin q)\) by vertical displacement. The down magnitude is \(\arcsin((2/k)\sinh I)\) to give twice this log drop.
* For R from initial tangents a,b, put \(H=\pi+E(a)-b\). The side angle f satisfies \(\tan(f/2)=\cot(H/2)/C\) by the cosine rule in either half across the neighbor diagonal (use \(\sinh(\text{diagonal}/2)=S\sin(H/2)\) and \(\cos(f/2)=\coth\ell\tanh(\text{diagonal}/2)\)). Hence
\[
 e^{if}=\frac{S^2-(C^2+1)\cos H+i\,2C\sin H}{C^2+1-S^2\cos H}.
\]
The new initial tangents are \(a'=a+f,\ b'=E(a')+H-\pi\) by the angles at the left parent and top. For T from tangent a they are \(a'=a+\alpha,\ b'=E(a')+\alpha-\pi\). Horizontal reflection and reversal replace a by \(-E(a)\).
* `add` checks rightward signs and computes depths. For an R the left-parent ray seen from V has downward magnitude \(E(a')\) and the right one \(-b'\). The left is checked shallow, the right either shallow or flagged. For a T the left is flagged and the right is shallow. For .05 the shallow criterion is sine at most .86 with positive cosine, and for .08 magnitude at most 1.04, both with slack to \(\alpha\). Output tangents have the stated signs, with the terminal check on the up and the initial check on the down. The guard's \(X,Y\) use the displacement VA, then \(x,y\) use AZ scaled by \(1/D(a)\).

## Numerical certification

Here are error bounds so the test does not depend on trusting long floating-point trajectories. They assume the usual correctly rounded MPFR operations and IEEE binary64 arithmetic (including square root, no fast-math). We prove existence of the exact finite construction with **the same selected list of operations**. Choice of subchain, choice of candidate, and the decision to skip a pair require no error bound. All performed R moves are checked strictly inside their allowed interval.

For .05 use 1280 bits, for .08 use 768. Let the respective one-operation angular error allowances be \(B=10^{-340},10^{-190}\). The stored error multiplier on an edge is `err`. The initial angle error is bounded by B. We will use \(B\cdot\texttt{err}\) for subsequent errors.

Here are details of the local precision estimates.

* For seed evaluation all exact intermediate magnitudes are below 50, square root arguments exceed .99, the arcsine arguments have modulus below .90 (the down argument is below .88), and the only small divisor is h. For instance \(\sin q\le\sin(.45)<.435\) and \((2/k)\sinh I=2\sin q\sqrt{1+(k\sin q/2)^2}\). Taking absolute roundoff \(64\cdot2^{-p}\) per MPFR operation at precision p suffices. For an explicit loose propagation bound, computing h, s, C, S and beta costs less than \(10^6\cdot2^{-p}\) absolute error each, by the product rule and divisors above .9. For q and I use successively \(10^9\cdot2^{-p}\) and \(10^{12}\cdot2^{-p}\), using slopes at most 2 of the elementary functions there. Forming the argument of the down arcsine costs below \(10^{16}\cdot2^{-p}\) including division by h. Taking the arcsine, initial tangent corrections, and forming unit vectors if used, keeps the bound below \(10^{20}\cdot2^{-p}\). This bound also covers the fixed angle constants.
* In the .08 program the local R,T and reflection formulas on exact input angles incur below \(10^{30}\cdot2^{-p}\) roundoff including the constants. Indeed E has a denominator above 1.9, and on the tested interval for H (even enlarged by .001), \(\tan(H/2)\) lies in (.56,1.8), with tangent derivative below 5. Trigonometric functions in E have slope at most 1, and each evaluation of E or f from its arguments and constants amplifies their maximum absolute error by less than 100 including intermediate operations (add \(10000\cdot 2^{-p}\) for fresh rounding per evaluation). At most two E evaluations and one f evaluation in sequence suffice.
* In the .05 program `Dir` stores cosine and sine. Interpret a stored vector by its argument. Its length differs from 1 by less than \(100\cdot2^{-p}\). To verify this jointly with the roundoff bound, start with the rounded sine and cosine of the computed seed angle. For one update compare to unit inputs with exactly the stored arguments. A complex multiplication of near-unit vectors increases the maximum component error by at most a factor 5, plus \(100\cdot2^{-p}\). E in vector form has denominator above .94 and the f formula denominator above 1.99. Each of these rational formulas propagates the largest component or constant error by at most a factor 100 plus \(1000\cdot2^{-p}\), by substitution using magnitudes below 3 and the indicated denominator bounds. The fixed derived constants in these formulas have errors below \(10^{20}\cdot2^{-p}\) (in particular form S and C directly from h and s). At most eight such maps or multiplications on any path give component errors below \(10^{38}\cdot2^{-p}\). The length correction `normed` multiplies by \((3-|z|^2)/2\), positive and preserving argument before rounding. For length \(1+d\) the corrected length is \(1-3d^2/2-d^3/2\). With \(|d|<2\cdot10^{38}\cdot2^{-p}\), this quadratic error plus the rounding of the correction is below \(100\cdot2^{-p}\) (products, sum and scaling on components bounded by 1.01). The local angular error is below \(10^{40}\cdot2^{-p}<B\), by the component bounds and lengths near 1.
* To propagate **angular** input errors, \(E'=1/D\) and \(f'=-2C/(C^2+1-S^2\cos H)\). These give \(|E'-1|\le e^\ell-1\) and \(|f'+1|\le C-1\). Put \(x=E'(a), y=E'(a'), z=f'(H)\). The R Jacobian rows are
\[
 (1+zx,-z),\qquad (y(1+zx)+x,-yz-1).
\]
The second row's first entry is \(1+(y-1)(1-x)+yx(1+z)\). For .05 use \(|x-1|,|y-1|<.052,\ |1+z|<.0013\), and for .08 use .084 and .0033 respectively. Entrywise absolute bounds with slack are therefore
\[
 \begin{pmatrix}.056&1.003\\1.006&.056\end{pmatrix},\qquad
 \begin{pmatrix}.095&1.006\\1.017&.095\end{pmatrix}.
\]
For reflection and the two reflected outputs of T use one or two factors \(e^\ell\), bounded by 1.055 and 1.114 for .05, 1.09 and 1.19 for .08. These are the positive recurrences in the programs with 1 added for fresh error. Each coefficient has slack exceeding .0001 over the needed bound, enough for binary64 evaluation of these sums of positive terms on multipliers at least 1 (relative error below \(10^{-14}\)). Thus the stated error bound follows by induction. In the runs the largest multipliers are below \(10^{251}\) and \(10^{88}\) respectively. This also justifies staying in the local ranges above, by applying the estimates in construction order. For tested H, before evaluating f use just the error in the two inputs and E. The .05 checks use positive sine and compare cosines; the .08 checks compare angles. The smallest reported margin exceeds \(10^{-7}\) in either comparison.
* Binary64 values used for the remaining tests are converted from the high-precision results. In the .08 code the sine and cosine polynomials of degrees 25 and 24 on \([-1.6,1.6]\) have error below \(10^{-13}\), including rounding. The Taylor remainder is below \(1.6^{25}/25!\) and in the nested evaluation each previous error is multiplied by at most \(2.56/(i(i-1))\), below .22 except at the last step, where it is below 1.29. Each local rounding contribution is below \(4\cdot10^{-15}\). Thus in both codes the displacements, D and rectangle tests have absolute errors below \(10^{-9}\) by the displayed formulas (divisors above .9, coordinates bounded by 3). Positive depths are obtained by multiplying or dividing by D with relative error below \(10^{-12}\) per step. Fewer than \(10^7\) such steps on any path give relative error below \(2\cdot10^{-5}\). The code checks a lower cut on inputs well above underflow. For comparisons to the **other** parent one can simply use the strict sign of the down displacement, independently of accumulated depth errors. All formal vertices are above the seeds' maximum by induction from the first move and the signs: the first cell is an R with the highest seed as a parent, and any cell not involving a new vertex would need an unused pair or edge of the seeds. For precision on this last point, the only remaining unused seed edge after that R is the second up ending at the highest seed. Any subsequent cell using only seeds therefore has the highest seed as a parent too.
* In particular, for the steep-side test the signs allow outward relaxation of X to \((0,.61)\) and Y to \((.79,\infty)\); positivity of X follows also from the cosine margin. The guard is strictly lower by the local ratio \(u>1.0001\) before rounding allowance. The minimum four-corner slack exceeds .14. The unguarded angle bounds have more than .004 radian slack to \(\alpha\). Extra consistency assertions such as comparing the two endpoint depths are diagnostics only.

## Outputs and contradiction

For .05, [high](../certificate/fast-high.txt) and [low](../certificate/fast-low.txt) give the following lines. Depth decreases with height.

```
maxerr 3.837e+250 margin 3.492e-06 boxmin 0.1715 guards 893529 bad 0
forced stage 669 count 136 depth 1.6592798133567e-140 1.7258913044665e-140

maxerr 1.15e+250 margin 1.606e-07 boxmin 0.1715 guards 897292 bad 0
forced stage 670 count 137 depth 1.7461792148219e-140 1.8254725063566e-140
```

In particular a stage 669 triangle has depth below \(1.67\cdot10^{-140}\) and a stage 670 triangle has depth above \(1.81\cdot10^{-140}\). For .08, [high](../certificate/cert-high.txt) and [low](../certificate/cert-low.txt) give

```
maxerr 4.53e+87 margin 1.034e-06 boxmin 0.146 guards 170831 bad 0
forced stage 209 count 133 depth 2.3192427046748e-44 2.5159662126602e-44

maxerr 7.486e+86 margin 1.661e-07 boxmin 0.1558 guards 170354 bad 0
forced stage 210 count 133 depth 2.6766020751852e-44 2.9434851233446e-44
```

Here one depth at stage 209 is below \(2.33\cdot10^{-44}\) and one at stage 210 above \(2.93\cdot10^{-44}\).

To apply the forcing argument it suffices that the supposed prefix reaches depth strictly below T, with \(T=10^{-140}\) and \(10^{-44}\) respectively. All dependencies of the indicated targets have greater depth than T. The circumference is below 1 by the three seed lengths (all seed depths are below 1.18). In a band of depths \([r,2r)\) the centers are separated by at least \(kr\) in the scaled plane, including copies. Disjoint disks of radius \(kr/2\) about them lie in a band of width \((1+k)r\). Area per period bounds their count by \(4(1+k)/(\pi k^2 r)<600/r\). Summing over \(r=2^iT, i\ge0\), gives fewer than \(1200/T\) centers. But the end fronts have \(F_{704}>10^{146}\) and \(F_{234}>10^{48}\) vertices respectively by Fibonacci recursion. This forces passage above the targets in either putative prefix.

The two forced triangles in each case occur in the opposite height order to that required by their labels. This contradiction proves the claims. Keeping the finite lists of cells and dependencies fixed, all conditions needed for the proof are strict continuous inequalities, so the contradictions persist on open neighborhoods. In particular a uniform threshold, if it exists, must be **strictly smaller** than .05.
