# Bellman's forest problem for right triangles, round 4

## Result

Let the hypotenuse be one. Write \(t=\min(\theta,\pi/2-\theta)\), \(k=\tan t,\ c=\cos t,\ s=\sin t,\ q=sc=k/(1+k^2)\). Write \(E_+\) for translations and rotations, and \(E_{\rm both}\) when reflected placements are also tested. Reflecting the entire problem shows that either choice of handedness for the forest gives the same \(E_+\).

**Theorem (computer-assisted).** The following prescriptions give exact values throughout the four requested gaps, including their endpoints. The direct proof covers the intervening short interval too. Each linked section is part of the proof. The common projection lemma is in [high.md](high.md), and the common interval root argument is in [overlap.md](overlap.md). Bracket endpoints throughout are rationals. Use either adjacent formula at a common switch.

|Convention|Closed range in k|Formula and proof, read in increasing k|
|---|---|---|
|Direct|.23321 to .34695|[Modes −1 through 5](direct.md)|
|Direct|.34695 to .4564164|[Modes 5 through 11](middle.md)|
|Direct|.4564164 to .5100242|[Modes 11 through 18](insert.md)|
|Direct|.5100242 to .51134|[Modes 18 through 21](bridge.md)|
|Both|.35274 to \(k_-\)|[Modes 3, 1, 0, 2 with positive sign](overlap.md)|
|Both|\(k_-\) to \(k_+\)|[Series (1)–(2)](central.md)|
|Both|\(k_+\) to .38026|[Modes 2, 0, 1, 3 with negative sign](overlap.md)|
|Both|.66156 to .9695|[C, P, W, Z](high.md)|

Here \(k_-\in(.363156988,.363156989)\) and \(k_+\in(.371504084,.371504085)\) are the respective zeros of \(\tan i\) on the mode 2 branches. The series holds on the entire closed interval [.36315,.37151]. The extra overlap establishes both joins without any delicate comparison between close numerical values.

### How to read the formulas

The direct answer is q times the total of a few point masses and integrals of constant densities on angular intervals, except in the last two modes where the formulas are written in original units. All integrals reduce to lengths of angular intervals or differences of sines and cosines. The equations determine the necessary sines, cosines, weights and segment lengths by algebraic operations and real roots. The proof selects roots by certified boxes. Any roots passing the stated construction and lower-bound checks give the same answer, since both bounds hold with equality. The code gives the equations in evaluation order. The small reflection formulas outside the series have the same structure, with an extra factor of two for the two hands.

For the larger reflection gap put \(R=k+1/k\). After a short initial circular-arc branch C, two polygonal answers occur before the final zigzag. In particular
\[
 P=\left(1+\left(\frac{\sqrt{4R^2-9}-R}{3}\right)^2\right)^{-1/2},
 \qquad Z=\frac{3}{\sqrt{9+k^2}} .
\]
For W put \(D=\sqrt{1+m^2}/(1+km)\) and \(Y=4/R+(m-4/R)D\). Then \(W=\sqrt{D^2+Y^2}\) at the unique stationary point for \(.10<m<.14\). The switches C to P, P to W, W to Z respectively lie in
\[
 (.662644564,.662644565),\quad
 (.711452419,.711452420),\quad
 (.966238253,.966238254).
\]
They are crossings of length functions for competing orders of traversal. P uses three segments and W uses four. [Selected paths at a common scale](paths4.svg) illustrate the difference.

For the central reflection range take the explicitly specified finite linear programs \(L_m\) in [central.md](central.md). Each term can equivalently be evaluated by a finite list of determinants, radicals and comparisons. With \(m_j=200\,2^j\), the formula and relative error certificate are
\[
 E_{\rm both}=2q\left[L_{200}
       -\sum_{j\ge0}(L_{m_j}-L_{m_{j+1}})\right],\qquad
 0\le\frac{2q L_{m_j}}{E_{\rm both}}-1\le\frac1{320000\,4^j}.
\]
All the differences are nonnegative. This is an exact, uniformly absolutely convergent series for the value. It also constructs minimizing paths as subsequential limits. There is no restriction on how often the active rotations exchange roles inside this interval.

### Direct switches

The table gives the lower endpoints of isolating brackets. Add \(10^{-7}\) for the first twelve rows and \(10^{-9}\) for rows 12–18. The last three upper endpoints are shown explicitly. The linked proofs specify the equations whose unique zeros inside these windows define the switches, and prove the compatibility of successive systems. The endpoints .34695, .4564164 and .5100242 used to divide the exposition are ordinary interior points of branches.

|Enter mode|Lower endpoint|Geometric event or change in weights|
|---:|---:|---|
|0|.2332126|Left arc opposite a right corner begins|
|1|.2477968|Right arc of scaled radius \(1/c\) ends|
|2|.2985671|Left terminal segment begins|
|3|.3245519|Right terminal segment begins|
|4|.3422306|Right unit arc ends|
|5|.3433567|Left unit arc ends|
|6|.3469502|First right unit arc begins|
|7|.3567654|Second left arc of radius \(1/s\) begins|
|8|.3653307|Second right unit arc begins|
|9|.4195069|Upper left arc ends|
|10|.4250244|Top segment begins|
|11|.4439978|First right unit arc ends|
|12|.456416557|Unit arc interrupts left arc|
|13|.468592032|One right corner splits into two|
|14|.468981974|Arc of radius \(1-s\) between corners begins|
|15|.473964466|Lower left arc of radius \(1/s\) ends|
|16|.485237014|Right unit arc ends|
|17|.487251767|Last left arc of radius \(1/s\) ends|
|18|.507226518|Right arc of radius \(1-s\) ends|
|19|.5100242134 to .5100242136|Right arc of radius \(1/c\) begins|
|20|.5112915219 to .5112915222|Left unit arc ends and a segment can be dropped|
|21|.5113345180 to .5113345182|Mass at \(\pi/2+t\) vanishes and another segment can be dropped|

At the last two transitions equality can be proved by identifying the same rotation weights without identifying the shapes. For the smaller reflection gap the six other changes have brackets of width \(10^{-7}\) starting at .3527468, .3604718, .3613042, .3731029, .3754944, .3802561. They are detailed in [overlap.md](overlap.md). These are changes of the prescription. No assertion of a singularity in the value function or uniqueness of the optimizer is necessary.


## Research record

### Computations and conjectures

I first varied the order in which a tour visits the extreme points of its hull. I used finite sets of rotation tests, looking for positive weights such that the vector sum at each allowed prefix of the tour stays in the unit disk. I approximated disk constraints by successively adding linear inequalities in directions where they were violated. Results from this stage are exploratory.

* [survey.log](experiments/survey.log) gives the initial numerical survey for both hands. For example the restricted test calculation at \(k=.69\) gave .956829 at a zero threshold. At \(k=.80\) it gave .966235 at zero and .957357 near seven degrees. The possibilities suggested by the active directions were a three-segment path with a parallelogram hull, and a symmetric W path with two bottom contacts. Optimizing the latter at .80 gave \(m=.11859387669\), length .95734711556 in [wprobe.log](experiments/wprobe.log). This led to the conjecture that these two paths intervene between C and Z. A fixed small test set by itself gives inadequate bounds at other thresholds.
* [direct2.log](experiments/direct2.log) and [direct3.log](experiments/direct3.log) give rotations and approximate masses multiplied by 1000 and 10000, respectively. For instance at 14 degrees the rotations 0 and 194 had weights about .306 and .052, with angular bands near 222–241 and 108–117 degrees. At 19.5 degrees an additional band was visible around 214 degrees. The conjecture was to use isolated weights at bottom contacts and angular densities on the other active bands. A unit angular density turns a unit cumulative vector along the circle. When the impulse comes from the other side with coefficient s, the required density is \(1/s\). Simultaneous contributions led to the \(1-s\) arcs. I continued each system until a weight, length or angular separation reached zero, or a previously slack test became tight.
* For both hands near twenty degrees I first tried to join the outer solutions by adding one unit arc, as in mode 2. The parameter i reaches zero on both sides and the ordering argument ceases to work beyond those points. The [central probe](experiments/center.log) at .3673 gave half mass 1.0779527007 and smoothed densities about .74 on **both** sides of the central direction. This suggested retaining both families of contacts on a symmetric grid. The useful change of variable was the tangent of the angle difference. It makes the maximum projected force a sum of piecewise linear functions, so grid refinement gives a rigorous quadratic error bound.

### Proof strategy and independent check

For each orientation the obstruction to fitting is one linear inequality in the three supports. Use a shortest tour of the extreme points of a finite sample for the lower bound. Noncrossing puts the assigned forces in intervals in angular order. Summation by parts turns a bound on the norm of each interval sum into a lower bound on length. This step handles arbitrary rectifiable curves. The proof does not assume that an optimizer is symmetric, convex, or of any particular traversal order.

For the arc formulas solve the equalities suggested by this bound, construct the corresponding curve and verify all its rotation tests. The weighted sum then equals the length because the cumulative forces are the unit tangents. For the larger reflection gap there are different orders giving sharp bounds. The analysis of almost equal angular thresholds in [high.md](high.md) is needed to allow the W path to win over an interval. For the series, finite convex duality gives the sharp value in the limit. The uniform estimates show that the other rotations and the other traversal orders cannot change this limit.

As an independent numerical check I reconstructed the paths by coordinates and used chords for circular arcs, 480 per arc, testing support at 2400 equally spaced rotations and repeating the first rotation. For each reflection example I also tested the mirror. All 35 cases passed the floating tolerances in [examples4.py](examples4.py). The worst minimum support printed was .999999932. Inscribed chords slightly shorten the path. This check and the drawing play no part in the proof.

Here are selected outward enclosures. The integer endpoints in [examples4.log](examples4.log) and [series4.log](series4.log) have scale \(10^{-15}\). For the central example the mesh is \(1/800\).

|Convention|k|Lower bound|Upper bound|
|---|---:|---:|---:|
|Direct|.24|.481136795228290|.481136795326266|
|Direct|.31|.599177281886252|.599177282009316|
|Direct|.40|.733292392269771|.733292392637643|
|Direct|.471|.820898018132410|.820898021039767|
|Direct|.51131|.862056882798508|.862056882814102|
|Both|.358|.683438014930927|.683438014983866|
|Both|.3673|.697733225497719|.697733361773812|
|Both|.374|.707846755728821|.707846755764466|
|Both|.662|.951320691272698|.951320691296806|
|Both|.69|.956828836246818|.956828836246822|
|Both|.80|.957347115556202|.957347115562076|
|Both|.968|.951684695683905|.951684695683908|

## Reproduction

From this directory, with Python 3, NumPy and SciPy and assertions enabled, run

~~~sh
sh verify.sh
export PYTHONPATH=round3:.
python3 -B examples4.py
python3 -B series4.py 0.3673 800
~~~

> **Erratum (1 January 2027).** These commands do not verify the strip \(k\in[.661,.714]\), \(f\in[0,.012]\) of case C: `local.py` checks an erroneous coefficient there (see the erratum in [high.md](high.md), "Small f in case C"). The proof of that strip is the repaired measure in `verify/independent/rt4_high_smallf.py`, run by `zsh run_all.sh rt4_high_smallf` in `verify/independent`.

I ran this with Python 3.14.3, NumPy 2.5.3 and SciPy 1.18.1. The first command verifies the proof, except the case C small-f strip named in the erratum above, including the sample series enclosures. For that strip run the repaired certificate: **cd ../../independent && zsh run_all.sh rt4_high_smallf** (from the release folder `verify/certificates/RT4`). The second Python program above evaluates just one central example. The [full log](verified.log) ends with “Central series checks passed”. Some useful counts are 1818, 43, 33, 6 accepted Bernstein boxes for the four general high-k cases A,B,C,E, 2306 intervals for the main part of direct mode 18, 166 intervals for the central weight certificates and 237 boxes for the extra rotation checks there. The counts exclude separately handled cases. For the research probes use the same environment and run, for example, **python3 -B experiments/survey.py**, **python3 -B wprobe.py**, **python3 -B experiments/direct2.py**, **python3 -B experiments/direct3.py**, **python3 -B experiments/centerprobe.py**. The directory experiments/trials contains superseded runs during development, including failed trials.

|Proof part|Verification entry points in verify.sh|
|---|---|
|High reflection|high.py, local.py (not the case C small-f strip: see the erratum above), cert.py EBCA|
|Outer small reflection|switch.py, runover.py, meeting.py|
|Direct|dswitch.py, drun.py, nrun.py, irun.py, bcheck.py, ucheck.py|
|Central reflection|events.py, central.py, series4.py|

The five JSON tables supply candidate weights, with all inequalities rechecked. Floating solvers also propose centers, approximate inverses and weights. The proofs use the integer checks after these proposals. Different solver versions may propose different centers. The arithmetical rules, bisections, interpolation bounds, switch tests and certificate formats are given in the proof sections. The verification uses some routines in round1 and round3, including arithmetic, elementary support checks, and enumeration of permitted intervals. Their mathematical content is derived here and the checks are run on the required ranges. There is no appeal to a prior optimality assertion.

## Scope and remaining questions

There is no uncovered k in the four requested ranges. Combining this theorem with the ranges **reported** for earlier rounds would cover the whole family. I did not independently audit all earlier results outside these ranges. I found no error in the earlier results used here.

I did not obtain a finite arc description of all optimal paths between \(k_-\) and \(k_+\), or prove how many times their contact patterns change. The series gives the value throughout that interval regardless of the pattern. To pursue a finite description I would study the equality set of the limiting inequality (1) in central.md, separating open intervals where both reflected constraints are tight from intervals where only one is tight. On a two-sided tight interval the two density equations have the constant solution \(1/(1+s)\) in angular coordinates. Controlling the boundaries and ruling out accumulation of such intervals remains open here.

