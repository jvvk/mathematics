# Bellman escape lengths for right triangles, round 3

Let the hypotenuse be one. Write \(t\) for the smaller acute angle in radians, \(k=\tan t\), \(s=\sin t,c=\cos t,q=sc\). The direct value allows translations and rotations. The both value also allows reflections of the path. The results below are partial. All decimal endpoints in the range column are exact rationals.

## Theorem

The following are the exact lengths on the indicated intervals. Each linked proof defines its own auxiliary parameters by algebraic equations with root selection and gives the path and matching lower bound. Start with the [projection principle](thin.md) for every case. Angles in the formulas are in radians. The lengths in this table are in units of the hypotenuse.

|Motions|Range of k|Length|Definitions and proof|
|---|---|---|---|
|Direct|\((0,.23321]\)|\(q[p+j+B-A+(A-H)/c+a-d+(b-a)/c]\)|[D0, D1](thin.md)|
|Direct|\([.34336,.34695]\)|\(q[p+z+J+(b-a)/s]\)|[One left arc](band.md)|
|Direct|\([.51134,.5203]\)|\(p+c\cos\gamma+s(\beta-\alpha)\)|[One right arc](slope.md)|
|Both|\((0,.35274]\)|\(2q(p+J+b-d)\)|[S](thin.md) with \(J=0\), then [0–3](middle.md)|
|Both|\([.38026,k_{45}]\)|\(2q(p+J+b-d)\)|[4](middle.md)|
|Both|\([k_{45},k_{56}]\)|\(2q[p+J+j-d+(b-a)/c]\)|[5](middle.md)|
|Both|\([k_{56},k_{78}]\)|\(2q[p+J+(b-a)/c]\)|[6–7](middle.md)|
|Both|\([k_{78},.46822]\) and \([.627,.66156]\)|\(2[p+cA+s(b-a)]\)|[Two cap cases](caps.md)|
|Both|\([.9695,1]\)|\(3/\sqrt{9+k^2}\)|[Three equal segments](high.md)|

![Examples of shortest escape paths with circular portions in orange](paths.svg)

The panels are individually scaled. The close-up two-radius construction in mode 5 has very short arcs. The plot is illustrative. Regenerate with `python3 -B examples.py > paths.svg`.

**Thin limit.** In both conventions
\[
 E_i(t)=Ct+B_2t^2+D_i t^3+O(t^4).
\]
Use the acute solution \(x=\tan(d/2),\ 2x\sin b=1,\ 2\cos b=\cos d\), unique since the last left side increases with x and the right side decreases. Then
\[
 C=2(\sin d+b-d),\qquad B_2=2(\cos d-3+\sqrt{1+9x^2}).
\]
The common leading coefficient lies between 2.278291641435 and 2.278291641445. The quadratic coefficient is about −1.14094646. The two lengths first differ at **third order**, with \(.47346696<D_{\rm both}-D_{\rm direct}<.47346699\). See [the derivation](thin.md) and [series bounds](series.log).

## Changes of form

Numerical locations below are rounded. The links in the theorem give the defining equations, rational brackets and proofs of which branch applies. No change of form is asserted at a cutoff of a verified interval.

|Motions|k approximately|What changes as k increases|
|---|---:|---|
|Direct|.0558097023|The first arc on the left contracts to a point.|
|Direct|.52026165|The additional left segment shrinks to zero.|
|Both|.27827583|The last straight segment splits at a corner.|
|Both|.28625583|The test with the shortest normal pointing down becomes tight.|
|Both|.34719009|The second unit arc vanishes on each half.|
|Both|.404206923|A lower arc of scaled radius \(1/c\) appears.|
|Both|.406680923|The upper unit arc vanishes.|
|Both|.46789913|A horizontal segment starts at the top.|
|Both|.46821319246|The isolated test with P down gives way to the test with Q down.|

## Computation and conjecture

I used the supplied hull-order idea, testing small angles on discrete sets of rotations. For example the direct grid search in [small.py](experiments/small.py) in the case with both t late gave the following objective values from [small.log](experiments/small.log). These floating-point searches guided the conjecture. They do not certify the answer.

|t in degrees|1|3|5|8|10|15|19|
|---|---:|---:|---:|---:|---:|---:|---:|
|Grid objective|.03941887|.11624510|.19051075|.29741756|.36591680|.52942833|.65327588|

I conjectured that short paths in the thin regime follow common tangents and circular arcs about centers determined by the endpoint and top positions. The hint was the nearly constant weight per degree on runs of active rotations. For example at 19 degrees the [finer search](experiments/dmid.log) gives weights around .0083 per half degree on one band. This is close to \(c\pi/360\), the mass from a scaled density \(1/s\). Integrating rotating forces gives a unit tangent along the corresponding circle. A point mass can join two different unit directions at a corner. I used these conditions first to find candidate paths, then separately verified the support tests for escape and the norm bounds for arbitrary hull orders. The proofs establish this conjecture in the cases above without any uniqueness claim about optimizers.

Here are sample values from [audit.log](audit.log), rounded. The audit evaluates path lengths and test masses separately at the same approximate roots. The finite certificates are separate.

|k|Direct|Both|
|---:|---:|---:|
|.05|.11104381192|.11109941436|
|.10|.21630835064|.21672720757|
|.20|.40968977575|.41259316610|
|.345|.65430657408| |
|.405| |.75234429706|
|.468216| |.83475176378|
|.516|.86543370360| |
|.64| |.94244219566|

## Reproducibility

Run **sh verify.sh** here with Python 3, NumPy and SciPy. The [combined output](verified.log) ends in “All checks passed”. Integer bounds in values and series are in units of \(10^{-15}\). The zero rows in values give C. The block extend verifies six last endpoint refinements in millionths. For example, 232000 233210 97 denotes 97 accepted closed boxes covering \([.232,.23321]\). The last audit block uses floating points only for cross-checking.

The proofs use exact integer arithmetic for the inequalities, including interval bounds for radicals and small arctangents. The floating solvers provide centers, matrices and trial weights. The programs must then certify them independently. The elementary interval operations from round1/verify.py are explained in thin.md. The contraction and switch tests are explained in middle.md, the two-variable polynomial bounds in high.md. The code checks finite inequalities, while the reduction to these inequalities, the continuum of rotations and passage to arbitrary rectifiable curves are proved in the text. This is a computer-assisted proof, without formal proof assistant verification.

[explore.py](explore.py) adapts the earlier discrete optimization approach. The experiments directory contains working notes and preliminary searches, including unsuccessful shapes and superseded logs. Run exploratory files from this directory with e.g. `PYTHONPATH=. python3 -B experiments/small.py`. No experimental log is a premise. The results here do not assume an earlier round's theorem. I found no specific error in the earlier results I used for guidance. I did not audit all earlier claims.

## Remaining gaps in the requested ranges

* **Direct** \((.23321,.34336)\cup(.34695,.51134)\).
* **Both** \((.35274,.38026)\cup(.66156,.9695)\).

The following are obstructions to these proofs, with no claim that they are exact phase boundaries.

* In D1 the inequality \(d+H>\pi/2+t\) needed to separate the two angle ranges fails just beyond the verified interval. At the upper end of the isolated left-arc interval the N test at C becomes a problem. At the lower end of the right-arc interval the right suffix after deleting t approaches unit norm. I would let a new corner form there and work back toward the middle using the active rotations of [dmid.py](experiments/dmid.py).
* For reflections near 20 degrees the second and third rows in the mode 3 proof change order. Mode 4 requires them in the opposite order. The [fine grid](experiments/close.log) suggests partly overlapping densities. I would solve the two coupled support equalities on the overlap, allowing both contact points to move. Treating one as a fixed corner did not suffice.
* In the larger reflection gap a competing tour can visit a bottom vertex early. My bounds for that order are insufficient to extend the cap or the equal zigzag across the gap. I would keep both early-angle thresholds as variables, as in the exploratory [pair search](experiments/pair.py), and recover a candidate tour from the simultaneous unit prefix sums. I have no proved formula there.
