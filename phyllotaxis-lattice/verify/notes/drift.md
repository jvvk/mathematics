> **Working note** (Codex, checked by Claude): Part I: fixed-stage phase (Theorem C); Part II: certificate and error analysis for h = 1/50 (Theorem B); Part III: conditional drift estimate (unproved), round 3. The paper is the authoritative statement. File names here refer to the proof-round folders; in this release the programs and their outputs are in `verify/certificate/` (`cert.cpp`, `fast.cpp`, `cert3.cpp`; outputs `cert-*.txt`, `fast-*.txt`, `cert3-high.txt` = `proof50hi.txt`, `cert3-low.txt` = `proof50lo.txt`), `verify/phase/` and `verify/drift/`.

# A rotating phase in the small-rate limit and a finite obstruction

The seed here obeys the diameter law, with $\beta=9/20$ radians and $h=-c>0$. Write $Y=-\log(t/t_{\rm top\ seed})$. A range in Y is also a range in log diameter. I use the front, triangle tie convention, hyperbolic geometry and ordered labels proved in [finite.md](finite.md), and the forcing lemma proved in [forcing.md](forcing.md). The two parts below are independent. **Neither proves a uniform long-time drift.**

## I. Fixed-stage asymptotics

Let $W_j$ be the range of Y over the tops of the triangles of stage j. Then
\[
 \liminf_{h\downarrow0} W_3/h\ \le\ 2\sqrt3/7
 \quad <\quad \sqrt3/2\ \le\ \limsup_{h\downarrow0} W_3/h .
\]
In fact both displayed numbers are subsequential limits. This is one obstruction to differentiating the profile at zero.

### The cut and its relation to actual placements

Throughout Part I the number of stages is **fixed**, and h can be taken as small as needed for the finite theorem. At the start of each stage orient the chain to have m downs and n ups, initially $(1,2)$. Swap adjacent DU by R whenever $H<2\alpha$, until no such pair remains. This is the cut. Split every U by T, then reflect and reverse, obtaining $(n,m+n)$. Here $H$ is the upper geodesic angle at a notch, $\alpha$ the equilateral angle. Write $K=2\sum w_i$ where $w_i=\arcsin((h/2)\cos\theta_i)$ for the signed chord direction $\theta_i$. Use the lifted labels z in finite.md. They increase by K per period. The joint rule there gives $z_U-z_D=H$ at a notch. At the cut the merged list
\[
                   z_D,\qquad z_U-2\alpha
\]
is ordered in the word. This follows for DU from the stopping condition, for UD from the cross bound in finite.md, and within either family from order. Swapping must terminate since each swap increases K by at least a positive multiple of $h^2$ while K is bounded. All splits are legal local moves. Work along each run of U's from the left. The first has the required hinge. Each subsequent one follows a new D with label equal to the preceding pre-split U label minus $2\alpha$, while the tail gained $\gamma=\pi-3\alpha>0$. Thus its hinge is also sufficient.

These triangles agree as a set with the actual triangles through the fixed stage limit. Here are details to justify changing the order. In fixed physical orientation mark each edge by its scheduled split number as in forcing.md. A notch uses two edges. If its hinge is below threshold the rewrite is R, preserving the labels of the two signs. Otherwise it splits the edge with smaller scheduled number. Indeed in the stage orientation a steep X cannot be chosen for T by finite.md, and an ordinary U has number j against $j+1$ for D. The output labels are determined by that number and orientation. These rewrites use only the two edges. Distinct notches have disjoint edge sets, and rewrites there commute, even when the two notches share an unchanged endpoint. Use the actual finite path through the desired last stage. Move each prescribed rewrite in turn to the beginning of the remaining path. Until the first rewrite touching either of its two edges, the notch persists unchanged, and that first rewrite must be at this very notch, since neither edge can participate in another notch. Such a rewrite exists because one of the two edges carries the current stage number and the final path has no label that small. Commute it past the intervening disjoint rewrites. The path so reordered need only be a sequence of local rewrites, with the very same terminal chain. This proves the claim by induction, since the prescribed splits already exhaust the counts at those stages.

### A phase calculation over many swaps

Put
\[
 L(H)=\sqrt{m^2+n^2-2mn\cos H},\quad
 H_*=2\pi/3,\quad T=L(H_*),\quad
 J'(L(H))=1/\sin H .
\]
Use the increasing branch $0<H<\pi$. Write $H_0=\pi-\beta-\arcsin(2\sin\beta)$ for the first stage, $H_0=\pi/3$ thereafter, and $L_0=L(H_0)$. Define
\[
 I=J(T)-J(L_0)=mn\int_{\pi/3}^{\pi-H_0}
       \frac{dx}{\sqrt{m^2+n^2+2mn\cos x}} .
\]
All implicit error constants below may depend on the stage.

During the pure swaps, with bars denoting separate arithmetic means, put $H_c=\pi+\bar\theta_D-\bar\theta_U$ and $l=K/h$. The label order within a period and $K=O(h)$ give individual angular deviations $O(h)$ within each family by the z formula. Vertical closure gives $\sum\sin\theta_i=O(h)$ since depths differ by relative $O(h)$. Consequently
\[
 l=\sum\cos\theta_i+O(h^2)=\left|\sum e^{i\theta_i}\right|+O(h^2)
 =L(H_c)+O(h^2).
\]
The real sum is bounded away from zero by the finite theorem. The last equality uses cancellation of the linear angular deviations within each family. All angles $H_c$ stay in a compact subinterval of $(0,\pi)$ by the cross bounds (compare both orders in a period).

For each D take **each** U once in the next period to its right. Denote the corresponding forward label difference by $H_{ij}$. From the definition of z it is $\pi+\theta_{D_i}-\theta_{U_j}$ plus the distance from midpoint to midpoint on a circle of consecutive intervals of lengths $2w_i$. Thus
\[
 \frac1{mn}\sum H_{ij}=H_c+K/2+O(h^2).
\]
Indeed lengths within each family differ by $O(h^2)$. For equal lengths within each family each endpoint contributes half its interval, and for each unordered pair of D's and fixed U exactly one D is inside the other's forward arc to U. The analogous count holds for pairs of U's. This gives half the circumference on average.

Organize the swaps in laps of $mn$ crossings. A lap crosses exactly these forward pairs once. To see schedulability ignoring the hinge test, use increasing initial word distance on the lift, with periodic copies together. Every intervening U has then crossed the left D and every intervening D has crossed the right U. No outside edge can enter the interval since D's move only right, U's only left, and order within a family is unchanged. At the end each D has advanced n slots, each U retreated m, restoring the word up to rotation. Stop this schedule at the first failed hinge and finish by any eligible swaps. During a lap each scheduled hinge at crossing equals the initial $H_{ij}+O(h^2)$, since a swap translates either label by $O(h^2)$ beyond the permutation, using the right-tail rule of finite.md on the lift. Here and below one may anchor the lift to the left of the bounded block being compared.

In fact the individual K increment is $2\delta=h^2\sin H+O(h^4)$ by the half-angle formula for f in finite.md and $\cosh\ell=1+h^2/2+O(h^4)$. Thus one complete lap gives
\[
 \Delta l=mn h\sin(H_c+hl/2)+O(h^3),
 \qquad \Delta J=mn h+O(h^3).
\]
For the first identity average the sine by Taylor's formula, as all deviations from the mean are $O(h)$. For the second, $L'(H_c)=mn\sin H_c/L(H_c)$, so $L^{-1}(l+\Delta l/2)=H_c+hl/2+O(h^2)$. Apply midpoint quadrature to $J'$. This midpoint term matters for the phase.

There are $O(1/h)$ laps at most. After the first failed hinge $H_c\ge H_*-O(h)$, and at every pure front $H_c\le H_*+O(h)$ by the U-before-D cross bound on nearby lifts. Thus only $O(1)$ more swaps are possible by the K increment bound. Each swap in the incomplete lap and remainder gives $\Delta J=h+O(h^2)$, since its hinge differs from $H_c$ by $O(h)$. Writing R for the total swap count gives
\[
             J(l_{\rm cut})-J(l_{\rm start})=Rh+O(h^2).                 \tag{1}
\]
Also each cyclic gap of consecutive D labels increases by $(K_{\rm cut}-K_{\rm start})/m+O(h^2)$, and similarly for U with divisor n. Indeed only swaps involving the two endpoints can change a D gap, each adding $\delta$ by the label rule. The two endpoints each participate n times per lap and all $\delta$ in a lap differ by $O(h^3)$. For a singleton family count both copies. The incomplete part costs $O(h^2)$.

### Recovering the word without tracing the swaps

At the cut let P be the sum over all forward pairs of their **adjusted** label distances $(H_{ij}-2\alpha)/K$, taking the forward order in the word also at equality. Write $A=P-mn/2$. The mean formula and $H_c=H_*+O(h)$ imply
\[
 J(l_{\rm cut})=J(T)+h A+O(h^2),
\]
since $H_c-H_*=KA/(mn)+O(h^2)$ and $(J\circ L)'(H_*)=mn/T$.

Initially $l_{\rm start}=L_0+O(h^2)$ by the seed formulas. At a subsequent start $L_0$ equals the preceding T. Each of the $n_{\rm old}$ splits adds $\gamma=\sqrt3 h^2/4+O(h^4)$ to K by the equilateral cosine formula. Since $\sin(\pi/3)=\sin(2\pi/3)$,
\[
 R= I/h + A-A_0+O(h),\qquad
 A_0=0\text{ initially},\qquad A_0=A_{\rm old}+n_{\rm old}/2\text{ otherwise}.       \tag{2}
\]

The following algorithm uses circle positions in units of h. From the second stage onward the common origin can be chosen in any positive gap of the preceding cut. It gives the leading cut word at each fixed stage whenever the limiting merged gaps are positive. More precisely take any sequence $1/h\to\infty$ with convergent phases $I/(mnh)$ modulo one for the finite list of stages. Use their limits in the algorithm.

* Initially use $d=(0),u=(0,\cos\beta)$, recording the within-family spacings, and $b=1/2$. Subsequently take the previous merged list in reverse order with positions negated. All points give u's and just the old U's give d's. At a doubled point put u before d. Set $b=(\bar u-\bar d)/L_0$ in these lifts.
* Add $i(T-L_0)/m$ to $d_i$ and $i(T-L_0)/n$ to $u_i$, indexing from zero. Translate the entire u list so that
\[
                 (\bar u-\bar d)/T=b-I/(mnh)\pmod 1.                \tag{3}
\]
  Merge modulo T. A common translation is immaterial. Moving the starting origin past a u moves that first entry to the end by adding $L_0$ to it and changes b by $1/n$. After the gap update this corresponds to moving the first output u by a full T to the end, up to common translation. For d the same argument changes b by $-1/m$.

For verification, choose the starting copies in one word and track them on the lift. Write B for the number of pairs with U before D in that starting word. At the end P is the sum of all plain adjusted differences of the tracked copies divided by K, plus $B+R$. At the start the forward-copy adjustment is B, and every crossing increases the needed U copy index for one pair by one. Hence by (2) the normalized difference of means is $1/2+(A_0-B)/(mn)-I/(mnh)+O(h)$. Initially $B=0$ using the seed word DUU. The U spacing is $2w_U/h=\cos\beta+O(h^2)$ in scaled units. At subsequent starts this constant part is exactly b to leading order. Indeed reflection negates labels up to translation, and splitting gives $z_X=z_U-\alpha$, $z_{D,\rm new}=z_U-2\alpha$ before reflection, up to preceding tail gains $O(h^2)$. Subtract $\alpha$ from reflected U labels to align the two families. This gives precisely the reversed negated positions described above after division by h, up to translation and $O(h)$. Their normalized forward sum equals the old P plus $n_{\rm old}(n_{\rm old}+1)/2$ to leading order. Old D versus old U contributes the old P by reversal and exchange, two distinct old U's contribute one per unordered pair, and each doubled point contributes one since u precedes d. Subtracting $mn/2$ gives $A_0$. This proves (3). The gap calculation following (1) proves the within-family rule, including the closing gap. Positive limiting merged gaps make the resulting cyclic order stable, proving the algorithm by induction.

Finally form a walk with increments m at U and $-n$ at D. If Q is the range of the walk **just before U steps**, then along the sequence
\[
                  W_j/h\longrightarrow Q\sqrt3/(2T).                \tag{4}
\]
In fact the stage-cut mean directions are separated by $\pi/3+O(h)$ and their vector sum with multiplicities is horizontal up to $O(h)$. Their sines are $m\sqrt3/(2T)$ and $-n\sqrt3/(2T)$ up to $O(h)$, by taking cross products with that sum. An edge gives $\Delta Y=h\sin\theta+O(h^2)$ and the rise to a triangle top from its left endpoint is common up to $O(h^2)$, by the T formula. This proves (4).

### Two verified subsequences

Use the phases given by $1/h=5000$ and 10000 **as target points on the four-dimensional torus**. Each is a limit along some $1/h\to\infty$. Indeed for the vector of four frequencies $v_j=I_j/(m_jn_j)$, pigeonhole among $0,v,\ldots,M^4v$ modulo one in $M^4$ equal cubes gives an integer $q>0$ with $qv$ within $1/M$ of integers in every coordinate. Either these q are unbounded along a subsequence or a fixed q gives exact recurrence and we can use multiples. Add these return times to the desired target time. No independence of the integrals is needed.

Replay with Python 3 and assertions enabled.

```sh
cd ../phase && python3 phase_bound.py && python3 check_phase.py
```

[Source](../phase/phase_bound.py) and its integer interval output (asserted by [check_phase.py](../phase/check_phase.py)) give the following limiting words, with every cyclic gap above $1/20$ in the algorithm's units.

|target time|cut 1|cut 2|cut 3|Q at 3|
|---:|---|---|---|---:|
|5000|DUU|UDUUD|UDUUDUDU|4|
|10000|DUU|UDUDU|UUDDUUUD|7|

Here $T=7$ in the third stage, proving the two limits by (4). For an audit of the computation, intervals have endpoints in $10^{-30}\mathbb Z$, with integer floor and ceiling for products and positive reciprocals, integer square root rounded outwards, and exact addition. The Machin formula for $\pi$ (by the tangent addition law) uses 20 terms and the first omitted term. On $[0,2]$ the sine and cosine remainders after 20 terms are bounded by $2^{40}/40!$. Bisection verifies the sine bracket on $[0,1.5]$. For the integral use $v=m^2+n^2$, $r=-2mn/v$ and integrate
\[
 (1-r\cos x)^{-1/2}=\sum_{j=0}^{60} c_j\cos^j x+\text{remainder},
 \quad c_0=1,\quad c_{j+1}=c_j r(2j+1)/(2j+2).
\]
Since $|\cos x|\le1/2$ and $|c_j|\le1$, the integrated remainder is at most $2\cdot 2^{-60}$ before the factor $mn/\sqrt v$. The integrals of cosine powers follow by integrating the derivative of $\sin x\cos^{j-1}x$. The modular reduction checks its integer choice by inclusion in $[0,T)$, and all adjacent comparisons are certified by the gap assertions.

**Scope.** In particular the first-order spread need not even increase at every early step. The same interval run verifies $Q=7$ at cut 4 for both target times. Along the second sequence $W_3/h\to\sqrt3/2$ while $W_4/h\to7\sqrt3/(2\sqrt{129})<\sqrt3/2$. This rules out a positive one-step lower bound starting at stage 3, of any power, for all small h. It leaves open an eventual or averaged bound. The error constants in (1) already depend on the number of crossings in a lap. At large stages a whole lap need no longer fit into the pure phase. Extrapolating (3) or (4) to polynomially many stages in $1/h$ is unjustified.

## II. A computer-assisted bound at $h=1/50$

**Theorem.** The seed cannot complete 1430 consecutive sequential Fibonacci transitions. This is an upper bound on the first failed transition. The witness compares stages 1399 and 1400. It does not determine the first failure or prove the existence of a pentagon.

### Reproduction

Run from `verify/certificate`, with assertions, MPFR, GMP and binary64 arithmetic, without fast math or the TEST macro. [Source](../certificate/cert3.cpp), [high output](../certificate/cert3-high.txt), [low output](../certificate/cert3-low.txt).

```sh
cd ../certificate
CUTOFF=674 sh run_cert.sh cert3.cpp Y 1399 1400 900 50 50 2048   # runs ./cert3 1400 ±1 900 50 50 2048
```

The arguments are target stage, sign, retained width, padding, denominator of h and MPFR precision in bits. The recorded build uses clang++ and Homebrew's include and library paths. The command runs the upward and downward patches and checks them with `check_cert.py`. Their relevant lines are

```
shift 1600 maxerr 2.819e+26 margin 4.823e-09 boxmin 0.1724 guards 11625081 bad 0
forced stage 1399 count 344 Y 673.01169319049 673.0358429328

shift 1600 maxerr 2.523e+26 margin 4.179e-08 boxmin 0.1724 guards 11626873 bad 0
forced stage 1400 count 342 Y 672.98708128588 673.00989798812
```

### Why the tested cells suffice

Use the geometric and stage certification lemmas of [forcing.md](forcing.md), sections “Geometry and the necessary order of events” through “How to certify the stage number”. Their bounds hold here. In particular $\ell<.021$, $1.045<\alpha<1.048$, $s=\sqrt{1-h^2/4}$, $k=h/s$, the initial period exceeds $1.7k$ by the up chords, and copies clear each proposed top. The following is the application in detail.

Assume the 1430-stage prefix exists. Its heights are nondecreasing. Consider the finite lists generated from the cyclic seed, later truncated to open chains. They are formal cells, with no claim that the actual history visits a cut. On each performed R the included angle lies strictly between $\alpha$ and $2\alpha$. On T we take the upper equilateral triangle, and after all T's read the chain reflected and reversed. The extra stage allows guard construction. The routine `known` accepts a nonseed only after both parents and any required guard have been accepted. It marks a cycle as failure. The index 0 in a guard slot denotes no additional condition, since it is a seed. The search criterion, decisions to omit swaps and window choice need no precision guarantee.

For each accepted top V the two lower parents cover the downward rays between them, and all exterior rays on sides with downward angle below $\alpha$, in the sense of the forcing lemma. For R the left ray is shallow, for T the right ray is shallow. An R right ray of sine magnitude over .86, and every T left ray, require a guard. At a later formal R on V,A,Z the descending edge VA of the flagged side is still present, possibly reflected. Indeed at V's creation there is just one flagged side. An edge descending from V can only have been created at V, and the R left ray has sine below .859 while T's right has magnitude below .859. The test requires magnitude over .8599 on VA. The R angle gives $d_{\mathbb H}(V,Z)>\ell$. The code checks the guard is lower and checks the four corners of the steep-side rectangle of forcing.md. This covers the remaining rays. Thus no other earlier center can obstruct V if its dependencies occur, and passing strictly above V forces it by lowest placement.

Induct on the accepted dependencies of the two targets. All are lower, so passage above the targets suffices throughout. The same two parents force the move type and labels. For R they are farther apart than contact, and the other circle intersection is the uniquely specified bottom. For T their edge survives while both endpoints survive unless already split at this very apex. Input edges are known by their higher endpoints or the seed. This is the stage certification argument of forcing.md, including the fact that the labels follow the signs through swaps and split to the next two numbers at T. No assumption on computed cells outside the dependency trees enters.

### Numerical bounds

The changes from [fast.cpp](../certificate/fast.cpp) concern h, precision, angular error scaling, log depth and patch selection. The unit-vector formulas and normalization are unchanged. Here are explicit bounds, using correctly rounded MPFR operations at $p=2048$ and round-to-nearest binary64.

1. Use $B=2^{-1900}$ as fresh angular allowance. The local estimates of forcing.md for the vector code apply with $10^{41}2^{-p}<B$. To detail the constants, the seed formulas have magnitudes below 50, inverse sine arguments below .90 in modulus and square root arguments above .99. The one division by h has reciprocal 50, so even using $10^{12}2^{-p}$ for the error in the up log rise and allowing $10^{17}2^{-p}$ in the down arcsine argument suffices by the product rule. The initial angles and fixed vector constants are within $10^{20}2^{-p}$. Here $D=C+S\sin a>.97$ with $C=\cosh\ell,S=\sinh\ell$. The denominator of the f formula is at least 2 on exact unit inputs. As in forcing.md, starting from the stored arguments, complex multiplication, E and f each propagate component or constant errors by at most a factor 100 plus $1000\cdot2^{-p}$, using the denominators above .94 and 1.99 and intermediate mathematical magnitudes below 3. There are at most eight such maps along a path. Thus raw component errors are below $10^{38}2^{-p}$. The correction by $(3-|z|^2)/2$ leaves the exact argument invariant and changes radial error d to $-3d^2/2-d^3/2$. The rounded length error is below $100\cdot2^{-p}$ as in the round-two estimate, closing the induction. This leaves ample room for conversion to angular error.
2. An edge represents angular error at most $B\,2^{\rm shift}\,\mathtt{err}$. For R put $x=E'(a),y=E'(a'),z=f'(H)$. From the formulas in forcing.md, $|x-1|,|y-1|<.02021$ and $|z+1|<.000201$. The absolute Jacobian is bounded entrywise by
\[
 \left|\begin{matrix}1+zx&-z\\1+(y-1)(1-x)+yx(1+z)&-yz-1\end{matrix}\right|_{\rm entrywise}
 \le \begin{pmatrix}.022&1.0006\\1.001&.022\end{pmatrix}.
\]
   For E after reflection use 1.022 and for two E's in a reflected split use 1.043. All coefficients have slack above $10^{-4}$, absorbing relative error below $10^{-14}$ in the short positive binary64 sums, including the added 1 for fresh error. When rescaling, divide by $2^{100}$ exactly, round multipliers up to at least one and add 100 to shift. The tracked maximum includes all updates before trimming. At the end of each stage it is below $2^{110}$ after rescaling, and shift never exceeds 1600. Thus even within each stage the unscaled multiplier is below $2^{1710}$ (a rescaling preserves the product for the maximum). Argument error is below $2^{-190}$. These a posteriori bounds apply by induction, first checking H on input directions, then the update. For H the positive sine and minimum cosine margin above $4\cdot10^{-9}$ easily absorb input and binary64 conversion errors.
3. The other local tests have the same slack as in forcing.md. The sine and cosine tests enforce signs with positive horizontal components. For example $\sin a>.12$ on an output up and $\sin b<-.15$ on an output down give strict rises from both parents by the displacement formula. The local values of D, displacements and rectangle expressions have errors below $10^{-9}$ by the binary64 bounds there (divisors above .9, coordinates bounded by 3). The guard uses $X<.6,Y_{\rm box}>.8,u>1.0001$ before relaxation to $.61,.79,1$ respectively, and $X>0$ also follows from the cosine bound. The minimum box slack exceeds .17. The unguarded .86 criterion is strictly below $\sin\alpha$. Every newly created vertex is above the highest seed by the first-R and remaining-seed-edge argument in forcing.md.
4. The field `t` now stores Y. For each addition we compute $\log D$ by its ten-term polynomial in $u=D-1$ with $|u|<.022$. The remainder is at most $.022^{11}/(11(1-.022))<10^{-18}$. The binary64 evaluation of D has absolute error below $10^{-14}$ from the displayed formula in the code (all factors bounded by 2 and denominator above .99). In the polynomial each Horner step multiplies the preceding error by at most .022 and adds below $10^{-15}$, so $10^{-12}$ covers the rise error. The addition to a parent with absolute Y below 5000 costs below $10^{-12}$. The seeds use zero and single signed rises. Even $10^{-11}$ per node on $10^9$ nodes gives at most .01 absolute error. The node bound is asserted. The displayed extrema can be used with .011 total tolerance including printing. Local lower-parent and lower-guard inequalities use the signs and u ratio above, independently of long sums. Checks comparing the two paths to a vertex are diagnostics.

### Reaching the targets and contradicting the order

In the high run some stage 1399 triangle has $Y>673.024$, whereas in the low run some stage 1400 triangle has $Y<672.999$. Both have $Y<674$, hence depth above $T_0=10^{-293}$, since $293\log 10>674$. The circumference is below 1 by the three seed chords. In any band of depths $[r,2r)$ center separation is at least $kr$. Disjoint disks of radius $kr/2$ in the band enlarged by that radius above and below give fewer than $4(1+k)/(\pi k^2 r)<3300/r$ as an upper bound per period. Summing over $r=2^iT_0$, $i\ge0$, yields fewer than $6600/T_0$ centers at these depths. But $F_{1434}>10^{299}$ (iterate the Fibonacci recurrence), exceeding this bound. Thus the claimed end front forces passage strictly above both targets. The accepted triangles must occur, contradicting the required order of their heights. All essential geometric inequalities are strict for the selected finite lists, so the same conclusion holds in an open neighborhood.

## III. A conditional quadratic estimate and the gap in (A)

This section explains a possible exponent. **The hypotheses needed for persistent growth have not been proved.** For the two searches retain a chain around a window of $w=\lceil3/h\rceil$ consecutive left endpoints immediately after splitting. Define
\[
 M_i=w^{-1}\sum_{r=0}^{w-1}Y_{i+r}
\]
for each admissible start i. At stage j, let $B_j^+,B_j^-$ be the averages of all these scores on the respective chains before selection, and $S_j^+,S_j^-$ the chosen maximum and minimum. Set $D_j=S_j^+-S_j^-$. Then exactly
\[
 D_j-D_{j-1}=G_j+E_j,\qquad
 G_j=(S_j^+-B_j^+)+(B_j^--S_j^-),\qquad
 E_j=B_j^+-B_j^--D_{j-1}.
\]
The common height advance disappears. The term E includes the change of the profile in the next round and the effect of averaging over a different interval.

Here is an elementary rigorous source of $h^2$ in G. On a patch with L consecutive scores,
\[
 w(M_{i+2}-2M_{i+1}+M_i)
  =(Y_{i+w+1}-Y_{i+w})-(Y_{i+1}-Y_i).
\]
Suppose at least $\rho L$ of these comparisons have opposite signs of the two rises, both of magnitude at least $a h$. The sum of absolute second differences is at least $2\rho L a h/w$. It is at most $4\sum_i|M_i-B|$ by the triangle inequality, and this is at most $8L(\max M_i-B)$ and also at most $8L(B-\min M_i)$, by zero mean. Thus on two such patches $G_j\ge \rho a h/(2w)\ge\rho a h^2/8$ for $h\le1$.

A variant removes the discordance hypothesis. Offer both w and $w+1$ at each of the same $L\ge2$ admissible starts, taking the mean B over all $2L$ choices. Then
\[
 (w+1)\Delta M^{w+1}_i-w\Delta M^w_i=Y_{i+w+1}-Y_{i+w},
\]
where $\Delta$ is the forward difference. If these rises have magnitude at least $ah$, then $(L-1)ah\le 2(w+1)\sum_{i,v}|M_i^v-B|\le 8L(w+1)(\max M_i^v-B)$, and likewise for the minimum. Hence $G_j\ge a h^2/40$ on two such patches for $h\le1$. This variant is a possible proof device. The experiments used a single width.

**Missing step.** Suppose one could keep the patches and their guards valid for $O(h^{-2})$ stages and prove, after a short initial interval, $\sum E_j\ge -(1-\eta)\sum G_j-O(h)$ with some $\eta>0$ uniformly over the needed interval. The first version would then give an averaged lower coefficient $\kappa=\eta\rho a/8$, the second $\eta a/40$. For example the latter with $a=.1,\eta=.05$ would give .000125. These choices are illustrative, not certified. One would additionally need control of the initial D, of a single-stage advance and of the difference between the scores and the heights of forced triangles. With initial $D\ge-O(h)$, increments $S_{j+1}^- -S_j^-=\log\phi+O(h)$ and forced triangle heights within $O(h)$ of each score, exceeding $\log\phi+O(h)$ in D forces an inversion. With heights $O(h^{-2})$ the area argument costs at most another $O(h^{-2})$ stages. The finite-run tests in Part II replace all of these assumptions only at the stated parameters. In particular a local selection gain could in principle be completely lost on passing to subsequent stages. A lower bound for G alone cannot decide the exponent.
