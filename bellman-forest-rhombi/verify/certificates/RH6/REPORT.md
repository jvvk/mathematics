# Escape from a thin rhombus — round 6

**Result.** I obtain a uniform real-root formula and an optimal path for every angle in the requested interval. See [The evaluated formula](#the-evaluated-formula) for the rule. The experimental sections record how the formula was found. Angles in formulas are in radians. All computations use width units (divide lengths by sin a). I am considering both motion conventions. A reflection of the rhombus in a diagonal converts a reflected fit into a direct fit. Translation can adjust independently the offsets of two strips with independent normals. Thus the escape test under either convention is that the open set of directions of projection width below one contains no pair separated by a, modulo pi.

**What the answer looks like.** In width units a direction is bad when the curve has projection width below one. The escape test turns this into a packing problem on the circle of directions. The key is to control the *integral* lost to bad directions, including the gains forced in nearby good directions. The long-cluster estimate allows us to replace arbitrary bad sets by separated intervals. At an optimum all but at most one on each side have length a. A second variation restricts the longer good intervals, and the split points of arbitrarily long repeated runs agree. This gives [at most five candidate counts per side](#at-most-five-possible-gap-counts-per-side), [at most seven positions](#uniform-bound-on-the-number-of-positions) for the exceptional interior interval, and real roots in at most six unknowns per pair of rows. The result is the least of the explicit values (E). The same roots give the path by [the link and arc instructions](#exactness-of-the-separated-model). The coverage is uniform on 0<a<=.085 radians. No assumption of periodicity or of a symmetric optimizer is needed.

**Selected evaluations.** The entries below use unit sides in the last column. Absolute errors for both lengths and relative errors for E are below 1e-17. The exact root specifications and 44 evaluations are in [samples.txt](samples.txt). The full check output is in [checks.txt](checks.txt). Run `sh check.sh` to reproduce it. The [numerical section](#faster-evaluation-and-the-numerical-certificates) explains how to evaluate other inputs. See the [worked example](#worked-evaluation-at-47-degrees) and [rounded paths](paths/).

|Angle in degrees|E / sin a|E|
|---:|---:|---:|
|4.823|2.243145677138547396|0.1885988757547748337|
|4.822|2.243153158195584417|0.1885604929332539773|
|4.8|2.243317802430897107|0.1877159956164068837|
|4.7|2.244039765411450655|0.1838732716843211662|
|4.2|2.247643099454289281|0.1646133283903943163|
|3.5|2.252622038117511612|0.1375192855511067714|
|2.8|2.257724668841853223|0.1102893303348017170|
|2.6|2.259160382937157112|0.1024822656332586826|
|1|2.270873632122459002|0.03963220959551139525|
|.1|2.277545203005660238|0.003975064247421401049|
|.01|2.278216945972536211|0.0003976238658007859837|
|.0001|2.278290894428349267|3.976367742596104136e-6|
|1e-15|2.278291641440437536|3.976369046380172170e-17|

For example, the four straight pieces still win at 4.822 degrees. There is a [certified change](#a-certified-switch) near 4.79621277094 degrees. At 0.0001 degrees the optimal construction in the table uses 91,355 gaps on each side. At 10^(-15) degrees the same rule gives 9,135,454,149,224,118 per side. No previous round's proof or certificate is assumed.

## Initial experiment

After reading the previous reports I started with the positive variation bound. For full bad gaps [p_i,p_i+a] (endpoints good), let x_i=p_i+d_i be link normals in those gaps and g_i=p_{i+1}-p_i-a the good lengths. In the dual measure, the vector between links is the integral of unit directions over [x_i,x_{i+1}]. Write u=a-d_i, v=d_{i+1}. If g>=u+v use midpoint atoms of masses 2 sin u and 2 sin v at the inner ends of the two gaps, with continuous density one in between. Otherwise resolve the same vector at the two ends of the good interval. The excess over angular length is respectively

    2(sin u-u+sin v-v)
    sin u-u+sin v-v+tan(g/2)(cos u+cos v)-g.

In particular the second expression separates in u and v at fixed g. I tried optimizing these formulas with symmetric end conditions in explore.py (output explore.txt, exploratory floating point, not a certificate). This is a nested and nonsmooth numerical problem. For two gaps at 4.823 degrees it reproduced 2.24314567714, and at 4.8 gave an arc candidate 2.24331885380. At 3.5 degrees three gaps gave 2.25262203812 and spacings g/a about 1.0427 and 1.0749. At 2.4 degrees four gaps gave 2.26062019580 with a circular arc in the middle. These initial tests led me to conjecture that there can be dense runs g=a with a nontrivial arc separating runs. A common smooth stationary polygon formula is unlikely to suffice. Arbitrary bad sets need not be made of full gaps, so this calculation by itself does not yield a lower bound.

A limitation of the full-gap search emerged on comparing the cost of moving the end contacts and that of reducing one interior gap. In an interior region with no boundary effects, gaps of lengths d_i separated by at least a should have a gain of sum 4(d_i/2-sin(d_i/2)) relative to a circle. This suggests concentrating residual length in one short gap. I began testing this possibility as well as trying to handle arbitrary patterns by merging short gaps. Simply enclosing bad sets in full gaps separated by a is false, for example for long strings of tiny gaps at spacing 0.7a.

## A sharp interior estimate

Here is an intermediate theorem isolating the interior contribution. Say H is continuous and H''+H>=0 (distributionally), as is the positive variation or convex width, on a window with H>=1 on buffers of length a at both ends. Suppose finitely many open bad intervals (H<1) occur, with no two bad angles differing by a. Angles are in radians and 0<a<=.085. Define
C(d)=4(d/2-sin(d/2)). Write L for the span from the first to the last bad point (infimum to supremum). Write L=2ka+s, 0<=s<2a. Then

    integral (1-H) <= k C(a)+ C(min(s,a)).

**Proof.** Group bad intervals into clusters, breaking whenever the good length between them is >=a. Assign to a cluster half the adjacent good intervals, capped at a/2 on each side (use the buffers similarly). Outside these assignments the deficit is nonpositive. For a cluster of span W<=a use the two symmetric intervals of length W centered at the extreme endpoints. These intervals partition the span and two extensions of W/2. At a good midpoint m the integral on [m-h,m+h] is at least 2 sin h, by integrating a supporting harmonic H(m) cos(t-m)+v sin(t-m). Such supports on intervals of radius below pi follow by integrating H''+H against the nonnegative sine kernel on either side with any intermediate slope v. Thus the deficit is <=C(W).

Now let W>a. Each interval of length d has at least one neighbor at good distance g<a, and for any such neighbor of length e we have d+g+e<=a (otherwise the open interval of distances includes a). Put h=d/2 and consider one half of the bad interval. When adjacent good length g>=d, use the symmetric interval of radius h as before, costing at most 2(h-sin h). Otherwise write l=g/2<h and take the adjacent length l on the good side. Use a support based at the endpoint, coordinate increasing into the gap. Its slope is at least -tan l since H=1 at the next endpoint a distance g back. In the degenerate case g=0, H has a local maximum at one, so its left and right derivatives are both zero by the upward jump condition, giving the same slope bound. Integration bounds the deficit by

    h-sin h + l-sin l + tan l (cos l-cos h).

The two halves' assignments do not overlap in their interiors. The following estimates are to be used with the elementary verification below. A half costs at most 1.21 times 2(h-sin h) in general, and when d>.78a the half with g<a costs at most (0.5+1.51(a-d)/d) times 2(h-sin h). The other half in that case costs at most 2(h-sin h) (if g<a it has the same improved bound). Thus the cost of any interval in this cluster is at most .75(d/a) C(a).

Here are details for the constants. With z=l/h, h<=.0425, use
t-t^3/6 <= sin t <= t-t^3/6+t^5/120, tan l<=1.001 l and cos l-cos h <= (h^2-l^2)/2. The first estimate follows from
(1+z^3+3.003 z(1-z^2))/(2(1-.0425^2/20)) <1.21
on [0,1], by differentiating the cubic. The second follows directly keeping h-sin h exact and using z<=(a-d)/d. For d<=.78a use 1.21(.78)^2/(1-.0425^2/20)<.75. For larger d put x=d/a. The ratio (h-sin h)/h^3 equals the integral of (1-t)^2 cos(th)/2 from 0 to 1, by Taylor's integral formula. Its derivative in h has absolute value <=h/60. Hence C(d)/C(a)<=x^3(1+.001(1-x)). The desired estimate follows from
x^2(.75+.755(1-x)/x)(1+.001(1-x))<=.75,
for .78<=x<=1, by differentiation.

Let D denote total bad length in this cluster. Writing W=2ja+t, 0<=t<2a, we have D<=ja+min(t,a) since each length 2a contains at most a of bad angles (translate its first half by a). If W in (a,2a) this already gives the result. For j>=1 use .75(j+v)<=j+v^3 on 0<=v<=1 by factoring v^3-.75v+.25, and C(va)>=v^3 C(a) by the same integral formula. This proves the claimed bound for one cluster.

For combining clusters, the right side for a span W is exactly the maximum sum of C(d) on disjoint gaps of lengths at most a separated by at least a in that span. Indeed total length is bounded as above, and convexity and monotonicity concentrate it at full gaps and at most one remainder. That configuration fits. Concatenate these maximizing configurations with the separating distances of the original clusters. This proves the estimate.

For sharpness take those gaps and on each symmetric endpoint interval of radius h=d/2 use cos(t-m)+v sin(t-m) with slope v pointing out of the gap of magnitude tan(h/2). This gives value one at both outer joins to H=1, with upward derivative jumps there and at the gap center. It gives precisely the declared bad intervals. Thus the local estimate is best possible for bad intervals allowed a span **at most** L. This does not yet impose the endpoint conditions of a Bellman escape path.

The idea leading to the estimate was to charge midpoint deficits separately. This initially failed because neighboring gaps can be too close for the symmetric intervals. Using the slope bound from that very neighbor repairs the overlap.

## Early boundary plan (research log)

This records the intermediate conjectures. The comparison, attainment, and spacing sections below resolve them.

Use H equal to positive variation, recenter the gap around the direction perpendicular to the displacement, and use the support B from that displacement and supports T_i at both outer directions. If B has good half-angle r and the T_i good half-angles are arctan q_i, the free middle on each side has length L_i from the base contact to the first good contact from T_i. The basic cost is the sum of tan r+q_i+L_i before deficit, with a penalty for velocities nearly horizontal.

Write c(d)=2(d-sin d). For separated gaps cut each gap into lengths v,u, left and right. The integrated deficit across an intervening good length g with adjacent cut lengths u,v<=a is bounded above by

    F_g(u,v)=c(u)+c(v)+R_g(u,v),
    R_g= g-tan(g/2)(cos u+cos v)-(u-sin u+v-sin v) if g<=u+v, else zero.

Here R is nonnegative and nondecreasing in u,v for g>=a. The earlier excess expressions are the negatives of F. For a boundary gap at an anchor of slope s the deficit on the boundary side of cut length d is bounded by d-sin d+s(1-cos d). For a slack t to the first gap use c(d)+s(1-cos h)-(h-sin h) with h=max(d-t,0), via the midpoint estimate. I am trying to show the best choice is to put the first gap at the anchor. A possible argument for a full gap is to transfer t to its following good interval, comparing cuts d and d+t, using F_u+F_g' >= c'(u). Short gaps with preceding slack can first be extended to full or to the anchor.

For nontrivial interior clusters of span >a the idea is to replace with the concentrated gaps of the preceding proof, keeping one full gap at the end where the original extreme bad interval was longer. This permits charging the R interaction of that end to the new full gap. At the other end the maximum R for u<=a is at u=a with g about sqrt(a^2+v^2). In charge.py I explored the resulting leading cubic estimates. Trial splits at .35 of the gap for the unprotected end and min(.5d,.396a) for the protected end appear sufficient. This needs uniform inequalities. A boundary cluster has the advantage that an actual full gap against the anchor saves much more than a gap with a close neighbor.

For separated gaps F is convex in the two cut lengths at given g and given anchor conditions. Minimizing the sum in all cuts should be exact by constructing the supports from the minimizing cuts. Optimized savings are convex in the vector of gap lengths for fixed good lengths (partial minimization). This suggests at most one short gap. Spacing is more difficult. On the part g<u+v the function is concave in g. It is flat when g>u+v. At equality the optimal cuts can coincide across many consecutive g=a spacings. Ideas tried so far include maximizing at fixed slack via a common derivative, analyzing runs of equal cuts, and looking for second variations to permit at most one larger internal g. I have not proved a pattern yet.

## Localization theorem, certified

The following is independent of previous certificates. I use it for 0<a<=.085, which includes the requested range. Put b=(pi-a)/2, C=cos b, S=sin b, u_j=(cos j,sin j), n_j=(-sin j,cos j).

**Upper comparison.** Take r=.290+.305a, X=1/(2 cos r), q=(X-C)/S, y=b-2 atan q. Then the chain from (2X,0) to u_r to u_y to (X,S-Cq), using the unit circle arc between the two unit vectors, and completed by reflection and reversal in the vertical line through the last point, escapes. Indeed the base covers [-r,r], the arc [r,y] and the top vector [y,b], by taking dot products relative to the endpoint at zero. The reflected chords from the other endpoint cover the negative angles. The only possible bad angles lie in a single open interval of length a modulo pi. Both straight links are tangent with lengths tan r and q. Write U=2(tan r+y-r+q)<2.30 for this upper bound.

**Competitors.** It suffices for lower bounds to study polygonal escaping paths of length <=U. Indeed continuous rectifiable competitors can be uniformly approximated by inscribed polygons of no greater length, with all projection ranges within twice the uniform error, so a dilation tending to one suffices for escape. If proving a bound <=U we need only rule out strict counterexamples. For a polygon, with velocities V of length one weighted by arclength, put H(j)=integral (V dot u_j)_+ ds, and let B be its displacement. Choose the first axis along B (arbitrary if zero). For |j|<=pi/2 positive variation dominates negative variation so H dominates the width (consider the order of extrema). Reflect individual velocities with negative first coordinate in the vertical line, preserving net height and increasing H weakly on this semicircle. Sort velocities by decreasing angle. For j>=0 all positive dot products now form an initial block, and for j<=0 a final block, up to zeros, so H is the exact width. The resulting path of the same length escapes. Its displacement is still called B. The width is piecewise harmonic with finitely many status intervals, and H has supporting harmonics on the whole line by retaining a fixed subset of the velocities.

If the perpendicular to B is good, let b'=pi/2. Otherwise recenter the bad interval about this perpendicular by turning the axes until the bad interval is (b',pi-b') modulo pi. Thus b<=b'<=pi/2 and the axes turned by at most pi/2-b'. On [-b',b'] the new H (in rotated coordinates) still equals the width as these directions belong to the original semicircle. Let T_i=(X_i,Y_i) be the velocity sum with positive projections at the outer direction b' on each side, expressed in local coordinates with the second coordinate reflected on the negative side. At a tie choose the one-sided support from outside the good interval if b'<pi/2 (use the right derivative in local coordinates). When b'=pi/2 allocate horizontal segments to exactly one of the two sides. Write S'=sin b', C'=cos b'. If b'<pi/2 the contact height is one and the derivative is nonpositive, so T_i=u_{b'}-q'_i n_{b'} with q'_i>=0. In the vertical case X_i>=0, Y_i>=1. Thus 0<=X_i<=2.30. In global coordinates T_1+reflected T_2=B+(W,Z) with W>=0 and |Z|<=W cot b'. Indeed every velocity occurs at least once by its original nonnegative first coordinate and the small rotation. The double occurrences are in the cone of half-angle pi/2-b' about the new horizontal. For b'<pi/2 a velocity along a boundary of the double cone might be counted only once, which is harmless.

For 0<t and t<y_i<b', let E_i bound the integral of 1-H over [t,y_i] in the local coordinates. Then length is at least

    2 sin(t) B_x + S' W + sum_i (y_i-t + T_i dot n_{y_i} - E_i).     (L)

Indeed length is at least the integral of H on [-b',b'] minus S' B_x plus C' sum Y_i. For a velocity of angle phi counted once, its integral is 1+sin(b'-|phi|) and the corrected contribution is one. For a double occurrence the corrected contribution is S' cos phi<=1. Integrate H>=B dot u on [-t,t] and H>=T_i dot u on the two outside intervals to get (L). Here -T_i dot n_{b'}=S' X_i-C' Y_i.

**Error bound.** On any length 2a there are good midpoints m,m+a with m in the first half. Otherwise that closed half is partitioned by the two disjoint relatively open sets of bad angles and angles with bad translate. By connectedness one is the whole half, impossible. Thus split into lengths 2h and 2(a-h) centered at those midpoints. Their combined deficit is <=a^3/3 by the midpoint estimate. On length 2d in [2a,4a] use first length 2(d-a) then 2a if the first midpoint is good. Otherwise the entire interval has good midpoint. Either way deficit <=d^3/3. Thus on length 2d>=2a one may use m=floor(d/a)-1 and E=(m a^3+(d-ma)^3)/3, also <=(d a^2+8a^3)/3. On length 2ma one can just use m a^3/3.

**Tests.** Run python3 -B localize.py (NumPy for proposals, python-flint Arb at 80 bits for verification). It checks 8500 closed cells [i,i+1]/100000. It verifies the stated upper comparison inequalities. In (L) use S' >= S, and initially Y_i>=1-C X_i (this follows directly from Y_i=(1-C' X_i)/S' and X_i<=2.30 when the vertical was bad). Once X_i>.10 use Y_i>=(1-C X_i)/S since (1-cX_i)/sqrt(1-c^2) decreases for 0<=c<=C<X_i. Substituting B_x=X_1+X_2-W in (L) gives a lower bound affine in X_1,X_2,W, with W coefficient >=S-2 sin t>0. The following five contradictions are checked. The script chooses t and two y's by floating suggestions, but independently checks each test's domain, signs and minimum by intervals. For fixed spans n/1000 it uses all possible integers m as above (the floor of 50n divided by a cell index means floor(50n/index)), capping d-ma by 2a on the applicable portion of each cell. In the smallest cells the simpler continuous bound suffices.

1. X_1 in [0,.10], X_2 in [0,2.30] by taking the smaller endpoint contribution for each, and likewise exchanging sides.
2. B_x<=1.027 using equal y's and common negative coefficient u of X_i. On writing X_1+X_2=B_x+W, the new W coefficient is nonnegative by S>M in the code.
3. X_1+X_2>=1.074 using common positive coefficient.
4. X_1<=.479. With coefficients u<v for X_1,X_2, move X_1 to .479 holding their sum fixed for a lower bound. This leaves X_2 in [.548,.595].
5. X_1>=.566 similarly with u>v, leaving X_2 in [.461,.508].

Thus 1.027<B_x<=X_1+X_2<1.074 and .479<X_i<.566. Also |B_y|<.006 by cot b' times (.087+.047), using the two T_i heights (equal when b'=pi/2). Put r=acos(1/|B|), beta=arg B, q_i=(X_i-C)/S, y_i=b-2 atan q_i. We get

    .225<r<.375, |beta|<.006, .436<q_i<.57, L_i=y_i-r-(+/- beta)>2a.

Here the signs are + on the positive side, - on the negative. The last tests are also in localize.py. The free strips of angles are [r+/-beta,y_i]. H is at least one from the central base up to each start, and from each y_i to b' by the actual T_i (on [y_i,b] use the smaller formal height S-Cq_i). In the vertical case the same assertion follows by sine interpolation to b'. For later use these estimates still hold replacing B by (X_1+X_2, -cot b (X_1-X_2)).

## From arbitrary bad sets to separated gaps

This section gives the detailed argument that developed out of the working plan. On either side use local angular coordinates starting at the base contact r +/- beta and ending at y_i. Write L for the resulting length, s=tan r and t=q_i. Both slopes are >=2.64a. Near the left end the support B has projection cos z-s sin z at distance z into [0,L]. Analogously the formal top support (X_i,S-Cq_i) gives cos z-t sin z from the right.

Call an **allowance** P valid if it bounds the deficit on [0,L], allowing the subtraction of any surplus over the respective supports on adjacent lengths <=a outside the interval. At the top we must in fact allow for the higher actual support. More precisely, in (L) of the localization proof we integrate the central B up to its contacts on either side (the resulting integral is 2 tan r), and the T_i from y_i outward. If a deficit estimate uses an extension by h at the top past y_i, integrate the actual T_i only from y_i+h outward and the formal projection on the extension. Then the lower bound on length is

    2(tan r-r)+sum_i (y_i+q_i-P_i)+S'W
       + sum_i (Y_i-(S-Cq_i)) cos(y_i+h_i).                 (A)

Indeed T_i dot n_{y_i+h_i} minus the analogous formal term equals the difference of heights times the displayed cosine, and the formal top dot n_{y_i} equals q_i. Extensions cannot overlap since r>a and y_i+a<b. We can use h_i=0 when there is no extension. The last sum is nonnegative.

### Cut estimates

Specify a list of open gaps of lengths l_j<=a in [0,L], with intervening good lengths g_j>=a, allowing slack at either end. The gaps may be enlarged to cover extra good points. For each gap split its length into two nonnegative parts, the distance from its start to a cut and the remaining distance. Write c(z)=2(z-sin z) and

    D_s(d)=d-sin d+s(1-cos d),    J_s(d)=D_s(d)-c(d).

For initial slack w and first cut at distance d into the first gap charge c(d)+J_s(max(0,d-w)). Use t at the other end. Indeed if d<=w use the good start as a midpoint and use goodness before that. If d>w take the same symmetric interval reaching back h=d-w into the extension and add the integral J_s(h) of the excess of the support over one there. This proves the charge even with no slack. J_s is nonnegative increasing since its derivative is s sin d-(1-cos d)>=0 for d<=a.

For a bridge of good length g between adjacent cut distances u,v (so the distance between cuts is u+g+v), charge

    F(u,v,g)=c(u)+c(v)+R(u,v,g)
    R=0                              if g>=u+v
    R=g-tan(g/2)(cos u+cos v)-(u-sin u+v-sin v) otherwise.

On the first part use two symmetric midpoint intervals and intervening goodness. On the second, in coordinates with good endpoints 0 and g, use weights
A=(cos v-cos(g+u))/sin g, B_1=(cos u-cos(g+v))/sin g there. They are nonnegative and integrate every harmonic exactly over [-u,g+v], by the sine and cosine integrals. They give a lower bound on the integral of H. To see this it suffices to check a unit derivative jump at z, i.e. sin(j-z) from z on, zero before, since H is piecewise harmonic with upward jumps. For 0<=z<=g we need

    1-cos(g+v-z) >= B_1 sin(g-z).

This holds since B_1<=2 sin v (use u>=g-v) and 1-cos(h+v)-2 sin v sin h=1-cos(h-v)>=0. For z>=g it is immediate and for z<=0 use the reverse direction after subtracting a harmonic. Thus the deficit is <=u+g+v-A-B_1=F. This second estimate only needs goodness of the endpoints. At g=u+v the formulas coincide. For a<=g<=2a, R is the positive part of the second formula, since on the second branch R_u=sin u(tan(g/2)-tan(u/2))>=0 and likewise for v, and the same derivative comparison applies on continuing its formula. More explicitly if u+v<g and neither can be increased enough within [0,a], increase to g-v<=g for the comparison. In particular R is nonnegative and nondecreasing in either cut. F is convex in the two cuts, being the maximum of the two convex expressions there. For g>=2a it is just the sum of the c's.

For any separated list write P for the minimum sum of charges over cuts. It exists by compactness. A full gap not first or last has both cuts >=.396a at this minimum. Indeed any smaller cut d has one-sided marginal charge at most
1-cos d+tan((a+d)/2) sin d or c'(d), both <.36a^2. The opposite cut has marginal at least c'(.604a)>.364a^2. A transfer reduces the sum. This uses tan z<=1.003 z for z<=.085 and the elementary sine and cosine series.

### Removing slack

Suppose a full first gap has initial slack w and a following bridge of length g. Move the full gap back to the boundary, increasing the bridge to g+w. The minimum charge cannot decrease. To prove this, take the minimizing cuts after the change, with first distance d, u=a-d, and opposite adjacent cut v. We have d<.32a. Otherwise the derivative D_s'(d)>=s sin d exceeds the other marginal, bounded by the larger of c'(u) and 1-cos u+tan((a+u)/2) sin u with u<=.68a. Also if d>.25a we have s<4.1a by the same comparison with u<=.75a.

For w<=a-2d take d+w in the old configuration. The J_s term stays unchanged. The sum c(d+w)+c(a-d-w) cannot exceed c(d)+c(a-d) by convexity and symmetry. Also R(u-w,v,g) <= R(u,v,g+w), since along simultaneous increase in its first and third arguments the derivative on the nonzero piece is

    F_u+F_g-c'(u)=(cos(g-u)-cos v)/(1+cos g)>=0

with variables evaluated at the moving point. For w>a-2d take first distance a/2 in the old configuration. Then h=max(0,a/2-w) is zero or <.14a with s<4.1a. In units of a^3/12 the charge excluding c(v) is bounded by
1 + 6(4.1)(.14)^2 + .56 <2.68,
using the R bound below. The new charge excluding c(v) is at least 2.68 in the same units, by the anchor bound below. This proves the assertion. The last gap is handled by reversal.

A short gap with exterior slack can first be extended to full or back to the anchor by ignoring goodness. This is done before applying estimates, without needing monotonicity of a minimized charge. For just one gap extend to length a, since L>=2a. Put it against the end with the smaller remaining slack w and use one of the new lists consisting of a full and a zero gap with g=L-a. The zero gap has no R interaction. If both old slacks are >=a/2, the old midpoint cut costs <=1 in the above units. Otherwise use the new minimizing distance d at the chosen end. If w<=d the opposite old slack is >=a-d and the old cost at d is at most the new one. If w>d use old cut w, with cost c(w)+c(a-w)<=c(d)+c(a-d) since w<a/2. When the whole interval is good, a nonnegative charge suffices.

### Quantitative bounds for clusters

Use units of a for distances and a^3/12 for deficits in this subsection only, displaying the factor a when using the original functions. As in the interior proof group bad intervals into clusters separated by good lengths >=a. Clusters of span <=1 can be made one gap, simply ignoring internal goodness. We now bound longer clusters. The following estimates are used.

* A full gap in a separated list contributes at least .9999 from its two c terms, and a gap of length x contributes >=.9999x^3, by convexity and the sine series. At an anchor with no slack the corresponding lower bound is 2.68x^3. Indeed for a split at relative fraction d the normalized D_s and opposite c sum to at least .999 times
2d^3+6(2.64)d^2+4(1-d)^3, multiplied by x^3. Its minimum exceeds 2.68. All R terms are additional.
* For 0<=z<=.5 the normalized R with one cut z and the other arbitrary is at most
(R_*(z)=3.018(z^2+z^4/4)-2z^3).
By monotonicity put the other cut at 1. Maximizing in g gives cos g=cos a+cos(az)-1, since the derivative is 1-(cos a+cos(az))/(1+cos g). This solution lies between a and a+az by the addition formula. Thus g<=1.001a sqrt(1+z^2) by 1-cos g>=g^2(1-g^2/12)/2. At the maximum the derivative in az is sin(az)(tan(g/2)-tan(az/2)) <= az(1.006 a sqrt(1+z^2)-az)/2 by tan(g/2)<=1.004g/2. Integrate from zero using sqrt(1+z^2)<=1+z^2/2. In particular R_*(.5)<.56.
* For a gap of length x with a close neighbor (good separation <1), a portion h of the gap on that side costs at most
N(x,h)=2(h^3+3.003 l h^2-2l^3),
where l=min((1-x)/2,sqrt(.5005) h). Indeed use up to half the good separation as in the interior proof. When less than h is available the same integration and tan(al)<=1.001 al bound the cost, maximizing the cubic over permitted l. Otherwise the midpoint bound is <=4h^3, also covered by N. Unused good parts need no charge. With close neighbors on both sides the midpoint split costs <=.56x. At an extreme of a cluster adjacent to the window boundary (only slack before the first gap or after the last), take h=x towards the close neighbor, costing <=2.003x. This uses the simpler upper bound 2x^3+3.003x^2(1-x), ignoring the negative cubic term in l. The slack can be ignored because good.
* For the end of a long cluster adjoining another cluster use a cut h from its outer end and charge 4h^3+N(x,x-h) plus the interaction R on the exterior bridge. If we preserve a full gap at this end in the replacement and it is internal to the separated list, take h=min(x/2,.396) and denote this bound without R by K(x). For an end without this protection take h=.35x and include R_*(h) in the bound, denoting the result by J(x). We use J(x)<=.56x+.47.

For the numerical inequalities here run python3 -B charges.py. It uses Arb at 90 bits with closed subdivisions of width .0002. The midpoint N estimate below x=.101 follows directly from l<=.708h and h=x/2. For the remaining two-variable inequality let d>=e be the two extreme gap lengths in an internal long cluster, and put

    M(z)=min(.70, .9999(1+v^3)-.56(1+v)),
    v=max(z-1,sqrt(.56/2.9997)).

The recursive check on [0,1]^2 verifies

    K(d)+J(e)-.56(d+e) <= M(d+e).                         (B)

It quarters with exact dyadic centers and nominal radii (any Arb enlargement only helps enclosure), dropping boxes wholly in d<e. The output is 2422 accepted leaves. This verifies all nontrivial numerical comparisons here.

### Assembling the comparison

Continue in normalized angular and deficit units. In a cluster of span W=2j+s_0 with integer j=floor(W/2), let v_0=min(s_0,1). The total bad length D satisfies D<=j+v_0. A concentrated replacement puts j full gaps and one more of length v_0, separated by unit good lengths, with any remaining slack added to good lengths. Zero gaps may be omitted. These are comparison lists, not claims about the goodness of any new angles for the old path.

For an internal cluster of span >1 put a full gap flush with the end having the larger extreme bad interval d (if j=0 then v_0=1). Let e be the other extreme length. All old contributions excluding the protected interaction are bounded by .56D+M(d+e), via (B). This is at most .9999(j+v_0^3). Indeed for j=0 the difference .9999-.56D is at least .4399, for j=1 use D<=1+v_0 and v_0>=d+e-1 and minimize the cubic, and for j>=2 the difference is at least .70 by the same minimization. Thus the new c terms pay this entire charge.

For a cluster of span >1 touching one boundary (meaning the first or last cluster), include its exterior slack in W and put a full gap against that anchor. The old cost is <=.56D+(2.003-.56)+.47. The new c and anchor terms pay at least .9999(j+v_0^3)+2.68-.9999. This suffices since .9999(j+v_0^3)-.56D>.27 by the preceding cubic minimization. If one cluster of span >1 is the whole list take W=L/a in original notation, so W>=2. For W>=3 put full gaps at both anchors, with any unused slack inside a bridge. Now the extra needed above .56D is at most 2(2.003-.56), covered by twice the anchor gain. For 2<=W<3 take gaps of lengths 1 and W-2 against the anchors with a unit bridge. Old cost <=2.003D<=2.003(1+v_0)<=2.68(1+v_0^3) by .75(1+v_0)<=1+v_0^3.

Here are the bookkeeping details of the comparison. Use the replacement lists concatenated in order, keeping the original intervening good lengths and adding any unused cluster span at unprotected ends. A cluster of span <=1 at the boundary can first be extended into any exterior slack up to length one. Minimize the cut charges for the new list (before removing the remaining slack). Use the same cuts in the old comparison on all unchanged or simply enlarged gaps. For the long clusters use the special cuts above. On bridges between clusters the separable c terms charge their respective end portions. If a protected end adjoins an unchanged gap the bridge length is unchanged and R is paid by the new R, since the protected replacement cut is >=.396 and R is nondecreasing in each cut. Between two long clusters the old R vanishes because the two outer cuts sum to <1. All other interactions are either unchanged or already charged to an unprotected end. New internal interactions are nonnegative. Within a long cluster the estimates with N use disjoint half buffers of adjacent good lengths, so the charges really bound the old integral. Finally remove slack via the preceding comparison. It is only needed at a full end gap, except for the single-gap case already handled. In particular all arguments apply on the two sides independently.

**Conclusion.** In original angular units, define P(s,t,L) to be the maximum of the minimized cut charge over lists of at least two gaps with first and last at the respective anchors, all gap lengths in [0,a] and intervening g>=a, total span L. The maximum exists (the number is bounded by 1+floor(L/a), and cuts can be parameterized by fractions of the gaps). Formula (A) holds with these allowances. For fixed g's the minimized sum is convex in the gap lengths because convex combinations of minimizing cuts are admissible and each charge is convex on this domain. Hence it suffices to use lengths 0 and a with at most one exception, by transferring length between any two strictly intermediate gaps to an endpoint of the transfer interval. This last argument gives a structural restriction, and has not yet evaluated the maximum over good lengths.

## Exactness of the separated model

The P just defined has two useful continuity estimates. Changing s costs at most a^2/2 per unit, by the coefficient in D_s. Changing L, for L>=2a, costs at most 1.6 a^2 per unit. To check this, first extend a list by increasing any g. The change in F is bounded in absolute value by 1.6 a^2 per unit since its g derivative on the nonconstant part is 1-(cos u+cos v)/(1+cos g), with g<=2a. To shorten a list, shrink gaps arbitrarily until the desired length is reached. From minimizing cuts on the shorter list, extend to the longer by putting all the extra length on a side of each gap not abutting an anchor. The F marginal <=1-cos a+tan(a)sin a or c'(a), both <=1.6 a^2. If all gaps disappear first the intermediate charge is zero and we only need nonnegativity for the rest. Apply both comparisons to maximizing lists.

Replace B by B_0=(X_1+X_2,-cot b (X_1-X_2)), holding X_i fixed. This changes the first coordinate by W and the second by at most .043W+Delta where Delta is the sum of the two height excesses in (A). The segment between them stays in the same coordinate bounds. Per differentiation of norm, argument and inverse secant, the changes in |B|, beta and r are bounded by

    M=1.001 W+.006 Delta,   N=.05W+Delta,    4.5 M,

respectively. Thus tan r changes by <=5.3 M and each L_i by <=4.5 M+N. The derivative of 2(tan r-r) in |B| is 2 sin r<=.74. The total change of the first terms of (A), up through the two P's, is at most

    .74 M + .085^2 (5.3 M+3.2(4.5 M+N)) <= .998 W+.6 Delta.

This is paid for by the last terms of (A) since S'>=.999 and y_i+a<.9 by localization. This proves the lower bound with B=B_0 and W and Delta omitted.

**Attainment for each list.** Use the formal top vectors T_i=(X_i,S-Cq_i). The sum of T_1 and the global reflection of T_2 is B_0. For each side construct a chain from B_0 (expressed locally) to T_i. Let x_j be the local angle of the minimizing cut of gap j. Use a link with direction n_{x_j} across that gap. Here are its endpoints, defined by the two anchors at the outside and the following bridge instructions in between. Put I(p,q)=u_p+tan((q-p)/2)n_p=u_q-tan((q-p)/2)n_q. On a bridge [p,p+g] with adjacent cut angles p-u,p+g+v use one of the following.

* If g<u+v use one point I(p,p+g).
* If g>u+v connect I(p,p+u) to u_{p+u}, use the unit arc up to u_{p+g-v}, then go to I(p+g-v,p+g).
* At equality choose a convex combination with coefficient lambda for the one-point rule and 1-lambda for the arc rule (the latter is then a single straight link along n_{p+u}). Interpolate the two endpoints of the straight link separately toward the one point.

We justify the coefficients and the prescribed directions. At an interior optimum of the cut variables take a convex combination of the active gradients summing to zero. Indeed the sum of maxima is the maximum of the finitely many sums, and if zero were outside the convex hull of active gradients, the negative of its closest point would decrease every active expression, hence the maximum locally. Use the resulting marginal coefficients at each equality. Nonzero gaps have both cut lengths positive. At zero the marginal on that side is zero even at a tie, while it is positive at positive distance. Omit zero gaps from the variables. For any cut, the marginal charge on either side is one minus the projected value of the corresponding chain endpoint on u_{x_j}. For a bridge this value is cos u-tan(g/2)sin u in the one-point rule, or 2 cos u-1 in the arc rule, and likewise for v. This follows by dotting the given intersections. At the anchor use cos d-s sin d or its counterpart with t. Therefore stationarity is exactly equality of the two projections. For a zero gap both projections are one. Since an endpoint covering the left boundary of a gap is there a unit vector minus a nonnegative multiple of its tangent, and the other endpoint is a unit vector plus such a multiple at the right boundary, their difference has nonnegative dot product with n_{x_j}. This proves the link prescription, allowing zero length.

The one-point rule covers the good bridge by dot products. The arc rule does too, and at a tie each interpolated endpoint covers the corresponding subinterval by linearity. For the length sum, dot each gap link with its unit direction. The first and last contributions at the anchors are tan r cos d+sin d and t cos d'+sin d' where d,d' are the cuts next to the anchors. Equivalently they are tan r+d-D_s(d) and t+d'-D_t(d'). Each bridge contributes u+g+v-F, counting the dot products from its two incident gap links and its own length. For one point this is I(p,p+g) dot (n_{p-u}-n_{p+g+v}). For the arc rule each end contributes 2 sin u or 2 sin v including the tangent piece, by substitution, and the arc has length g-u-v. At a tie use linearity along the stated segment. Thus each side costs tan r+q_i+L_i-P_i.

Take the positive chain from B_0 to T_1 followed by the negative chain reversed and transformed by P -> B_0-reflection(P) where reflection negates the vertical coordinate. This ends at the origin. The position vectors of the first chain and the chords to B_0 from the transformed chain give all required projections on their respective sides. Base and top contacts cover the rest up to +/- b. All potential open gaps have length at most a and separations at least a, including round the central and vertical directions. This proves escape in both conventions.

Consequently the exact normalized answer is the minimum on the closed localization domain (.479<=X_i<=.566, 1.027<=X_1+X_2<=1.074) of

    2(tan r-r)+sum_i (q_i+y_i-P(tan r,q_i,L_i)),            (S)

using B_0. The formula at this stage is a continuous minimization, not yet an evaluated answer. In particular no symmetry of the minimizer is assumed. The proof by strict counterexamples works since the continuous comparison U is itself obtained on this domain by two zero gaps on each side (X=sec(.290+.305a)/2 lies in the displayed bounds by substitution).

## A spacing theorem uniform in the number of gaps

Here is a further simplification. It resulted from testing the marginal cost of extra good length (pressure.py, press2.py, press3.py). The initial approach of saving the deficit separately at each gap is not exact when two large cuts abut a short good interval. Instead I compare each end with a two-gap problem having a free arc beyond it. This rules out certain large marginal costs, uniformly. The analysis below uses only pressure_check.py for certification.

**Statement.** In P(s,t,L) some maximizing list has all gap lengths positive, all full except at most one, with the following alternatives.

1. All bridges have length a except possibly the first and last.
2. All gaps are full. One interior bridge absorbs extra length. Either this is the only bridge longer than a, or it uses the arc rule with zero coefficient of the one-point rule, and all remaining bridges except possibly the two end bridges have length a.

Furthermore, if two or more bridges are longer than a, each such bridge can use either the pure one-point rule or the pure arc rule. If there is a short gap, every bridge longer than a is an end bridge using the pure one-point rule.

**Zero gaps.** Start with the extreme lengths already proved. Delete any internal zero gap and merge its two adjacent bridges. This preserves the charge since on each bridge R was zero and the merged bridge has length >=2a. A zero end gap can be removed leaving slack. The function c is the exact boundary expression there since the slack is at least a. At a short adjacent gap one may extend it into the slack to full before removing remaining slack. To check this directly for minimized charges, take a split of the enlarged gap and use the same inner cut distance in the original if possible. For clarity, let l be the old length, h the increase, w>=a the old slack. The old boundary charge is just c because w>=l, and the enlarged boundary charge is >=c. Reduce the two enlarged cut distances in any way to sum to l. Monotonicity of c and R pays the old costs. The slack removal lemma now applies if there are two or more nonzero gaps. With only one nonzero gap and slack on both sides, both cut charges are just c if both slacks >=a. With slack on only one side and the other against an anchor, increasing to a with the same anchor is feasible since L>=2a and dominates by monotonicity. Either way use a full anchored gap with a zero gap at the other end. This can be strictly improved. Shorten its bridge L-a to allow a small positive gap against the other anchor, paying at least the same plus the latter's strictly positive own charge. The all-zero case is immediate too.

**Scaled notation.** Until the end of this section measure angles in units of a and charges in units of a^3 (not a^3/12). Write
k(z)=(1-cos(az))/a^2, j(z)=sin(az)/a, T(g)=tan(ag/2)/a.
Call the two expressions for F the M and A rules (one point and arc). With respect to u the derivatives of M, A, and the anchored expression at slope s are, respectively,

    k(u)+T(g)j(u),      2k(u),      k(u)+(s/a)j(u).

The g derivative is zero in A and in M equals minus

    H_g(u,v)=(k(g)-k(u)-k(v))/(1+cos(ag)).

For g>2 use A only. The minimized sum has a unique minimizing split by strict convexity in the cuts. All cut distances are positive and either distance on an internal gap is <=.604 even with a short gap. A larger distance would have an opposite distance below .396, excluded by the same marginal test as for a full gap. On any anchored gap the distance to the anchor is <.32 by the same test as in the slack proof (if d>=.32, its opposite cut is still <=.68).

At a tie g=u+v the coefficient lambda of M in the stationary convex combination is unique. Indeed at positive u,v the difference of the two u derivatives is strictly positive, and one can recover coefficients successively from stationarity starting at the first gap. Use lambda=1 or 0 off ties for M or A. The derivative of the minimized charge in a bridge length is -lambda H_g. The derivative with respect to a gap length is the common marginal in its two cut distances, strictly positive. Here and below a derivative at a domain boundary is used only for admissible changes. A proof of the differentiation rule follows. Freeze the chosen mixture as a lower bound to the maximum in each term. Minima of the frozen smooth expression have the asserted first derivative by stationarity and strict convexity. In detail, the change to the gradient at the old minimizer is O(h) for parameter displacement h (use cut fractions with positive lengths), and the Hessian in the cut variables is positive definite nearby since the displayed marginal derivatives are strictly increasing there. The old minimizer is unique and the new ones tend to it by compactness, so the further decrease is O(h^2) by the quadratic lower bound. For the reverse estimate change the cuts by O(h) so as to preserve all tie equations. They are consecutive difference equations on a chain, hence solvable successively, retaining positive splits. Now the frozen expression agrees with the maximum and has the claimed first variation by stationarity. This proves the rule.

If any bridge has g>1, there is a common p=lambda H_g on all such bridges, with lambda H_g>=p when g=1, by varying bridge lengths oppositely. If a short gap exists p<0 by varying that gap and a free bridge oppositely. Thus every g>1 uses M strictly in this case, and is at an end since two internal cuts <=.604 give H_g>0.

### Pressure bound for full gaps

Suppose there are n>=4 full gaps and a free bridge (g>1). I claim

    p < .0965.

The proof compares the two ends independently. Suppose otherwise. Every end bridge uses M or is at a tie with positive lambda. Write u for its outer cut (against the anchored gap), V for its inner cut. Then .396<=V<=.604 and H_g(u,V)>=.0965, even at g=1.

Construct a comparison first spacing G in [1,1.09] by solving the following auxiliary equations for U and G.

    k(1-U)+(s/a)j(1-U)=k(U)+T(G)j(U),
    G=max(1,sqrt(U^2+.43^2)).

Use the appropriate end slope. The first equation has a unique solution U in (0,1) at fixed G by monotonicity and signs. It decreases with G, so the second has a unique solution by endpoint comparison. One has U>.75 since at U=.75 the second equation gives G=1 and the left side of the first exceeds the right. The magnitude of the derivative of this first-equation solution with respect to g on [1,2] is at most .13 and at most .065 if the auxiliary U>.90. Indeed its numerator is j(u) sec^2(ag/2)/2<=.504 and its denominator is

    j(1-u)+j(u)+(s/a)cos(a(1-u))+T(g)cos(au).

Use s/a>=2.64, and if U>.90 then s/a>8 by the auxiliary equation. The actual u is at least that first-equation solution at g, since the tie's inner rule on the anchored gap has marginal no larger than M. In particular for g<=G it is >=U, and for g>=G it is >=U-gamma(g-G) for the stated derivative bound gamma.

For use below, pressure_check.py verifies the following elementary inequalities over .75<=U<=1 and .396<=V<=.604. Write c=.9993 and let y solve

    (G+y)^2-c(U^2-2 gamma U y+V^2)=3.985(.0965).

The constant term after moving the right side over is negative. The positive root gives 0<y, G+y<min(1.4,U+.5). It follows that g>=G+y. Indeed if g<=1.4 then H_g>=.0965 implies g^2-c(u^2+V^2)>=3.985(.0965), by the cosine series. Use the preceding lower bounds on u and drop the positive quadratic term in its square. For g>1.4 the comparison is automatic.

Define E(g,u,v) as the sum of the normalized charges of the anchor at 1-u, the bridge at (u,v,g), and the c charge (the original function 2(z-sin z) rescaled) at 1-v. A lower bound to the attainable maximum is obtained by putting both end bridges at their G's and assigning any unused length to an interior bridge. Ignore all interior R's. At each end the minimum E(G,u,v) occurs at U and the unique v_0 satisfying

    k(v_0)+T(G)j(v_0)=2k(1-v_0).

Indeed v_0 is between .42 and .5 by substitution, U+v_0>G, and both partial derivatives of the convex function vanish. Each remaining gap not in these two pairs just contributes its midpoint charge. This construction works also at n=4 since there is at least one interior bridge.

For an upper bound to the charge of the purported maximizer use test cuts U at both ends and .5 on all internal gaps. All internal bridge interactions vanish. Also deduct .86(V-.5)^2 at each end. To justify this deduction, along the segment between the true minimizing cuts and these test cuts every internal cut stays within [.396,.604]. For each internal gap the sum of the two second derivatives in its split variable is >=1.72. Each M contributes j(x)+T(g)cos(ax)>=.89 for x>=.396, each A contributes 2j(x), and if both occur use that the two cuts sum to one (the M contribution is >=.998x+.498). There are no cross terms for fixed rules. At a change of rule the convex function has an upward derivative jump. Integrating the resulting quadratic bound from a minimum proves the deduction.

We compare E(g,U,.5) to E(G,U,v_0). At fixed G the increase to .5 costs at most 1.07(.5-v_0)^2, since the M second derivative plus the opposite A second derivative is <=2.14 on [v_0,.5]. A lower bound v<=v_0 used in the checker is the small root of

    .5 v^2 + .501 G v = .999(1-v)^2,

by the equation for v_0. The decrease from G to G+y at fixed (U,.5) equals the integral of H_g(U,.5). On this entire range (M applies) we have

    H_g(U,.5) >= (.9988 g^2-U^2-.25)/4-.0003.

This uses g<=1.4, 1-cos x>=x^2/2-x^4/24, and the doubled denominator in [3.985,4]. A negative numerator in the displayed fraction has magnitude <=.252. The right side is positive at G+y by the checker. Further increase of g cannot increase the charge, by monotonicity of H_g in the M region followed by the constant A piece. With h the right side at G, the checker verifies

    h y + .9988(G y^2/4+y^3/12)+.86(V-.5)^2 > 1.07(.5-v)^2.

Thus the upper bound is strictly below the attainable lower bound at both ends. This contradiction proves the claim. Run python3 -B pressure_check.py. Its Arb checks subdivide the U,V rectangle dyadically, with gamma=.13 wherever the cell is not certified above .90, and accept 680 leaves.

### Consequences and mixed bridges

If an interior free bridge uses pure M (including a tie with lambda=1), both u and v are <=.552. Otherwise the marginal at a cut x>.552 is at least k(x)+T(1)j(x) whereas the opposite cut z=1-x<.448 has marginal at most max(2k(z), k(z)+T(1+z)j(z)). The latter is smaller by substituting .552 and .448, respectively. Here use monotonicity and g<=1+z when the opposite bridge uses M. This gives H_g>=(.9993-2(.552)^2)/4>.0965, impossible.

We next show that a genuinely mixed free bridge (0<lambda<1) cannot coexist with another free bridge. At the mixed one p>0, since H_g>0 when g=u+v with both cuts positive. There is no free pure A bridge. Vary the mixed length by epsilon and a second free length by minus epsilon. In the minimizing split for the varied data the mixed equality persists. The minimizing cuts converge by compactness and uniqueness, and the stationary coefficients converge by the same argument and their uniqueness. In particular the difference of changes of the two adjacent left cut distances, right one minus left one, must equal epsilon. If the second bridge is mixed too its equality persists as well. On such equalities use the A expression for evaluating the charges, since the M and A expressions agree. Equivalently the original frozen first variation applies along these constraints, so all linear terms sum to zero by cut stationarity and the common p. For two mixed bridges the remaining change is strictly positive by positive curvature in the cuts, impossible at a maximum.

For precision consider the second bridge pure M, allowing a tie. Use its M expression for a lower bound during the variation, freezing all remaining coefficients at their stationary values. Let z_i be changes of the left cuts, indexed in order. In the quadratic form of the Hessian (before division by two), internal cut diagonals are at least 1.8 and anchor gap diagonals at least 3.5 at the original data. These bounds follow as above, using .998x+.498 for M, 1.997x for A and the anchor derivative. Replacing a mixed bridge by A along its equality preserves these bounds. The varying M bridge contributes in addition

    -(1+a^2 p) T(g) epsilon^2 + 2 epsilon (b_i z_i-b_{i+1} z_{i+1}),

where the bridge is between gaps i and i+1, and b is j(cut) sec^2(ag/2)/2. Indeed the M spacing decreases by epsilon. The b's are nonnegative, bounded by .504 at an anchor gap and .305 internally. The two gaps on the mixed bridge have z_{j+1}-z_j=epsilon. Minimizing just the diagonal part under this restriction costs at least .9 epsilon^2 for an internal mixed bridge, and (1/1.8+1/3.5)^(-1) epsilon^2 for one at an end. At the minimizing vector the linear cross term above is nonnegative, even if the bridges share a gap. If i=j-1 then z_j has sign opposite epsilon and if i=j+1 then z_{j+1} has the same sign. Departing from that minimizing vector costs the full diagonal form in the increments. Hence completing squares loses at most (.504^2/3.5+.305^2/1.8) epsilon^2 from the cross term, since the M bridge must be at an end. For n>=4, p<.0965 implies g<1.33 by the formula for H_g and u<=1,v<=.604, so (1+a^2 p)T(g)<.67. For n=3 use g<=1.604 giving (1+a^2 p)T(g)<.82, with the mixed bridge necessarily at an end. Thus on the constrained changes the quadratic form is strictly positive definite (also when epsilon=0). This dominates the higher order remainder since the changes tend to zero. It contradicts maximality.

Finally if p=0, any free interior bridges must use pure A. We can transfer all their excess length to just one, leaving all other lengths unchanged. Indeed replace each such bridge expression by A everywhere. This can only lower the maximand after minimizing over cuts, and at the old spacings the same stationary combinations prove the minimized value unchanged by convexity. The resulting bound is independent of those spacings. The new list thus attains the same optimum and can still use those pure A rules. The same argument works for free A end bridges. This completes the spacing theorem.

## Gap counts, position of the short gap, and compression

Here is a strengthening of the spacing theorem. Retain the scaled notation. Write N=floor((L/a+1)/2) with L in original units. It suffices to consider

* N full gaps, if N>=2.
* N+1 gaps with exactly one short gap, only if L/a>2N. This short gap is internal unless N=1, in which case it is at the smaller slope (either in a tie).

This includes N=1 because L/a>2. Full gaps mean length one in scaled units. No count below N is needed.

First, a short end gap can be swapped with the adjacent full one. In the resulting list let the split be (d,u) and (v,w), with d on the anchor and g between u and v. The cost is the sum of D_s(d), F(u,v,g), and a term G(w) on the next bridge with all its other parameters fixed. For n=2 choose the full gap on the larger slope s so G is the other anchor charge. In both cases G'<=D_s' since T(g)<=tan(a)/a on M (where g<=2) and the bound for A follows by k(w)/j(w)=tan(aw/2)/a. If d>w, exchange d with w and u with v to give old cuts costing no more. If d<=w then u-v>=1-l for short length l. Move 1-l from u to v, costing no more by symmetry and convexity. Thus the old minimum cannot be greater.

A bridge incident to a short gap cannot be free. Otherwise the common marginal of that gap must equal F_g there. On M the difference between F_u and F_g in unscaled charges is (cos v-cos(g+u))/(1+cos g)>0 for u>0. This contradicts stationarity. The same holds for v and A has zero spacing derivative.

If an internal short gap l exists and any bridge is free, then -p>=2k(l/2)>=.249l^2 by the larger cut marginal. At any free bridge (an end, M) the pressure formula gives

    .997 g^2 <= 1+.604^2-.98 l^2

by k(g)>=.997g^2/2 for g<=1.604 and 1+cos(ag)>1.99. Thus the sum of the excess lengths of at most two free bridges is strictly less than 1-l. Indeed .997(1.5-.5l)^2>1+.604^2-.98l^2 by completing the square. The same strict excess bound holds without free bridges. Consequently for any count n a short gap implies L/a<2n-1.

Now if L/a>=2n+1, count n cannot be optimal. For n=2 the old bridge has length >=3 and cannot save any interaction R. Inserting a third full gap and using full lengths at both anchors strictly improves the charge, even ignoring all interactions, by monotonicity and the extra midpoint charge. For n>=3 let the old list be full (a short gap was already excluded). Compare n+1 full gaps with both end bridges of length one and all slack in an interior bridge. As in the pressure proof lower bound the attainable charge by ignoring all internal R, using the two E minima at G=1, and midpoint charges for the rest. In the old list take those same anchor cuts, every internal cut .5. For n=3 the two E terms then include one extra midpoint charge, since each end counts both halves of the same internal gap. Subtract it. In general the old test value is the sum of the two E terms plus n-4 midpoint charges, whereas the comparison has n-3 midpoint charges in addition to its two E terms. At fixed anchor cut the change to .5 increases each E at most 1.07(.5-.42)^2 by the pressure proof at G=1. Increasing g can add at most .005 to each E since H_1(U,.5)>=-.064, and H_g increases with derivative (1+a^2 H_g) T(g) >=.49 up to the tie (the function then becomes flat). Thus total possible increase is less than .024, against an extra midpoint charge >=.9999/12 in the comparison. This proves the count claim.

**Compression.** In a list allowed by the spacing theorem, consecutive internal full gaps each bordered on both sides by unit bridges have identical left cuts. Indeed for two such gaps with left cuts x,y, if x>y their intervening bridge uses pure A. The other bridge marginals are at least the A marginals, so stationarity implies x<=.5<=y. If x<y then M applies strictly, while on each of the two other bridges the M marginal is an upper bound, so x>=.5>=y. Both are impossible. Thus an arbitrarily long run can be represented by a single split variable. Keep its multiplicity m and use (m-1) copies of the sum of the two A half-charges for the internal bridges, since each is at equality. Minimizing with these identifications gives exactly the same minimum. There are at most two end gaps, two more gaps next to the end bridges, and either one short gap or two further gaps next to a possible long interior bridge. The remaining runs number at most two. Thus at most eight split variables per side suffice, independent of a. This observation also applies at nonmaximizing spacings subject to the same structural restrictions.

## Derivation of the split formula (research log)

Work in scaled charges as in the pressure proof. A bridge is marked M, A or K (mixed equality). At K put g=u+v. The difference between the M and A marginals in each of u,v equals H_g there, by the half-angle addition formula. Thus passing across a tie adds the same force mu=lambda H_g to either A marginal. Equilibrium determines mu successively by taking the preceding force plus the left A marginal minus the right A marginal (use actual anchor or M marginal on a non-tied incident edge). In a repeated run this is an arithmetic progression, so only its extremes need testing.

For consecutive K joins all left cuts are d+offset with known offsets. The sum of the left marginals minus the right, using A at ties, is zero by cancellation of mu. Each marginal is a linear combination of k and j, so the equation at displacement z from a fixed reference is f+B j(z)+C k(z)=0, with B,C its first two derivatives at the reference. The root with positive derivative is
z=2 atan(-a f/(B+sqrt(B^2-2Cf-a^2 f^2)))/a
when the reference has positive B and displacement is small. These conditions hold at a reference with all distances feasible, using the midpoint of the admissible split range if necessary. This eliminates all cut variables by elementary operations. This led to the finite formula below and its interval evaluation.

## The evaluated formula

Here is my answer, in terms of real roots. No search over curves, continuous minimization, or selection of a cutoff near zero is needed in this version. It uses the **same equations of bounded size** at every angle. See form.py for the expressions and evaluate.py for interval evaluation. The angle range 0<a<=.085 includes all the angles asked for below 4.823 degrees.

For each pair of rows below take the indicated stationary roots (at most six real unknowns in total, including the two coordinates of the central geometry). At a root put in the list the **number**

    sin(a) [ 2(s-r)+sum_i(q_i+y_i) - a^3 (P_1+P_2) ].        (E)

Here s=tan r and P_i is just the sum of the indicated elementary terms in scaled units, with no minimization. **E(R_a) is the least number in this list.** Use the root giving that number in the chain construction above, multiplying all angular distances in each row by a and all path coordinates by sin a. At K use lambda=mu/H_g. Either root of a tie gives an optimum. Both conventions give this same answer. Below I specify also how to take the finite root list in case of singularities.

### Central quantities

Use unknowns m,z, with X_1=m+z, X_2=m-z on the closed localization domain. Set h=C/S and

    D=2 sqrt(m^2+h^2 z^2),  s=sqrt(D^2-1),  r=atan s,  beta=-atan(h z/m),
    q_i=(X_i-C)/S,    y_i=b-2 atan q_i,    T_i=(y_i-r-/+ beta)/a.

In this section only T_i denotes the available scaled span, taking minus on side 1, plus on side 2. Define N_i=floor((T_i+1)/2). The count is either N_i full gaps or, if T_i>2N_i, N_i+1 with one short gap, as in the count theorem. Discard counts below two. See [the five-count bound](#at-most-five-possible-gap-counts-per-side) for a direct short list. To generate the finite index set before knowing the root, one may simply use the integer counts 2 through 1+floor(1/a) and test the inequalities for T_i. Indeed y_i<.8 and r>|beta|. At N_i=1 the smaller slope is always s since tan(.375)<.436.

### Rows (one per side)

Number n gaps from 1 to n and their bridges from 1 to n-1 (the code numbers from zero). Lengths of full gaps and fixed bridges are 1. A free bridge means g>1. Use exactly the following options. Repetition at a tie is harmless.

* All full, all bridges fixed. Use one extra variable w and one equation T_i=2n-1.
* All full, one free bridge. Mark it M (only at an end), K or A. Its length is determined by the span.
* All full, both end bridges free M, others fixed. Take the first length as unknown, last determined by the span. This option requires n>=3.
* All full, one free A anywhere, with any subset of the remaining end bridges free M and all others fixed. Use the free M lengths as unknowns. The A length is determined by the span.
* One short gap as in the count theorem, all bridges fixed except for any subset of the end bridges not incident with the short gap, free M. Take these free lengths as unknowns. The short length is determined by the span and must lie in (0,1).

In each case use the sum of gap and bridge lengths equal to T_i for the length determined by the span. For any still unmarked fixed bridge, use M at an end between full gaps, M or K between internal full gaps, and M, A or K when incident with a short gap. Compress as proved above. In a compressed run all joins are K. Fixed end bridges between full gaps must be M since .68+.396>1 (with two anchor cuts the inequality is even stronger). Internal full neighbors at a unit bridge cannot have strict A by the same marginal comparison used in compression. Thus these choices suffice. For each n the number of rows is O(n) even before applying (P), since the number of uncompressed marks is bounded. Use [the position rule (P)](#uniform-bound-on-the-number-of-positions) to make this O(1).

### Explicit split and row value

Write l_j for a gap length, d_j for its left cut and u_j=l_j-d_j for its right cut. At a K join impose

    d_{j+1}=d_j+g_j-l_j.

For the moment use A at every K. For any group of consecutive gaps connected by K, including singletons, sum the left minus right marginal at each gap. A marginal is evaluated at the distance on that side of the cut using the derivative formulas at the start of the spacing theorem. For a repeated run just add the internal A contributions by multiplicity. With d the first left cut, all the others in the group are d plus known offsets. These are nonnegative since g>=1>=l. Discard if an offset is >= its gap length. At d=0 let f,B,F be the sum just described and its first two derivatives in d. Then set

    d = (2/a) atan( -a f / (B+sqrt(B^2-2 F f-a^2 f^2)) ).

Indeed the sum at d is f+B j(d)+F k(d), by addition of angles. Its derivative is positive throughout the feasible split range, including at zero (each positive gap has a positive contribution on at least one side). Use the half-angle quadratic and the root with positive derivative. Require a real root with all cuts strictly interior. An isolated gap between two A rules just has d=l/2.

Now restore the K joins from left to right. Add the same unknown force mu to both incident A marginals, determining it by equality of the two marginals of the gap on its left. In detail, subtract the right A marginal from the completed left marginal. The sum equation already gives stationarity at the final gap in the group. The equality of the two force increments follows from

    j(u)(T(u+v)-T(u))=H_{u+v}(u,v)=j(v)(T(u+v)-T(v)),

where T(g)=tan(ag/2)/a as in the spacing proof. Check 0<=mu<=H on each K. Within a run the forces are an arithmetic progression of difference 2k(d)-2k(1-d), so only its two extremes need checking. Require u_j+d_{j+1}>=g_j at M and <=g_j at A. Write mu_j=H_{g_j}(u_j,d_{j+1}) at M, mu_j=0 at A, and the force just obtained at K. Let V_j be the common completed marginal on gap j. These equations prove cut optimality, since their mixture gives zero gradient in the convex split problem.

For the row value P_i add D_s(a d_1), D_{q_i}(a u_n), and F(a u_j,a d_{j+1},a g_j) over the bridges using the unscaled definitions, then divide by a^3. At K use A in this sum. No optimization occurs in this evaluation.

### Remaining equations

If there is a short gap j set w_i=V_j. Otherwise if a bridge j is determined by the span put w_i=-mu_j. In the all-fixed case use the extra unknown w_i. For **every** independent free M length impose w_i=-mu_j. Check

    -mu_j<=w_i on all bridges,     w_i<=V_j on all gaps.

For the repeated gaps it suffices to check the extreme forces and marginals as they vary arithmetically. Put A_i=k(d_1), B_i=k(u_n) on side i. The last two equations are the two components of

    gradient [2(s-r)+sum(q_i+y_i)] / a^2
       = sum [ A_i gradient s + B_i gradient q_i + w_i gradient(a T_i) ],     (G)

where gradients are in (m,z) and apply only to the indicated central quantities. These are explicit elementary expressions. See Geometry.eq in form.py.

To verify necessity, regard all positive gap lengths and all bridge lengths on each side as variables with one linear sum constraint (in unscaled units the sum is a T_i). Use the differentiability proof of the spacing theorem, which also gives derivatives A_i and B_i with respect to the slopes after dividing original charges by a^2. Equivalently the slope derivative of D_s(az) is a^2 k(z). A full gap length can decrease and a unit bridge length can increase. The constraint gradients for both sides with respect to the two central variables have full rank. In fact, put J_i=2/(S(1+q_i^2)), M=4m/D^2, Z=4z/D^2. The two derivatives with respect to m of a T_i are -J_i-M/s respectively minus and plus h Z. Both are negative. The z derivatives are -J_1-h^2 Z/s+hM and J_2-h^2 Z/s-hM, strictly negative and positive respectively by the localization bounds. Thus we can vary every individual length independently and solve for (m,z) by the implicit function theorem. This remains valid if a localization bound is attained since the constructed paths work in an open neighborhood, and an improvement there would still contradict global optimality. The elementary first derivative tests in these length coordinates give (G) with the unique row multipliers w_i and exactly the inequalities and equalities above. The tests are made in the original list, before compression or restricting to the smaller pattern family. Conversely every retained root gives the path of the attainment proof. This proves (E) as soon as the root operation is specified.

### Finiteness of this root formula

Use all isolated admissible roots, with one representative per connected smooth cell if a root set has positive dimension. Here are precise details showing that this is a finite elementary root operation, even at exceptional angles. Use tan(ag/2) for each independent free length variable g. Leave m,z and any w variables alone. All root equations and inequalities can be written by algebraic operations, real square roots and sign tests over the input sin(a/2), cos(a/2), a. Indeed the angles r,beta and atan q_i have algebraic sines and cosines. A dependent length times a is their linear combination with integer multiples of a,b and the other bridge angles. Sums and integer multiples need just addition formulas. The angles themselves where used in domain tests are bounded. In particular a T_i is in (0,.8), all free lengths are <=3 in scaled units by the count test, and the remaining length after subtraction from the span can first be tested before taking trigonometric functions of cuts. Use 2 sin^2(ag/2)=1-cos(ag) and positive half-angle cosines or the half-angle tangent to avoid any ambiguity. Domain tests on sums can equivalently be done step by step on the unit circle, tracking the quadrant at addition. In particular the split expression uses atan only in reading off the angle. Its half-angle tangent is given directly. Only a bounded number of distinct lengths arise because of compression. Repetition as a coefficient or the input constants cos(ka), sin(ka) for known integers k does not increase the algebraic degrees in the unknowns. Auxiliary positive square roots may be adjoined as coordinates with their defining equations, clearing denominators while retaining their sign tests.

For completeness, the following explicit convention for taking real roots works without any assumption of genericity. To obtain sign cells for such a finite polynomial list, project out the last variable X by keeping all coefficients in X. For every subset take its product Q, keeping its coefficients as well. For each possible positive degree d truncate Q after degree d, writing the result as P, and keep every square minor of the coefficient matrix of
(U,V) -> U P + V P' with deg U<d-1, deg V<d and the prime differentiates in X. Recurse on the projected list to dimension zero. Over each cell returned, take the ordered distinct real roots of the product of the nonzero specialized polynomials, and take both root sections and intervening open sectors. At samples use the indicated ordered univariate roots and midpoints, one unit beyond any solitary endpoint, or zero on the whole line. Test the required signs at the resulting samples.

Here is a proof of the rule. The coefficient signs fix membership of the product and the degree. Its relevant matrix ranks are constant. The nullity at actual degree d is deg gcd(P,P'), by dividing both polynomials by their gcd and using coprimality in the displayed relation. Thus the number of distinct complex roots is constant. Locally roots stay near the original roots with the same total multiplicities (by boundedness of roots at fixed degree and subsequential limits of factorizations). Hence none splits, real roots stay real by conjugation, and multiplicities and membership in individual factors stay fixed. The ordered real roots are smooth on each base cell by using the derivative of order one less than their multiplicity in the implicit function theorem. This proves by induction that the sections and open sectors are connected by piecewise smooth paths, lifting base paths by the sample prescriptions with vertical segments as needed, and signs are fixed by continuity. On any retained cell the length is constant. Differentiate along its paths, using the split stationarity and (G). At a tie both rules have the same derivative along the equality, so the force mixture gives the correct derivative there too. Every allowed varying length has price w_i, all fixed lengths have zero differential, and the two sum constraints give precisely the cancellation in (G). This proves constancy and the finite rule. For isolated roots the direct equations suffice, as in the interval evaluations below.

Unlike a growing word search, the stationary systems in this formula have at most six real variables before algebraic expansion and bounded algebraic degrees independent of the gap count. The finite-root convention is for mathematical completeness. It is unnecessary to form large projection matrices in the evaluations reported here.

## Faster evaluation and the numerical certificates

These extra pruning rules avoid large numbers of tied or dominated cases. They are optional in the mathematical root formula. All constants in this section are in the scaled variables of the spacing theorem.

1. If T_i>2n+.60 and n>=4, n full gaps cannot be best. For T_i>=2n+1 this is already proved. Otherwise put n+1 gaps on unit spacings, taking the third gap of length T_i-2n. Neither end pair is affected. Repeat the count comparison at G=1. The extra contribution is >=.9999(.60)^3/12. At G=1 we have v_0>.437, so the two possible gains of the n-gap list total at most 2(1.07(.063)^2+.064^2/(2(.49))), strictly smaller.
2. With a short gap and any free bridge, that bridge is an end M. The cut on its internal gap against this bridge is <=.5. Indeed the other incident bridge has length one (there are at least four gaps) and the other marginal is bounded above by its unit M expression. If the cut were larger than .5 the marginal against the free bridge would strictly exceed it. Thus for the common price w=-p we have .249 l^2<=w<.064, where l is the short length, by H_g and the two cuts <=1,.5. Both short cuts are below .26 by 2k(.26)>.064. Hence short joins with internal gaps use strict A because .26+.604<1. Also .997 g^2<=1.25-.98 l^2, so g<=sqrt(1.26-.98 l^2)<1.13. Consequently
   T_i-(2n-2)<=l+2(sqrt(1.26-.98 l^2)-1)<.52
   by Cauchy-Schwarz. These are the restrictions used in bounds.
3. With a short gap and all unit bridges, if n>=5 it suffices to test positions 2,n-1 and one middle position. Indeed, otherwise at least one internal full gap intervenes on each side between the short gap and the end gap. Write m_1,m_2 for the two counts of such gaps. Compress each run to one split variable. Restrict those variables to [.396,.604] and anchor distances to [0,.32], which we know retains the optimum. Both outer bridges now use M, which separates additively in the two cuts. Thus the dependence on the anchor slopes is only through additive terms after minimizing the anchor cuts. The remaining minimum is symmetric in m_1,m_2 by reversal and is an infimum of affine functions of these multiplicities on a fixed domain. It is concave in the multiplicities, so for their fixed sum it is maximized at either nearest integer to the middle. This uses *maximization* of a deficit. One may move a maximizing short gap there before applying the outer stationarity conditions. The argument does not require that the two sides of the escape path have identical lists.

For reproducibility use python3 with python-flint (here 0.9.0), NumPy, and assertions enabled. Run from this directory

    sh check.sh
    python3 -B evaluate.py 4.7 3.5 1 .01
    python3 -B witness.py 4.7 real

The last command prints a rounded CSV chain in the actual rhombus units. Omit real to use width units. A row with an arc gives the endpoint, center and counterclockwise angular sweep from the preceding point. These coordinates illustrate the exact construction. Do not rely on rounded coordinates to retain exact tangencies. The checks in samples.py include expanding the actual links and adding their Euclidean lengths and the arcs for every example up to 1000 gaps per side. This last check is an independent numerical consistency check using overlapping enclosures of diameter below 1e-15 for differences. Exact projection equalities and exact lengths follow from the proof.

### Reading samples.txt

Each output line starting with an angle in degrees gives the normalized length, actual length, two row labels, box count and root box count (duplicates possible). Each length is correct within 1e-17. A decimal integer in the row is a run of that many full gaps, the letter s is a short gap. Bridge letters M,A,K are as above. Digits after the underscore are the indices of the independent free bridges, numbered from **zero after compression**. A slash indicates the index of the dependent bridge. For example 1M1K2AsA3K1M1_05 means ten gaps with a short one, two end bridges independently free, two intervening arc bridges, and multiplicities two and three at the indicated runs. A coordinates line gives m,z then the independent variables on the two sides in order, meaning either the free lengths in index order or w in an all-full fixed row. **An exact specification for each sample** is the unique root with those labels within 1e-16 of each printed coordinate, or within the explicitly printed radius when one is given. That box is checked separately. On repeated unit joins the K coefficient is obtained from the arithmetic progression above. In the all-full all-fixed MM compressed case the middle split is 1/2 by symmetry of the separated M terms, and all its internal coefficients are exactly one.

### Verifier details

The proof for all a uses constants.py, localize.py, charges.py and pressure_check.py for the stated finite inequalities. constants.py uses k(x)>=x^2(1-(.085x)^2/12)/2, j(x)>=x(1-(.085x)^2/6), T(x)<=tan(.085x/2)/.085 by monotonicity of tan(z)/z, and the corresponding elementary upper bounds on k,j. It includes the remaining strict comparisons for boundary and spacing constants. The other files are explained at the corresponding lemmas. The root formula itself is uniform and does not depend on any successful Newton search.

Here are details for checking the additional sample evaluations. The interval checker uses Arb balls including forward differentiation, with 126 bits for the first 33 evaluations and increased precision for the very small angles as specified in precision in evaluate.py. It narrows only by necessary conditions on a globally minimizing root. Starting bounds are .5135<=m<=.537 and |z|<=.0435. In form.py, Param, Geometry, branches, solve, charge and system implement the scaled equations and the rows in order. In branches, the exceptional indices are ends, gaps incident with free bridges and the possible short gap. A join is retained explicitly if either incident gap is exceptional. The bounds on split distances are imposed as proved above. For the split formula at d=0 a marginal k_0 k(x)+j_0 j(x) has first derivative k_0 j(x)+j_0 cos(ax) and second derivative k_0 cos(ax)-a^2 j_0 j(x) in x. If the radicand or B is not certified positive the checker allows further subdivision, never excluding a root merely for excessive width.

The following facts justify the interval contractions in evaluate.py.

* A_i,B_i are in [0,.052] from the .32 cut bound. All w are between -.51 and 1.52 by the derivative tests. Indeed at g<=u+v the maximum H_g is at g=u+v and is at most (sec a-1)/a^2. V_j<=1/2+tan(a)/a by considering its non-anchor side. On a free M the upper price bound .26 follows from k(u)+k(v)<=1 and k(g)>=.9993/2. On a free K the price is nonpositive. Use the sharper pressure bound when applicable. For n>=3 an independent free M has g<1.61 from the cut bounds, improved to 1.33 for n>=4 by the pressure bound without a short gap and to 1.13 with one. At an interior short gap w>=2k(l/2). This inequality holds also at a short boundary gap since D_s'>=2k on [0,1] in scaled notation. An incident non-A bridge requires l>=.396 when the other gap is internal, or l>=.46/(s/a+.16) at the base, and analogously for the top. Indeed the outer anchor distance d must then be at most l, and its marginal is at least 2k(.68)>.46 and at most d(s/a+.16).
* For a free M, k(g)=(k(u)+k(v)-2w)/(1-a^2 w). Inverting by the principal arcsine contracts g. The bound [.498,1.31] used with this inversion holds on [1,1.61]. With two free M lengths one can subtract the dependent length from their known sum.
* Write U_0=2(s-r)+sum(q_i+y_i). The unscaled central derivatives are U_{0,m}=2sM+2/S-J_1-J_2 and
  U_{0,z}=z(8s h^2/D^2+8(m-C)/(S^3(1+q_1^2)(1+q_2^2))).
  Here h,M,Z,J_i are as in (G). In uc, U_{0,mm}=8s/D^2+8mM(1/s-2s/D^2)+sum J_i^2 q_i. Move all of (G) to the left. The coefficients of w are the negatives of the span derivatives displayed after (G). The s derivatives are D^2(M,h^2 Z)/s. In center use the first equation to contract m by the mean value theorem in U_{0,m} about the midpoint while enclosing the remaining terms on the box. The second gives z by division by the displayed coefficient of z, enclosing all remaining terms on the box. Use the two equations jointly to contract w by ordinary linear solution. If denominators have uncertain sign the corresponding contraction can be skipped.
* First bound the center with the universal ranges and enumerate every count allowed by its spans. The floor of the lower endpoint in ids gives a starting count. The loop checks all smaller counts excluded by it using the necessary upper span 2n+1. Enclose the prices and anchor derivatives for each side separately, repeating the contractions with their interval hulls. Pair all survivors up to exchanging sides. This symmetry is valid by changing z to -z. For each such pair repeat the contractions on just those rows. Every division into subboxes uses both closed halves. The float choices of order, number of contractions and split axis do not affect coverage.
* For the remaining equations F_0(x)=0 use a Krawczyk test. For midpoint m_0 of the variable box I, let J enclose its Jacobian, and let P be a point approximation to the inverse of its midpoint. Every root lies in
  m_0-P F_0(m_0)+(Id-PJ)(I-m_0).
  This follows by integrating the derivative along a segment. Intersect, or if the image lies strictly inside I and the maximum absolute row sum of Id-PJ is <1, the mapping x -> x-P F_0(x) is a contraction into I. It has a unique fixed point and P is invertible by the same norm test, giving a unique root. Further enclosures preserve that root. A small box can be enlarged for the existence test, checking containment first. Smoothness of the row equations on the box follows from the explicit split formula with positive radicands and denominators and fixed choices of M,A,K, regardless of feasibility of the whole box. A feasibility check may discard a box only by a necessary inequality failing throughout.
* Retained enclosures are compared by strict inequalities on (E). A possible root need only supply a lower bound unless it is used as a witness. The witness is checked by valid with interior gap and split lengths and with the required bridge and mixing conditions. For exact ties, same uses a further uniqueness test on a box containing both enclosures with identical analytic equations. Besides identical rows, the permitted identities of signature are as follows. At unit spacing with a short interior gap, both outer M bridges separate their cut terms. In MAM one may exchange the two internal gaps while reversing their splits. In MAAM one may exchange the two runs around the short gap by reversal. For MMKAKMM and MMAAMM with both end bridges free M and with respectively a central dependent A or a central short gap, reverse the inner part between the two *fixed* M bridges. These M expressions separate at their fixed lengths, leaving the outer parts unchanged. The two runs trade multiplicities. In each of these identities the internal charges are identical under the permutation, the anchor terms untouched, and the common marginal of the short gap, if any, is the same. For the central A case the dependent length is unchanged and w stays zero. Hence both (G) and the lengths agree identically there. No tolerance test is used to decide a tie.

The numerical evaluator is an accelerator for the formula. Its finite precision and depth limit can lead to a failed assertion or inconclusive evaluation near multiple roots. The mathematical root rule handles these cases as well. None of the reported certified samples requires the singular fallback.

### At most five possible gap counts per side

Here is an optional sharper integer rule. It makes the size of the explicit list in (E) at most O(1/a^2) even before any numerical contractions. Set m_* to the unique root in [.5135,.537] of

    2 sqrt(4m^2-1)/m + 2/S - 4/(S(1+((m-C)/S)^2)) = 0.

Evaluate the common span T_* at (m_*,0). For each side take only the integers n>=2 satisfying

    (T_*-33a-1)/2 <= n <= (T_*+33a+2)/2.

The length of this interval is <5. The two types of count must still satisfy the tests in the formula. Before (P) each count has only linearly many rows, and the root operations per pair have bounded degree and bounded dimension. This refinement also shows why an arbitrarily large number of pieces can be handled by the same equations.

**Proof.** Use the price and anchor bounds and the central derivative identities in the verifier details above. The scalar expression is U_{0,m} at z=0. It has opposite signs at the two endpoints and derivative at least 2/(s m^2)>17 there and throughout the interval. On the localization domain the coefficient of z in U_{0,z} exceeds 2.14. Also

    U_{0,mz}=2 M h^2 Z (1/s-s) + J_1^2 q_1 - J_2^2 q_2

has absolute value <4. The m,z derivatives of each a T_i have absolute values <10.5 and <1.8 respectively. Those of s are bounded by 9.6 and .002. These comparisons follow by substitution using .225<s<.4, h<.043 and the localization bounds, as checked in counts.py. Thus (G) gives |U_{0,m}|<33.1a^2 and |z|<2.62a^2. Moving to z=0 at fixed m, then using the scalar derivative bound, gives |m-m_*|<2.62a^2. All segments in use stay in the convex localization domain. Hence |T_i-T_*|<33a. Finally 2n-2<=T_i<=2n+1 by the count theorem, proving the rule.

## A certified switch

There is a change of optimal path at a unique angle in the interval [4.79621277,4.79621278] degrees. In degrees the change lies strictly between

    4.79621277093568988     and     4.79621277093568990.

On the lower side within this interval an optimal path has eight straight pieces and two arcs. On the upper side it has four straight pieces. At the change both paths are optimal.

**Proof.** Run switch6.py, included in check.sh. It executes the global enclosures just described on the entire angle interval, using both endpoints in a single ball. Only three root boxes remain up to exchanging sides. Each has two full gaps on both sides, with the single bridge determined by the span, and the two sides carry the same letter. K is more expensive than both other branches by strict interval comparisons. For each of M and A a separate inclusion test gives a root at every angle in the interval. A uniqueness test on a common larger box identifies it with any possible optimum of its label. All strict bridge tests are verified. In particular these roots are simple, and vary smoothly by the implicit function theorem and uniqueness. When differentiating the normalized length on these two branches one can hold m,z fixed, since (G) is precisely stationarity in them after using the dependent bridge. Forward interval differentiation in a gives the M minus A derivative per radian in [-.015935,-.015925]. The endpoint brackets after 42 bisections have strictly opposite signs, positive at the left and negative at the right, verified independently at those endpoints in switch6.txt. Continuity and the derivative sign prove the assertion. This is a local result about a transition. The formula (E) is independent of any assertion about the number or ordering of transitions.

## Record of other trials and checks

The directory exploratory contains the initial scripts and intermediate logs. These are for provenance only and are unnecessary to reproduce the proof. Use PYTHONPATH=. from this directory if running those that import form or evaluate. Some experiments use SciPy.

* The nested floating optimization of full gaps in explore.py sometimes selected a local branch. At 4.8 degrees its arc value loses to the four-link path in samples.txt. Assuming that the polygons continued optimally would also have failed, for example at 4.7 degrees. The short-gap comparison and the M,A,K rules allow both effects.
* loc.py tested the possible localization by linear programming with a guessed improvement in the upper bound. coarse.py removed that guess. The final five affine tests need only the elementary upper path and no floating LP certificate.
* The cubic experiment in charge.py suggested unequal cuts at the two ends of a cluster. A charge bounded using only the total bad length was too coarse to cover all boundary terms. The protected-end comparison (B) keeps the larger of the two extreme gaps and compares its bridge directly.
* pressure.py, press2.py and press3.py varied the end comparison. An estimate without the loss for the inner split can overestimate the maximum. The final curvature deduction and comparison G avoid having to guess a pressure from examples.
* center.py estimated the curvatures of the cost before subtracting the two allowances. I considered using them to impose symmetry. Switching between different maximizing lists prevents an immediate smooth convexity argument. Keeping both central coordinates avoids any such assumption.
* smoke.py tested the reduced equations against SciPy solves, and examine.py and the logs fast, fast2, fast3, sweep, testlog and tiniest record intermediate runs and diagnostics. Repeated equal lengths can produce duplicate answers or zero links. For instance at 2.6 degrees the compressed repeated joins have coefficient exactly one, so expansion uses the single corner. Direct interval square roots of squared distances between two copies of the same corner had given a spurious indeterminacy. The equality check on signatures handles duplicates such as 2.8 degrees without assuming numerical near-equality is exact.

## Uniform bound on the number of positions

This last improvement makes the number of rows itself bounded independently of the angle. In each row with an internal short gap or a single free interior bridge, call this the central feature. The two arms consist of the full gaps to its left and right, excluding the very first and last gaps, which are at anchors. Let m,k be their counts. We may restrict to

    min(m,k)<=1   or   |m-k|<=2.                            (P)

For a row without either feature there are no positions to choose apart from the ends. Thus (P) leaves at most seven possible internal positions of the feature, for each count. Together with the five-count bound and compression this gives an exact expression with a uniformly bounded number of candidate values, including arbitrarily close to zero. Multiplicities in it still grow. The path itself can have many pieces.

Here is the argument. We need only handle m,k>=2. For a short gap with all bridges fixed, the concavity argument in the numerical section already gives a stronger restriction. When the feature is a free interior bridge and the ends are fixed, keep the feature length and vary its position. The final gap of each arm toward the feature is a separate split variable. The other m-1 and k-1 gaps of the arms respectively are two compressed runs. As before the unit outer bridges are M on the restricted cut domains, so the dependence on anchor slopes separates as an additive constant independent of m,k. The residual minimized value is symmetric and concave as a function of the two run multiplicities. More explicitly for real multiplicities at least one take the infimum, over the same restricted split domains, of the same affine expressions. This agrees with the true minimum at integer multiplicities. By symmetry and concavity moving to either nearest integer to the middle cannot decrease this value. This applies even for a mixed central bridge.

It remains to consider free ends. Write g for an end spacing, possibly one. The feature is either a pure A bridge or a short gap with strict A bridges on both sides by the .52 pruning proof above. In the first case p=0 and in the second p<0. In particular every free end uses M with H_g<=0. Replace the feature bridge (or the two incident bridges of the short gap) everywhere by the A charge. This is a lower bound and is exact after minimization at the given position, since the original split stationarity still holds. It separates the two arms, with a constant extra term in the short case. At every new position this frozen minimum is a lower bound for the true minimized charge. We will show that one can balance the counts to within two without decreasing the frozen minimum, keeping the same end spacings, feature lengths and slopes.

Consider one arm in its inward direction, from its outer anchor toward the feature, with m>=2 internal full gaps. At the free end, write u for the original distance on the anchored gap next to g. Its other distance is below .32, so u>.68. The inner cut next to g is <=.604. Since H_g<=0 we have .997 g^2<=u^2+.604^2, hence g<u+.396. (Here g<=1.604 by M.) Thus this M is strict. The distance u minimizes the anchor charge together with its own part of the M expression, independently of the adjacent split, by stationarity. For a fixed end g=1 the same strictness and independence hold. At any new multiplicity one can use this same anchor solution and the M expression on the outer bridge. Indeed at a minimum of the frozen arm all internal distances still lie in [.396,.604] by the marginal comparison, which also works with a prescribed A on the inner end. With any such first internal split the anchor solution makes M strict and minimizes its own terms, by convexity. This proves the assertion about the end rule.

Write c here for the scaled function c(ax)/a^3, and put

    C_0(x)=c(x)+c(1-x),   D_0(x)=C_0'(x)=2k(x)-2k(1-x),
    e_g(x)=k(x)+T(g)j(x)-2k(x).

For each integer r>=1 write t_r for the root in (.396,.5) of r D_0(x)+e_1(x)=0. The expression is strictly increasing since it is (r-1)D_0(x) plus the unit M marginal at x minus the A marginal at 1-x. It is negative at .396 by the cut estimates and positive at .5. The t_r increase since D_0 is negative below .5.

Let x be the first internal left cut and y_m the common left cut of the remaining m-1 gaps, always measured inward. The equality of the latter cuts follows from compression, since a prescribed A also satisfies both marginal comparisons on the last gap. Then

    t_{m-1} <= y_m <= t_m.

Indeed if x>y_m their joining bridge uses A strictly, forcing x<=.5 and y_m=.5, a contradiction. If x<y_m it uses M strictly, giving (m-1)D_0(y_m)+e_1(y_m)=0 by differentiating the entire repeated group. If x=y_m the group of m-1 gives the same equation with e_1 multiplied by a coefficient in [0,1], so y_m>=t_{m-1}. The entire arm gives m D_0(y_m)+e_g(y_m)=0, hence y_m<=t_m since g>=1. These group equations use the stationary mixtures, with internal tie forces cancelling.

Write W_m for the minimized frozen arm cost including the anchored gap. At given x,y, after eliminating the anchor, the dependence on m>=2 is through (m-2) C_0(y) alone. Testing each minimizing split in the other problem gives

    C_0(y_{m+1}) <= W_{m+1}-W_m <= C_0(y_m).

Consequently for k>=m+3 the loss in decreasing the k arm by one is at most C_0(t_{k-2}), and the gain in increasing the m arm by one is at least C_0(t_{m+1}). The latter is at least the former since C_0 decreases up to .5. The estimates are independent of the two end spacings. Iterating proves (P) for the frozen problem. By the lower bound it gives a true maximum at the new position. The usual stationarity and spacing restrictions therefore apply there too. If any end bridge has become free pure A in the full-gap case its excess may be transferred to the central A by the same frozen argument as for the spacing theorem. This leaves the position unchanged. In fact equality of the frozen and true minima retains the strict outer M solutions above.

## Worked evaluation at 4.7 degrees

Here is a smaller version of (E) for one of the certified winners. The global exclusion in samples.py gives two identical rows with two full gaps each and a strict A on the intervening bridge. Reflection exchanges the sides and replaces z with -z, so uniqueness on the sample box symmetric about z=0 gives z=0 exactly. Use the following scalar equations with b=(pi-a)/2, S=sin b, C=cos b, and k,j in the scaled notation.

    s=sqrt(4m^2-1),  r=atan s,  q=(m-C)/S,  y=b-2 atan q,
    k(d)+(s/a)j(d)=2k(1-d),   k(e)+(q/a)j(e)=2k(1-e),
    s/m+1/S-2/(S(1+q^2))=a^2 (4m k(d)/s+k(e)/S).

Take m within 1e-16 of .5259033319545949556 and d,e in (0,1). The two cut equations are strictly monotone, and the scalar stationarity equation is (G) divided by two and rescaled, with zero price for the arc. The uniqueness test in samples.py isolates this root. In particular d is approximately .169747700555579328 and e is approximately .127307759618859123. Set p=r+a, t=y-a, u=a(1-d), v=a(1-e). In width units go from (2m,0) to I(p,p+u) to the unit vector of argument p+u. Follow the unit circle to argument t-v, a sweep of about .0072114852221738832 radians. Go to I(t-v,t), then (m,S-Cq). Append the reversal of its reflection across the vertical line through that last point. Multiply all coordinates by sin a. The unit-side answer is

    2 sin(a) (s+q+y-r-D_s(ad)-D_q(ae)-c(u)-c(v)),

using the original unscaled D,c. See example.py for the substitutions and [the CSV path](paths/4.7.csv) for the coordinates. This is a case where the arc is small but matters to the optimal length.

## Status and scope

For 0<a<=.085 radians I obtain the exact value (E) and an attaining path for both motion conventions. In particular this covers the whole open interval asked for. The proof uses the four uniform inequality checks constants.py, localize.py, charges.py, pressure_check.py. The optional count and position simplifications use counts.py as well. I found no error in earlier results. I did not independently audit every previous certificate. At 4.823 degrees the independently computed value agrees with the round 5 table to its displayed accuracy.

I compared the first 33 sample lengths before and after the position bound (the older run is in exploratory/samples-before-position-bound.txt). The printed values agree. For additional stress tests I used powers of ten down to 10^(-15) degrees. The first version encountered exact ties due to reversal between fixed M bridges, and near-equalities too small for its precision. The reversal identity, precision increase, and narrower uniqueness boxes resolve these cases. These tests are separate from the uniform proof. The two bounds on integer choices, plus the elementary split formula and finite root rule, avoid any residual search over a family of growing dimension. In particular there is no assumption about the correctness of a guessed edge pattern as a tends to zero.

The formula selects a winner at each angle and includes ties. I have not classified all changes of winner or proved uniqueness of an optimal curve. I would next study how the maximizing row depends on the fractional part of the reference span and use that to compile transition intervals. Those questions are unnecessary to evaluate (E).

VERDICT: PROVED
