# The two remaining Lindelöf hexahedra

**Claim.** Neither (c) nor (d) admits centroid tangency. The proof below is computer-assisted. Part (d) uses polynomial arithmetic only. Part (c) uses explicit interval bounds and a second derivative test at one singular zero. The accompanying source files are part of the proof.

## Experiments and conjecture

The question concerns the area centroid of a polygon. In all computations I used either signed triangle area weights or equivalent first moments. I normalized the radius to 1.

* For (d), `python3 -B explore.py` tries 30 starts in the four coordinates below. The two smallest residuals, with parameters rounded, were
```
2       0.5      -0.49999  1        res=2.48436e-10
3.05573 0.80902   0.30902  0.61803  res=3.6872e-11
```
  At the first limiting point two pairs of base vertices merge. At the second, the two vertices off the base merge.
* For (c), `python3 -B search_c.py` tries 35 starts. The coordinates are the wedge parameter c below and two pairs (z, angle), where the triangular normal has y component sqrt(1-z²) sin(angle). Two outputs, in that order of coordinates, were
```
0.40824829 -0.40824642 -0.20135867 -0.40825017  0.20135717   6.07772e-12
0.57735027 -0.04543130 -0.45652120 -0.04543130 -0.45652120   1.35596e-14
```
  The last column is the residual norm. In the first pattern the common pentagon edge shrinks to zero. In the second, three successive vertices on one side coalesce. See `explore.out` and `c.out` for the numerical records. These are unconstrained searches except for simple parameter bounds. Small residuals establish neither feasibility nor absence of other solutions.

I conjectured that only boundary configurations survive and that the answer is no for both. The proof uses no completeness assumption about the searches.

## Incidences

A pentagon has a different neighbor across each edge, hence is adjacent to all other faces. In (d) Euler's formula gives seven vertices. Use the pentagon as base. Each quadrilateral meets the base along exactly one edge and has both other vertices off the base. Thus the two off-base vertices are joined. There are then five edges from the base to the two vertices, one per base vertex. The two sets of base vertices joined to a given off-base vertex are consecutive blocks of sizes three and two. In fact a change of endpoint gives a quadrilateral, and there are exactly two changes. This gives the labeling below.

In (c) Euler gives eight vertices, all simple. The two pentagons share an edge and exhaust the vertices. The three remaining vertices on each side are matched by edges across the complementary strip, in order, since base diagonals are impossible and edges do not cross. Thus each end of the strip is triangular, followed by a quadrilateral. The two quadrilaterals share the middle matching edge.

## Part (d)

Write the base cyclically as V, U+, W+, W−, U−. The off-base vertices M and N are joined respectively to the V,U block and to the W block.

### Forced reflection

The triangles VMU± are mirror images across the plane of the sphere center O and VM. Indeed their unit normals solve the two equations of incidence at V,M and have norm 1. The vectors V−O,M−O are independent, so the two distinct solutions are exchanged by this reflection. Since their centroids are the points of tangency, subtracting the two fixed vertices from three times the centroid shows that U+ and U− are exchanged. The base plane is preserved, being determined by V and U±. The two quadrilateral planes are exchanged as well. Along each MU edge there are only two tangent planes, and we already know how the triangular planes correspond.

The base is cut out in its plane by the two triangle planes, the two quadrilateral planes and one last half-plane from NW+W−. Before that last cut the region is reflection invariant. If the cutting line were not invariant, on the two open sides of the reflection axis the last inequality would favor one side consistently, by comparing the linear form at a point and its reflection. This gives strict inequality of the two absolute first moments about the axis. Indeed an interior point of the cutting edge away from the axis is strict for all earlier constraints, and its reflection is strictly off the cutting line. Perturb the point slightly to the side of the line opposite its reflection. This produces an open set of reflected pairs with just the favored member retained. This contradicts the base centroid being fixed. Thus the cut is reflection invariant (a cut along the axis itself would exclude one of U±). The last edge therefore has exchanged endpoints. The last tangent plane is fixed (the other plane along this edge is the base), and N is fixed.

### Coordinates

Set the base at Z=0 and O=(0,0,1), with reflection reversing Y. Take
\[
 V=(v,0,0),\quad U_\pm=(tv,\pm a,0),\quad W_\pm=(-yv,\pm la,0),
 \quad M=(mv,0,h),\quad N=(nv,0,k).
\]
Here \(v,a,l,h,k>0\), \(x=v^2\), and \(-y<t<1\) by strict convexity. In particular the upper boundary is a graph between its two extreme X coordinates. Also \(y>1/2\). Triangulate from V. Every triangle centroid has X coordinate at least \(v(1-2y)/3\) and some have strictly larger X coordinate. The base centroid has X coordinate zero.

For any tangent face the vector from O to the face centroid is a unit normal. For VMU+ this vector is \(((1+t+m)v,a,h-3)/3\). Taking its scalar product with V−O and U+−O gives \((1+t+m)x=h\) and \(a^2=(1-t)h\). Its squared length gives h. In the same way NW+W− has vector \(((n-2y)v,0,k-3)/3\). Thus
\[
 h=\frac{(5+t)x}{1+x},\quad m=h/x-1-t,\quad
 k=\frac{6y^2x}{1+y^2x},\quad n=2y-k/(xy).
\]
In particular \(t+5>0\). Integrating X over the base triangle at V and the remaining trapezoid gives, after division by a positive common factor,
\[
 B=(1-t)(1+2t)+(t+y)(2t-y+l(t-2y))=0.
\]

For the positive-Y quadrilateral put
\[
 p=l-1,\quad q=t+y,\quad D=tl+y,\quad r=(D-pm)/h.
\]
Its plane is \(pX/v+qY/a+rZ=D\), by U+,W+,M. The negative-Y vertex U− is strictly on the inner side since q is positive, so \(D-r>0\). The conditions of containing N, and distance 1 from O, give
\[
 pn+rk-D=0,\qquad p^2/x+q^2/((1-t)h)+2rD-D^2=0.
\]
The Y coordinate of contact must be \(q/(a(D-r))\). Compute the polygon centroid twice, projecting first onto YZ, then XZ. In YZ the signed double area is \(a(lk-h)\) and the signed first moment times six is \(a^2(l^2k-h)\), by the fan from the origin. Hence
\[
 (l^2 k-h)(1-t)h(D-r)-3(lk-h)q=0.
\]
This remains necessary if the projection collapses, when both signed sums vanish. In XZ the two triangles cut by U+N have double areas divided by v
\[
 A_1=(t+y)k,\qquad A_2=(t-n)h+(m-t)k.
\]
This projection is nonsingular since q is positive. Their Y centroids are \(a(1+l)/3,a/3\). Therefore
\[
 (A_1(1+l)+A_2)(1-t)h(D-r)-3(A_1+A_2)q=0.
\]

### Exact elimination

The following is reproducible with `python3 -B verify_d.py`. Call the numerators of the last four conditions P,T,Y,Y2, in order. All original denominators are nonzero. At every resultant remove powers of factors in
\[
 x,\ y,\ y+1,\ 2y-1,\ t-1,\ t+5,\ t+y
\]
and nonzero numerical factors. Each removed factor is nonzero in our domain. Take resultants of P,T,Y,Y2 with B in l to get F,G,H,I. Take resultants of F,H,I with G in x to get J,K,L. Take the gcd of the two resultants of J with K and L in t. A simultaneous solution must survive each operation, including when a leading coefficient vanishes.

The gcd up to scale is the product of the following three polynomials. The script counts real roots above 1/2 by exact polynomial root counting.
```
4y² − 2y − 1                                                  1
48y^5 − 16y^4 + 592y^3 + 228y² + 572y − 53                    0
8192y^12 + 2048y^11 + 17408y^10 + 151552y^9 + 131200y^8
 − 115552y^7 − 179120y^6 − 33680y^5 + 46244y^4
 + 29958y^3 + 7457y² + 698y − 2                               0
```
Thus \(y=(1+\sqrt5)/4\). Over that quadratic field the monic gcd of J,K,L is \(t-y+1/2\). At this value of t the linear polynomial G in x has nonzero leading coefficient and gives \(x=12-4\sqrt5\). Direct substitution gives \(h=k=4\) and \(m=n=0\). This would make M=N, impossible.

## Part (c)

Use the unit sphere centered at the origin. An uppercase coordinate denotes a component in space. The calculations below use the same letters as the source code where possible, independently of part (d).

### General bounds

With weights proportional to face areas and sum one, the random outward unit normal n satisfies
\[
 \mathbb E n=0,\qquad \mathbb E nn^T=I_3/3.
\]
The first identity follows by integrating a constant vector field's flux. For the second integrate each coordinate times each normal component. The divergence theorem gives volume times the identity, and each face has mean position n. Take the trace to normalize.

For a vertex V the random variable \(t=n\cdot V\) is between \(-|V|\) and 1. Taking expectations in \((1-t)(|V|+t)\ge0\) gives \(|V|\le3\). The same argument with a unit direction and upper bound the maximum normal component gives maximum at least 1/3.

Write the pentagon normals as \(A_\pm=(0,\pm s,-c)\), \(s,c>0\), \(S=s^2=1-C,\ C=c^2\). The common edge lies at \(Y=0,Z=-1/c\), so \(C\ge1/9\). On the two sides use the height coordinate
\[
 t=\frac{2(1+cZ)}{3S},\qquad (Y,Z)=\left(\pm\tfrac32 s t,\frac{3St/2-1}{c}\right).
\]
On either pentagon its mean is 2/3. Each vertex has height strictly below 2. Indeed triangulate from a vertex of maximum height. Each triangle has mean at least a third of the maximum, some strictly greater since the pentagon has three vertices off the common edge. Thus \(1+cZ<3S\) throughout. Some normal has Z component at least 1/3 and is itself a point of the body. Hence \(1+c/3<3S\), which implies \(C<39/64\).

### One end determines its half of the middle edge

Work from one end, with positive X directed outward along the pentagons' common edge toward that end. Denote the end vertex by L, its triangle by LP+P− and the following quadrilateral by P+Q+Q−P−. The signs denote the two pentagons. Write n for the triangle normal, with positive X component X (the adjacent common edge goes inward in the negative X direction). Let the heights of P± be \(a=M+E,b=M-E\). By the triangle centroid,
\[
 n=(X,sE,B/c),\quad B=SM-1,\quad P=ab=M^2-E^2,\quad
 H=CP-(M-1)^2,\quad X^2=SH/C.
\]
Here P without a sign denotes a product. We have \(H>0\), \(1/2<M<2\) since \(M\ge 1/(1+c)\), and \(|E|<1\). In scaled horizontal coordinate \(\bar x=c X_{\rm point}/s\), L is at \((M-1)/\sqrt H\), so \((9C-1)H\ge S(M-1)^2\).

Define
\[
 D=8M-4-3SP=4H+SM^2+(3+C)E^2>0,\quad
 F=2M-3SP,\quad r=1+2F/D,\quad j=r-4/D.
\]
To obtain the quadrilateral normal n', introduce the affine coordinates of a point x
\[
 \xi=\frac{1-A_-\cdot x}{3Sa},\qquad
 \eta=\frac{1-A_+\cdot x}{3Sb}.
\]
They equal (1,0) and (0,1) at P+ and P−. The vector
\[
 T=\left(\frac1{Sa}+\frac1{Sb}-3\right)n-\frac{A_-}{Sa}-\frac{A_+}{Sb}
\]
satisfies \(T\cdot x=0\) along P+P−, \(n\cdot T=-1\), \(|T|^2=D/(SP)\), by substitution. Thus the other unit normal satisfying incidence there is \(n'=n+\lambda T\), \(\lambda=2SP/D\). Its components are
\[
 n'=(rX,sjE,B_2/c),\qquad B_2=rB+4CM/D,\quad M_2=(1+B_2)/S.
\]
Put
\[
 p=3\xi(n')-1=2(F+3b-2)/D,\qquad q=3\eta(n')-1=2(F+3a-2)/D.
\]
Directly \(p+q=1+r\), \(q-p=12E/D\), and \(M_2=M+(ap+bq)/2\).

The next calculation is important when \(r=0\). Introduce \(\tau=(1-n\cdot x)/(3\lambda)\). These three affine coordinates are independent since \(X>0\). The quadrilateral plane is \(\xi+\eta=1+r\tau\). Put \(f=\tau(Q_+), g=\tau(Q_-)\), both strictly positive because neither point lies on the triangle. In the coordinates \((\xi,\tau)\) of this plane the quadrilateral in order is
\[
 (0,0),\ (1,0),\ (u,f),\ (0,g),\qquad u=1+rf,\quad v=1+rg.
\]
Its Q heights are \(U=au,V=bv\), both positive. Its double area in this chart is
\[
 k=f+ug=g+vf=f+g+rfg.
\]
This is also the ratio of its true area to the triangle area. For example, in the coordinates \((\xi,\eta,\tau)\) the volume element is a constant times their product differential. For the triangle slice replace \(\tau\) by \(1-n\cdot x=3\lambda\tau\), and for the quadrilateral replace \(\eta\) by \(1-n'\cdot x=3\lambda(1+r\tau-\xi-\eta)\). Both changes give the same absolute Jacobian and the last coordinate in each case is signed distance. The triangle chart has double area 1.

Set \(w=uv=1+rk\). The centroid conditions in \(\xi,\eta,\tau\) give
\[
 p=f/k+u-1=fw/k,\quad q=gw/k,\qquad
 1=3\tau(n')=f+ug^2/k=g+vf^2/k.
\]
For the first and third formulas use the two triangles of double areas f and ug. Interchanging signs gives the other formulas. In particular \(0<f,g<1\), \(p,q>0\). Multiplying the last identity by k gives \(k=k^2-wfg\).

Let \(N=pq,\ W=w/k\). Then \(W=w-N\), \(f=p/W,g=q/W\), \(k=1+N/W\). From \(k=f+g+rfg\) one gets
\[
 W^2-(p+q-N)W-rN=0,\qquad
 W=\frac{p+q-N+\sqrt{(p-q)^2+N(2p+2q+N)}}2.
\]
Indeed the polynomial at p is \(N(p-1-r)=-Nq<0\), and likewise at q, and \(W>\max(p,q)\). Also \(W=p+q-N/w\) from \(w=1+rk\) and \(W=w-N\) or by expanding the quadratic. Thus \(W\le p+q\) and \(k\le1+\min(p,q)\).

The common middle edge can now be reconstructed. Write
\[
 R=4CP/D,\quad
 X_U=M-1-\tfrac32[U(B+CE)+Rf],\qquad
 X_V=M-1-\tfrac32[V(B-CE)+Rg].
\]
Then its two endpoints have scaled horizontal coordinates \(X_U/\sqrt H,X_V/\sqrt H\), by substituting their heights in \(n\cdot Q_+=1-3\lambda f\) and the analogous minus equation. Put
\[
 M_Q=(U+V)/2,\quad E_Q=(U-V)/2,\quad Q_X=(X_U+X_V)/2,\quad D_X=(X_U-X_V)/2.
\]
For ease of checking the implementation, equivalent expressions are
\[
 \begin{aligned}
 M_Q&=M+(M_2-M)r/W, & E_Q&=E T_0,\qquad T_0=1+(j-1)r/W,\\
 Q_X&=M-1-\tfrac32[M_QB+CE E_Q+R(1+r)/(2W)],\\
 D_X&=-\tfrac32 E[T_0 B+C M_Q-6R/(DW)].
 \end{aligned}
\]
These use \(ap-bq=2E(j-1)\), obtained from the two normal components.

### Necessary equations in five unknowns

Label the ends 1,2. Arrange that \(r_1\ge0\). Otherwise if both r were negative, then \(u,v<1\) at both ends. On each pentagon the middle vertex would have height smaller than both its neighbors, impossible since the same linear functional has smaller value zero at the common edge. (At a vertex the polygon is contained in the cone of the two incident edge rays.) Swapping the names of the pentagons allows \(E_1\ge0\). The search box in the order \(C,M_1,E_1,M_{\text{other}},E_{\text{other}}\), where the last two denote the second triangle, is consequently
\[
 [7/64,39/64]\times[1/2,2]\times[0,1]\times[1/2,2]\times[-1,1].
\]
In the one-end formulas \(M_2\) always means the quadrilateral parameter, not the other triangle parameter.

For a one-end function let \(\Delta\) mean its value at end 1 minus its value at end 2, and \(\Sigma\) the sum. The middle heights agree, and the horizontal coordinates have opposite signs because the local axes point in opposite directions. Thus four equations are
\[
 F_0=\Delta M_Q=0,\quad F_1=\Delta E_Q=0,\quad
 F_2=\Sigma (Q_X/\sqrt H)=0,\quad F_3=\Sigma(D_X/\sqrt H)=0.
\]

To include the pentagon conditions without computing their centroids, use the normal moment identities. Each of the following polynomials in the components of a normal has mean zero and vanishes at both pentagon normals.
\[
 (Z+c)(3Z-1/c),\qquad 3X^2-(1+Z/c),\qquad Y(Z+c).
\]
By projection onto YZ, the triangle area is proportional to \(P/X\), with the same proportionality constant for both ends. Indeed the double projected area is the determinant of the vectors from L to P± in YZ, of absolute value \(9sSP/(2c)\). The quadrilateral has k times this true triangle area. Define
\[
 \begin{aligned}
 ZZ&=(M-1)(3B-1)+k(M_2-1)(3B_2-1),\\
 XX&=3H(1+kr^2)-(M-1+k(M_2-1)),\\
 YZ&=E((M-1)+kj(M_2-1)).
 \end{aligned}
\]
Substituting the two normals cancels common factors to give \(\Sigma (P J/\sqrt H)=0\) for \(J=ZZ,XX,YZ\). Also \(Pw=UV\) is common and strictly positive. Equivalently,
\[
 F_4=\Sigma\frac{ZZ}{w\sqrt H}=0,\quad
 F_5=\Sigma\frac{XX}{w\sqrt H}=0,\quad
 F_6=\Sigma\frac{YZ}{w\sqrt H}=0.
\]
Moreover one of the four nonpentagon normals has squared X component at least 1/3, by its weighted mean.

### Global finite check

The global calculation proves that all admissible zeros are in two small closed boxes. The reproduction command is `sh build.sh`. It compiles `cert.cpp`, which includes `tree.h` and `affine.h`. These files implement the following interval test. All tests are necessary, so the calculation can allow extra points.

1. Bisect every coordinate of the search box at each level. For each half separately evaluate the preceding formulas using closed intervals, intersecting independent bounds on the same quantity. Require \(a,b,U,V\in[0,2]\), \(H,p,q\ge0\), the L bound, the bounds on squared normal components, and \(r_1\ge0\). Intersect D with its positive expression using H. For W use the larger-root formula and \([\max(p,q),p+q]\) with interval endpoints rounded out. For k use \([1,1+\min(p,q)]\) and for f,g use [0,1]. When the lower bound on W is positive, also use their quotient formulas.
2. Test overlap of the two copies of U,V, their half sum and half difference, and Pw. Test the X coordinates and the three moment equations after clearing positive denominators, using both forms of the moment equations. Test the maximum squared X bound.
3. A further bound handles a potentially singular end. At the first end let \(z=(M-1)/b\). Since \(a\le2\) we have \(z\le1/2\), and \(p>0\) implies \(2(M-1)+3b-3SP>0\), so \(z>-3/2\). Since \(H=b(Ca-bz^2)\),
\[
 \frac{X_V}{\sqrt H}=\frac{\sqrt b}{\sqrt{Ca-bz^2}}
 \left[z-\tfrac32\left((1+rg)(B-CE)+4Cag/D\right)\right].
\]
When b is small and this denominator bounded away from zero, compare this expression with the negative of its counterpart at the other end, clearing the latter square root. On that other end with \(r<0\) use the common V to narrow \(g=(1-V/b)/(-r)\). The thresholds in `tree.h` only decide when to try this redundant bound.
4. Starting at level 5 also use first-order Taylor enclosures on each half-box, as specified below. Check the seven equations, as well as the combination
\[
 G=6F_4+13F_1+4F_2.
\]
This combination was chosen to have vanishing gradient at one limiting point. Unavailable Taylor bounds are skipped. Discard a box only for disjoint bounds or an interval excluding a required value.
5. At level 22 check **containment of whole surviving boxes**, including endpoints, in the union of two boxes \(\mathcal B,\mathcal P\). Each has radius \(4096\cdot 2^{-30}\) in each coordinate, with centers respectively \(2^{-30}\) times
```
(178956971, 1073741824, 214748365, 1073741824, -214748365)
(357913941, 1568366726, 579116922, 1568366726, 579116922)
```
The recursion keeps one common C interval, caching each end's data by its two remaining grid indices, packed at a separation of 28 bits (only 22 needed). Each surviving parent produces both C children, with all four children for each end, hence all 32 subboxes. The actual output is in `global.out`. Selected counts are
```
level    surviving boxes
  1               32
  4           219975
  6           329182
  8             1145
 12              609
 16              606
 22              625
Inside B: 586, inside P: 39, uncovered: 0
```

**Rounding and Taylor bounds.** The global code uses IEEE-754 binary64 with gradual underflow, correctly rounded basic operations and square root, no fast math and contraction disabled. Each elementary interval endpoint calculation is widened one representable number in the appropriate direction by `nextafter`, except exact operations, such as negation, or clipping to a known bound. The threshold 1./3 for the maximum squared X test is rounded down in binary64. Grid endpoints, centers and radii of subboxes are exactly representable dyadics. The code asserts finiteness at outward rounding and positivity at division. It does not use an arbitrary numerical tolerance to accept a zero.

In `affine.h` a quantity is enclosed as \(a_0+\sum_{i=1}^3 a_i t_i+\epsilon\) with \(|t_i|\le1\) the normalized box coordinates, interval coefficients for the value and linear terms, and \(|\epsilon|\le e_a\). Write \(t(a)=\sum_{i>0}|a_i|\), \(d(a)=t(a)+e_a\) using upper magnitudes. Addition and subtraction add the error bounds. For multiplication the error bound is
\[
 |a_0| e_b +|b_0| e_a+d(a)d(b).
\]
For \(c=a/b\) take the constant and linear terms from formal division. Subtract b times this linear model from a, and bound the remaining error after division by
\[
 (e_a+|c_0|e_b+d(b)t(c))/\inf b.
\]
For \(c=\sqrt a\) subtract the square of its linear model from a and divide by the sum of the square root and the model. This gives the error bound
\[
 (e_a+t(c)^2)/(\sqrt{\inf a}+\inf c_0-t(c)).
\]
All denominators used for these estimates are strictly positive. When combining the two ends, the linear terms for C use the same normalized variable and are combined before taking magnitudes. Other variables can be bounded separately. This proves the enclosures used for exclusion.

### Local finite check

Run `python3 -B local.py`. Let \(F=(F_0,\ldots,F_4)\) for this step. In the two boxes there are respective exact zeros
\[
 b_*=(1/6,1,1/5,1,-1/5),\qquad
 p_*=(1/3,m,2-m,m,2-m),\qquad m=(11-\sqrt5)/6.
\]
Substitution checks the zeros and \(\nabla G(b_*)=0\) exactly. For the second zero the first two differences vanish by symmetry. These checks are also made in the script. Neither zero is admissible. At the first, both common-edge endpoints L have scaled horizontal coordinate 0. At the second, \(a=2\) violates the strict pentagon height bound.

It remains to certify uniqueness in these boxes. The local script uses integer endpoints in units of \(2^{-90}\), with floor and ceiling in multiplication and inversion, and integer square root bounds. Its class Jet propagates the value, five first derivatives and the Hessian by the ordinary chain and product rules. Thus each computed derivative interval encloses the derivative everywhere on the box. All inverses and square roots used are smooth there, checked by the bounds (a square root in the derivative code also requires inversion of its value).

* On \(\mathcal P\) interval Gaussian elimination of the Jacobian completes with no pivot interval containing zero. Every matrix in the interval family is therefore nonsingular. If there were a second zero, the integral of the Jacobian on the segment between them would belong to this family and annihilate the nonzero displacement. This is impossible.
* On \(\mathcal B\) suppose the displacement from \(b_*\) to another zero is d. The first three equations show that d is in the kernel of a matrix in the interval family of the first three Jacobian rows, again by integration. Eliminate the three columns numbered 1,2,3 starting from 0. The pivots exclude zero. Taking free coordinates 0 and 4 equal to (1,0) and (0,1) gives interval enclosures for a basis of each such kernel. Restrict the Hessian of G to these two vectors by interval multiplication. The script gives, rounded here to wider bounds, the symmetric matrix with entries
\[
 h_{11}\in[561,650],\quad h_{12}\in[-6,47],\quad h_{22}\in[70,97].
\]
Its determinant is strictly positive, even using just these rounded intervals. Thus for any nonzero such d, \(d^T\nabla^2 G(x)d>0\) throughout this box. Since G and its gradient vanish at \(b_*\), integrating twice along the segment gives \(G(b_*+d)>0\). This contradicts the five equations.

The recorded local output is in `local.out`. This finishes the exclusion of (c), including the singular boundary neighborhoods and the case of a quadrilateral normal with zero X component.

## Scope and reproducibility

These are proofs of nonexistence under the stated centroid-tangency hypothesis. They do not rely on any theorem about local maxima, a literature search, or a conjectured symmetry of type (c). The obstacle to a plain numerical search was the presence of boundary zeros, including a singular zero. The exact elimination and the local second derivative test resolve that obstacle. There is no remaining case in the argument. A useful further step would be a shorter geometric proof of (c) dispensing with the subdivision.

Run `sh verify.sh` in this directory with Python 3, SymPy and a C++17 compiler supporting the arithmetic assumptions above. The recorded run used SymPy 1.14.0 and Apple Clang 21. The two exploratory searches also need NumPy and SciPy. For a separate check, `python3 -B crosscheck.py` reconstructs three exact halves and tests the unit normals, incidences, polygon centroids and area ratio directly in 3D. Their values of r are 0, 347/457 and −3/34. All three passed. This redundant test is not used in the proof. The earlier scratch calculations under `exploration/` are not used as certificates.
