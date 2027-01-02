# One-sided affine geodesics and the omitted convex set

**Theorem.** Let \(M\) be a connected affine manifold without boundary of dimension \(n\ge 1\). Suppose every nonconstant maximal affine geodesic has an interval of definition unbounded in at least one direction. Write \(X=\widetilde M\), \(V=\mathbb R^n\), and \(D:X\to V\) for a developing map.

1. The set \(K=V\setminus D(X)\) is closed, convex and invariant under affine holonomy.
2. If \(M\) is compact and \(D\) is not a diffeomorphism onto \(V\), then \(K\ne\varnothing\).
3. If \(M\) is compact and \(D\) is noninjective, then \(K\) is an affine subspace of codimension two.

Thus the answer to Question 4.4 is **no**. In the closed case one-sidedness and (a) contradict (c), independently of (b) and (d). Equivalently, for a closed connected one-sided affine manifold, surjectivity of the developing map forces completeness.

**Plan.** In the incomplete case we cover \(X\) by open sets developed bijectively onto open half-spaces. This proves convexity of the complement. If the normals span at least three dimensions, triple intersections let us glue the inverses on the whole image. In the exceptional case of a plane of normals we keep track of their angles on the real line. Compactness then forces the supporting lines to go through one point whenever the angular interval is longer than a semicircle.

## 1. From nearest failures to half-spaces

Use a fixed Euclidean structure on \(V\) upstairs. It need not be holonomy invariant. A branch on an open set \(U\subset V\) is a continuous section \(s:U\to X\) of \(D\). Its image is open and it is smooth, since \(D\) is a local diffeomorphism. Two branches agreeing at one point agree throughout the connected component of the overlap containing that point. Indeed agreement is open by local injectivity and closed by Hausdorffness. A branch on all of \(V\) implies completeness, since its image is also closed in \(X\), being the equalizer of \(sD\) and the identity.

Assume henceforth that \(D\) is not a diffeomorphism onto \(V\). For \(x\in X\), \(q=D(x)\), let \(E_x\subset V\) consist of endpoints \(y\) for which the segment from \(q\) to \(y\) lifts through \(x\), including both ends. Such a lift is unique by the same open and closed argument. Liftability is open in \((x,y)\), and the lifted endpoint varies continuously. Indeed, subdivide a lifted segment into finitely many closed subintervals each in a local inverse chart. At the subdivision points the consecutive inverses agree on small neighborhoods. All sufficiently small perturbations of the segment and its starting lift still use these same charts, by compactness of the subintervals. Consequently the endpoints of these lifts define a branch on \(E_x\), and
\[
 r(x)=\operatorname{dist}(q,V\setminus E_x)
\]
is positive and finite. Write \(B_x=B(q,r(x))\) and \(s_x\) for this branch restricted to \(B_x\).

A closest point \(w\) in the nonempty closed set \(V\setminus E_x\) exists. No branch on an open ball about \(w\) can agree with \(s_x\) anywhere in their overlap. Otherwise they agree on the entire overlap by convexity, extending the radial segment to \(w\). The same argument works with any open convex neighborhood of \(w\).

There is just one such \(w=w(x)\). For two distinct closest points the open chord between them lies in \(B_x\), so \(s_x\) lifts it. Continuation through either end would give the forbidden agreeing branch by using a small inverse chart at the continuation point. This geodesic projects to a geodesic with the same two finite ends, since any continuation downstairs lifts through the universal covering and the original lift. This contradicts one-sidedness. These observations adapt the branch and chord arguments in the supplied paper to the fixed Euclidean metric upstairs.

### The radius has unit gradient

For any \(q'\in B_x\) and \(x'=s_x(q')\), inclusion of balls and the obstruction at \(w(x)\) give
\[
 r(x)-|q'-q|\ \le\ r(x')\ \le\ |q'-w(x)|.
 \tag{1}
\]
For the lower bound use the branch on \(B_x\). For the upper bound a larger ball at \(x'\) would contain \(w(x)\) and its branch agrees at \(q'\). In particular \(r\) is continuous. As \(x'\to x\), the \(w(x')\) remain bounded and every subsequential limit is a failure at \(x\) by openness of liftability, at distance \(r(x)\). Uniqueness gives continuity of \(w\).

For sufficiently close \(x'\) we also have \(r(x)\le |q-w(x')|\), since the branches agree at \(q'\) and \(B_x\) cannot contain \(w(x')\). Writing \(d=q'-q\), we have
\[
 2(q-w(x'))\cdot d+|d|^2
 \ \le\ r(x')^2-r(x)^2
 \ \le\ 2(q-w(x))\cdot d+|d|^2.
\]
Thus \(r\) is \(C^1\) in developed coordinates with continuous unit gradient
\[
 N(x)=\frac{q-w(x)}{r(x)} .
\]

### Enlarging the ball

Fix \(0<\rho<r(x)\). For \(0<c<1\) maximize
\[
 r(s_x(y))-c|y-q| \qquad (|y-q|\le\rho).
\]
The center is not a maximum, since the directional derivative toward \(N(x)\) is \(1-c>0\). At any other interior maximum the gradient of \(r\) would have norm \(c\). Hence the maximum is on the sphere and there \(r\circ s_x\) attains a value at least \(r(x)+c\rho\). Letting \(c\uparrow1\), the maximum of \(r\circ s_x\) on this sphere is at least \(r(x)+\rho\). By (1), which holds throughout \(B_x\), it is at most this value, with equality possible only at
\[
 y=q+\rho N(x).
\]
The ball there has radius \(r(x)+\rho\), contains \(B_x\), and its branch agrees with \(s_x\) on \(B_x\). Its nearest failure is still \(w(x)\), since the new radial segment to \(w(x)\) runs through \(q\) on the old branch and a lift to its end would extend the old lift.

Repeat, for instance taking half the current radius each time. The centers are \(q+tN(x)\) with \(t\to\infty\), and the radii are \(r(x)+t\). Their nested balls exhaust
\[
 \{y\in V:N(x)\cdot(y-w(x))>0\},
\]
as follows by squaring the ball inequalities. The branches glue to a branch on this half-space through \(x\).

It follows that \(D(X)\) is a union of open half-spaces. Its complement is the intersection of the opposite closed half-spaces, hence closed and convex. Equivariance gives invariance under the full holonomy. This proves assertion 1, including the trivial complete case. It remains to prove **nonemptiness** under compactness and identify the complement in the noninjective case.

## 2. Comparing half-space branches

Take all pairs \(P=(H_P,s_P)\) of an open half-space
\[
 H_P=\{y:a_P(y)>b_P\},\qquad 0\ne a_P\in V^*,
\]
and a branch on it. The positive scale of the inequality is arbitrary. Write \(U_P=s_P(H_P)\). Say \(P,Q\) meet if \(U_P\cap U_Q\ne\varnothing\). In that case their branches agree on \(H_P\cap H_Q\) and glue on the union. The graph with this meeting relation is connected, since the \(U_P\) form an open cover of the connected space \(X\).

We will use three observations.

* Meeting branches cannot have opposite normals. Their half-spaces would cover \(V\), giving a global branch.
* If \(P,Q\) meet, any positive linear combination of their strict inequalities defines a half-space contained in \(H_P\cup H_Q\), with a branch by restriction. Its lifted image contains every point of \(U_P\cap U_Q\).
* If \(P,Q\) meet and \(Q,R\) meet, a common developed point of the three half-spaces implies that \(P,R\) meet. The two agreements with \(Q\) hold at that point.

Let \(W\subset V^*\) be the span of all \(a_P\), of dimension \(m\). If \(m=1\), connectedness and the first observation give a single oriented normal up to scale. All half-spaces in any chain then contain a common point, so the branches agree pairwise on their overlaps. They glue to one inverse on \(D(X)\), which therefore cannot be all of \(V\).

### The case \(m\ge3\)

For each \(P\), let \(W_P\) be the span of the normals of all branches meeting \(P\), including itself. If \(P,Q\) meet and \(Q,R\) meet, fix \(x\in U_P\cap U_Q\). For sufficiently small \(\epsilon>0\) the inequality
\[
 (a_Q+\epsilon a_R)(y)>b_Q+\epsilon b_R
\]
holds at \(D(x)\), and the branch obtained from \(Q,R\) contains \(x\) in its image. Thus \(a_Q+\epsilon a_R\) and \(a_Q\) belong to \(W_P\), so \(a_R\in W_P\). By symmetry \(W_P=W_Q\). Connectedness gives \(W_P=W\) for every \(P\).

Fix \(x\in U_P\). The normals of branches through \(x\) span \(W\), since we can likewise perturb the inequality of \(P\) by that of any branch meeting it while keeping \(x\). They include an open cone in \(W\), by taking positive combinations of a basis through \(x\).

Take any finite chain \(P=P_0,\ldots,P_k=Q\) with successive meetings. Choose a branch \(R\) through \(x\) with normal outside every span of a successive pair of normals and outside the span of \(a_P,a_Q\). This is possible since finitely many proper linear subspaces cannot contain an open cone (take a product of nonzero linear forms vanishing on the respective subspaces). Whenever the two half-spaces of such a pair intersect, their intersection meets \(H_R\). Indeed there is a vector annihilated by both normals on which \(a_R\) is positive, and we can move along it. By the third observation \(R\) meets each branch in the chain in turn. If \(H_P,H_Q\) intersect, the same triple argument with \(R\) shows \(P,Q\) meet. All branches therefore glue on \(D(X)\). The resulting section recovers every point of \(X\) because the branch images cover it. This gives injectivity and again proves \(D(X)\ne V\).

## 3. A plane of normals and its unwrapped angles

Suppose \(m=2\). Pass in developed space to the quotient plane
\[
 L=W^*,\qquad \Pi:V\to L,\quad \Pi(y)(a)=a(y)\quad(a\in W).
\]
The map \(\Pi\) is onto, and all the half-space inequalities depend only on \(\Pi(y)\). We keep using the branches in \(X\), without assuming any quotient of \(X\) by the fibers. Choose oriented orthonormal coordinates for \(W\) with the induced Euclidean structure, identify \(L\) with its Euclidean dual as needed, and write
\[
 u_\theta=(\cos\theta,\sin\theta),\qquad v_\theta=(-\sin\theta,\cos\theta).
\]
Thus a normalized half-space inequality is \(u_\theta\cdot\Pi(y)>b\).

### Labels

By Section 1 the continuous unit normal \(N(x)\), viewed as a covector, is in \(W\) and occurs for a branch through \(x\). Lift its angle to a continuous real function \(\alpha:X\to\mathbb R\), using simple connectivity. For each \(P\) and \(x\in U_P\), choose the representative \(\theta(P)\) of its unit normal angle in
\[
 (\alpha(x)-\pi,\alpha(x)+\pi).
\]
The representative exists uniquely because opposite normals cannot meet. It is locally constant as a function of \(x\in U_P\), hence constant by connectedness.

If \(P,Q\) meet then
\[
 |\theta(P)-\theta(Q)|<\pi. \tag{2}
\]
Indeed at a common point both labels are within \(\pi\) of \(\alpha(x)\). Equality of their separation to \(\pi\) is impossible. For separation greater than \(\pi\), the shorter arc between the unit normals contains \(-N(x)\) in its interior, so a positive combination gives that opposite normal through \(x\), also impossible. Positive combinations for meeting branches realize all intermediate labels, since the angular interval between them lies within the chosen interval about \(\alpha(x)\). Thus the set \(I\) of labels is an interval, by connectedness of the meeting graph. It has nonempty interior since \(m=2\).

**Conversely, branches whose labels differ by less than \(\pi\) meet.** First note that any finite family with labels in a real interval of length strictly less than \(\pi\) has a common developed point. In the plane take a sufficiently large multiple of the unit vector at the midpoint angle and lift it to \(V\). Now join the two branches by a shortest meeting chain. Any interior weak local maximum or minimum of its labels can be removed, since that label and its two neighbors have total spread less than \(\pi\) by (2), so the neighbors meet by triple intersection. The remaining labels are monotone (a chain of one edge needs no reduction). They therefore lie between the endpoint labels. All the developed half-spaces have a common point, and successive agreements there imply that the endpoints meet.

### Thresholds and support points

For \(\theta\in I\) let \(h(\theta)\) be the infimum of the thresholds \(b\) of half-space branches with this label and unit normal. All such branches agree on their overlaps by the converse just proved. The infimum is finite, since otherwise they glue over \(V\), and their union gives a branch at threshold \(h(\theta)\) with the same label. Denote this branch by \(P_\theta\). In particular,
\[
 K=\{y\in V:u_\theta\cdot\Pi(y)\le h(\theta)\text{ for all }\theta\in I\}. \tag{3}
\]
Whenever \(\theta_1<\theta<\theta_2\) in \(I\) and \(\theta_2-\theta_1<\pi\), express \(u_\theta=c_1u_{\theta_1}+c_2u_{\theta_2}\) with \(c_i>0\). Combining the inequalities for the two meeting branches gives
\[
 h(\theta)\le c_1 h(\theta_1)+c_2 h(\theta_2). \tag{4}
\]

For an interior label \(\theta\), put
\[
 F_\theta=\{p\in L:u_\theta\cdot p=h(\theta),\quad
 u_\phi\cdot p\le h(\phi)\ \text{whenever }\phi\in I,\ |\phi-\theta|<\pi\}.
 \tag{5}
\]
These are local support points. The inequalities in (5) only concern labels that meet the given branch.

**Support facts.** Every \(F_\theta\) is nonempty. For \(\theta\) in a compact subinterval of the interior of \(I\), all these sets together are bounded.

To prove this, consider
\[
 g_\theta(s)=\sqrt{1+s^2}\,h(\theta+\arctan s).
\]
This function is convex on its interval of definition. Indeed \(u_\theta+s v_\theta\) has length \(\sqrt{1+s^2}\) and angle \(\theta+\arctan s\), and (4) applies to convex combinations of these unnormalized vectors. The interval contains zero in its interior. For a finite convex function the slope on \([a,b]\) is at most the slope on \([a,c]\), which is at most the slope on \([b,c]\) for \(a<b<c\), by the convexity inequality. This bounds slopes locally using fixed outside endpoints, giving continuity in the interior. Hence \(h\) is continuous at \(\theta\) by the displayed formula, for every interior \(\theta\).

Choose a real number \(d\) between the supremum of the slopes of \(g_\theta\) from negative arguments to zero and the infimum of the slopes from zero to positive arguments. Such a number exists by the same slope inequalities. Then \(g_\theta(s)\ge h(\theta)+sd\), so
\(p=h(\theta)u_\theta+d v_\theta\) satisfies the inequalities of (5) near \(\theta\). Any violation at an angle less than \(\pi\) away would imply a violation at every intermediate angle by (4), using equality at \(\theta\). Thus \(p\in F_\theta\).

Finally, for labels \(\theta\) in the given compact interval choose a fixed \(0<\epsilon<\pi/2\) so \(\theta\pm\epsilon\) stay in the interior. For \(p\in F_\theta\),
\[
 \cos\epsilon\, h(\theta)\ \pm\ \sin\epsilon\,v_\theta\cdot p
 \ \le\ h(\theta\pm\epsilon).
\]
Continuity on compact intervals bounds \(v_\theta\cdot p\) in both directions and also \(u_\theta\cdot p=h(\theta)\). This proves the support facts.

If the length of \(I\) is at most \(\pi\), a point of \(F_\theta\) for any interior \(\theta\) already satisfies every inequality in (3) by (5). Thus \(K\ne\varnothing\). Moreover all branches agree on overlaps. The only labels that could fail to meet are two endpoints separated by \(\pi\), and their opposite open half-spaces are disjoint since the two complementary weak inequalities have a common solution. Gluing gives injectivity in this case.

## 4. What compactness forces in the plane

Assume \(M\) is compact and \(I\) has length greater than \(\pi\). Each deck transformation sends branches to branches by equivariance, using the corresponding affine holonomy on their domains. In particular \(W\) is invariant under the inverse transpose of the linear holonomy, and its annihilator in \(V\) is invariant under the linear holonomy. We have an induced affine action on the quotient \(L\). Pass to the subgroup \(\Gamma\) preserving orientation on \(L\), of index at most two. There is a compact set \(C\subset X\) with \(\Gamma C=X\). Indeed, take lifts of finitely many compact neighborhoods covering \(M\), each in an evenly covered open set, and add finitely many translates for the cosets. Both \(\alpha\) and \(\Pi D\) are bounded on \(C\).

Write the action of \(\gamma\in\Gamma\) on \(L\) as \(Tz=Az+b\). Its action on normal angles is given by a strictly increasing lift \(f:\mathbb R\to\mathbb R\) of the circle map
\[
 u_{f(\theta)}=\frac{A^{-T}u_\theta}{|A^{-T}u_\theta|}.
\]
This is an orientation-preserving circle homeomorphism, since the linear map is invertible of positive determinant (the angular derivative is \(\det(A^{-T})/|A^{-T}u_\theta|^2>0\)). Its lift satisfies \(f(\theta+\pi)=f(\theta)+\pi\), by antipodality and a single full turn in \(2\pi\).

Choose the lift so that \(\theta(\gamma P)=f(\theta(P))\) for one branch. This holds for **all** branches, since for meeting neighbors both the actual and the predicted labels differ from the already matched label by less than \(\pi\), and they agree modulo \(2\pi\). Use connectedness of the graph. In particular \(f(I)=I\). This argument does not require the Euclidean gradient \(N\) to be equivariant.

Put \(\lambda(\theta)=1/|A^{-T}u_\theta|\). Since \(\gamma\) bijects the branches with label \(\theta\) to those with label \(f(\theta)\), transformation of the normalized inequalities gives
\[
 \begin{aligned}
 h(f(\theta))&=\lambda(\theta)h(\theta)+u_{f(\theta)}\cdot b,\\
 u_{f(\theta)}\cdot Tz-h(f(\theta))
    &=\lambda(\theta)(u_\theta\cdot z-h(\theta)),\\
 T F_\theta&= F_{f(\theta)} \qquad(\theta\text{ interior}).
 \end{aligned} \tag{6}
\]
For the last identity use (5) and the fact that \(f\) preserves angular separation less than \(\pi\) in both directions.

### Choosing one reference point

Choose an interior label \(\theta_0\) as follows.

* If \(I\) has a finite endpoint \(a\), choose \(\theta_0\) one step of length \(\pi\) from \(a\) toward the interior. This is possible since \(I\) has length greater than \(\pi\). Every \(f\) fixes \(a\) by continuity and monotonicity, even if \(a\notin I\). Hence \(f(\theta_0)=\theta_0\).
* If \(I=\mathbb R\), choose any \(\theta_0\).

Fix \(p\in F_{\theta_0}\). We claim the following boundedness property. For **any fixed** \(\psi\in I\), any \(x_j\in U_{P_\psi}\) and any \(\gamma_j\in\Gamma\) with \(y_j=\gamma_j x_j\in C\), the points \(T_jp\) stay bounded. Here \(T_j,f_j\) are the maps just defined for \(\gamma_j\).

Indeed \(T_jp\in F_{f_j(\theta_0)}\). For a finite endpoint this is one bounded set. Otherwise \(f_j(\psi)\) is within \(\pi\) of \(\alpha(y_j)\) by the label definition, so is bounded. Fix an integer \(k>0\) with \(|\theta_0-\psi|<k\pi\). Monotonicity and \(f_j(t+\pi)=f_j(t)+\pi\) give
\[
 |f_j(\theta_0)-f_j(\psi)|<k\pi .
\]
Thus \(f_j(\theta_0)\) stays in a compact subinterval of \(\mathbb R=I\), and the support facts give the claim.

### All interior supporting lines contain \(p\)

Fix any interior \(\psi\), and take \(q\in F_\psi\). Suppose that \(u_\psi\cdot p\ne h(\psi)\). Put
\[
 \epsilon_j=\frac{\operatorname{sign}(h(\psi)-u_\psi\cdot p)}{j},\qquad
 z_j=q+\epsilon_j(q-p),\qquad j\ge2 .
\]
Then \(u_\psi\cdot z_j-h(\psi)=|h(\psi)-u_\psi\cdot p|/j>0\). Choose \(x_j\in U_{P_\psi}\) with \(\Pi D(x_j)=z_j\), using surjectivity of \(\Pi\) and the branch on the entire half-space.

Move \(x_j\) to \(y_j=\gamma_j x_j\in C\) and pass to a subsequence with \(y_j\to y\in C\). By the boundedness property and affinity,
\[
 T_j q=\frac{T_j z_j+\epsilon_j T_j p}{1+\epsilon_j}
      =\frac{\Pi D(y_j)+\epsilon_j T_j p}{1+\epsilon_j}
      \ \longrightarrow\ \Pi D(y).
 \tag{7}
\]
On the other hand, take any half-space branch \(R\) through \(y\), with label \(\phi\). For all large \(j\) it contains \(y_j\) in its open image and hence meets \(\gamma_j P_\psi\). By (2),
\(|\phi-f_j(\psi)|<\pi\). Since \(T_j q\in F_{f_j(\psi)}\), (5) gives
\[
 u_\phi\cdot T_jq\le h(\phi).
\]
Passing to the limit contradicts \(u_\phi\cdot\Pi D(y)>h(\phi)\), which holds because \(y\in U_R\).

We have proved \(h(\psi)=u_\psi\cdot p\) throughout the interior of \(I\). At any interior angle \(\theta\), a point of \(F_\theta\) must now equal \(p\). Indeed its difference from \(p\) is perpendicular to \(u_\theta\), and pairing with the two nearby normals \(u_{\theta\pm\epsilon}\) gives nonpositive values on both sides, forcing the difference to vanish. Hence (5) also gives the required weak inequality at any included endpoint, by choosing a nearby interior angle.

Finally an open interval longer than \(\pi\) contains a normal positive on any given nonzero vector of the plane, since the angles nonpositive on it form disjoint closed intervals of length \(\pi\). The interior inequalities in (3) therefore force \(\Pi(y)=p\), and \(p\) satisfies all the inequalities. Thus \(K=\Pi^{-1}(p)\) is a nonempty affine subspace of codimension two. All other incomplete cases gave a nonempty complement and injectivity. This proves the theorem. \(\square\)

## 5. Why compactness matters

Here is a noncompact one-sided affine surface with surjective, incomplete development. Take separate copies of the following seven open half-planes, in order, in coordinates \((x,y)\).
\[
 x>0,\quad y>0,\quad x<0,\quad y<0,\quad x>1,\quad y>1,\quad x<1 .
\]
Identify consecutive copies by the identity on their entire intersection. Two steps apart the domains are disjoint. Thus an equivalence class consists of one point or a pair in consecutive copies, and there are no further identifications. Each copy embeds as an open chart, since the saturation of any open subset adds only open subsets of its neighbors. The quotient is second countable by the finite open cover. It is Hausdorff since different projected points separate in the plane, and distinct points over the same projected point have representatives in nonconsecutive copies, whose chart images are disjoint. It is connected since all consecutive overlaps are nonempty.

The coordinate projection is a local diffeomorphism, and its composition with the universal covering is a developing map by the identity transitions. It is surjective since the first and last domains cover the plane. It is noninjective since these two charts have distinct points over \((1/2,0)\). Each initial velocity can follow a ray forever in one of the two parameter directions inside its starting half-plane, proving one-sidedness. The surface is noncompact since it maps continuously onto the plane. This also shows why one cannot infer global agreement from agreement only along a chain of charts without controlling the normals.

## Sources and dependencies

* I read the supplied **paper.tex**, especially “Setting,” the branch agreement and failure lemmas, and the chord construction in Step 4 of the proof of the balanced configuration theorem. For a connected affine manifold the developing map on its universal cover is a local diffeomorphism equivariant for affine holonomy, and lifted geodesics develop to parametrized straight lines. I use this setup as in the supplied paper. The branch and chord arguments needed here are given in Section 1.
* I use elementary covering-space facts from memory (Hatcher, *Algebraic Topology*, §1.3). For a covering, a path lifts uniquely given an initial point over its start. A continuous map from a connected, locally path-connected, simply connected space to the base lifts after choosing a point over the image of a base point. For a connected universal cover of a manifold the deck group acts transitively on each fiber. These apply to the universal manifold covering and to the real angle covering of the circle. No covering hypothesis on \(D\) is used.
* The consequence for the Euler characteristic also follows from Proposition 4.1 of **paper.tex**, read locally. For a closed affine manifold whose developing image misses a nonempty convex set invariant under affine holonomy, that proposition gives \(\chi(M)=0\). It is not an input to the proof.
* I read the introduction and Theorems 1.1–1.2 in **lit/2701.00756.txt**. If the surjective, noninjective development asserted there for Wan's closed connected affine three-manifold is correct, the theorem here implies that the example has a geodesic with two finite ends. This is a conditional application to an unrefereed text. No result from it or from the holonomy vanishing theorems is needed.
