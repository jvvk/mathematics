# A multiplicity bound in degree twenty

**Certificate correction.** In the earlier PROOF8 §7, the all-distinct branch of `cert12.py` used Singular's `div` on a dividend having nonzero remainder. Three quotient identities fail in the specified monomial order. The replacement `certfix.py` subtracts the evaluation **before** division and checks the identities. The corrected ideal is still the unit ideal. The calculation below uses the corrected version.

**Theorem.** If a monic complex polynomial of degree 20 has a common zero with each of its first nineteen derivatives, then it is a twentieth power or every zero has multiplicity at most six.

This is a computer-assisted proof. Run `python3 -B -u low.py reproduce.py` here with Python, python-flint and Singular on PATH. The scripts for §§1–7 are in `round3/` except for the driver and `certfix.py`, which the driver loads as `cert12` before any dependent import. Sections 8–9 finish multiplicity seven, using the additional scripts alongside the driver. The logs collect the intermediate results. The files `audit.py` and `safeguards.py` check additional coefficient and residue identities from §§8–9. Paragraphs marked **Check** are finite computations. The rest are hand arguments. Integers in residue formulas stand for their images in the indicated field. In each table the underlying numbered list of subsets is ordered by cardinality and then lexicographically, starting at zero.

## 1. Two simultaneous restrictions

Translate a zero of exact multiplicity $m\ge7$ to zero. Write
\[
 f=\sum_{i=m}^{20}\binom{20}i b_i x^i,\quad
 N_k=\frac{(20-k)!}{20!}f^{(k)},\quad
 b_k=-\sum_{i>k}\binom{20-k}{i-k}b_i y_k^{i-k}.                 \tag{1}
\]
Here $b_{20}=1$, $y_k$ is a common zero of $N_k,f$, and the last equality follows from $N_k(y_k)=0$. Choose the centroid $c=-b_{19}=y_{19}$ whenever possible. Assume a nontrivial example. One may take algebraic data by the Nullstellensatz, encoding all choices and nonvanishings by equations with inverse variables. At each prime take a valuation with $v(p)=1$, scale by a nonzero root of least valuation and restore monicity. All roots and, by (1), all $b_i$ are integral. We keep the same witnesses across primes up to the common rescaling. Since the leading nonzero term is at $m$, both $b_m$ and $y_m$ are nonzero. At 2 the reduction is $x^{20}+\bar b_{16}x^{16}$, so $b_{16}\ne0$ because 1 is a root. At 19 it is $x^{19}(x-\bar c)$, so $c$ is a unit and the unique root in its residue class, simple. Henceforth at 19 set $c=1$.

At 5 put $T=x^5,B=\bar b_{10},C=\bar b_{15}$. The reductions are
\[
 \bar f=T^2(T^2-CT+B),\quad \bar N_{10}=T^2+2CT+B,\quad \bar N_{15}=T+C.
\]
If $C\ne0$, order 10 forces $T=0$, hence $B=0,C=1$ by the root 1. Now $T=-1$ is impossible at order 15. Thus $C=0,B=-1$ and $\bar f=x^{10}(x-1)^5(x+1)^5$. This excludes $m>10$. In particular $y_{10}\ne0$. If $m=10$ all roots reducing to zero are zero, so $y_{15}=b_{15}=0$ and $c$ is a unit. Otherwise a nonzero root reducing to zero has valuation at least $1/(10-m)$ by comparison with the unit coefficient at degree $10-m$ of $g=f/x^m$. Thus $v(b_{15})>1$ by (1) at $y_{15}$, using divisibility of the four interior binomials of degree five. The witnesses $y_m,\ldots,y_9$ cannot all reduce to zero for $m<10$. Otherwise their minimum valuation $d$ is positive and finite since $b_m\ne0$. Descent gives $v(b_i)\ge(10-i)d$ below 10. At a witness attaining $d$, index 10 strictly dominates in $g$.

Scale by $c$ at 5 if it is a unit. Write $c_0=\bar c\in\{0,1\}$ and $s_i=\bar y_i$, $s=s_{10}$. At $y_{10}$ subtract $\binom{20}{10}f(x)/x^{10}$ from $f^{(10)}(x)/10!$ and divide by 5. The multiplier is $(\binom i{10}-\binom{20}{10})\binom{20}i/5$ on $b_ix^{i-10}$. The term at 15 disappears by the strict valuation bound. Hence
\[
 1+3\bar b_{16}+s\bar b_{17}+\bar b_{18}-3c_0s
 -\sum_{m\le i<10}(\tbinom{20}i/5)\bar b_i s^{10-i}=0.          \tag{2}
\]
Use labels $s_i\in\{0,1,-1\}$, $s\ne0$, $s_{15}=0$ and (1) with $B=-1,C=0$. At ten use only slots $10,16,17,18$, with $c_0=1,s_{16}\ne0$. At nine require $s_9\ne0$. At eight and seven we may postpone the restriction on the labels below 10.

At 19 let $K=[m,18]$ (omit 15 at ten), $J=\{k\in K:y_k=1\}$. Put $A_i=\binom{20}i/19$ for $m\le i<19$. The centroid equation is
\[
 \mathcal E=f(1)/19=-1+\sum A_i b_i=0.                         \tag{3}
\]
Treat the free witnesses outside $J$ as variables and compute by (1). At all free variables zero write $B_i$ for the resulting integers. These are the reductions of $b_i$ because the free witnesses reduce to zero. Thus $\mathcal E(0)\equiv0\pmod{19}$. Equivalently $\sum\binom{20}iB_i\equiv0\pmod{361}$. At least one $B_i$ below 19 is a unit. Equivalently one can keep the free $b_k$ as variables, solving (1) on $J$ only. This gives $\mathcal E=\mathcal E(0)+\sum w_k b_k$ with weights obtained by applying the linear recursion to each free unit vector.

**Check 1.** `check10,check9,check8,check7` enumerate these subsets and require some label from (2) with $s_i=c_0$ on $J$. The last column counts those compatible sets by first unit index $r$. The sum in the congruence above runs from $m$ through 20.
 
|$m$|labels|at 19|after 5|$r$ and counts|
|---|---:|---:|---:|---|
|10|6|12|7|10 (6), 11 (1)|
|9|3159|50|14|9 (5), 10 (5), 11 (3), 12 (1)|
|8|15471|119|72|8 (42), 9 (12), 10 (11), 11 (4), 12 (2), 14 (1)|
|7|47319|226|153|7 (74), 8 (46), 9 (13), 10 (11), 11 (4), 12 (3), 13 (1), 14 (1)|

## 2. Local tests used throughout

Here $p=19$ or 17, $A_i=\binom{20}i/p$ for $m\le i<p$, and
\[
 g(x)=p\sum_{m\le i<p} A_i b_i x^{i-m}+x^{p-m}U(x)
\]
with $U(0)$ a unit. The case at 17 will specify the top coefficients. Suppose $r$ is the first unit index below $p$, all $y_m,\ldots,y_{r-1}$ reduce to zero, and $t=1/(p-r)$. For $r=m$ all nonzero roots near zero have valuation $t$, by comparison. Otherwise take $d=\min_{m\le i<r}v(y_i)$, finite since $y_m\ne0$. Then $v(b_i)\ge(r-i)d$ below $r$ by (1). If $d<t$, the top term strictly dominates at the minimum witness. Thus $d\ge t$ and the same comparison excludes all positive root valuations below $t$. No root has valuation strictly between $t$ and $d$, since index $r$ would dominate.

Choose $q=y_j$ at the first low index attaining $d$, or any root of valuation $t$ when $r=m$ (put $d=t$). Use $Z_i=y_i/q$, $x_i=\bar Z_i$ when integral. Reducing $g(qz)/(p q^{r-m}b_r)$ gives
\[
 a_r=1,\quad a_k=-\sum_{k<i\le r}\binom{20-k}{i-k}a_i x_k^{i-k},
 \quad h=\sum_{i=m}^r A_i a_i z^{i-m},\quad
 H=h-Dz^{p-m},\quad D=h(1).                                  \tag{4}
\]
Indeed $a_k$ is the reduced scaled coefficient and the root 1 fixes the top term. $D=0$ exactly for $d>t$. Each scaled label satisfies $P(x_i)=0$ for $P=zH$ and requires $H(x_i)=0$ if the witness is nonzero. A simple root of $P$ forces equal witnesses at equal labels by the unit divided difference, including exact zero if $H(0)\ne0$.

For $j>m$, substitute (1) at $m$ into the normalized root equation at $Z_m$, divide by $Z_m\ne0$ and reduce. This gives $(A_{m+1}-(20-m)A_m)a_{m+1}=0$. In the applications the factor is nonzero. Thus $H'(0)=0$. If $a_j\ne0$, rescale the lower block $[m,j)$ at its own minimum $d'>d$ with $b_j$ in place of $b_r$. This gives (4) with endpoint $j$ and $D'=0$. Higher low terms are suppressed by at least $d'-d$, and the top by $(p-j)d'-1-(r-j)d>0$.

**Check 2.** The low ideals constructed from `arithmetic8.scaled` set $x_i=0$ below $j$, $x_j=1$, impose $P(x_i)=0$ for $j<i<r$ and $H'(0)=0$ if $j>m$. The dummy $z$ is set to zero after substitutions. We can adjoin $D=0$ or other indicated equations. Singular computes a standard basis over the prime field. Quotient dimension zero certifies the unit ideal. Reduction of a positive power to zero proves vanishing at every geometric point. For $m=8$, `certfix` checks $D=0$ impossible at both primes for $9\le r\le11$ and every pivot. Thus at pivot 10 with $a_{10}\ne0$ the inner rescaling above is impossible as well.

### Lowest forms and lifting

For $p=19$ form the integer polynomial (3) by (1), writing $P_l$ for its homogeneous part of degree $l$ reduced modulo 19. Merge variables at forced equalities and remove exact zeros first. If the first nonzero part is $P_l$ with $ld<1$ and all arguments integral after scaling, then $P_l(x)=0$. Enumerate just the new arguments of this form from the roots of $P$, merge again and repeat. If $r=m$ one may take the first nonzero assigned witness as $q$. Discard contradictions to exact nonvanishings or the labels at 5. If the entire reduced polynomial vanishes and the integer constant has valuation one, all nonconstant terms have larger valuation, impossible.

For higher precision at 19 with $r=\min J$, put $\beta_i=b_i/q^{(r-i)_+}$ and
\[
 A(z)=\sum_{i=m}^{18} A_i\beta_i q^{(i-r)_+} z^{i-m},\quad
 G(z)=(20-q)A(z)-(20-qz)z^{19-m}A(1).                         \tag{5}
\]
In (1) off $J$ replace $b_i y_k^{i-k}$ by $\beta_i Z_k^{i-k} q^{(i-r)_+-(k-r)_+}$ to obtain $\beta_k$. On $J$ no scaling is needed. Eliminating the top terms by $g(q)=0$ gives $G(Z_i)=0$ at every nonzero free witness. An unassigned index $k>r$ first affects these scaled coefficients and (3) in degree at least its gap to the next member of $J\cup\{19\}$. This follows by induction down the intervening free block, each step contributing the corresponding power, with subsequent propagation by integral multipliers.

To test through degree $l<19-r$ when $d=t$, compute modulo $q^{l+1}$ in the residue field. For simple systems solve the reduced Jacobian for successive coefficients with pivot ratio fixed at one. This is valid even for ramified solutions. Lift constants in the unramified extension with the given residue field. Polynomial identities there modulo 19 suffice at the tested precision. Between the proposed and actual solutions the matrix of polynomial divided differences reduces to the same invertible Jacobian. Thus an error of valuation at least $b$ in the equations implies that accuracy in the unknowns. A nonzero leading residual in the unused equation gives a contradiction. Omissions beyond precision satisfy the same estimate.

For a double root with local leading terms $a q+b\delta^2$, $ab\ne0$, and other terms of strictly higher valuation than the lesser, the two valuations must tie. Then $\delta^2/q$ reduces to $-a/b$. Test both signs relative to a square root of $q$. Alternatively, with one singular parameter take its displacement $X$ as variable and solve for $q$ instead. An invertible exchanged Jacobian and $q=c'X^2+O(X^3)+O(19)$ with $c'$ a unit force $v(X)=t/2$. The same precision argument works through degrees below $2(19-r)$ in $X$. When a known root is repeated, any other witness there either equals it or solves the divided polynomial. These tests never assume that an arbitrary solution lies in an unramified field.

## 3. Multiplicity ten

**Check 3.** `check10` computes the labels in order $(s,s_{16},s_{17},s_{18})$,
\[
 (++0+),\quad(+++0),\quad(+--0),\quad(-+-+),\quad(--0-),\quad(----).
\]
In the following table brackets list indices forced to vanish in successive degrees of (3). The displayed constants are $\mathcal E(0)/19$. All weights follow by the unit-vector recursion of §1.

|$J$|constant|successive indices|
|---|---:|---|
|10,11|−32615|18,17,16|
|10,12|−154165|[11,18],17,16|
|10,12,13,16,17|8210150|11,14|
|10,11,12,16,18|2302850|14,13|
|10,11,12,13,16,17|−2309450|14|
|10,11,13,14,16,18|−7879300|12|
|11,13,16,18|−1325324|exception|

In the first six rows $r=10$. At 5 any zero label forces an exact zero since all ten roots reducing to zero are already accounted for. First put the exact zeros from the labels into (3), in particular 18 in rows three and five and 17 in rows four and six. A single index at the least gap has nonzero weight and nonzero leading multiplier $-\binom{20-k}{j-k}B_j$ at the next fixed slot $j$ once intervening witnesses have vanished. It must therefore vanish. In row two the pair gives $15x_{11}+8x_{18}=0$, forcing both zero since $2^9=-1$ and nonzero ratios are ninth roots of unity. The first two rows contradict $b_{16}\ne0$ and the next four leave a nonzero constant.

In the exception $q=y_{10}$, (4) gives $D=7$ and up to sign $H=7z^9-5z-2$. Equation (3) gives $15+3x_{12}+2x_{17}=0$. The gcds of $H$ with $15+3z,15+2z,H(-10(15+3z))$ are $1,z-2,1$. Thus $y_{12}=0$ and $x_{17}=2$. Dividing (5) by $b_{11}$ up to an invertible factor gives $-H(z)+7qz^9(z-1)$ through order one, so $Z_{17}=2+8q+O(q^2)$. Now $b_{17}=-6q+(12-24)q^2+O(q^3)$, $b_{11}=B_{11}+3b_{17}+O(q^2)$ modulo the indicated precision, and $b_{10}=-10qb_{11}+O(q^3)$. The weights at $10,14,17$ are $15,8,12$ modulo 19, and $B_{16}=16$. The quadratic is $10-x_{14}^2$. But $z^2=10$ gives $H(z)=-z-2$, impossible.

## 4. Multiplicity nine

**Check 4.** Here and only here use the indices among the 50 sets passing (3). The table gives the support of $P_1$ in increasing order and the linear solutions used by `check9`. Entries in a tuple follow that support. Write $R$ for the roots of $P$.
 
|$r$|indices|support|solutions or next test|
|---|---|---|---|
|9|3,4,25,33|11 18 / 11 16 / 11 15 17 / 17|zero|
|9|11|10 12 18|$(a,a,-a)$, $a\ne0$|
|10|0,1,14,28|9 18 / 9 11 18 / 9 15 17 / 9 15 18|all one|
|10|16|9 11 15 18|$(1,a,a,1)$|
|11|6,7,19|10 12 15 17 / 10 13 18 / 10 14 18|below|
|12|22|11 14 18|below|

In every row $r=\min J$. The pivot for $r>9$ must be 9. Otherwise $a_{10}=0$ by §2. For $r=10,11$ this contradicts the minimum. For $r=12$, $a_{10}=45x_{10}(2x_{11}-x_{10})$. The nonzero option $x_{10}=2x_{11}$ would require $-9=-27\cdot2^8$ by (4), false. The zero option has $j=11$, $a_{11}=-9$ and gives the inner homogeneous test at 11.

**Check 5.** With pivot 9, $D=0$ is impossible. At 10 this is $15-55\ne0$. At 11 the gcd of $h(1),h(u)$ in $u=x_{10}$ is one. At 12 write $h(1)=-a(u)+b(u)w$, $w=x_{11}$. The gcds of $a,b$ and $a,h(u;u,0)$ are one, and at $w=a/b$ the numerators of $h(u),h(w)$ cleared by $b,b^4$ are coprime. Here $u$ must satisfy the root equation even when zero since $y_{10}\ne0$.

For $r=9,10$ the polynomials $5(1-z^{10}),15z-55+40z^{10}$ split simply in extensions of degrees 2 and 8. Enumerating $P_1=0$ gives the first four rows above. Cases 4 and 33 violate nonvanishing at 16 or a nonzero label at 17. In case 3 the remaining least gaps force 17 then 16, and in 25 they force 14, contrary to (2). Cases 14 and 28 identify 15 with 9, impossible at 5. In 11 take $q=y_{10}$ and use $Z_{18}=-1+4q$ through degree one by (5) since $b_{10}=O(q)$. In 16 use the indicated exact equalities. The quadratic of (3) fails over all choices for $(x_{15},x_{17})$ in 11 and $(a,x_{14})$ in 16. In 0 and 1 try $x_{17}$ at degree two. Only case 0 with $x_{17}=13$ passes. Its first correction from (5) is 7 and no $x_{16}$ passes degree three.

**Check 6.** For 22 write $H(u;u,w)=-a(u)+b(u)w$. The gcd is $u-1$. Factor $a$ for $w=0$, $H(w;1,w)$ for $u=1$, and $b^{11}H(a/b;u,a/b)$ away from $b=0$. One root per irreducible factor suffices by Frobenius, and only full-degree $H$ is needed. There are 2, 4 and 11 entries respectively, allowing duplication. For $l(z)=-4(10w+4z)$, the linear constraint $x_{18}=l(x_{14})$ and $\gcd(P,P\circ l)=z-w$ force $x_{11}=x_{14}=x_{18}$. The script checks simplicity there. Exact equality contradicts (2), checked directly by the driver.

For 6,7,19 put $u=x_{10}$ and $F(u)=H(u;u)$ with
\[
 h(z;u)=5(110u-55)-150uz+5z^2.
\]
Factor $F$. Its roots are $1,12,10$ and orbits of degrees 2 and 5. Only 10 is double. For the five representatives $H$ splits simply in degrees $8,10,10,30,75$. In 19 the linear solutions identify 10,14,18, impossible at 5. In 7 the diagonal solution identifies 10,13,18. Then (2) forces $s_{17}=c_0=0$, hence $y_{17}=0$ since only one nonzero root reduces to zero at 5 and it is $c$. The quadratic in $x_{12}$ is coprime to $P$, computed by interpolation at $0,1,-1$. In 6 discard $x_{15}=1,u$ by (2). The remaining linear tuples, omitting $u$, are

|index|$u$|tuple|
|---|---|---|
|7|12|$(1,11)$|
|6|12|$(0,11,1)$|
|6|1|$(0,17,1)$|
|6|10|$(0,0,1)$ or $(a,a,b)$ for two ordered quadratic conjugates|

Since $12\notin J$, $b_{12}=O(q)$. Thus (5) after unit division is
\[
 H(z;Z_{10})+q h(1;Z_{10}) z^{10}(z-1)+O(q^2).
\]
For $u\ne10$ solve at $Z_{10}$ first using $F'$, then the other simple roots. The quadratic in (3) fails over $x_{14}$ in 6. In 7 it leaves only $(x_{12},x_{17})=(12,0)$. Through degree two $Z_{10}=Z_{12}=12+12q+5q^2$, $Z_{18}=11+4q+8q^2$, verified by substitution. The cubic in (3) is 2.

For $u=10$ put $\delta=Z_{10}-10$. The quadratic coefficient of $F$ there is 6 and $\delta^2=14q+o(q)$. Put $d_x=-H_u/H_z$ at $(x,10)$. In the zero tuple allow either $d_0$ or 0 independently for the two zero labels, since $H(0)=0$. The coefficient of $q\delta$ in (3) is $15+3d_{12}-d_{15}+2d_1$ with the two chosen slopes at slots 12 and 15. All choices fail. In the conjugate tuples the coefficient vanishes. The next correction $Z=x+d_x\delta+e_xq+o(q)$ follows by Taylor expansion, since $H$ is affine in $u$,
\[
 e_x=-\frac{14(H_{zz}d_x^2/2+H_{zu}d_x)+h(1;10)x^{10}(x-1)}{H_z}.
\]
For both tuples $P_2(x)+2(e_a+e_b)$ is nonzero for all $x_{14}\in R$. This completes nine.

## 5. Multiplicity eight at 19

**Check 7.** Among the 72 sets, $r=8,9$ implies $r=\min J$. Use (4) with $H$ proportional to $1-z^{11}$ or $5z+12-17z^{11}$, respectively, splitting in degrees 10 and 7. Only the second has a repeated root, a double at 8. The lowest-form recursion of §2 in `check8.test` exhausts all 54 sets. The only calls needing corrections have $r=9$, degree $l=1,2$ and assigned residues in the prime field. Through first order the second polynomial has correction
\[
 C(z)=(B_{10}/B_9)(15z^2+66-81z^{11})+17z^{11}(z-1)
\]
by (1),(5). When 8 occurs, $C(8)\ne0$ and the directional derivative of $P_l$ on the double slots is nonzero for every sign vector. Otherwise put $T_x=-C(x)/H'(x)$ at nonzero labels and zero at zero. No choice of the new arguments passes $dP_l[T]+P_{l+1}=0$. The 18 remaining sets are indexed anew. 

|index|$J$|test|
|---:|---|---|
|0,1|10 11 / 10 12|19|
|2|14 17 18|17|
|3,4|11 13 16 18 / 11 14 15 16|19|
|5,6|10 11 12 16 18 / 10 11 13 17 18|19|
|7,8|10 12 13 16 17 / 10 12 13 17 18|19|
|9|11 12 15 16 17|19|
|10,11|11 14 16 17 18 / 12 13 14 17 18|17|
|12|12 13 15 16 17|§7|
|13,14|10 11 12 13 16 17 / 10 11 13 14 16 18|19|
|15–17|$\{10,11,13,14,16,18\}$ with 8, 9, or both added|17|

**Check 8.** In the eleven rows marked 19, $r=\min J=10,11$. The low tests exclude pivot 9 at 10 and force $x_{10}=10$ at pivot 9 for 11. Pivot 10 at 11 is impossible by inner rescaling. For pivot 8 denote the parameters by $u=x_9,v=x_{10}$. At 10 factor $uH(u;u)$. At 11 write $H(u;u,v)=-a(u)+b(u)v$ with gcd $u-1$. As in Check 6 factor at $u=0,1$ using $vH(v)$, at $v=0$ using $a$, and otherwise use $b^{12}H(a/b;u,a/b)$ away from zero denominators. Include $(0,1,10)$ for the later pivot. The five and 25 representatives respectively are checked by `cert19`. It splits $H$ with multiplicities, using an irreducible octic quotient and Frobenius conjugates for the degree-107 orbit. The only zero root of $H$ occurs at the later pivot, with multiplicity two.

Run the same lowest-form recursion with low labels fixed and with $s_8,s_9$ not both zero. The calls needing lifts at degrees 1 and 2 by index are $1:(0,1),3:(18,0),4:(1,0),7:(2,0),8:(0,1),9:(5,1),14:(2,0)$. Assign all new arguments through the next degree. Missing slots have larger gaps, checked individually. `series.py` tests (5) and (3) through degree $l+1$, then through four for survivors with all slots assigned. It checks the constant equations, invertible Jacobians, and residuals. The following modifications exhaust the nonsimple calls.

* At $r=10,u=9$ the double label 1 is either the pivot or a root after dividing $G$ by $z-1$.
* At the later pivot use $W=Z_8\ne0$, impose $G(W)/W=0$ by (1), and branch other zero labels among exact zero, $W$ and the divided difference with $W$.
* At this pivot and at $r=11,(u,v)=(1,18)$ use $X=Z_{10}-x_{10}$ and solve for $q$ as in §2, verifying quadratic order and doubling the tested degrees.

Every call fails. In particular the changes of parameter use all free arguments.

## 6. Prime 17

For the six indicated sets, $18\in J$, so $b_{18}=c^2$. Thus
\[
 \bar f=x^{17}\bar N_{17},\qquad N_{17}(x)=(x-c)^3+b_{17}+c^3.
\]
If $c$ is small (positive valuation), a unit root forces $b_{17}$ a unit, so $17\notin J$. Set $y_{17}=1$. Enumerate reductions at slots $m,\ldots,16$ from zero and the cube roots of unity, zero on $J$, imposing
\[
 L=(f(1)-N_{17}(1))/17=
 \sum_{i=m}^{20}\frac{\binom{20}i-\binom3{i-17}}{17} b_i=0           \tag{6}
\]
with out-of-range binomials zero.

**Check 9.** `cert17.small_centroid` finds one row at index 15 and none at 16,17. The only nonzero label is at 9, so $y_9=1$ by simplicity and $b_9$ is a unit. Here $q=y_8=c$, $d=1/8$, and (4) gives $H=3z-180+177z^9$. With $y_{12}=qU,y_{15}=qV$, (6) is zero through degree one modulo 17, with quadratic coefficient $5-6V+3V^2$, coprime to $zH$. The check uses interpolation at $0,1,2$ separately, sufficient by the degree bound.

If $c$ is a unit set $c=1$. Then $\bar f=x^{17}(x-1)^3$, $b_{17}=-1+\epsilon$, $\epsilon=-(y_{17}-1)^3$. The centroid equation gives $\epsilon=O(17)$ since $\binom{20}{17}$ is a unit. For a nonzero displacement $\delta$ from 1, subtract $f(1)$ and divide by $\delta$. This gives $(1+\delta)^{17}\delta^2+O(17)=0$, so $v(\delta)\ge1/2$ and $v(\epsilon)\ge3/2$.

**Check 10.** Enumerate the slots $I\subseteq[m,16]$ reducing to 1, containing all required ones. Apply (1) at the indicators with $b_i=(-1)^{20-i}$ for $17\le i\le20$. The integer $f(1)$ so obtained must vanish modulo $17^2$ by the last estimate and divisibility of the lower binomials. `cert17.seventeen` obtains respectively $10,2,1,0,0,0$ rows at indices $2,10,11,15,16,17$. On every survivor $17\in J$, so $\epsilon=0$ exactly, $r=\min I$ is a unit index and $b'=f'(1)/17$ is a unit. Hence $\delta^2/17$ reduces to $-\bar b'$ by the difference equation. Relative to one such displacement the labels are signs and equal signs imply equal displacements by simplicity in the scaled quadratic.

For $r=8,9$ equation (4) gives respectively $1-z^9$ up to scale and $3z-180+177z^9$, with nine simple roots each. Expand $f(1)/17$ in near-zero witnesses and displacements outside $J$ with weights 2 and $17-r$ in units of $1/(2(17-r))$. `cert17.outer` tries all relative signs, merges forced equalities, tests (2) and uses the lowest-form test below weight $17-r$. All calls reaching that weight have $r=8$, weight 9, only $y_{13}=0$ assigned near zero, and a nonzero sum of signed displacement coefficients. Total degree six more than covers these tests.

### The row $I=\{12,13,14,16\}$

**Check 11.** At indices 2 and 11 this is the remaining row. Here $t=1/5$. In $f(1)/17$ the linear part is $6(y_{11}-y_{15})$ modulo 17, and mixed quadratics between clusters vanish. Terms of higher degree involving displacements have valuation at least $1/2+2/5$. The successive pure low parts after identifying $15$ with $11$, then $10$ with $11$, then $9$ with $11$, are
\[
 -(y_{10}-y_{11})^2,\quad 8(y_9-y_{11})^3,\quad (y_8-y_{11})^4.
\]
These polynomial identities are checked by collection in `cert17.inner` and `certfix.diagonals`.

If $d=t$, then $x_{11}=x_{15}$. The low ideals exclude pivot 9 and show simplicity of $x_{11}$ for $P$ at pivots 8 and 11. At pivot 10 nonsimplicity requires $x_{11}=0$, giving $a_{10}=-45\ne0$, excluded by the inner rescaling. Thus $y_{11}=y_{15}$, and the quadratic gives $y_{10}=y_{15}$ by the same simplicity, impossible at 5.

If $d>t$, then $y_{15}$ cannot have valuation $t$ by the linear part. The homogeneous tests exclude pivot 11 and at pivot 10 give $x_{11}=-3$, $a_{10}=90(-3)-45\ne0$ modulo 17. At pivot 8 they give $x_9=x_{11}=0$, $x_{10}^2=-6$, $H(0)\ne0$. Thus $y_9=y_{11}=0$. For $d<1/2$ the linear part gives $y_{15}=0$ and the quadratic is impossible. Hence $d\ge1/2$.

Put $u=Z_{10}$ and for $k=12,13$ set
\[
 B=-\binom{10}{k-10}u^{k-10},\qquad
 h_k(z)=A_8(-\binom{12}{k-8}-66B)+A_{10}Bz^2+A_k z^{k-8}.
\]
These are the contributions of $b_k$ after (1). At $z=1,u$ the scaled equations are $h_{12}(z)+q(b_{13}/b_{12})h_{13}(z)+o(q)=0$, since $5d-1>d$. Retain the integer coefficients.

**Check 12.** In the unramified quadratic extension lift $\bar u$ to $\alpha^2=-6$. The two evaluations of $h_{12}$ are multiples of 17. Their total derivatives in $u$ reduce to $(12\alpha,11\alpha)$, and the evaluations of $h_{13}$ to $(6\alpha+7,8\alpha+3)$. The determinant $10\alpha+7$ is nonzero. Thus $d<1$ is impossible, since the first equation gives $u-\alpha=O(q)$ and division by $q$ would give dependence. For $d\ge1$, $u-\alpha=O(17)$ and the constant vector divided by 17 reduces to $(0,16)$. Using $\overline{b_{13}/b_{12}}=12$ gives $\overline{q/17}=8\alpha+3$, hence $d=1$. Now $x_{15}\in\{0,\pm1,\pm\alpha\}$ by the even quartic. The constant of $f(1)/17$ divided by 17 reduces to 12 and its only pure displacement quadratic is $5\delta_{13}^2$, taken as zero for a centroid slot. Since $\bar b'=6$, the ten tests of `cert17.deep17` are
\[
 12-i-6(8\alpha+3)x_{15}\ne0,\qquad i=0,30.
\]
This contradicts the centroid equation.

## 7. Index 12 at 19

Now $J=\{12,13,15,16,17\}$, $r=12,t=1/7$. The linear form is $10y_{11}+4y_{14}+5y_{18}$. First suppose $d=t$. Thus $x_{14}=x_{11}+s$, $x_{18}=x_{11}+3s$. If $s=0$ and $P'(x_{11})\ne0$, merge these three slots. The successive parts of (3) force more equalities by simplicity, as the quadratic, cubic and quartic after each preceding merger are
\[
 -2(y_{10}-y_{11})^2,\quad6(y_9-y_{11})^3,\quad4(y_8-y_{11})^4.
\]
With all free witnesses equal the fifth coefficient is 5, impossible since $5t<1$.

**Check 13.** Otherwise both $s,3s$ annihilate $Q(z)=(P(x_{11}+z)-P(x_{11}))/z$, including the derivative case. `certfix.twelve` adds these equations to (4). Pivots 9 and 11 are impossible, and pivot 10 forces $x_{11}=0$ so the inner rescaling applies. At pivot 8 consider
\[
 1,x_9,x_{10},x_{11},x_{11}+s,x_{11}+3s .
\]
If distinct and nonzero these are six roots of $H$. With auxiliary $a=D$, start $B=h-az^{11}$, successively require $T=B(k)=0$ at the six entries $k$ and replace $B$ by $(B-T)/(z-k)$. The corrected `primefield` verifies every division identity and finds the unit ideal for the six remainders and $a-D$. Otherwise impose each possible pair equality, including zero as another entry. The last two need not be compared to one another since that forces $s=0$. With the low and both $Q$ equations, $(b^{19}-b)^8$ reduces to zero for $b=x_9,x_{10},x_{11},s$ in every pair test. Thus enumerate over the prime field. The ten tuples in that order are
\[
 (0,7,1,6),(0,13,0,5),(0,13,0,13),(0,14,0,1),(0,14,0,14),
 (1,0,1,0),(10,1,0,1),(11,11,11,3),(11,11,11,9),(18,1,17,1).
\]
All have $H(0)D\ne0$. Discard $x_{10}=0$. The remaining nine fail the lift in §2. `series.py` solves through order two, exchanging the equation at 11 with $(\mathcal E-\mathcal E(0))/q$ when $x_{10}=11$ and checking the displaced equation. The omitted constant divided by $q$ has valuation at least $6t$.

If $d>t$, the homogeneous ideals exclude later pivots and imply $x_{11}(x_{11}+1)=0$, $x_{10}=-x_{11},x_9=-3x_{11}$. The zero choice has $H(0)\ne0$, impossible at 10. The other gives $H=-(z+1)(z-4)(z-3)(z-1)$ and $y_{10}=q$. Neither 14 nor 18 can have valuation $t$. Otherwise both do by the linear form, and their residue ratio would be $-4/5$ or its inverse, not a seventh root of unity as the two minimum terms at that scale require. Hence their scaled ratios are integral. For $d\le1/6$ the same linear and quadratic comparisons are valid. The ten exceptional tuples have $D\ne0$ and the diagonal would force $x_{10}=x_{11}$.

**Check 14.** For $d>1/6$ put $(U,W,X,Y)=(Z_9,Z_{11},Z_{14},Z_{18})$. At $1,U,W$ the equation is $A(z)+(q^7/19)z^{11}(-20+qz)=0$ using (5). The second term has valuation $7d-1>d$. `certfix.deep19` checks the Jacobian of the three $A$ evaluations in $U,W,q$ at $(3,-1,0)$ by integer differences of step 19 for every $x_{14},x_{18}\in\{0,1,-1,3,4\}$. It is invertible with residuals divisible by 19. Holding $X,Y$ fixed, the divided-difference estimate forces $d\ge1$ (otherwise the coordinate error would be $o(q)$). The omitted term now has valuation at least 6. Add the evaluations at nonzero $X,Y$ or fix exact zeros. The extra diagonal entries are units by simplicity, and derivatives in $X,Y$ in the first three rows vanish at $q=0$.

The first correction to $(3,-1,0)$ in units of 19 is $(8,9,3)$ for every pair. Testing (3) modulo $19^2$ leaves two rows. The script checks by substitution the following further corrections.

|$x_{14},x_{18}$|add to $U,W,q$ in units of $19^2$|add to $X,Y$ in units of 19|$\mathcal E/19^2$ mod 19|
|---|---|---|---:|
|4,0|11,7,18|18,0|6|
|−1,4|11,7,7|9,18|12|

Residual valuations are at least three in the first three equations and two in the others. All coordinates are therefore correct modulo $19^2$. The first three are correct modulo $19^3$ because the dependence on $X,Y$ carries $q$, as it does in (3). Neither last entry vanishes. This finishes multiplicity eight.

## 8. Multiplicity seven

The index hereafter is in the following list of 18 remaining after Check 15. The first column numbers these sets in order.

|index|$J$|checks|
|---|---|---|
|0,1|10 11 / 10 12|16|
|2|14 17 18|23–25|
|3,4|11 13 16 18 / 11 14 15 16|20–22|
|5|7 8 10 16 17|18|
|6,7|10 11 12 16 18 / 10 11 13 17 18|16|
|8,9|10 12 13 16 17 / 10 12 13 17 18|16|
|10|11 12 15 16 17|20–22|
|11|11 14 16 17 18|17|
|12|12 13 14 17 18|23–25|
|13|12 13 15 16 17|26–27|
|14|13 14 15 17 18|17|
|15,16|10 11 12 13 16 17 / 10 11 13 14 16 18|16|
|17|7 9 11 13 14 15 16|19|

**Check 15.** In `check7` there are 74, 45 and 12 sets with $r=\min J=7,8,9$ respectively. For 9 a later pivot violates $H'(0)=0$. The three scaled polynomials up to units are
\[
 1-z^{12},\quad 8-z-7z^{12},\quad 5z^2-7uz-u-9+(8u+4)z^{12}
\]
where $u=x_8$ in the last one. The factors of $uH(u;u)$ have degrees $1,1,1,5,6$, all simple. All scaled polynomials have degree 12, nonzero constant, and simple roots except for a double at 2 when $u=12$.

Here the script assigns free slots above $r$ by gap $l$. At each degree solve the existing ratios through degree $l-1$ as in §2 and enumerate the new labels cancelling degree $l$ of (3). Their contributions add because a path through (1) involving two such slots must include the powers in their disjoint intervals to the next fixed slot, thus has degree at least $2l$. The script verifies each accepted sum by substitution. It uses the total derivative of $H(u;u)$ for a nonzero low parameter, then the root derivatives. At the double root take $q=X^2$. At each call the quadratic leading balance has two nonzero slopes in the field. Try all relative signs, fixing the first by choice of $X$. The simple corrections at degree $k$ precede the double corrections at degree $k-1$, the latter determined at degree $k$ by twice the quadratic coefficient times the slope. Indeed the high arguments enter the low equations and other root coefficients with a factor $X^2$. Equivalently substitute $2+XW$ and divide by $X^2$ after solving the low equation, giving simple derivatives. The code checks residuals through $2l-1$ for existing roots when needed, enough for (3) through $2l$ including its odd coefficients. A newly assigned double at gap $l$ cannot affect lower degrees. All-zero assignments fail the integer constant. The only two reaching precision $19-r$ have $r=7$, with 11 the sole nonzero free slot. In each the gcd of $f(1),g(q)$ over the integers is 1.

At 17 apply §6. For $J=\{7,12,13,14,17,18\}$ there are eight unit-centroid rows and no small-centroid option. Each has $r=7$, $\bar b'\ne0$. The two weights are 2 and 10, with tenth roots of unity near zero. The same lowest-form search in `p17m7` excludes all rows. Calls reaching weight 10 have no nonzero reduced terms through weight 20 and constant of valuation one.

The last three sets in the eight-table also occur at seven. Their unit-centroid lists are empty and (6) leaves only the set with 8 added, with labels $7,\ldots,16$ given by $(u,0,1,0,0,0,0,0,u^2,0)$ for $u=0$ or either primitive cube root. Thus $y_9=1$ exactly. For $u\ne0$, $b_7$ is a unit, $v(c)=1/10$, $v(y_{12})\ge1/10$. At a unit root $N_{17}(y)=O(17)$, so the lifts of the two unit slots 7 and 15 are $u+(1-u)c,u^2+(1-u^2)c$ modulo 17 using $u^3=1$. In (6) the linear coefficient at 12 vanishes and that of $c$ after substitution is nonzero. At $u=0$, $r=9$, $q=y_7$ by the later-pivot test. Put $w=x_8,y=x_{15}$. Then
\[
 H=12w-6+7wz+3z^2-(2w-3)z^{10}.
\]
The homogeneous ideal is empty, so $d=1/8$. In (6) constant and linear vanish and the quadratic gives $2+13w+5w^2+3y^2-6wy=0$, checked by interpolation in the four small witnesses. With $H(w)=yH(y)=0$ this implies $w=1,H'(1)=6$. Thus $y_7=c$, contrary to the centroid preference.

**Check 16.** Indices $0,1,6,7,8,9,15,16$ start at 10. For pivot 8 the low ideal is empty. Pivot 9 has $a_9=-11$, impossible by the inner test at 9 with $D'=0$. Put $u=x_8,v=x_9$. The computation `lin.py` uses (4) and the two-parameter factorization of Check 8 with exponents 12 and 13 in place of 11 and 12. Explicitly $H(u;u,v)=-a+bv$, $\gcd(a,b)=u-1$. Use $vH(v)$ at $u=0,1$, $a$ at $v=0$, otherwise $b^{13}H(a/b;u,a/b)$. All $H$ have degree 12 and nonzero constant. For the two large orbits of degrees 84 and 43 the nonlinear factors have degrees $(2,7)$ and $(2,5)$. In `big.py` use Frobenius in the odd-degree quotient, then pairs $a+b\sqrt D$ for the quadratic (the square root stays outside the odd extension). The lowest-form test alone rejects both orbits. For the other orbits split directly and apply the same test, using the additional restriction below order 10 from §1. In `lift7.py` a repeated label 1 is split between the pivot and the divided equation. Other assigned double labels requiring correction occur together only over $u=v=0$, at degree one. Compute $a,b$ in the double-root rule of §2 from (5), verifying both nonzero. The slope squares lie in the prime field and no choices in its quadratic extension annihilate the linear form. All remaining calls use simple Jacobians, extending through the next degree with all new slots up to that gap and repeating on survivors. The script checks omission bounds, solves through at most degree six in the ratios, and rejects every call.

**Check 17.** Indices 11 and 14 use §6 with $17,18\in J$. `unit.py` needs no restrictions from (2), using only $y_{10},y_{16}\ne0$. The unit-centroid rows have counts $(7,2),(7,1)$ for $r=7,8$, with $\bar b_r\ne0$. The root forms are $1-z^{10}$ up to scale or $15z-52-(15-52)z^{10}$, splitting simply. Use the weights and signs of Check 10. At weight $n=17-r$ or higher, apart from a pure signed linear test, the comparisons with $\bar b'\ne0$ use $n=10$ and $q^{10}/17$ reducing to $4\bar b_7$. Thus a displacement divided by $q^5$ has square reducing to $-\bar b'/(4\bar b_7)$. Enumerate the new near-zero slots and test the two signs by squaring, including the constant divided by $q^{10}$ at weight 20. Terms through degree ten suffice.

The only remaining call has $I=\{7,8,9,10,11,12,14,16\}$, $\bar b'=0$, $y_{13}=y_{15}=0$. The least valuation $e$ of nonzero displacements is at least 1. Indeed $v(f'(1)/17)\ge\min(1,e)$ by the indicator calculation, and $f''(1)/2$ is divisible by 17. At a displacement of valuation $e<1$ the squared term would strictly dominate in the divided difference. With $u=\overline{(y_{12}-1)/17}$, `deep.py` computes $f(1)/17^2,f'(1)/17^2,f''(1)/34$ reducing respectively to $9+8u,1+6u,14$. No other first displacement enters. Thus $u=1$ and $u^2+14u+1+6u=0$, impossible.

### A single smaller root

**Check 18.** At index 5, $J=\{7,8,10,16,17\}$ and $B_7\equiv133\pmod{361}$, $B_8\equiv14\pmod{19}$. Choose a root $q$ of least positive finite valuation $s$ among roots other than the centroid. Necessarily $s=1/11$. Indeed $v(b_7)\ge\min(1,s)$ by (1), so $s<1/11$ gives strict dominance of the top term. If $s>1/11$ the sum of the eleven smallest valuations among the twelve nonzero roots near zero gives a lower bound greater than one for the valuation of the coefficient of $x$ in $g$, contrary to $B_8$ being a unit. More precisely this coefficient is a sum of products each containing at least eleven such roots.

The linear parts of $b_7,\mathcal E$ in slots $(9,15,18)$ are $(13,15,18),(17,18,3)$. If one scaled label there is nonzero choose the first as pivot. For $L=13x_9+15x_{15}+18x_{18}$ the scaled polynomial is
\[
 H=14L-14z-(14L-14)z^{12}.
\]
The three pivot ideals in `split.py` with $P(x_i)=0$ and the linear condition force all three labels to 1. It is simple, so merge them. Now $H=17-14z-3z^{12}$ and the quadratic $16+11x_{14}+4x_{14}^2$ is coprime to $P$.

Otherwise $H=14(z^{12}-z)$. In $g$ there is just one smaller nonzero root $u$ since zero is simple in $H$ and the constant of $g$ is nonzero (equivalently apply Hensel's lemma to $g(qz)/(19q)$). Write $(y_9,y_{15},y_{18})=(i,j,k)u$ with binary entries. In $g(u)/(19\cdot14)$ and (3) the respective linear coefficients at $u$ are
\[
 a=13i+15j+18k-1,\qquad b=17i+18j+3k.
\]
The top terms of the first equation are $o(u)$ since $11v(u)>1$. If any of slots $14,13,12,11$ has valuation $s$, let $n$ be the largest such slot and $l=16-n$. The first possible contributions independent of $u$ from free witnesses occur at $y_n^l$ by the gap rule, with coefficients the corresponding ones in $b_7,\mathcal E$. Higher slots contribute only through $u$, lower slots have larger gaps. All $a$ are nonzero. Thus $v(u)\ge ls$, and cancellation requires the determinant of the two coefficient columns to vanish. The script checks nonvanishing except possibly $n=11,i=j=k$. With no such slot, $v(u)=1$ since $v(B_7)=1$, and $v(\mathcal E(0))\ge2$ forces $b=0$, again $i=j=k$.

For equal bits, slots $14,13,12$ are each zero or $u$, and 11 may be arbitrary $v$. For these 16 assignments `res.py` computes the two resultants of $v g(v)$ against $g(1),g(u)$ eliminating $v$. Their gcd in $u$ has degree zero over the rationals in every case, impossible.

### Two small roots at index 17

**Check 19.** Here $J=\{7,9,11,13,14,15,16\}$. The 12 labels satisfying also the low restriction of §1 make $y_8,y_{10},y_{17}$ nonzero and different from $y_{18}$. If the free slots use at most two distinct nonzero values, call them $u=y_8,v$ (allow $v=u$). In `finish17.small` the resultants of $g(v)$ against $g(1),g(u)$ again have constant gcd in $u$ for every allowed assignment.

Otherwise choose $q$ of least valuation among the nonzero free witnesses, $s=v(q)$. We have $s\le1/10$, since at greater scale the reduction of $g(qz)$ after division by a coefficient of least valuation would have degree at most two (index 9 is a unit). Such a reduction bounds the number of distinct integral roots, by successively dividing out their monic linear factors. Write $x_i=\overline{y_i/q}$ and use slots $8,10,12,18$ in that order. The linear parts of $b_7,\mathcal E$ are
\[
 B=(10,14,4,10),\qquad L=(18,11,7,2).
\]
The remaining free slot 17 first contributes squares with coefficients 16,18. Always $Lx=0$. In $g(q)$ the terms at indices 7,8,9 have valuation at least $1+s,1+2s,1+2s$, respectively, so $s\ge1/11$.

* For $s<1/10$ the top balances index 7, $v(b_7)=12s-1$, so the nonzero labels are twelfth roots of unity and zero means exact zero. Take $q=y_8$. If $Bx\ne0$, $s=1/11$. In `outer17` enumerate the labels over the quadratic field, with $x_{18}$ distinct from $x_8,x_{10},x_{17}$. Use (5) with $A(z)=\sum A_i b_i(qz)^{i-7}$, dividing $G$ by $q$. The reduced form is $14(Bx)(1-z^{12})$, independent of the unknown corrections at its roots up to this common factor. Solve for corrections at simple nonzero labels. Of 102 assignments 99 fail the quadratic of (3), three the cubic.
* If $Bx=0$ here, $1/11<s<1/10$. Put $\lambda=q^2/b_7$. Then $0<v(\lambda)<s$. Through order $\lambda$ the scaled equation is $14(1-z^{12})+\lambda(h(z)-h(1)z^{12})$, $h=144z+60z^2$, by (1). The only tuple is $(1,11,8,7)$ and the first correction in $L$ is 7, impossible since the error in (3) divided by $q$ is $O(q)$.
* For $s=1/10$, $v(b_7)\ge2s$, so $Bx=0$. Take $q$ from the first of the four slots attaining $s$ if possible. In (4) replace the low part by $h=a+144x_8 z+60z^2$ with $a=\overline{14 b_7/q^2}$. The ideals in `residual.py` use $H(x_8)=H(x_{10})=0$ at nonzero witnesses and $P(x_{12})=P(x_{18})=0$. Only pivot 8 remains. Saturating by $x_{18}-1$ via an inverse variable gives $(x_8,x_{10},x_{12},x_{18},a)=(1,0,6,8,0)$. At $x_{18}=1$ all four labels coincide, forcing $H'(1)=0$ and $a=8$, with 1 exactly double.

Here are the lifts for the last item. In the first tuple write $A_0=14b_7/q^2$ as a variable, and in (5) use
\[
 A(z)=A_0+A_8(b_8/q)z+\sum_{i=9}^{18} A_i b_i q^{i-9} z^{i-7}.
\]
Take $14b_7/q-qA_0$, $\mathcal E/q$ and $G$ at $Z_{10},Z_{12},Z_{18}$. The constants divisible by 19 discarded after division are beyond precision. For every root of $H$ assigned to slot 17, `t17` finds rank four in $A_0,Z_{10},Z_{12},Z_{18}$ and an inconsistent first correction. Here $Z_{17}$ enters only with positive powers of $q$.

In the double case there are only two roots near 1 in scaled coordinates, so $y_{10}=y_8$, and $y_{12}$ equals $y_8$ or $y_{18}$. The first equation above has unit derivative in $Z_{18}$, so $Z_{18}-1=O(q)$. Testing its first correction against $\mathcal E/q$ over the roots of $H$ for slot 17 leaves $y_{12}=y_{18}$, $x_{17}=8$, $Z_{18}=1+16q+o(q)$. In `finish17.higher` use the first equation and $G(Z_{18})/(Z_{18}-1),G(Z_{17})$ with invertible Jacobian. The coefficients of $q,q^2$ in $(Z_{18},Z_{17},A_0)$ are $(16,16,18),(6,1,11)$. The quadratic coefficient in $\mathcal E/q$ is 7.

Finally suppose only slot 17 attains $s=1/10$. Put $q=y_{17}$ and $b$ equal to the minimum valuation among the other four slots. At that inner scale $g$ has no top term in the reduction normalized by $19$ times the square of the scale. Hence $v(b_7)\ge2b$ by evaluating at the inner minimum. If $b<2s$ use the same four-slot equations with $D=0$. They force coincidence at a simple root ($144+120\ne0$), impossible. If $b>2s$ the term $18q^2$ in (3) cannot cancel. At equality use scale $q^2$ and replace $Bx,Lx$ by $Bx+16,Lx+18$. The ideal gives $(1,8,1,1,5)$ including $a$ last. Again 8 and 18 coincide at a simple root, impossible.

### First centroid order eleven at seven

**Check 20.** These are indices $3,4,10$. The supports and coefficients of $P_1$ are respectively
\[
 (10,12,15,17):(15,3,-1,2),\quad
 (10,13,18):(1,2,-3),\quad
 (10,14,18):(9,3,7).
\]
The endpoint tests in `certpivot` exclude $D'=0$ at endpoints 9 and 10. Hence for a later pivot $j=8,9,10$ require $a_j=0$ by §2 (at 8 directly). This excludes 8 and 10, leaving only $(x_7,x_8,x_9,x_{10})=(0,0,1,10)$.

At pivot 7 enumerate partitions by **actual** equality of the low witnesses. Each successive slot 8 through 10 is zero (forbidden at 10), an earlier root, or new. As in Check 13 require successive division of $H$ by the distinct nonzero witnesses including 1. This is necessary even when their residues coincide by division before reduction. With $a=D$, `rur.py,orbits.py` compute standard bases then convert to lexicographic order by FGLM. For each pattern the basis has a univariate polynomial of degree the quotient dimension in the first new variable (use slot 8 if none) and linear expressions for the others. Factor this polynomial and take one representative per factor, checking the equations. Of 98 entries one has $D=0$. For all others $H(0)\ne0$.

For 39 entries of degrees 1, 2, 9 or 11 split $H$ and run the lowest-form search (`test11`). Assign the remaining slots and solve (5) through successive degrees until (3) fails, at latest degree seven. `standard.py` identifies simple equalities. In calls involving a double root it is at slot 10. Branch between that witness and a second one at the same residue. Use a divided difference for the second root, taking the pivot first if present. When $(x_8,x_9,x_{10})=(0,15,1)$ exchange the equation at 9 with $\mathcal E/q$ as in §7, testing the omitted equation multiplied by $q$. The Jacobian solves and residuals are checked at each step.

For the 58 other entries $P$ is squarefree. Write $v=x_9,w=x_{10}$. The following are the tests in `tri.py,third.py`.

1. In each case the linear condition forces all its arguments to equal $w$. For two additional arguments compute the gcd of $P(X)$ with $P$ at the affine expression for the other one. For three use $X=x_{12},Y=x_{15}$ and $x_{17}=(Y-15w-3X)/2$. At $X=w$ use the same gcd. Otherwise take the gcd in $Y$ of $P(Y)$ and $P((Y-15w-3X)/2)$ modulo $P(X)/(X-w)$. It is a unit on every component. When a leading coefficient is a zero divisor the script splits the squarefree modulus by its gcd with that coefficient and continues on both factors. In index 3 the resulting diagonal violates $y_{10}\ne y_{15}$.
2. At index 4 the quadratic is $5(v-w)^2+10(x_{12}-w)^2-2(x_{17}-w)^2$. Write $P(w+X)=A(X^2)+XB(X^2)$ and $S(T)=A(T)^2-TB(T)^2$. Substitute the required square of $x_{17}-w$ into $S$ and take the gcd with $P(x_{12})$. The only possibility is $v=x_{12}=x_{17}=w$. At index 10 the quadratic is $7(v-w)^2+12(x_{13}-w)^2$, forcing $x_{13}=v$ since $2w-v$ is excluded unless $v=w$.
3. After these exact identifications a zero cubic requires $x_8=v=w$ and the quartic is then nonzero.

#### The homogeneous branch

The sole $D=0$ tuple is $(1,1,0,1)$ with $h=15+16z+2z^3+5z^4$, simple at 1, $h(0)\ne0$. Thus $y_7=y_8=y_{10}=q$ and $y_9=0$. In the scaled equation at 1 the multipliers of $b_{11},qb_{12},q^2 b_{13}$ are $209,2,2$ modulo $361,19,19$ respectively, by (1). The top term has valuation $8d-1$. Call a free witness outer if of valuation $t=1/8$. Ratios of outer roots reduce to eighth roots of unity by comparison at that scale. Otherwise the scaled labels are zero or roots of $h$.

**Check 21.** In indices 4 and 10 neither high linear slot can be outer by the linear form and the eighth-root test. In 10, $b_{12}$ is a unit, so $d=1/7$ or $1$ by the preceding multipliers. In 4, $v(b_{12})\ge t$ and $d\ge1$ is impossible since 209 has valuation one. If an outer slot at 12 or 17 contributes quadratically, their pure outer form $10x_{12}^2-2x_{17}^2$ cannot vanish at the outer scale since $5^4\ne1$. Thus $d>1/4$ excludes such slots. For $d<1/4$ the linear condition at scale $q$ applies even if these slots are outer.

At $d=1/4$ in index 4 an outer 12 gives $v(b_{12})=2t$ since 13 is inner and $b_{14}$ a unit. Then $v(qb_{12})=1/2$ strictly dominates the terms at 11, 13, 14 and the top. Otherwise put $a=x_{12},b=x_{13}$. The term at order $3d$ divided by $B_{14}$ must vanish. Its coefficient by (1) is
$15-14b+112ab-56a^2$.
On the roots of $zh$ only $(1,1)$ works. This forces $y_{12}=y_{13}=q$, incompatible with the low equalities at 5 (`safeguards.boundary`).

For index 3, if any high linear slot is outer the only ratios in order $17,15,12$ are $(1,-1,-1)$ by `d3.py`. Write $r_0=y_{17}$, $\alpha=q/r_0$. Then $v(b_{12})=t$ since $b_{13}$ is a unit, so $d=9/56$ or $7/8$ by the scaled equation at 1. In particular $4v(\alpha)>t$. At the outer scale the normalized low polynomial through valuation $t$ is
\[
 5z^4+2\alpha z^3+16\alpha^3z,
\]
since index 12 carries $r_0b_{12}$ and index 7 carries $\alpha^4$. Subtract its value at 1 times $z^{12}(20-r_0z)/(20-r_0)$. The simple root at $-1$ lifts to $-1+2\alpha+5r_0+o(r_0)$ by substitution. Hence $y_{12}=y_{15}$ and in (3) the terms in $q$ cancel. The coefficient at $r_0^2$ is 10 plus the quadratic evaluated at $(x_{12},x_{15},x_{17})=(-1,-1,1)$, the other low labels zero and slot 14 zero or an eighth root of unity. It never vanishes.

If none of those linear slots is outer then $v(b_{12})\ge d$, and the combined order $2d$ term has nonzero coefficient $2B_{13}(1-8x_{12})$ since $h(1/8)\ne0$. Thus $d=1/6$ or $1/2$. At $1/2$ slot 14 cannot be outer by its lone square. At either value the linear condition applies. In all three indices whenever the linear condition applies at scale $q$, `casesdeep,d3` find only all ones on the support. In 3 this contradicts (2), as it does in 4 with the stated low equalities. In 10 at $d=1/7$ the linear test applies even for outer 13, since $2t>1/7$. It forces $y_{14}=y_{18}=q$. Now 13 cannot be outer, since its square with coefficient 12 would occur alone before the inner quadratic. The same lone square excludes outer 13 at $d=1$, even before the linear test. At $d=1/7$ the quadratic requires $x_{13}=0$ or 2, hence $y_{13}=0$ since $h(2)\ne0$. The resulting $g(q),g(1)$ have constant gcd. At $d=1$ one has $\overline{q/19}=8$ and no pair from the roots of $zh$ cancels (3) modulo $19^2$.

#### The later pivot at 9

**Check 22.** Here $q=y_9$, $H=-1500z^3+5z^4+1495z^{12}$, with nine simple nonzero roots. In the lowest-form test treat zero as an unresolved label. `test11` excludes index 4. In 10 it requires $x_{14}=x_{18}=10,x_{13}=0$. In 3 it requires
\[
 (x_{12},x_{15},x_{17})=(1,1,0),(0,0,1)\text{ or }(a,a,a^{19})
\]
where $a$ is quadratic over the prime field.

Write $X=Z_{10}-10$. By (1) the ratios $\beta_{10}/b_{11},\beta_9/b_{11}$ are $-100-10X,110X$ modulo $O(q)$. Take $\rho$ of valuation $\min(v(X),v(Z_7),v(Z_8),t/2)$. If $X/\rho$ reduces to zero and either inner label divided by $\rho$ is a unit, scaling again gives the excluded homogeneous endpoint 10, since $\beta_9/\rho$ vanishes in reduction. If all three vanish, $v(q)=2v(\rho)$ and $\beta_8=o(q)$ by descent. In $G(10+X)/b_{11}$ the linear coefficient in $X$ vanishes modulo 19, and the coefficient of $q$ is 17 or 10 as $B_{12}/B_{11}$ is 0 or 10 (`certpivot`). This too is impossible.

Take $\rho=X$, $u=\overline{Z_7/X},v=\overline{Z_8/X}$. The inner polynomial obtained from $A(Xz)/(b_{11}X^3)$ is
\[
 b=-12\cdot110v+66\cdot100v^2,\qquad
 h_*=14(-13bu-78\cdot110u^2+286\cdot100u^3)-bz+550z^2-1500z^3.
\]
Use $h_*(u)/u=0$ after symbolic cancellation and $vh_*(v)=0$. If $u=0$, these imply $v=0$, excluded by a further rescaling with endpoint 9 since $\beta_9/(Xb_{11})$ is a unit. Otherwise the basis tests give $v=0,u=7$ or
\[
 (v-11)(v^3+8v^2+2v+6)=0,\quad u=-9v^3+2v^2-3v+1.
\]
All unresolved labels are now integral on dividing by $X$ since the cubic term would dominate at any intermediate valuation. Their reduced choices are roots of $zh_*$. In `high9` none is 2. But in 10, after the two exact equalities at 10, the term linear in $X$ of $7(1-Z_{10})^2+12(Z_{13}-Z_{10})^2$ requires 2 for slot 13. Similarly the first tuple in 3 requires 2 for 17. The second requires $15+3\overline{Z_{12}/X}-\overline{Z_{15}/X}=0$, leaving only $u=v=11$ with labels $8,1$.

For 3 put $Q=q/X^2$. Through degree two in $X$, $A(z)/b_{11}$ is
$-bX^2z+550Xz^2-150(10+X)z^3+5z^4$
since $b_{12}=O(q)$. The equation at $10+X$ gives a unique nonzero residue for $Q$. For the conjugate pairs solve for the simple roots through this order. In $\mathcal E/q$ add the linear part on these lifted roots to $q$ times the reduced quadratic. The result is nonzero for every possible $x_{14}$.

In the remaining case $\bar Q=14$, $h_*$ has simple roots $11,8,1$. Thus $y_7=y_8,y_{17}=q$. In `innerlast` the three ratios at $7,12,15$ divided by $X$ are $11+11X,8,1+4X$ through degree one. Degree two in $\mathcal E/q$ forces $x_{14}=10$, hence $y_{14}=y_{10}$. In `last3` use these three inner unknowns and $Q$, evaluating (5) at the three inner roots divided in the equations by $X^3$, and at $10+X$ divided by $X^2$. The reduced series have these factors by (1) and the above cancellations. Multiples of 19 are negligible even after division since $v(19)=16v(X)$. The Jacobian is invertible and the solve through degree three gives coefficient 5 at $X^5$ in (3), impossible.

## 9. The last three sets at 17

Use the numbering of §8. For small exact patterns use the following auxiliary test. Represent the centroid and the other distinct nonzero witnesses by $X_0,\ldots,X_n$ respectively. Construct $g$ by (1) without setting $c=1$. Successively evaluate and divide as in Check 13 at these $n+1$ variables. The homogeneous remainders must all vanish. In every use below `projective.py` or its four-variable version `proj4.py` verifies the division identities and a finite quotient dimension $13\cdot12\cdots(13-n)$ over $\mathbb F_{1009}$ (with dummy variable set to zero). Thus the only geometric zero is the origin, since a nonzero homogeneous solution gives a line. A characteristic-zero solution scaled to have minimum valuation zero at 1009 would contradict this.

At 17 write $E=f(1)/17$ and $\delta_i=y_i-1$ at unit witnesses. Use (4) as before. To lift with $d=t$ eliminate the top term exactly by using
\[
 A(z)-z^{10} A(1)U(qz)/U(q)
\]
with $A$ defined as in (5) ending at index 16 and $p=17$. Here $U$ is from §2. In the cases below the ratio through first order is $1+3q(1-z)$ and, with the alternating top coefficients, it equals $(1-qz)^3/(1-q)^3$ modulo 17.

### Indices 2 and 12

**Check 23.** Both contain 17 and 18. At index 12, `u12` eliminates eight rows with $r=7$ as in Check 17. At index 2, `verify2` finds 24, 7 and 2 rows with $r=7,8,9$ respectively besides the common exceptional row below. For 9 pivot 8 is excluded as in §2. With $u=x_8$ factor $uH(u)$ where $h=4(156u-78)-180uz+3z^2$. For 7 and 8 use Check 17's polynomials. Split over finite fields, checking degree ten, nonzero constant and multiplicities. Apply the lowest-form search with weights 2 and $17-r$ to near-zero labels and displacements, respectively. Exclude zeros at 10 and 16. Merge only simple labels. A pure linear displacement form with $\bar b'\ne0$ requires cancellation for some sign choice.

Below weight $17-r$, nine calls need corrections after the leading test. In `lift2` assign all remaining near-zero slots. For the only double label encountered, 1, assign each such witness to the pivot or to the divided equation. Solve by the Jacobian rule with displacements set to zero. A nonzero coefficient of $E$ occurs through degree four, strictly before valuation $1/2$ in every call, so the omitted displacements cannot affect it.

At weight $17-r$ six calls remain, all with $r=7$.

* For $I=\{7,13,14,15,16\}$ the remaining condition is $11x_8^2+4x_8^5+7\overline{\delta_7/q^5}=0$ with $q=y_{10}$. The last ratio has square $-2/40$ by Check 17. No zero or tenth root works for $x_8$.
* For $I=\{7,11,12,14,15,16\}$ the sole nonzero near-zero witness is $y_{10}$ and the form $5\delta_{12}+12\delta_7$ forces equality by the sign rule.
* For $I$ equal to $\{7,10,11,12,14,15,16\}$, $\{7,8,10,14,16\}$, $\{7,8,9,10,12,14,16\}$ or $\{7,8,9,10,11,12,14,16\}$ all near-zero witnesses are zero.

For the latter five calls distribute $I\setminus J$ among at most two roots other than the centroid (the cluster has total multiplicity three). The projective test in `all2` excludes every pattern, including when $\bar b'=0$.

### The common row $I=\{12,13,14,16\}$

Here $\bar b'=6$, $r=12$, $t=1/5$. The displacements are at 16 alone for index 12, and at 12,13,16 for index 2. Put $\delta_i=0$ at centroid slots. Equation (1) gives $b_{16}=1-\delta_{16}^4$. By the consecutive conditions at 12 through 14, $b_{12},b_{13}$ have no terms linear in displacements. In particular $b_{13}/b_{12}$ reduces to 12. The formulas for $E$ in Check 11 hold through the cubic after the respective mergers, since slot 7 starts in degree five. The constant divided by 17 reduces to 12. The only displacement term through degree two modulo 17 is $5\delta_{13}^2$ and even over the integers the displacement linear coefficients vanish. Write $C=12$ or $12-30$ respectively for the resulting constant at valuation one.

When $d>t$, slot 15 cannot be outer by the linear form. For $d<1$ we have $x_{11}=x_{15}$. If $d<1/2$ and this is a simple root of $P$, merge exactly. The quadratic then gives $x_{10}=x_{11}$, forcing $y_{10}=y_{15}$, impossible at 5. Thus we need only $D=0$ or $P'(x_{11})=0$.

**Check 24.** In `exceptional.pivot17` the inner homogeneous tests are empty for endpoints 8 and 9. At 10 they require pivot 7 and $(1,0,0)$. At endpoint 12 impose $a_j=0$ for later pivots 8,9 as justified in §2. The two required alternatives above are impossible for pivots 8,9,11. For pivot 10 they give $x_{11}=-3,0$ respectively. Then $a_{10}=90x_{11}-45\ne0$, so the endpoint 10 inner test applies. Its polynomial is $5(z^3-1)$, hence $y_8=y_9=0$ and every nonzero smaller root has the same valuation as $y_7$ with relative residue a cube root of unity. This follows by dominance of the constant below that size and of the cubic above it until scale $q$.

Put $s=y_7/q$. Substituting (1) at 7 in the root equation gives, after division by $17y_7^3q^2 b_{12}$, terms
\[
 c_{10}\beta_{10}/b_{12}+c_{11}s\beta_{11}/b_{12}+c_{12}s^2+o(s^2),
\quad c_i=(\tbinom{20}i-\tbinom{13}{i-7}\tbinom{20}7)/17 .
\]
Here $c_{10},c_{11},c_{12}$ are $272,152,188$ modulo 289. For $x_{11}=0$ the coefficient on $s^2$ from the last two terms reduces to $1+9\overline{Z_{11}/s}$, nonzero at zero and the cube roots. Thus $v(s)=1/2$. As $d=t$, both linear witnesses are negligible at $2d$, contradicting the quadratic at 10. For $x_{11}=-3$ we have $v(s)=1$, and $H$ is simple at $-3$ and 1. Thus $d\ge1/2$.

For pivot 7 use the actual partitions of Check 20 through slot 11. `exceptional.classify` adds each of the two required conditions separately to the successive-division ideal. For each partition the finite quotient dimension equals the sum after separately imposing the disjoint tuples below, including the quadratic orbit by its defining equations. These quotient maps together are surjective by comaximality, so this accounts for every point. Listed are $(x_8,x_9,x_{10},x_{11})$.
\[
\begin{array}{c|l}
D\ne0 &(-8,-8,-8,-8),(1,0,1,1)\\
D=0 &(1,1,5,5),(1,-2,-2,-2),(-6,0,-6,0),(-6,-6,1,1),\\
 &(-2,-2,6,6),(-7,-2,-2,-2),(u,2u,2u,u),\quad u^2+4u-2=0 .
\end{array}
\]
Here $H(0)\ne0$. Repetition at $x_{11}$ occurs only in the first row and the two tuples starting with equal negative entries in the second row. It is double in each.

Suppose $d<1$ with such repetition. We need two actual roots there since $y_{10}\ne y_{15}$. For each partition including 15, form successive divided equations for the distinct nonzero roots, using $D_*=-q^5U(0)/(17 b_{12})$ as an unknown. Through order $q$ use (4) with additional scaled coefficient $12q$ at 13 propagated by (1), and top term $-D_*z^{10}(1-3qz)$. In `ee17` the Jacobian in the nonpivot ratios and $D_*$ is invertible. If $D=0$ the correction of $D_*$ is nonzero, so $5d-1=d$, giving $d=1/4$.

When 11 and 15 differ their first corrections differ, contradicting the linear term of $E$ at order $2d$ since its quadratic vanishes at the residues. Otherwise $y_{10}-y_{11}=O(q^2)$. If $x_9\ne x_{11}$ the cubic now contradicts $3d<1$. The remaining tuple is all $-8$, with $d=1/5$. The first corrections at 10 and 11 differ. After merging 11 and 15, the cubic and its first derivatives vanish on the diagonal and the quartic vanishes there by collection. Thus the quadratic alone contributes at $4d$, impossible.

**Check 25.** It remains to handle $D=0,d\ge1/2$. In the divided equations for the distinct nonzero low witnesses (through 11), use $q$ as an unknown and omit the top, of valuation $5d-1>d$. For pivot 10 use the evaluations at $1,Z_{11}$, since slot 7 affects them only at valuation at least three. As in Check 12 compute columns in the ratios by integer differences of step 17, the column at $q$ by propagating $12q$ at index 13, and the residual at the lifted constants divided by 17. For the quadratic orbit work modulo $u^2+4u-2$. The two columns and residual for pivot 10 are $(15,16),(8,3),(16,3)$.

In `depth17,q30,quad17,safeguards` the matrix is invertible except at $(-6,0,-6,0)$. Hence $d\ge1$, and the first correction determines $R=\overline{q/17}$. The test
\[
 C+6R(x_{11}-x_{15})=0,\qquad x_{15}H(x_{15})=0
\]
leaves only the following entries.

|index|pivot|tuple or $x_{11}$|$R$|$x_{15}$|
|---|---|---|---|---|
|12|7|$(1,-2,-2,-2)$|12|1|
|12|10|$-3$|12|0|
|2|7|$(-7,-2,-2,-2)$|4|10|
|2|10|$-3$|12|1|

The last contradicts simplicity at 1 and $y_{10}\ne y_{15}$. In the first the exact pattern in order $7,8,9,10,11,15,16$ is $(1,1,2,2,2,1,3)$, where numbers name distinct nonzero roots. Use the projective test.

For the singular tuple $(-6,0,-6,0)$ put $V=Z_8=Z_{10}$ by simplicity, with 9 and 11 exactly zero. Evaluate at $1,V$. The ratio column $(12,14)$ and residual $(4,7)$ are independent, while the $q$ column is dependent on the ratio column. Thus $d\ge1$ is impossible. Now $y_{15}=0$ by the linear form and $H(0)\ne0$. For index 12 use the projective test at $(1,2,0,2,0,0,3)$ with zeros literal.

For index 2 the first equation gives $V=-6+6q+O(17)$, since $2d\ge1$. In `ex2` retain also $14q^2$ at slot 14 in the normalized recursion. Indeed $b_{14}/b_{12}$ reduces to 14 and $b_{13}/b_{12}=12+O(17)$ as the unit displacements have no linear effect and $y_{15}=0$. At $V=-6+6q$ the quadratic vector is $(13,2)$. Thus modulo terms of valuation greater than one,
\[
 (12,14)(V+6-6q)+17(4,7)+q^2(13,2)=0 .
\]
This forces $\overline{q^2/17}=9$, contradicting $E/17$ since $12-30-36\cdot9\ne0$ modulo 17.

Consider now the third row of the table. The low ratios and $q/17$ differ from the displayed residues by $O(17)$ by the same invertible solve, since $b_{13}/b_{12}=12+O(17)$ and omitted errors are $O(17^2)$. This estimate also holds at 15. Indeed 10 as a residue is exactly double in $H$, with one root already given by slot 8. Use equality or division by that known root. Put $e=\delta_{13}$. We have
\[
 e^2/17=-6-5e+O(17).
\]
To see this, expand $(f(1+e)-f(1))/e$. The terms of degrees zero and one have coefficients $17(6+O(17)),17(5+O(17))$ by (1) and the absence of linear displacement effects. For higher terms the reduction is $(1+e)^{17}e^2$ by the exact alternating top block modulo 17. The pure displacement cubic of $E$ is $10\delta_{12}^3+4\delta_{12}e^2$ modulo 17, and mixed quadratics are zero modulo 17 (`ex2`). Thus after the constant cancellation in $E/17$, the coefficient of $e$ reduces to $-25-6\cdot14\sigma$ with $\sigma=\overline{\delta_{12}/e}=\pm1$. Neither vanishes.

Finally in row two write $q=17r$, $Z_{11}=v$, $Z_7=17u$, $Z_{15}=17w$. The earlier inner calculation gives $\bar u=6$ and $w=0$ or $\bar w^3=6^3$. The first solve gives $v=-3+5\cdot17$ modulo $17^2$. In `lower17` use (1) with $b_{16}=1-36\cdot17^2$ through valuation two. The two scaled equations at $1,v$ determine $r=182$ modulo $17^2$, $v=4417$ modulo $17^3$. To verify, try the two next digits in the prime field, testing residuals modulo $17^3$. The invertible matrix gives uniqueness and this accuracy for $q,v$ even in ramified extensions. One can divide by $b_{12}$ here, so changes to slot 15 of order $17^2$ affect these equations only with the extra factor $q$. The precision of $b_{16}$ suffices for the same reason. In $E$ through valuation two the coefficient of $w$ in units of $17^2$ is nonzero. Substitution forces $\bar w=10$, impossible.

### Index 13

Here $J=\{12,13,15,16,17\}$. Since $15\in J$, the centroid reduces to zero at 5, so $y_{10}\ne c$. At 17,
\[
 \bar f=x^{17}\bar N_{17},\qquad
 N_{17}(x)=(x-c)((x-c)^2-3(y_{18}-c)^2)
\]
by (1). If $c$ were small, existence of a unit root would force $y_{18}$ a unit, which cannot annihilate this reduction. Put $c=1$ and use $E=(f(1)-N_{17}(1))/17$ to keep the coefficients integral.

**Check 26.** Suppose $y_{18}$ is small. Unit labels are $1,1\pm\sqrt3$, all simple. In `j13top` enumerate the six labels at $7,8,9,10,11,14$ from these and zero, forbidding 1 at 10. The reduction of $E$ leaves 18 assignments. In every case $b_7$ is a unit and at most one of the six labels is zero. Each unit label $a$ lifts to $a+(1-a)y_{18}$ modulo 17 since $N_{17}(y)=O(17)$ at unit roots. Substitute this in the linear form of $E$ in $y_{18}$ and the possible other small witness. The coefficients are nonzero and if two, their tenth powers differ. All nonzero small roots would have valuation $1/10$ with relative labels tenth roots of unity. Thus all small witnesses are zero, and the projective test excludes all 18 patterns.

Otherwise $y_{18}=1+e$ with $v(e)>0$, $e\ne0$. Subtract $f(1)$ from $f(1+e)$ and divide by $e$. This gives $-2(1+e)^{17}e^2+O(17)=0$, so $v(e)\ge1/2$. The same divided equation at any other unit root gives $v(\delta_i)\ge1/2$. Since $b_{18}=1-e^2$, $b_{17}=-1+3e^2$, the indicator test and all terms of $E$ below valuation one use the same alternating top coefficients as before. In `verify13` the four rows are
\[
 \{7,9,12,13,14,15,16\},\quad
 \{7,8,9,10,11,12,13,15,16\},\quad
 \{10,12,13,15,16\},\quad
 \{11,12,13,15,16\}.
\]
In the first the linear small part $3y_{11}+12y_8$ forces both zero by tenth powers and the quadratic $11y_{10}^2$ is impossible. In the second the linear term $12y_{14}$ forces zero, so distribute 7 through 11 among the at most two noncentroid unit roots, one of which is $y_{18}$. The projective test excludes all assignments.

**Check 27.** For $r=10,11$ impose $a_9=0$ for pivot 9 by Check 24. At 10 only pivot 7 is possible. At both endpoints $P'(x_{r-1})$ cannot vanish at later pivots. The homogeneous tests give only pivot 7 with $(x_8,x_9)=(0,0)$ at 10 or $(x_8,x_9,x_{10})=(1,1,0)$ at 11. The latter has $H(0)=5$, impossible at 10.

At $r=10$ the linear part is $9y_9+3y_{11}+5y_{14}+2\delta_{10}$. If $d=t$, adjoining $P(x_{11})=P((-9x_9-3x_{11})/5)=0$ forces $x_{11}=x_9$, and $P'(x_9)\ne0$. Merge the three small slots. Successive forms through degree three are $15(y_8-y_9)^2$ and, after merging, $11y_9^3+y_7y_9^2-y_7^2y_9+6y_7^3$. Here $3t<1/2$. The low ideal with these mergers and cubic forces $x_9=1$. All five small witnesses coincide.

For $d>t$, $H=5(z^3-1)$ so $y_8=y_9=0$. Neither 11 nor 14 can be outer, by the linear form and $(-5/3)^7\ne1$. In the scaled equation at 1 the index 10 term has valuation one by $c_{10}$ of Check 24, and all remaining low terms have valuation at least $2d$ as $b_{11}=O(q)$. The top has valuation $7d-1$. Hence $d\le1/2$. Here $\bar b'=0$ and in fact $v(\delta_{10})>1/2$. Indeed the equation at $e$ above improves to $e^2=o(17)$ because its error divided by 17 reduces to the indicator derivative $\bar b'$. Apply the same comparison at every other displacement. Thus $3x_{11}+5x_{14}=0$, forcing both witnesses zero by the cube-root test. In both $r=10$ cases distribute slots 10 and 18 between one or two noncentroid unit witnesses. The four resulting patterns fail the projective test.

At $r=11$ the displacement at 11 first occurs cubically because $N_{12}(1)=N_{13}(1)=0$. Thus through degree five in $q$ for $E$ we may use just the small witnesses. The linear part is $2(y_{14}-y_{10})$. If $P'(x_{10})\ne0$ successive mergers force equality by the forms
\[
 7(y_9-y_{10})^2,\quad 4(y_8-y_{10})^3,\quad
 8y_{10}^4+2y_7y_{10}^3+14y_7^2y_{10}^2+2y_7^3y_{10}+8y_7^4 .
\]
For the quartic, a later pivot is impossible since $y_7/q$ would reduce to zero and the other low labels to 1. At pivot 7 the low ideal with $x_8=x_9=x_{10}$ and this quartic forces $x_{10}=1$. The fifth coefficient is then 16, impossible.

With $P'(x_{10})=0$ the reductions in `verify13.low` give
$(x_8,x_9,x_{10})=(6,6,0),(12,1,12),(9,4,9)$.
In the first, zero is simple in $H$, so $y_{14}=0$ since $y_{10}\ne0$ and equality would contradict the quadratic. The residue 6 is simple. In the other two $x_{10}$ is double in $H$. Again the quadratic requires distinct roots for 10 and 14, so 8 equals one of them.

In `dd13` take the scaled equations at $8,9,10$, the divided difference at 10 and 14 (or $Z_{14}=0$ in the first case), the indicated equality at 8 and $E/q$. For the first two tuples the Jacobian in $Z_8,Z_9,Z_{10},Z_{14}$ has rank four and the first corrections are inconsistent. In the last tuple put $X=Z_{10}-9$. In `ram13` set 8 to either specified root and solve the equation at 9, the one at 10 and the divided difference for $Z_9,Z_{14},q$. Use the normalized low recursion with $5q$ at index 12 and the first-order top ratio of §9, sufficient modulo $O(q^2)$. The derivative is invertible. The first-order solve gives $q=O(X^2)+O(17)$, hence $v(X)\le t/2$. Through degree two the result is $q=11X^2$ or $10X^2$ according as 8 equals 10 or 14. Thus $v(X)=t/2$. The residual in $E/q$ through degree two is computed as
\[
 2(Z_{14}-Z_{10})+7q(Z_9-Z_{10})^2
\]
since $Z_{14}-Z_{10}=O(X^2)$. The respective quadratic coefficients are 16 and 5. This excludes the last tuple, completing the proof.
