# Certifying all good characteristics at once

> **Errata (fix round 4, 2026-12-13).** A dated working note by Codex, kept as written, except that its links to a
> local `lit/` folder (not archived) now point to the arXiv versions read (fix round 5): `lit/math_0605090.txt` is Graf von Bothmer et al., arXiv:math/0605090v2 (25 June 2007),
> §2; `lit/clo2012.txt` is Castryck, Laterveer and Ounaies, arXiv:1208.5404v1 (27 August 2012), §§4-5 and Table 2;
> `lit/2402.18717.txt` is Ghosh, arXiv:2402.18717v4 (19 October 2026), where the Chebyshev inequalities occur just before Proposition
> 5.18 (citing Apostol, Theorem 4.6). "The L10 table" means the table of Theorem A in the paper.

## 1. What is being classified

Write \(H_k f=[u^k]f(x+u)\). Use these Hasse derivatives in every characteristic. In characteristic zero \(k!H_k f=f^{(k)}\). Call a prime bad for \(n\) if over its algebraic closure there is a monic degree-\(n\) polynomial with at least two distinct roots which meets every \(H_k f,\ 1\le k<n\), at a root.

The main result here is a **divisibility classification**. It gives the whole bad set without having to factor large integers. For \(n=8\) take the positive hexadecimal integers in the last column of [the table](degree8.out). Let \(B_8\) be their product. Then

* \(p\) is bad for 8 **if and only if** \(p\mid B_8\).
* For **every prime \(p\nmid B_8\)** and every \(a\ge1\), the complex Casas–Alvero conjecture holds in degree \(8p^a\).

Thus the test for a given \(p\) uses only ordinary integer remainders. Neither the definition of the table nor its use requires an oracle for existence of polynomial solutions. A bad prime in this result is **no conclusion** about the complex degree \(8p^a\). In particular no necessity for the characteristic-zero assertion is claimed.

The transfer and the use of assignments of witnesses are old. See [Graf von Bothmer et al.](https://arxiv.org/abs/math/0605090v2) §2 and [Castryck, Laterveer and Ounaïes](https://arxiv.org/abs/1208.5404v1) (CLO) §§4–5. CLO §5.8 gives the first good prime 419 not dividing 8 and describes obtaining an exhaustive list for 8 as out of reach. My contribution relative to these sources is the computed classifier, including the certificates for primes of arbitrary size. I use a small homogeneous determinant with its extraneous factors removed, instead of recovering primes from many affine ideal-membership certificates. This is a use of classical resultant methods, with a proof of the particular determinant formula below. I make no priority claim outside the supplied material.

## 2. Small cases and the mechanism

In degree 3 translate a double root to zero and write \(x^2(x-u)\). The witness for \(H_2\) is either 0, forcing \(u=0\), or \(u\), giving \(2u=0\). The only bad prime is 2.

In degree 4 write \(f=x^2(x^2+A x+B)\). For a single marked nonzero witness \(u\), the three possibilities for the witnesses of orders 2 and 3 are
\((u,0),(0,u),(u,u)\). The condition \(f(u)=0\) gives \(B=-u^2-Au\). Substituting \(A=0,-4u,-4u\), respectively, in the equation of order 2 gives \(5u^2,3u^2,-3u^2\). With two different nonzero witnesses \(u,v\) in order, \(A=-u-v,\ B=uv\). The last equation is \(3v-u=0\) and the other is \(3u^2-2uv=0\), giving \(21v^2=0\). Thus the absolute factors are \(5,3,3,21\). This suggested computing **one integer per partition**, retaining their prime supports exactly and testing the product by remainders.

### The square systems

For \(3\le n\le8\), translate a shared root with \(H_1\) to zero. A root where \(H_1=0\) has multiplicity at least two, also in positive characteristic. Assign the other orders \(2,\ldots,n-1\) a word \(w\) of length \(n-2\) with entries in \(\{0,\ldots,t\}\), first appearances of positive letters in ascending order, every positive letter used. Put \(X_0=0\). A polynomial with distinct marked nonzero witnesses has the form
\[
 x^2\prod_{i=1}^t(x-X_i)
 \left(x^l+h_1x^{l-1}+\cdots+h_l\right),\qquad l=n-2-t.
\]
The all-zero word forces every intermediate coefficient to vanish by evaluation at zero. Discard it.

Let \(f_j=[x^{n-j}]f\), \(f_0=1\). At offset \(i=n-k\) the required equation is
\[
 E_i=\sum_{j=0}^i {n-j\choose k} f_j X_{w_k}^{\,i-j}=0 .
\]
Here \(w_k\) means the letter at order \(k\). In succession for \(1\le i\le l\), \(h_i\) occurs with coefficient 1 and no later \(h_j\) occurs. Solve by negating the value with \(h_i=0\). This preserves homogeneity with \(\deg h_i=i\). There remain \(t\) forms of degrees \(l+1,\ldots,n-2\) in \(t\) variables. When \(l=0,\ n\ge4\), the first form is \(n X_{w_{n-1}}-\sum X_i\). Eliminate a variable **different** from the last letter, with coefficient \(-1\). Thus there are at most five variables in degree 8. All these operations work over every field.

For each system a non-origin solution gives an actual nontrivial polynomial. At least one surviving variable is nonzero, zero is a root, and every marked coordinate is still a root by the product formula. **No inequations are needed.** Equal coordinates give multiple factors and cause no false positives. Conversely every counterexample is represented using its actual distinct witnesses. Thus it suffices to test whether any square system has a projective zero.

The same table gives a refinement. To test for a bad example with some root of multiplicity at least \(m\ge2\), restrict to words with zero at orders \(2,\ldots,m-1\). Necessity follows by translating that root and using it as witness. Sufficiency follows since \(H_kf(0)=[x^k]f\). This will also bound characteristic-zero multiplicities.

## 3. Why the determinant gives the exact prime support

Here are the details of the certificate algorithm. All vector spaces of forms have their ordinary monomial bases. For one variable just take the absolute coefficient. For \(t\ge2\) write \(F_1,\ldots,F_t\) for the forms after the eliminations, now using \(t\) for the number of remaining variables, and \(d_i\) for their degrees. Let
\[
 S_h=\{ \text{forms of degree }h\},\qquad
 s=\sum_i(d_i-1),\quad a=\lfloor s/2\rfloor,\quad b=s-a.
\]
Negative subscripts mean zero spaces. For \(h=a,b\) use the two maps
\[
 \bigoplus_{i<j} S_{h-d_i-d_j}\xrightarrow{K_h}
 \bigoplus_i S_{h-d_i}\xrightarrow{A_h} S_h .
\]
The second multiplies by the \(F_i\) and sums. The first sends \(g\) in slot \(ij\) to \(g F_j\) in slot \(i\) and \(-g F_i\) in slot \(j\). In particular \(A_h K_h=0\). Let \(k_h\) be the number of columns of \(K_h\), \(r_h\) the number of columns of \(A_h\) minus \(k_h\). Select \(k_h\) rows of \(K_h\) giving nonzero determinant \(\Delta_h\), using 1 for the empty determinant. Delete those columns of \(A_h\), leaving \(A'_h\). The code selects independent rows by binary elimination and checks oddness of the integer determinant. This is only a choice of minor, **not** a restriction to odd characteristics.

Use a second variable tuple \(Y\). Let \(D_{ij}\) be the difference in \(F_i\) between replacing the first \(j-1\) variables by the \(Y\)'s and replacing the first \(j\), divided by \(X_j-Y_j\), in that order. This is polynomial by the difference of powers formula. Let \(B\) be the coefficient matrix of the part of \(\det D\) of bidegree \((a,b)\), rows indexed by \(X\)-monomials, columns by \(Y\)-monomials. The integer used is
\[
 R=\left|\frac{\det\begin{pmatrix} B&A'_a\\(A'_b)^T&0\end{pmatrix}}
 {\Delta_a\Delta_b}\right| . \tag{1}
\]
In particular testing the numerator alone would give no reliable classification at primes dividing either denominator.

### Proof of (1)

Temporarily treat all coefficients of all forms as independent indeterminates. Use the standard homogeneous resultant theorem in its usual integral normalization. For \(t\) forms of positive degrees \(d_i\) in \(t\) variables the universal resultant is a primitive integer polynomial, irreducible over \(\mathbb Q\), of degree \(\prod_{j\ne i}d_j\) in slot \(i\), equal up to sign to 1 on \(X_i^{d_i}\), and after specialization to any field it vanishes precisely for a common projective zero over the algebraic closure. These are the classical defining properties of the multivariate resultant. The determinant representation is proved here, not assumed from a computation.

1. **Dimensions and degrees.** In the cases at hand \(h\) is below the sum of the three smallest degrees whenever \(t\ge3\). For monomial forms \(X_i^{d_i}\), each monomial of degree \(h\) is divisible by at most two of them. Each double representation gives exactly one column of \(K_h\), a difference of basis vectors. Thus \(K_h\) has full column rank and \(A_h\) has rank \(r_h\) there and generically. Write \(H=\dim S_a-r_a=\dim S_b-r_b\). The equality follows on monomials by complementing exponents inside \((d_i-1)_i\). This proves squareness. A nonzero determinant term has \(H\) entries from \(B\) of coefficient degree \(t\) and \(r_a+r_b\) ordinary linear entries. After division the degree is \(tH+r_a+r_b-k_a-k_b\). For transparency the following are all lists needed for the main case \(n=8\).
   
   |degrees|\(a,b\)|\(k_a,k_b\)|\(r_a,r_b\)|\(H\)|degree after division|
   |---|---|---|---|---|---|
   |5,6|4,5|0,0|0,1|5|11|
   |4,5,6|6,6|0,0|10,10|18|74|
   |3,4,5,6|7,7|1,1|68,68|52|342|
   |2,3,4,5,6|7,8|22,62|229,394|101|1044|
   
   In each case this is \(\sum_i\prod_{j\ne i}d_j\). The smaller controls use the same dimension calculation, reproduced in the audit.

2. **Cancellation as a polynomial.** Over the rational function field, the retained coordinate vectors form a basis modulo \(\operatorname{im}K_h\). Appending them to the columns of \(K_h\) gives determinant \(\pm\Delta_h\) by expansion. Thus changing the chosen rows changes the numerator by the ratio of new to old minors up to sign, by change of basis on the two borders. The quotient is independent up to sign.
   
   There is no common irreducible divisor of all full column minors of either \(K_h\) over \(\mathbb Q\). For \(k_h=0\) this is immediate. Otherwise the degree list starts with \(u,u+1,\ldots\), with \(u\ge2\), and \(h\le8\). A relation among the columns can be inspected at the largest slot \(j\) still used. Its equation involves only \(F_i\) with \(i<j,\ d_i\le h-d_j\). There are at most two such \(i\) (for the longest list \(2,3,4,5,6\), at slot 4 of degree 5 only degrees 2 and 3 fit, and at slot 3 only two earlier slots exist). A single term cannot cancel. Two terms cannot cancel if \(F_1,F_2\) are coprime, since \(h-d_j<d_1+d_2\). So full rank holds wherever the first forms are nonzero and coprime. Here \(t\ge3\). To see directly that loss of coprimality is not a divisor, restrict the two forms to the coordinate planes on variables \(1,2\) and \(1,3\). A common homogeneous factor forces both binary resultants to vanish, even if a restriction is zero. Those resultants are relatively prime, since each is irreducible in its own independent coefficients and depends on coefficients absent from the other. Zero forms also cause no divisorial exception. This proves the assertion. By choosing the two minors independently to avoid each proposed denominator factor, the quotient before absolute values is a polynomial over \(\mathbb Q\).

3. **Vanishing.** At a projective zero \(z\), all numerators vanish. If the retained columns on either border are dependent the assertion is immediate. Otherwise one can argue first on the open set of the resultant hypersurface where the selected minors are nonzero. Such an open set is dense since their individual degrees are less than the resultant degree. On it the selected columns span the images of the full \(A_h\). In the quotient by the \(F_i(Y)\), the identity
   \[
   D(z,Y)(z-Y)=F(z)-F(Y)
   \]
   and the adjugate imply \((z_j-Y_j)\det D(z,Y)=0\) for every \(j\). For \(z_j\ne0\), multiplication by \(z_j-Y_j\) is injective in this graded quotient, by taking the lowest nonzero homogeneous component. Hence the degree-\(b\) part of \(\det D(z,Y)\) is in the ideal. In matrix language evaluation at \(z\) annihilates \(A'_a\), and its product with \(B\) is a row in the row span of \((A'_b)^T\). Subtracting the corresponding bottom rows gives a nonzero left kernel vector. Therefore the polynomial quotient vanishes on the resultant hypersurface by density.

4. **Constant.** Irreducibility and the degree equality now give a constant multiple of the universal resultant. At \(F_i=X_i^{d_i}\) choose one omitted column per double representation. Both minors are units. The retained columns give the divisible monomials once each. The remaining block pairs the other monomials with their complements with coefficient 1 by the product of the univariate difference quotients. Its determinant is a sign. The constant is thus \(\pm1\). This proves the universal integer identity, so exact division after specializing to integers works even for testing a prime that divides a selected minor.

## 4. Transfer and multiplicity

Here is the version of the transfer needed for both results. Suppose \(d=nQ,\ Q=p^a\), and a complex counterexample has a root of multiplicity \(M\). Work with algebraic numbers by encoding a factorization into linear factors, all witness choices and all distinctions of roots (invert each required difference) by polynomial equations over \(\mathbb Q\), then applying the weak Nullstellensatz. Translate the marked root to zero. Extend the \(p\)-adic valuation and divide all roots by a nonzero one of least valuation, restoring monicity. The new roots are integral and 0 and 1 both occur. Write
\[
 f=\sum_{i=0}^d {d\choose i} b_i x^i,\quad b_d=1,\quad
 b_k=-\sum_{i>k}{d-k\choose i-k} b_i y_k^{i-k}
\]
at the chosen witnesses. This follows by dividing \(H_k f(y_k)=0\) by \({d\choose k}\) **in characteristic zero**. Thus all \(b_i\) are integral by descent and \(b_0=0\). Since \((1+X)^d=(1+X^Q)^n\bmod p\), reduction gives \(\bar f=U(x^Q)\) where \(U\) is monic of degree \(n\), with roots 0 and 1. Comparing coefficients of \(u^{iQ}\) in \(\bar f(x+u)=U(x^Q+u^Q)\) shows that \(U\) meets all its proper positive Hasse derivatives. The zero root has multiplicity at least \(\lceil M/Q\rceil\) in \(U\). This proves the family assertion and the refinement. In particular if \(p\) misses the product for words with the first \(m-2\) letters zero, \(M\le(m-1)Q\). The unit factor case \(n=1\) is impossible from the two roots. The case \(n=2\) is impossible from the double root condition.

## 5. A quantitative family with unbounded cofactors

Here is a separate bound which needs no determinant evaluations. It uses the same transfer but a different square matrix. Let \(n=\ell^b\) be a prime power, \(2\le m<n,\ s=n-m\), and set
\[
L(n,s)=2^s\frac{n!}{(n-s)!},\qquad
 D(s)={s^2+s\choose s-1}.
\]
There is an explicitly specified positive integer \(J(n,m)\le L(n,s)^{D(s)}\), prime to \(\ell\), such that in degree \(np^a\) every nontrivial complex example satisfies
\[
                  M\le(m-1)p^a\qquad(p\nmid J(n,m)).
\]
Consequently **at most \(D(s)\log_2 L(n,s)\) primes** can fail this sufficient test, uniformly in \(a\). The bound is on their number, not just on the logarithm of the largest bad prime.

To construct the integer, in degree \(n\) translate a root of multiplicity at least \(m\) to zero. Use \(s\) separate variables \(Y_i\), the marks for orders \(n-i,\ i=1,\ldots,s\). In the polynomial ring over the integers put
\[
 A_0=1,\qquad A_i=-\sum_{j<i}{n-j\choose i-j}A_j Y_i^{i-j},\qquad
 G(X)=\sum_{j=0}^s A_j X^{s-j}.
\]
These are exactly the coefficients of the only possible \(x^m G(x)\), by the Hasse equations. The marks must satisfy \(P_i=Y_iG(Y_i)=0\), of degree \(s+1\). Conversely this suffices, and a nontrivial polynomial requires some nonzero mark. Every \(A_i,\ i>0\), vanishes modulo \(\ell\) by induction since \(\ell\mid{n\choose i}\). Thus \(P_i\equiv Y_i^{s+1}\pmod\ell\).

Use the monomials \(U\) of degree \(s^2+1\) in these \(s\) variables as both row and column indices. In row \(U\) use the coefficient vector of \((U/Y_i^{s+1})P_i\) for the **first** \(i\) at which \(Y_i^{s+1}\mid U\). Such \(i\) exists by the degree. The matrix reduces to the identity modulo \(\ell\). Its absolute determinant is \(J(n,m)\). A non-origin solution makes the vector of the values of all the monomials a nonzero kernel vector. For the height bound expand the recursion all the way to \(A_0\). For \(i>0\) a chain of positive steps \(e_1+\cdots+e_k=i\) contributes one monomial with absolute coefficient
\[
 \prod_{j=1}^k {n-e_1-\cdots-e_{j-1}\choose e_j}
 =\frac{n!}{(n-i)!\prod_j e_j!}\le \frac{n!}{(n-s)!}.
\]
There are \(2^{i-1}\) chains by choosing the intermediate breakpoints. Including the initial coefficient, this gives at most \(2^s\) contributions to each row. Hadamard's inequality gives the claim since the Euclidean norm of each row is bounded by its sum of absolute values. Apply §4.

Two specializations illustrate the tradeoff.

* With \(m=2\) this proves nonexistence (every example needs a double root). This gives an explicit uniform sufficient condition, though the qualitative statement with finitely many exceptions was known.
* Let \(n\ge16\), \(m=\lfloor n/2\rfloor+1\), and **\(p>L(n,n-m)^{D(n-m)}\)**. Then \(M\le d/2\) in degree \(d=np^a\). Here \(P=p^a\) is the largest prime power and \(d-2P>d/2\). Even the L10 table gives at most \(3P\) of gap at \(p\), and at most \(6n\) at \(\ell\), since \(p>n+1\). The new statement is stronger as a numerical bound. The displayed range is very large. The following counting version works with much smaller primes.

For \(n\ge16\) as above and \(s=n-m\), set \(X=n^{\,2n}\). Among primes in \((n,X]\) the proportion for which the half-degree conclusion is not certified by this matrix tends to zero as \(n\) increases through prime powers. Indeed \(D(s)\le (s^2+s)^{s-1}\le n^n\) and \(\log_2 L\le s(2n+1)\). By the elementary Chebyshev bound \(\pi(X)\ge X/(6\log X)\) quoted in [Ghosh, Proposition 5.18](https://arxiv.org/abs/2402.18717v4), the resulting fraction is at most
\[
 \frac{n^n s(2n+1)}{X/(6\log X)-n}=o(1).
\]
In fact one can replace \(X\) by \(n^{(1/2+\epsilon)n}\) for any fixed \(\epsilon>0\), using \({N\choose k}\le(eN/k)^k\), which follows from the exponential series. Thus \(\log D(s)\le (n/2)\log n+O(n)\). These are sufficient estimates. No distribution of the prime factors of a random integer is assumed.

## 6. A simultaneous obstruction and the smallest degree

Here is a precise limit on an approach to A. Use every characteristic \(p\le d\), keeping **one common witness pattern**, a double root, the capacities for specialization of the marked roots with multiplicities, the normalized derivative recursion, and the following first divided tests where applicable. At \(p=d-1\) use the centroid test of the earlier rounds. At \(d=(p+1)Q,\ Q=p^a,\ a\ge1\), translate the order-\(Q\) witness to zero and put the order-\(pQ\) witness at 1. Test the first digit of \(f(1)/p\) by substituting the binary marks in the downward recursion. In this last test \(b_Q=0\), the only interior indices with binomial coefficients prime to \(p\) are \(Q,pQ\), and \(N_{pQ}(1)=0\). Thus \(f(1)-N_{pQ}(1)\), with the zero \(b_Q\) term removed, has all coefficients divisible by \(p\). This explains why the binary test is necessary even with ramification. At \(d=p+1\) the double root supplies \(b_1=0\). These are separate first-digit tests, not a demand for a simultaneous lift of the entire root factorization modulo \(p^2\).

This relaxation first fails to prove nonexistence at **12**. Below 12 each degree \(d\ge2\) is a prime power or twice one, except that 6 and 10 can also be viewed directly as twice an odd prime. The prime-power and twice-prime-power tests in §4 already eliminate all these degrees, and their characteristic-\(p\) Hasse versions follow directly too. Indeed, without normalized coefficients in characteristic \(p\), descend from the top coefficient to the constant term. In a Hasse equation at order \(k\) not divisible by \(Q\), higher terms at indices divisible by \(Q\) contribute zero since \((1+X)^{iQ}\) has only \(Q\)-spaced powers. Thus every coefficient at an index not divisible by \(Q\) vanishes. The remaining polynomial in \(x^Q\) must itself satisfy the Hasse incidences, as before.

Take the following word in increasing order \(1,\ldots,11\).
\[
                 Z,\ A,\ T,\ Z,\ T,\ C,\ D,\ E,\ B,\ F,\ T.
\]
The eight letters are distinct before reduction. Give \(Z\) multiplicity two and each other letter multiplicity one, leaving three unmarked simple roots. Thus neither the elementary counting of witnesses nor the requirement of room for three unmarked vertices forces a larger multiplicity. Consecutive letters always differ, so reusing the witnesses of all higher orders for a proper derivative cannot be justified just by their equality to the mark of that derivative. This does not preclude extra incidences inferred by other methods.

Assign the indicated letters to 1 and all others to 0, with the single exception in the table. Here \(F_p\) denotes the reduction, not the field.

|prime|letters at 1|exception|\(F_p(x)\)|
|---|---|---|---|
|2|A,E,T|none|\(x^{12}-x^8\)|
|3|A,B,C|none|\(x^{12}-x^9\)|
|5|F|none|\(x^{12}-x^{10}\)|
|7|D|\(C=\zeta,\ \zeta^5=1,\ \zeta\ne1\)|\(x^{12}-x^7\)|
|11|T|none|\(x^{12}-x^{11}\)|

For 2 and 3 the choice of coordinate in the table places the order-\(Q\) mark at 0 and the order-\(pQ\) mark at 1. Each specialization accommodates the nine marked roots with multiplicities. At 7 two distinct nonzero marks are needed, and \(H_6(x^{12}-x^7)=0\) identically, allowing precisely the indicated change without disturbing any ordinary coefficient modulo 7. More explicitly, constructing the coefficients downward from the marks sets the coefficient of \(x^6\) to zero modulo 7 for **every** value of that mark. The normalized recursion also exists, because it is a polynomial recursion over \(\mathbb Z\) and multiplying by the respective binomial coefficients gives the ordinary recursion identically. At 5 the spare nonzero root is \(-1\), and at 7 the three other nontrivial fifth roots fill the spare places.

For a direct check, put \(a_{12}=1,\ a_0=0\) and for \(k=11,\ldots,1\) take \(a_k=-\sum_{i>k}{i\choose k}a_i y_k^{i-k}\). With the binary entries, the integer sums \(\sum a_i\) for 2, 3, 11 are divisible by 8, 9, 121 respectively. The exact arrays and all checks are in [obstruction.py](obstruction.py) and [its output](obstruction.out). The multiplicity 2 is consistent with L10. The example passes the stated tests only. It is **not** a complex solution, a system of full local lifts, or an obstruction to using arbitrarily large primes. CLO §6 proves degree 12.

There is a general reason primes below the degree are weak when used in isolation. If \(p<n,\ p\nmid n\), take \(j=n-(n\bmod p)\). Then \(x^n-x^j\) meets every \(H_k\) at 0 except \(k=j\), where 1 works because \({n\choose j}\equiv1\pmod p\). The binomial congruence follows from \((1+X)^j\in\mathbb F_p[X^p]\) and \(0<n-j<p\). These examples also satisfy normalized witness equations in the sense of existence of integral polynomial recursions reduced modulo \(p\), by using just one nonzero mark at \(j\). For the frequently suggested \(x^p-x\), the first derivative is \(-1\), so this particular polynomial fails the hypothesis. The actual example \(x^{p+1}-x^p\) passes in characteristic \(p\), while its order-\(p\) Hasse derivative at 1 over the integers is \(p\), which fails after division by \(p\). This is exactly where a characteristic-zero test can be stronger.

## 7. How much further does the obstruction go at 2?

Here is an additional necessary condition uniform in \(d=12T,\ T=2^j,\ j\ge0\). It explains the extra factor of two tested in §6. It applies to the open sequence starting with \(24,48,96\) as well as the solved control 12. For the normalized coefficients of §4 use \(y_{4T}=0,\ y_{8T}=1\). This normalization is possible at 2. In fact first translate the former mark to zero and scale to integral diameter one. Then \(b_{4T}=0\) and \(\bar f=x^{12T}+\bar b_{8T}x^{8T}\), so \(\bar b_{8T}=1\) and \(y_{8T}\) is a unit by its witness equation. Scale by it. Every mark reduces to 0 or 1.

Write \(B_i=b_{iT}\), \(s_i=\bar y_{iT}\), and \(v(2)=1\). In this section a congruence modulo \(2^k\) means valuation **at least** \(k\), and a bar means residue, so a positive valuation suffices for a bar. Then
\[
 s_2=1,\quad s_{10}=0,\qquad
 \begin{cases}
 s_1=0 &\text{if }s_{11}=1,\\
 s_1=1,\ s_3\ne s_9 &\text{if }s_{11}=0.
 \end{cases} \tag{2}
\]
In particular the marks at \(T,11T\) must be in opposite clusters. In degree 12 the word in §6 still passes, with \(s_{11}=1\).

For the binomial computations below one may use
\[
 (1+X)^{12T}\equiv(1+X^T)^{12}\pmod8,\quad
 (1+X)^{4T}\equiv(1+X^T)^4\pmod8,\quad
 (1+X)^{10T}\equiv(1+X^T)^{10}\pmod4 .
\]
Indeed the bases \( (1+X)^T\) and \(1+X^T\) agree modulo 2, and each squaring increases the precision by at least one digit.

Since \(N_{8T}(1)=0\), subtract it from \(f(1)=0\). Keep \(B_4=0\). Dividing by 2 and reducing gives \(\bar B_2+\bar B_8=0\), hence \(\bar B_2=1\). At order \(2T\), modulo the maximal ideal, the only indices involved are \(2T,4T,10T,12T\). Thus \(s_2=1\) and \(\bar B_{10}=0\). The latter forces \(s_{10}=0\) since \(N_{10T}\) has degree \(2T\), a power of two.

We need two strict estimates to take the next digit. First, for the displacement \(e=y_{2T}-1\) one has \(v(e)>1/(2T)\). Indeed, if \(0<v(e)\le1/(2T)\), the equation \(N_{2T}(1+e)=0\) gives \(v(N_{2T}(1))\ge 2T v(e)\), because all positive powers below \(2T\) have coefficients divisible by 2, by the binomial expansion of degree \(10T\) and integrality of the translated normalized coefficients. In \(f(1+e)\) the constant vanishes, the coefficient at \(4T\) is a unit by the reduction of \(f\), and the term at \(2T\) has valuation at least \(1+4T v(e)\). All other terms below \(4T\) have valuation strictly greater than 2. The term at \(4T\) alone dominates, a contradiction. Returning to the normalized equation gives \(v(N_{2T}(1))>1\), also true if \(e=0\).

Next \(v(B_{10})>1\). Modulo 4 the equation \(N_{8T}(1)=0\) gives \(B_8\equiv-1-2B_{10}\). The previous difference after division by 2 gives \(B_2+3B_8\equiv0\pmod2\). Thus \(B_2\equiv1\pmod2\). The equation \(N_{2T}(1)=0\pmod2\) implies \(B_{10}\equiv0\pmod2\). To make this strict put \(w=y_{10T}\). In \(N_{10T}(w)\) all intermediate terms have valuation strictly greater than 1, so \(v(w)\ge1/(2T)\). Equality is impossible since the term at \(2T\) of \(f(w)\) then has valuation 2 and every other nonzero term has higher valuation. This proves the estimate.

Now the three binomial computations, using \(B_4=0\), give
\[
\begin{split}
0&\equiv4B_1+2B_2+4B_3+4B_6+6B_8+4B_{10}\pmod8,\\
B_8&\equiv-1\pmod4,\\
N_{2T}(1)&\equiv B_2+2B_3+2B_6+2B_8+B_{10}+2B_{11}+1\pmod4.
\end{split}
\]
The first row is the difference \(f(1)-N_{8T}(1)\). Substitute the last two in the first. Because both quantities with strict valuation greater than 1 now carry factors divisible by 2, division by 4 and reduction gives
\(\bar B_1+\bar B_{11}=1\).
By the witness equations and binary residues
\[
 \bar B_{11}=s_{11},\quad
 \bar B_3=s_3(1+s_{11}),\quad
 \bar B_9=s_9(1+s_{11}),\quad
 \bar B_1=s_1(s_{11}+\bar B_3+\bar B_9).
\]
This proves (2). No assumption on ramification was used. At the level of the §6 word, \(s_{11}=1\) puts \(s_1=0\) exactly as required. The higher constraints from the positions of the individual roots inside the two clusters are not imposed by this test.

## 8. Iteration gives families larger than any fixed-cofactor list

Let \(\log_j\) denote the \(j\)-fold iterated natural logarithm, used only for sufficiently large arguments. For every fixed \(k\ge1\) there is an effective family \(\mathcal C_k\) of proved degrees, squarefree with exactly \(k\) distinct prime factors all at least 11, of size
\[
 \#\{d\le X:d\in\mathcal C_k\}
 \asymp_k \frac{X}{\log X}\prod_{j=3}^{k+1}\log_j X .                 \tag{3}
\]
The empty product is one. In particular even the \(k=2\) family exceeds the order of magnitude of any fixed finite collection of families \(c p^a\) as \(X\to\infty\). The construction provides an explicit test for membership, albeit very expensive. It does not prove all degrees with \(k\) prime factors.

**Construction.** Use \(\mathcal C_1=\{\text{primes at least }11\}\). For \(n\in\mathcal C_k\), construct the forms \(P_i\) of §5 with \(m=2,\ s=n-2\). Form the rectangular integer matrix with columns the monomials of degree \(s^2+1\) and rows the coefficient vectors of **all** monomial multiples of the \(P_i\) of that degree. Let \(I_n\) be the gcd of its maximal square minors, with as many rows as columns. Define
\[
 \mathcal C_{k+1}=\{np:n\in\mathcal C_k,\quad p\text{ prime},\quad
                           p>n^{3n},\quad p\nmid I_n\}.
\]
The large-prime cutoff is used to give this simple counting law. It is unnecessary for the transfer. The membership test consists solely of bounded integer operations. One can check the rank modulo the proposed \(p\) instead of forming the gcd.

**Proof of the certificates.** For \(n\in\mathcal C_k\) assume the complex conjecture by induction. The forms \(P_i\) have no common projective zero over \(\mathbb C\) by the equivalence in §5, which did not use the prime-power hypothesis. Hence the matrix has full column rank. For clarity, the ideal has radical the homogeneous maximal ideal by the Nullstellensatz. The \(s\) forms are a homogeneous system of parameters in the polynomial ring on \(s\) variables, hence a regular sequence by the standard Cohen–Macaulay theorem for polynomial rings (equivalently localize at the homogeneous maximal ideal, where a system of parameters is regular, and use grading). Multiplication by each successive form on the preceding quotient is injective, so the Hilbert series is
\[
 \frac{(1-z^{s+1})^s}{(1-z)^s}=(1+z+\cdots+z^s)^s.
\]
In particular the component of degree \(s^2+1\) vanishes as asserted. Consequently \(I_n>0\), and the row bound of §5 applies to a nonzero minor. There are at most \(s(2n+1)D(s)\) prime divisors of \(I_n\), which is \(\exp(O(n\log n))\). If \(p\nmid I_n\), full column rank over \(\mathbb F_p\) excludes even geometric solutions by the same nonzero evaluation vector argument. Transfer proves the induction step. The base follows from the prime-power argument.

**Counting.** Write \(A_k(X)=\#(\mathcal C_k\cap[1,X])\) and \(L_k(X)=\prod_{j=3}^{k+1}\log_j X\). Chebyshev's two inequalities quoted in [Ghosh, Proposition 5.18](https://arxiv.org/abs/2402.18717v4) give the base case. Assuming (3), partial summation gives
\[
 \sum_{\substack{n\le Y\\n\in\mathcal C_k}}\frac1n
 \asymp_k (\log_2 Y)L_k(Y).
\]
Indeed use \(A_k(Y)/Y+\int_1^Y A_k(t)t^{-2}\,dt\). For the upper bound use monotonicity from a fixed large lower limit. For the lower bound integrate just from \(\exp(\sqrt{\log Y})\) to \(Y\). The integral of \(1/(t\log t)\) on this interval is \(\frac12\log_2Y\) and all the iterated logs in \(L_k\) there are comparable to their endpoint values.

There is no double counting because the last prime is the largest factor. For the upper bound the inequality \(n^{3n}<X\) requires \(n\le\log X\), and \(\pi(X/n)\ll X/(n\log X)\) uniformly there. For the lower bound restrict to \(n\le\sqrt{\log X}\). Then \(n^{3n}<\sqrt X\) eventually and the number of excluded primes per \(n\) is at most \(\exp(O(\sqrt{\log X}\log_2 X))=X^{o(1)}\). Thus at least a fixed positive multiple of \(X/(n\log X)\) primes survive in \((\sqrt X,X/n]\), uniformly by Chebyshev. Apply the reciprocal sum estimate with \(Y=\log X\) and \(Y=\sqrt{\log X}\) respectively. In both cases \((\log_2 Y)L_k(Y)\asymp_k L_{k+1}(X)\), proving (3).

For comparison, each fixed family \(c p^a\) supplies \(O_c(X/\log X)\) degrees by Chebyshev and the elementary \(O(\sqrt X\log X)\) bound for powers with exponent at least two. For \(k\ge2\) the constructed degrees cannot equal \(c p^a\) with \(c\le 7\), since every prime factor is at least 11 and at least two occur. This quantitative statement uses classical transfer and an effective bound for the **number** of exceptional characteristics. The unquantified existence of extensions of each solved cofactor by almost all primes is already in the supplied literature.

## 9. A short independent half-degree theorem

For all \(a\ge1\), in degree \(d=8p^a\) a nontrivial complex example has
\[
                M\le d/2
\]
provided
\[
 p\notin\{3,5,7,11,17,23,43,47,149,257,2287,2417,33767,72053\}.
\]
This statement does not require the large determinants. For odd \(p\) outside this list one has \(p\ge13\) and \(P=p^a\). Thus the gap \(4P\) beats \(2P\), and also the full L10 table, whose two gaps are at most \(3P\) at \(p\) and \(20\) at 2. For \(p=2\) the degree is a prime power.

By §4 a violation would give a nontrivial degree-eight Hasse example of multiplicity at least five at zero. Only orders 5, 6 and 7 need attention.

* With multiplicity seven scale to \(x^7(x-1)\). The polynomial \(H_7=8x-1\) requires characteristic 7.
* With multiplicity exactly six we can scale a witness for order 6 to 1 since the coefficient of \(x^6\) is nonzero. Write \(x^6(x-1)(x-v)\). The condition of order 6 gives \(21-6v=0\), and that of order 7 gives one of \(-1-v,7-v,7v-1\) zero. The absolute two-by-two determinants are \(27,21,141\).
* With multiplicity exactly five, likewise use an order-5 mark at 1 and write \(x^5(x-1)(x-b)(x-c)\), \(B=b+c,\ C=bc\). Then
\[
 H_5(1)=5(7-3B+C),\quad
 H_6(x)=28x^2-7(1+B)x+B+C,\quad
 H_7(x)=8x-1-B.
\]
Allow 5 as an exception. Otherwise \(C=3B-7\). Evaluating \(H_6\) at \(0,1,b,c\), using the quadratic equation at the last two, gives
\[
 4B-7,\quad 14-3B,\quad A b+D,\quad A c+D,
 \qquad A=21B-7,\quad D=189-80B .
\]
If \(H_7\) is witnessed by 0 or 1, then \(B=-1\) or 7. The absolute values of the first two expressions and of the product of the last two, \(A^2 C+ABD+D^2\), are respectively
\[
 (11,17,72053),\qquad(21,7,48461).
\]
Otherwise, renaming \(b,c\) if necessary, \(B=8b-1,\ c=7b-1\), and \(g(b)=-7b^2+25b-10=0\). The four expressions become
\[
 -11+32b,\quad17-24b,\quad269-668b+168b^2,\quad
 297-1004b+1176b^2 .
\]
Their absolute Sylvester resultants with \(g\) are
\(2287,2417,19789,35218981\). A common root forces the corresponding integer to vanish modulo \(p\), even if a leading coefficient vanishes. These numbers require only determinants of size three or four.

Collecting the prime factors gives precisely the displayed list, as checked by trial division in [cubic.py](cubic.py) with [output](cubic.out). This proves the exclusion independently. In the full classification exactly the 14 words with prefix 000 can allow multiplicity at least five at zero. Their product has precisely these primes by [high.out](high.out). Thus the list is exact for this **Hasse reduction test**, without implying any complex counterexample.

## 10. Numerical form of the family

The completed certificate has 63, 301, 350, 140, 21, 1 entries for \(t=1,\ldots,6\), a total of 876. The product has 514665 bits. One can replace it by the product of [bad8.txt](bad8.txt), a list of **pairwise coprime integers**. Only the first 512 entries are asserted to be a list of primes, namely the bad primes up to 100000. The other 765 entries have no prime divisor up to 100000. The largest has 4262 bits. In particular **every prime \(p>2^{4262}\)** works, as do all primes missing the smaller explicit divisibility test. The good odd primes below 1000 are exactly
\[
\begin{split}
&419,443,499,547,557,607,613,619,683,701,719,733,739,751,\\
&761,773,787,797,811,823,859,881,883,887,919,937,991.
\end{split}
\]

[The compression check](bounds.py) strips small factors, then splits large integers with a common divisor into that gcd and the two quotients, dropping units and duplicates. Each split reduces the product of the pending and retained integers, so this terminates. As an independent check of support equality it verifies that the compressed product divides the original product, and iteratively divides each original row by its gcd with the compressed product until reaching 1. It verifies pairwise coprimality. Thus there are at least \(512+765=1277\) bad primes. Each large entry \(v\) admits at most \(\lfloor\log_{100001}v\rfloor\) prime factors by the lower bound on them. The sum plus 512 gives at most 19176 bad primes, by integer division in [bounds.out](bounds.out).

### Cross-check of the presentation

[second.py](second.py) starts with the witness equations in the other direction. Compute the ordinary coefficients \(f_j\) by the triangular \(E_i=0\) recursion through \(i=n-2\), leaving the bottom two zero. Divide \(g=f/x^2\) successively by the linear factors at the marked coordinates in reverse order, keeping the constant remainder at each step. These remainders must all vanish. When there is a linear equation eliminate it using the trace equation as in §2.

For clarity, the two systems for fixed coordinates are related by triangular changes. Compare that \(g\) with the product constructed in §2 after solving for the unmarked factor. They agree in all offsets through \(l\). The coefficient differences at the remaining offsets give the \(E_i\) of the product by a unit triangular transformation, by subtracting the equations for \(g\). The difference polynomial has degree less than the number of marked factors, so division of \(g\) by their product gives that difference up to sign. Successive remainders are its coefficients in the monic Newton basis, another unit triangular transformation in descending degree. If the final degree-one form is eliminated, take the transformations modulo it. Different choices of eliminated coordinate with unit coefficient give unimodular changes of the remaining coordinates. These operations preserve the absolute resultant. For adding a multiple of a lower-degree equation to another this follows, for example, by treating the multiplier as indeterminate. The transformation and its inverse preserve the universal vanishing hypersurface, so the irreducible equation changes by a constant, fixed by taking multiplier zero. A fixed unimodular variable change preserves the primitive equation up to sign by the integral inverse. The row check is redundant for the proof of (1).
