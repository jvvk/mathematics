from pathlib import Path
p=Path('PROOF8.md')
s=p.read_text().replace('Use the normalizations and the centroid preference in PROOF10. The initial reductions at 5 and 19 are unchanged since the additional coefficients have binomial multipliers divisible by both primes. At 5 there are two','\nAt 5 there are two')
i=s.index('Use the residue labels')
j=s.index('Integrality of',i)
s=s[:i]+r'''At 5 scale by the centroid if it is a unit, otherwise keep the initial maximal-root scaling. Put \(c_0=\bar c\in\{0,1\},s_i=\bar y_i,\ s=s_{10}\). Enumerate labels \(s_8,\ldots,s_{18}\in\{0,\pm1\}\) requiring \(s=\pm1,\ s_{15}=0\), and use the recursion with \(\bar b_{19}=-c_0\). At the unit \(y_{10}\), subtract \(\binom{20}{10} f(x)/x^{10}\) from \(f^{(10)}(x)/10!\), divide by 5 and reduce. The index-15 term disappears by the valuation just proved. For all other indices the integer multipliers are
\((\binom{i}{10}-\binom{20}{10})\binom{20}{i}/5\).
Thus require
\[
 1+3\bar b_{16}+s\bar b_{17}+\bar b_{18}-3c_0s-2s\bar b_9-4\bar b_8=0.
\]
This leaves 15,471 labels.

At 19 scale to \(c=1\). Its reduction is simple and all other roots reduce to zero. Put \(K=\{8,\ldots,18\}\), \(J=\{k\in K:N_k(1)=0\}\). Compute \(B_i\) from the recursion with indicator witnesses on \(K\) (1 on \(J\), zero elsewhere) and \(B_{20}=1,B_{19}=-1\). Then \(b_i\) reduces to \(B_i\), and
\[
 \mathcal E=f(1)/19=-1+\sum_{i\in K}(\tbinom{20}i/19)b_i=0.
\]
Its constant when all free witnesses vanish is \(19E\), with \(E=\sum_{i=8}^{20}\binom{20}iB_i/361\). Reduction forces that integer constant to be divisible by 19. '''+s[j:]
s=s.replace('which exists by (4)','which exists by the centroid equation').replace('## Scaled roots','### Scaled roots').replace('## Elimination by successive','### Elimination by successive').replace(', which proves the proposition.', '.')
s=s.replace('The listed indices have','The indices assigned to this calculation in §2 have')
s=s.replace('If \\(\\bar c=0\\) then \\(y_{17}\\) could still be a unit, so one must first justify scaling by \\(c\\).','We treat both possible valuations of the centroid.')
s=s.replace('To allow reductions of integer coefficients at this precision we must have \\(d<1\\), or separately handle the terms divisible by 17. In fact the two \\(h_{12}\\) evaluations have a common root modulo 17, and for larger \\(d\\) we use the following additional check.', 'We retain the integer coefficients of these equations because terms divisible by 17 may contribute when \\(d\\ge1\\).')
p.write_text(s)
