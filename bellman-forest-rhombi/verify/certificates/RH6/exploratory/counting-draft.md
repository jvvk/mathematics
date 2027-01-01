### At most five possible gap counts per side

Here is an optional sharper integer rule. It makes the size of the explicit list in (E) at most O(1/a^2) even before any numerical contractions. Set m_* to the unique root in [.5135,.537] of

    2 sqrt(4m^2-1)/m + 2/S - 4/(S(1+((m-C)/S)^2)) = 0.

Evaluate the common span T_* at (m_*,0). For each side take only the integers n>=2 satisfying

    (T_*-33a-1)/2 <= n <= (T_*+33a+2)/2.

The length of this interval is <5. The two types of count must still satisfy the tests in the formula. Each count has only linearly many rows, and the root operations per pair have bounded degree and bounded dimension. This refinement also shows why an arbitrarily large number of pieces can be handled by the same equations.

**Proof.** Use the price and anchor bounds and the central derivative identities in the verifier details above. The scalar expression is U_{0,m} at z=0. It has opposite signs at the two endpoints and derivative at least 2/(s m^2)>17 there and throughout the interval. On the localization domain the coefficient of z in U_{0,z} exceeds 2.14. Also

    U_{0,mz}=2 M h^2 Z (1/s-s) + J_1^2 q_1 - J_2^2 q_2

has absolute value <4. The m,z derivatives of each a T_i have absolute values <10.5 and <1.8 respectively. Those of s are bounded by 9.6 and .002. These comparisons follow by substitution using .225<s<.4, h<.043 and the localization bounds, as checked in counts.py. Thus (G) gives |U_{0,m}|<33.1a^2 and |z|<2.62a^2. Moving to z=0 at fixed m, then using the scalar derivative bound, gives |m-m_*|<2.62a^2. All segments in use stay in the convex localization domain. Hence |T_i-T_*|<33a. Finally 2n-2<=T_i<=2n+1 by the count theorem, proving the rule.

