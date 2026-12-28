"""The constant of Theorem 1, assembled from the contributions in Section 5 as exact fractions."""
from fractions import Fraction as F
from itertools import product

# patterns of five points of F_5^2 that do not lie on a line, and types T and C among them, by enumeration (first point 0)
P = list(product(range(5), repeat=2)); sub = lambda a, b: ((a[0]-b[0]) % 5, (a[1]-b[1]) % 5)
det = lambda a, b: (a[0]*b[1]-a[1]*b[0]) % 5
total = T = C = 0
for q in product(P, repeat=4):
    nz = [x for x in q if x != (0, 0)]
    if not nz or all(det(nz[0], x) == 0 for x in nz): continue
    total += 1; c = ((0, 0),)+q; m = max(c, key=c.count); k = c.count(m); rest = [x for x in c if x != m]
    if k == 3 and len(set(rest)) == 2: T += 1
    if k == 2 and len(set(rest)) == 3:
        s = [sub(x, m) for x in rest]
        C += sum(x[0] for x in s) % 5 == 0 and sum(x[1] for x in s) % 5 == 0
assert (25*total, 25*T, 25*C) == (9672000, 120000, 120000)
half = 1-F(T+C, total)
assert half == F(393, 403)
geo = lambda r: 1/(1-r)                                              # sum of r^k over k >= 0
prop9 = F(3, 7)*F(4, 13)
a = F(3, 5)*F(1, 4)*geo(F(1, 4))+F(1, 5)*(2*F(1, 3)-F(1, 8)*geo(F(1, 8)))
b = F(1, 5)*F(1, 8)*geo(F(1, 8))
q1 = F(3, 4)*F(1, 2)*geo(F(1, 8)); q2 = F(3, 4)*F(1, 4)*geo(F(1, 16))  # averages of q and q^2 over k
new = (F(3, 5)*q1+F(1, 15)*(q1-q2))*F(9, 13)+F(3, 4)*F(1, 2)*(F(3, 5)*F(1, 2)+F(1, 15)*(F(1, 2)-F(1, 4)))*F(4, 13)
assert (prop9, a, b, new) == (F(12, 91), F(32, 105), F(1, 35), F(4097, 18200))
bound = half+F(T, total)*prop9+F(120000, 25**5)*(a+b+new)
assert bound == F(14091662359, 14325390625) and bound > F(9836, 10000)
print("Theorem 1:", bound, float(bound), "half-turns:", half)
