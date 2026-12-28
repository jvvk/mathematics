"""The two proportions for Proposition 11 as the paper counts them: fixed origin, U, V; either order of C, W.
Usage: python3 -I check_density.py [samples] [seed]. Exit 1 if a proportion is more than 4.5 standard errors off."""
import random, sys
from math import gcd, sqrt
n = int(sys.argv[1]) if len(sys.argv) > 1 else 300000
rnd = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 7)
B = 10**8; big = lambda: 5*rnd.randint(-B, B)
npi = lambda z: (lambda m: (m & -m).bit_length()-1)(z[0]**2+z[1]**2) if z != (0, 0) else 10**9
sub = lambda p, q: (p[0]-q[0], p[1]-q[1]); det = lambda p, q: p[0]*q[1]-p[1]*q[0]
hit = new = six = sub2 = 0
for _ in range(n):
    while True:
        a, b = [(rnd.randrange(5), rnd.randrange(5)) for _ in range(2)]
        if det(a, b) % 5: break
    T = [(big(), big()) for _ in range(3)]; R = [(a[0]+big(), a[1]+big()), (b[0]+big(), b[1]+big())]
    k = min(npi(sub(T[0], T[1])), npi(sub(T[0], T[2])))
    i, j = next((i, j) for i, j in ((0, 1), (0, 2), (1, 2)) if npi(sub(T[i], T[j])) > k)      # the close pair
    o = T[i]; U, V = sub(T[3-i-j], o), sub(T[j], o); R1, R2 = sub(R[0], o), sub(R[1], o)
    D = lambda C, W: (U[0]+V[0]+W[0]-2*C[0], U[1]+V[1]+W[1]-2*C[1])
    ok11 = any(det(V, D(C, W)) != 0 and npi((W[0]-2*C[0], W[1]-2*C[1])) == k and any((C[0]+m*C[1]) % 5 and (W[0]+m*W[1]-2*C[0]-2*m*C[1]) % 5 == 0 for m in (2, -2))
               for C, W in ((R1, R2), (R2, R1)))
    d = sub(R2, R1); x, y, m = det(V, d), det(d, U), det(U, V); g = gcd(gcd(x, y), m)              # x U + y V + m d = 0
    ok9 = g != 0 and (x//g-y//g) % 3 == 0 and (m//g) % 2 == 0
    indep = (U[0]*V[1]-U[1]*V[0]) % 2 == 1; assert not (ok9 and indep)
    sub2 += ok11 and (g != 0 and (x//g-y//g) % 3 != 0 or indep); hit += ok11; six += ok9; new += ok11 and not ok9
bad = 0
for name, c, p in (("Prop 11", hit, 143/525), ("Prop 11, the two sub-cases outside Prop 9", sub2, 4097/18200), ("Prop 9", six, 12/91)):
    z = (c/n-p)/sqrt(p*(1-p)/n); bad |= abs(z) > 4.5; print(f"{name}: sample {c/n:.5f}, paper {p:.5f}, z = {z:+.2f}")
print(f"Prop 11, everything outside Prop 9: sample {new/n:.5f} (the paper claims only the sub-cases)"); bad |= new < sub2
print("FAIL" if bad else "PASS"); sys.exit(bad)
