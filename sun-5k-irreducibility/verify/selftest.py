"""Sanity checks of the ingredients against exact integers (independent of Codex's code)."""
from math import factorial
from flint import nmod_poly, fmpz_poly
from ddf_tables import coeffs, small_degrees
NMAX = 6000
EX = [1]
for j in range(1, NMAX + 1):
    EX.append(EX[-1] * (5*j)*(5*j-1)*(5*j-2)*(5*j-3)*(5*j-4) // j**5)
assert EX[10] == factorial(50)//factorial(10)**5
MODS = {p: [e % p for e in EX] for p in (7, 11, 13, 17, 101, 1009)}
def a(j): return EX[j]
# 1. recurrence coefficients equal exact a_j mod p
for p in (7, 11, 13, 101, 1009):
    assert coeffs(p, p//5) == MODS[p][:p//5+1]
CASES = 0
# 2. reduction lemma P_N = H^L P_k^q on kq+mL <= N < (k+1)q, exhaustively for small p,h,k
for p in (7, 11, 13, 17):
    m = p//5; H = nmod_poly(coeffs(p, m), p)
    for h in (1, 2, 3):
        q = p**h; L = (q-1)//(p-1)
        for k in range(m):
            Pk = nmod_poly(MODS[p][:k+1], p)
            rhs = H**L * Pk**q
            for N in [n for n in range(k*q + m*L, min((k+1)*q, k*q + m*L + 40)) if n <= NMAX] + ([(k+1)*q-1] if (k+1)*q-1 <= NMAX else []):
                assert nmod_poly(MODS[p][:N+1], p) == rhs, (p, h, k, N); CASES += 1
# 3. small_degrees agrees with full factorisation on random-ish cases
for p in (101, 1009, 4001):
    m = p//5; f = nmod_poly(coeffs(p, m), p)
    full = sorted({g.degree() for g, e in f.factor()[1] if g.degree() <= 17})
    assert small_degrees(f, p) == full, (p, small_degrees(f, p), full)
print("selftest ok;", CASES, "reduction cases")
