"""Numerical and exact checks of the formulas in the note (the proofs are in ../lean).

1. Lemma 1 (bilateral sum) at real irrational and imaginary d, several rational u, to 40 digits.
2. The exponential form (2)-(4): B_d(u) = pi * R(E).
3. The examples: sum 1/(n^2-2) = 1/4 - pi cot(pi sqrt2)/(2 sqrt2); sum 1/(2n^2+2n+1) = (pi/2) tanh(pi/2) - 1.
4. Part (a): for D = k^2 a^2 the exact telescoped value (fractions) equals the numerical sum.
5. Part (b): 4a(an^2+bn+c) = (qj+s1)(qj+s2) with n = j+N, and s1 = s2 mod q exactly when D = k^2 a^2.
6. Reindexing: the question's sum for (a, b, c) equals the n >= 0 sum for (a, 2a+b, a+b+c), same D.
Usage: python3 check.py [--mutant const|swap|telescope]   (a mutant must make the script FAIL; needs mpmath)
"""
import random, sys
from fractions import Fraction
from math import isqrt
import mpmath as mp

mp.mp.dps = 40
MUT = sys.argv[sys.argv.index("--mutant") + 1] if "--mutant" in sys.argv else ""
ok = True
def report(name, good):
    global ok
    print(("PASS " if good else "FAIL ") + name); ok &= bool(good)

def F(d, u):                                   # sum_{n>=0} 1/((n+u)^2 - d^2), with tail acceleration
    return mp.nsum(lambda n: 1 / ((n + u) ** 2 - d ** 2), [0, mp.inf])

def B(d, u):
    c = mp.pi / d if MUT == "const" else mp.pi / (2 * d)
    lo, hi = (u + d, u - d) if MUT == "swap" else (u - d, u + d)
    return c * (mp.cot(mp.pi * lo) - mp.cot(mp.pi * hi))

# 1, 2
worst, worst2 = 0, 0
for d in (mp.sqrt(2), mp.sqrt(3) / 4, 1j * mp.sqrt(5) / 2, 1j * mp.sqrt(7) / 6):
    for u in (mp.mpf(1) / 2, mp.mpf(1), mp.mpf(1) / 3, mp.mpf(5) / 7):
        worst = max(worst, abs(F(d, u) + F(d, 1 - u) - B(d, u)))
        E, eps = mp.exp(2j * mp.pi * d), mp.exp(2j * mp.pi * u)
        X, Y = eps / E, eps * E
        worst2 = max(worst2, abs(B(d, u) - mp.pi * 1j * (Y - X) / (d * (X - 1) * (Y - 1))))
report(f"Lemma 1, 16 cases, max error {mp.nstr(worst, 3)}", worst < mp.mpf(10) ** -30)
report(f"exponential form, max error {mp.nstr(worst2, 3)}", worst2 < mp.mpf(10) ** -30)

# 3
s2 = mp.nsum(lambda n: 1 / (n ** 2 - 2), [1, mp.inf])
report("sum 1/(n^2-2)", abs(s2 - (mp.mpf(1) / 4 - mp.pi * mp.cot(mp.pi * mp.sqrt(2)) / (2 * mp.sqrt(2)))) < 1e-30)
s3 = mp.nsum(lambda n: 1 / (2 * n ** 2 + 2 * n + 1), [1, mp.inf])
report("sum 1/(2n^2+2n+1)", abs(s3 - (mp.pi / 2 * mp.tanh(mp.pi / 2) - 1)) < 1e-30)

# 4, 5, 6
random.seed(7)
tele = cong = reidx = valid = 0
for _ in range(3000):
    a = random.choice([x for x in range(-6, 7) if x]); b = random.randint(-20, 20)
    k = random.randint(1, 4)
    num = b * b - k * k * a * a                        # D = k^2 a^2 needs 4ac = b^2 - k^2 a^2
    if num % (4 * a): continue
    c = num // (4 * a)
    if any(a * n * n + b * n + c == 0 for n in range(1, 200)): continue
    valid += 1
    al = Fraction(-b + a * k, 2 * a)                   # roots alpha, beta = alpha - k
    exact = Fraction(1, a * k) * sum(Fraction(1) / (j - al) for j in range(1, k + 1))
    if MUT == "telescope": exact = Fraction(1, a * k) * sum(Fraction(1) / (j - al) for j in range(1, k + 2))
    num_sum = mp.nsum(lambda n: 1 / (a * n ** 2 + b * n + c), [1, mp.inf])
    tele += abs(num_sum - mp.mpf(exact.numerator) / exact.denominator) < 1e-25
    # 6: reindexing
    r2 = mp.nsum(lambda n: 1 / (a * n ** 2 + (2 * a + b) * n + (a + b + c)), [0, mp.inf])
    reidx += abs(r2 - num_sum) < 1e-25 and (2 * a + b) ** 2 - 4 * a * (a + b + c) == b * b - 4 * a * c
    if valid >= 60: break
report(f"part (a): telescoped value = numerical sum ({tele}/{valid} cases)", tele == valid >= 60)
report(f"reindexing to n >= 0 ({reidx}/{valid} cases)", reidx == valid >= 60)
for _ in range(2000):                                   # 5: square D, exact algebra and the congruence
    a = random.choice([x for x in range(-9, 10) if x]); b = random.randint(-30, 30); c = random.randint(-30, 30)
    D = b * b - 4 * a * c
    if D <= 0 or isqrt(D) ** 2 != D: continue
    s, q, sg = isqrt(D), 2 * abs(a), (1 if a > 0 else -1)
    N = abs(b) + s + 1
    s1, s2 = q * N + sg * (b - s), q * N + sg * (b + s)
    for j in range(5):
        n = j + N
        assert 4 * a * (a * n * n + b * n + c) == (q * j + s1) * (q * j + s2)
    tel = s % abs(a) == 0
    cong += 1 if ((s1 - s2) % q == 0) == tel else -10**6
report(f"part (b): factorisation and congruence <=> D = k^2 a^2 ({cong} square cases)", cong >= 50)
print("PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)
