"""Exact check of every numerical inequality quoted in the hand part of the two counting proofs (Sections 6 and 7).
Rational arithmetic only. Run: python3 -I constants.py"""
from fractions import Fraction as F

checks = 0


def claim(name: str, ok: bool, value: F) -> None:
    global checks
    assert ok, name
    checks += 1
    print(f"{name}: {float(value):.6g}")


# --- cube-free words ---
lam = F(145758, 100000)
d = [22 + 3 * h for h in range(13)]
a = [24]
for h in range(13):
    a.append(2 * a[h] - (d[h] + 1) // 2 + 1)
assert a[:5] == [24, 38, 64, 115, 215] and a[13] == 101066
for h in range(13):
    A, B, t = a[h], a[h + 1], d[h]
    assert A < B and t <= A and 2 * B + t <= 4 * A + 2 and 5 * A - B - 2 * t + 2 <= 2 * (3 * A - t)
v = sum(F(2, 5 * a[h] - a[h + 1] - 2 * d[h] + 2) for h in range(13))
claim("blocked positions, share < 0.105", v < F(105, 1000), v)
claim("blocked or marked < 0.108", F(105, 1000) + F(256, 100000) < F(108, 1000), F(105, 1000) + F(256, 100000))
assert all(45 * (n - 479) > 120 * 2 * F(108, 1000) * n for n in (1400, 10**9)) and F(108, 1000) * 1400 < 152 < 180
for L in range(24, 481):
    c = lambda x: 20 if x < 12 else 3
    if L >= 42:
        assert sum(c(l) * c(L - l) for l in range(L + 1)) <= 481 * 9 + 24 * 51 == 5553
v = 5553 * sum(lam ** (-2 * p) for p in range(14, 100)) + 192400 * sum(lam ** (-2 * p) for p in range(100, 241))
claim("loss B < 0.28", v < F(28, 100), v)
v = sum((a[h + 1] - a[h]) * 3 * lam ** (-d[h]) for h in range(13))
claim("loss C, sum < 0.028", v < F(28, 1000), v)
assert F(28, 1000) / F(15, 100) < F(19, 100)
v = 100000 * 300000 * 20 / F(15, 100) * lam ** -160
claim("loss D < 0.01", v < F(1, 100), v)
claim("total loss < 2.772", 2 * (F(9, 100) + F(28, 100) + F(19, 100)) + F(1, 100) < F(2772, 1000), F(113, 100))

# --- square-free words ---
H, h0 = F(1301939, 1000000), F(118, 1000)
C = {r: min(F(1), H ** (1 - r) / h0) for r in range(1, 142)}
C[142] = F(0)
dl = {t: C[t] - C[t + 1] for t in range(1, 142)}
assert min(dl.values()) >= 0
Bt = {t: max(1, 47 - t) for t in dl}
v = sum(dl[t] * (300 * max(t - 46, 0) + sum(F(300, 2**j * Bt[t]) + 2 for j in range(5))) for t in dl)
claim("cost of a window < 28", v < 28, v)
v = sum(dl[t] * F(600, 32 * Bt[t]) for t in dl)
claim("tails < 0.56 n", v < F(56, 100), v)
assert 2 * F(56, 100) * 1600 / (1600 - 1281) < 6 and 2 * (F(56, 100) + F(1536, 1000)) * 100000 / (100000 - 1281) < 6
v = F(221, 1000) * F(42, 100) ** 2
claim("fillings > 0.038", v > F(38, 1000), v)
v = F(225, 1000) ** 2 * F(4, 10)
claim("loss A < 0.021", v < F(21, 1000), v)
v = 100000 * 201084 * H ** -140 / h0**2
claim("loss C < 0.001", v < F(1, 1000), v)
v = 2 * 1082 * F(225, 1000) * H ** -47 / (1 - 1 / H)
claim("loss D < 0.009", v < F(9, 1000), v)
print(checks, "claims hold")
