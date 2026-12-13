"""Check 25 row two (index 12, J = {12,13,14,17,18}, pivot 10, x11 = -3, R = 12, x15 = 0), Claude 2026-12-13.
Exact integer model: y8 = y9 = 0, y10 = q = 17r, y11 = q v, y7 = 17 q u, y15 = 17 q w, y12 = y13 = y14 = 1,
b20..b17 = 1,-1,1,-1, b16 = 1 - delta16^4 = 1 - 36*17^2 (+ O(17^(5/2))), b_k by (1). f = sum C(20,i) b_i x^i.
Scaled equations at y10, y11: G(Z) = f(qZ)/((qZ)^7 17 q^5), e = G/17 with v = v0 + 17 s; inner equation at y7.
Hensel digit search; then E = f(1)/17 at valuation 2 as a function of w."""
from math import comb
import sys
P = 17


def val(n: int) -> int:
    if n == 0:
        return 99
    k = 0
    while n % P == 0:
        n //= P; k += 1
    return k


def bvals(r, v, u, w):
    q = 17 * r
    y = {7: 17 * q * u, 8: 0, 9: 0, 10: q, 11: q * v, 12: 1, 13: 1, 14: 1, 15: 17 * q * w}
    b = {20: 1, 19: -1, 18: 1, 17: -1, 16: 1 - 36 * 289}
    for k in range(15, 6, -1):
        b[k] = -sum(comb(20 - k, i - k) * b[i] * y[k] ** (i - k) for i in range(k + 1, 21))
    return b, y


def g(b, x):  # f(x)/x^7
    return sum(comb(20, i) * b[i] * x ** (i - 7) for i in range(7, 21))


if __name__ == "__main__" and len(sys.argv) == 1:
    r0, v0 = 12, 14
    for u in range(0, 17):
        b, y = bvals(r0, v0, u, 0)
        print(f"u = {u}: v17 g(y10) = {val(g(b, y[10]))}, v17 g(y11) = {val(g(b, y[11]))}, v17 g(y7) = {val(g(b, y[7]))}, v17 f(1) = {val(g(b, 1))}")


def residuals(r, v, u, w):
    b, y = bvals(r, v, u, w)
    e10, e11, e7 = g(b, y[10]), g(b, y[11]), g(b, y[7])
    assert e10 % 17**7 == 0 and e11 % 17**7 == 0 and e7 % 17**10 == 0
    return e10 // 17**7, e11 // 17**7, e7 // 17**10, g(b, 1)


def hensel(W, levels=3):
    """Digit levels: level 0 fixes v1 (v = 14 + 17 v1) with r = 12 and u = 6 fixed (the first solve); level k >= 1
    chooses (r_k, v_(k+1), u_k) (r = sum r_k 17^k, v = sum v_k 17^k, u = sum u_k 17^k) with all three residuals
    = 0 mod 17^(k+1). Returns the lifts and the number of accepted digit choices per level (1 = unique)."""
    r, v, u = 12, 14, 6
    counts = []
    for k in range(levels):
        ok = []
        rng_r = range(17) if k >= 1 else [0]
        rng_u = range(17) if k >= 1 else [0]
        for dr in rng_r:
            for dv in range(17):
                for du in rng_u:
                    rr, vv, uu = r + dr * 17**k, v + dv * 17 ** (k + 1), u + du * 17**k
                    a, b_, c, _ = residuals(rr, vv, uu, W)
                    if a % 17 ** (k + 1) == 0 and b_ % 17 ** (k + 1) == 0 and c % 17 ** (k + 1) == 0:
                        ok.append((rr, vv, uu))
        counts.append(len(ok))
        if len(ok) != 1:
            return None, counts, ok[:5]
        r, v, u = ok[0]
    return (r, v, u), counts, None


if __name__ == "__main__" and len(sys.argv) > 1 and sys.argv[1] == "solve":
    for W in range(17):
        sol, counts, sample = hensel(W, 3)
        if sol is None:
            print(f"w = {W}: digit counts {counts} (not unique) {sample}"); continue
        r, v, u = sol
        _, _, _, f1 = residuals(r, v, u, W)
        E = f1 // 17
        print(f"w = {W}: r = {r % 289} (mod 17^2), v = {v % 17**3} (mod 17^3), u = {u % 289}; counts {counts}; v17(E) = {val(E)}, E/17^2 mod 17 = {(E // 289) % 17 if E % 289 == 0 else 'not div 17^2'}", flush=True)

if __name__ == "__main__" and len(sys.argv) > 1 and sys.argv[1] == "inner15":
    # y15 = 17 q w is a root of f: test g(y15) at the solved r, v, u for each residue w (w = 0 means y15 = 0 exactly)
    sol, _, _ = hensel(10, 3)
    r, v, u = sol
    for W in range(1, 17):
        b, y = bvals(r, v, u, W)
        gv = g(b, y[15])
        print(f"w = {W}: v17 g(y15) = {val(gv)}", flush=True)
    print("cube map on F17* is a bijection (gcd(3,16) = 1); 10^3 mod 17 =", pow(10, 3, 17), " 6^3 mod 17 =", pow(6, 3, 17))
