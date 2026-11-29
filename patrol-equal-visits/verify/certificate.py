"""Certificate for the equal-visits theorem (needs mpmath). Exits nonzero on any failure.

E[T] is computed directly: F_j (expected time to detection at the start of search j) from the cyclic recursion
F_j = (1 - e_j)/lam + e_j (y_j + F_{j+1}), and the arrival time integrated over every search and gap in closed form.
That value is compared at 50 digits with the quadratic form of Section 3, Lemma 3 is checked by solving K v = 1,
and the bound of Theorem 1 is checked on random patterns (including zero searches), with equality at the equal
pattern."""
import random
import sys

import mpmath as mp

mp.mp.dps = 50
TOL = mp.mpf(10) ** -40


def need(ok: bool, what: str) -> None:
    if not ok:
        sys.exit(f"FAIL: {what}")


def direct(x: list, y: list, lam) -> mp.mpf:
    """E[T] from the recursion and a direct integral over the cycle (no kernel used)."""
    m = len(x)
    e = [mp.e ** (-lam * xi) for xi in x]
    # compose F_j = a_j + b_j F_{j+1} once round the cycle to get F_0, then go backwards
    a = [(1 - e[j]) / lam + e[j] * y[j] for j in range(m)]
    A, B = mp.mpf(0), mp.mpf(1)  # F_0 = A + B F_0 after composing j = 0..m-1
    for j in range(m):
        A, B = A + B * a[j], B * e[j]
    F = [mp.mpf(0)] * m
    F[0] = A / (1 - B)
    for j in range(m - 1, 0, -1):
        F[j] = a[j] + e[j] * F[(j + 1) % m]
    tot = mp.mpf(0)
    for j in range(m):
        nxt = F[(j + 1) % m]
        # search j: arrival r before its end, r uniform on [0, x_j]
        tot += mp.quad(lambda r: (1 - mp.e ** (-lam * r)) / lam + mp.e ** (-lam * r) * (y[j] + nxt), [0, x[j]]) if x[j] > 0 else 0
        # gap j: arrival r before its end
        tot += y[j] ** 2 / 2 + y[j] * nxt
    return tot / (sum(x) + sum(y))


def kernel(x: list, lam) -> mp.matrix:
    m, th = len(x), lam * sum(x)
    p = [lam * sum(x[: j + 1]) for j in range(m)]
    return mp.matrix([[mp.cosh(th / 2 - mp.fmod(p[k] - p[j] + th, th) if mp.fmod(p[k] - p[j] + th, th) != th else th / 2)
                       for k in range(m)] for j in range(m)])


def quad(x: list, y: list, lam) -> mp.mpf:
    s, Y = sum(x), sum(y)
    th = lam * s
    K = kernel(x, lam)
    yv = mp.matrix(y)
    Q = (yv.T * K * yv)[0]
    return 1 / lam + (Y / lam + mp.e ** (-th / 2) / (1 - mp.e ** (-th)) * Q) / (s + Y)


def bound(s, Y, lam, m: int) -> mp.mpf:
    return 1 / lam + (Y / lam + Y ** 2 / (2 * m * mp.tanh(lam * s / (2 * m)))) / (s + Y)


def main() -> None:
    lam = mp.mpf(1)
    ex = {(1, 1, 1, 1, 1, 1): "2.0410", (2, .5, .5, 1, 1, 1): "2.1060", (1, 1, 1, 2, .5, .5): "2.1129",
          (1.5, 1.5, 1.5, 1.5): "2.0904"}
    for key, want in ex.items():
        h = len(key) // 2
        v = direct([mp.mpf(t) for t in key[:h]], [mp.mpf(t) for t in key[h:]], lam)
        need(abs(v - mp.mpf(want)) < mp.mpf("0.00005"), f"worked example {key}: {mp.nstr(v, 8)} != {want}")
    rng = random.Random(4)
    n = 0
    for _ in range(400):
        m = rng.randint(1, 8)
        lam = mp.mpf(rng.uniform(0.05, 5))
        x = [mp.mpf(rng.uniform(0, 3)) * (rng.random() > 0.1) for _ in range(m)]
        if sum(x) == 0:
            x[0] = mp.mpf(1)
        y = [mp.mpf(rng.uniform(0, 3)) * (rng.random() > 0.1) for _ in range(m)]
        if sum(y) == 0:
            y[0] = mp.mpf(1)
        d, q = direct(x, y, lam), quad(x, y, lam)
        need(abs(d - q) < TOL, f"quadratic form != direct value, m={m}")
        need(d >= bound(sum(x), sum(y), lam, m) - TOL, f"bound of Theorem 1 violated, m={m}")
        if all(t > 0 for t in x):
            K = kernel(x, lam)
            v = mp.lu_solve(K, mp.matrix([1] * m))
            lhs = sum(v)
            th = lam * sum(x)
            need(abs(lhs - sum(mp.tanh(lam * t / 2) for t in x) / mp.sinh(th / 2)) < TOL, f"Lemma 3, m={m}")
        if m == 2:
            s, E = sum(x), mp.e ** (-lam * sum(x))
            p10 = 1 / lam + ((y[0] + y[1]) / lam + (y[0] ** 2 + y[1] ** 2 + y[0] * y[1] * (mp.e ** (-lam * x[0]) + mp.e ** (-lam * x[1]))) / (1 - E) - (y[0] ** 2 + y[1] ** 2) / 2) / (s + sum(y))
            need(abs(p10 - d) < TOL, "formula (10) of the source, m = 2")
        s, Y = sum(x), sum(y)
        eq = direct([s / m] * m, [Y / m] * m, lam)
        need(abs(eq - bound(s, Y, lam, m)) < TOL, f"equality at the equal pattern, m={m}")
        need(m == 1 or eq < d + TOL, f"equal pattern not best, m={m}")
        n += 1
    print(f"{n} random patterns (m <= 8, zero searches and gaps included), 50 digits: direct value = quadratic form, "
          "Lemma 3, Theorem 1 bound and equality, source formula (10) for m = 2, worked example; failures=0")


if __name__ == "__main__":
    main()
