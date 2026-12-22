#!/usr/bin/env python3
"""The finite computation of Sections 5 and 7 of the paper, second program (written by Claude).

Written from the text of the proof and the definition (1.1) of P only; program1.py and
small.py were not read. Equation numbers are those of the paper.

Checks, for (p, mu) = (13, 2) and (7, 4):
  C0  F built from the eta quotient (r_1, r_2, r_4, r_8) equals q * sum P(n) q^n,
      with P counted from the paper's product definition (mod p^3 and mod 10007).
  C1  the L x L matrix D of coefficients 1..L of e_{r,i} (r <= p+3) is invertible mod p.
  C2  M = D' D^{-1} mod p^3; minimum block valuations; inequality (5.2) for r <= p,
      s <= p+3, (r, s) != (1, 1), wherever the requirement is <= 3 (the rest by (4.3)).
  C3  residual: the fitted expansion of U e_r reproduces coefficients L+1..L+2d mod p^3,
      an empirical test of the truncation claim (4.3) that the certificate relies on.
  C4  A = M_11 mod p: A = 0 for 13, A^2 = 0 for 7; f's coordinates are (p v, 0) mod p^2
      with v A = 0 mod p; residual test of f's two-block fit mod p^2.
  C5  Lemma 6.1 exactly over Z: the elementary symmetric functions S_i of y((z+j)/p) are
      polynomials in y with v_p(c_it) >= a(t-1) and p | c_i1 for i < p.
  C6  agreement of A and v with the printed certificate (program1_output.txt).
"""

from __future__ import annotations

import sys
if not __debug__:
    raise SystemExit("run without -O: the checks are assertions")
from pathlib import Path
from fractions import Fraction

import numpy as np

ROWS = {  # p: (mu, N, b, a, d, {delta: r_delta})
    13: (2, 2, 6, 1, 3, {1: -2, 2: 2, 4: -1, 8: 0}),
    7: (4, 8, 3, 2, 12, {1: -2, 2: 1, 4: 1, 8: -1}),
}

PRINTED = {  # transcribed from program1_output.txt (output only)
    13: (np.zeros((3, 3), dtype=np.int64), [7, 8, 4]),
    7: (
        np.array(
            [
                [int(ch) for ch in s]
                for s in ["252361256140", "434160153420", "001130136000", "562250155460", "562155443150", "631423551066", "120641435614", "025236125614", "043416015342", "000113013600", "056225015546", "056215544315"]
            ],
            dtype=np.int64,
        ),
        [3, 3, 1, 1, 1, 0, 0, 6, 6, 2, 1, 0],
    ),
}


def printed_table(p: int) -> list[list[int]]:
    """Block-valuation rows for p from program1_output.txt (Codex's printed output, not its code)."""
    lines = (Path(__file__).resolve().parent / "program1_output.txt").read_text().splitlines()
    start = next(i for i, ln in enumerate(lines) if ln.startswith(f"p = {p} "))
    rows = [ln.split() for ln in lines[start + 2: start + 2 + p]]
    assert all(int(r[0]) == k + 1 for k, r in enumerate(rows))
    return [[int(x) for x in r[1:]] for r in rows]


# ---------- truncated power series mod m (numpy int64; m^2 * n must fit) ----------


def mul(a: np.ndarray, b: np.ndarray, m: int) -> np.ndarray:
    n = len(a)
    return np.convolve(a, b)[:n] % m


def power(a: np.ndarray, e: int, m: int) -> np.ndarray:
    if e < 0:
        return power(inv(a, m), -e, m)
    out = np.zeros_like(a)
    out[0] = 1
    base = a.copy()
    while e:
        if e & 1:
            out = mul(out, base, m)
        base = mul(base, base, m)
        e >>= 1
    return out


def inv(a: np.ndarray, m: int) -> np.ndarray:
    """Inverse of a series with constant term 1 (Newton iteration)."""
    assert a[0] % m == 1
    n = len(a)
    x = np.zeros(1, dtype=np.int64)
    x[0] = 1
    k = 1
    while k < n:
        k = min(2 * k, n)
        ak = a[:k]
        xk = np.zeros(k, dtype=np.int64)
        xk[: len(x)] = x
        t = mul(ak, xk, m)
        t = (-t) % m
        t[0] = (t[0] + 2) % m
        x = mul(xk, t, m)
    return x


def euler(delta: int, n: int, m: int) -> np.ndarray:
    """prod_{k>=1} (1 - q^{delta k}) via the pentagonal number theorem."""
    a = np.zeros(n, dtype=np.int64)
    j = 0
    while True:
        hit = False
        for jj in [0] if j == 0 else [j, -j]:
            e = delta * jj * (3 * jj - 1) // 2
            if e < n:
                a[e] += -1 if jj % 2 else 1
                hit = True
        if not hit and j > 0:
            break
        j += 1
    return a % m


def shift(a: np.ndarray, k: int) -> np.ndarray:
    out = np.zeros_like(a)
    out[k:] = a[: len(a) - k]
    return out


def eta_quotient(exps: dict[int, int], n: int, m: int) -> tuple[np.ndarray, Fraction]:
    """prod eta(t z)^{s_t} as (series of the product part, q-exponent sum t s_t / 24)."""
    s = np.zeros(n, dtype=np.int64)
    s[0] = 1
    for t, e in exps.items():
        if e:
            s = mul(s, power(euler(t, n, m), e, m), m)
    return s, Fraction(sum(t * e for t, e in exps.items()), 24)


def eta_series(exps: dict[int, int], n: int, m: int) -> np.ndarray:
    s, o = eta_quotient(exps, n, m)
    assert o.denominator == 1 and o >= 0, (exps, o)
    return shift(s, int(o))


# ---------- the paper's count P_{l,mu}(n), straight from the product (1.1) ----------


def P_counts(l: int, mu: int, n: int, m: int) -> np.ndarray:
    a = np.zeros(n, dtype=np.int64)
    a[0] = 1
    for j in range(1, n):
        if j % l == 0:
            continue
        # divide by (1 - q^j): a[i] += a[i-j], ascending
        for i in range(j, n):
            a[i] = (a[i] + a[i - j]) % m
        if j % mu:
            # multiply by (1 + q^j): descending
            a[j:] = (a[j:] + a[: n - j]) % m
    return a


# ---------- linear algebra mod p^k ----------


def vp(x: int, p: int, cap: int) -> int:
    x %= p**cap
    if x == 0:
        return cap
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def inverse_mod(Mx: list[list[int]], p: int, k: int) -> list[list[int]]:
    """Gauss-Jordan inverse mod p^k; requires unit determinant (pivots units mod p)."""
    m = p**k
    n = len(Mx)
    A = [
        [x % m for x in row] + [1 if i == j else 0 for j in range(n)]
        for i, row in enumerate(Mx)
    ]
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] % p), None)
        if piv is None:
            raise ValueError(f"singular mod {p} at column {c}")
        A[c], A[piv] = A[piv], A[c]
        iv = pow(A[c][c], -1, m)
        A[c] = [x * iv % m for x in A[c]]
        for r in range(n):
            if r != c and A[r][c]:
                f = A[r][c]
                A[r] = [(x - f * y) % m for x, y in zip(A[r], A[c])]
    return [row[n:] for row in A]


def matmul(X, Y, m):
    return np.array(X, dtype=object).dot(np.array(Y, dtype=object)) % m


# ---------- the basis e_{r,i} ----------


def H_forms(p: int, n: int, m: int) -> list[np.ndarray]:
    mu, N, b, a, d, _ = ROWS[p]
    if p == 13:
        sig_odd = np.zeros(n, dtype=np.int64)
        for j in range(1, n, 2):
            sig_odd[j::j] += j
        T = (24 * sig_odd) % m
        T[0] = 1
        X = mul(T, T, m)
        Y = eta_series({2: 16, 1: -8}, n, m)
        C = eta_series({1: 8, 2: 8}, n, m)
        CT = mul(C, T, m)
        return [
            mul(CT, mul(power(X, 2 - i, m), power(Y, i, m), m), m) for i in range(3)
        ]
    th = np.zeros(n, dtype=np.int64)
    k = 0
    while k * k < n:
        th[k * k] += 1 if k == 0 else 2
        k += 1
    th2 = np.zeros(n, dtype=np.int64)
    th2[::2] = th[: (n + 1) // 2]
    X = mul(th, th, m)
    Z = mul(th2, th2, m)
    # cross-check the eta identity X = eta(2z)^10 / (eta(z)^4 eta(4z)^4)
    assert np.array_equal(X, eta_series({2: 10, 1: -4, 4: -4}, n, m))
    Y = (X - Z) % m
    C = mul(mul(X, Z, m), mul(Y, (X - 2 * Z) % m, m), m)
    return [mul(C, mul(power(X, 11 - i, m), power(Y, i, m), m), m) for i in range(12)]


def basis(p: int, R: int, n: int, m: int) -> list[list[np.ndarray]]:
    """e[r-1][i] = B^{1+2a r} Delta^{r-1} H_i, r = 1..R, as series mod m."""
    mu, N, b, a, d, _ = ROWS[p]
    Bs = eta_series({p: 1, 1: -p}, n, m)  # eta(pz)/eta(z)^p, q-order 0
    y = eta_series({p: 2 * a, 1: -2 * a}, n, m)  # (eta(pz)/eta(z))^{2a} = q + ...
    assert y[0] == 0 and y[1] == 1
    D = eta_series({1: 24}, n, m)
    assert np.array_equal(mul(D, power(Bs, 2 * a, m), m), y), "y != Delta B^{2a}"
    H = H_forms(p, n, m)
    first = [mul(power(Bs, 1 + 2 * a, m), h, m) for h in H]
    out = [first]
    for _ in range(R - 1):
        out.append([mul(y, e, m) for e in out[-1]])  # e_{r+1} = y e_r
    return out


# ---------- Lemma 6.1 exactly ----------


def check_modular_equation(p: int) -> list[str]:
    mu, N, b, a, d, _ = ROWS[p]
    extra = 15
    n = p * (p + extra) + 1

    # exact integer y via the same routines with a huge modulus is unsafe for int64; use python ints
    def emul(x, z):
        out = [0] * n
        for i, xi in enumerate(x):
            if xi:
                for j in range(n - i):
                    if z[j]:
                        out[i + j] += xi * z[j]
        return out

    def eeuler(t):
        e = [0] * n
        e[0] = 1
        for k in range(1, (n - 1) // t + 1):
            # multiply by (1 - q^{tk})
            for i in range(n - 1, t * k - 1, -1):
                e[i] -= e[i - t * k]
        return e

    def einv(x):
        out = [0] * n
        out[0] = Fraction(1, 1) if x[0] != 1 else 1
        for i in range(1, n):
            out[i] = -sum(x[j] * out[i - j] for j in range(1, i + 1))
        return out

    E1, Ep = eeuler(1), eeuler(p)
    base = emul(Ep, einv(E1))
    y = [0] * n
    yb = [1] + [0] * (n - 1)
    for _ in range(2 * a):
        yb = emul(yb, base)
    y[1:] = yb[: n - 1]  # q^{2a(p-1)/24} = q
    m_out = n // p  # precision of U-extracted series
    # power sums P_k = sum_j y^k((z+j)/p) = p * U_p(y^k)
    yk = [1] + [0] * (n - 1)
    Pk = []
    for k in range(1, p + 1):
        yk = emul(yk, y)
        Pk.append([p * yk[p * i] for i in range(m_out)])
    # Newton: i S_i = sum_{k=1}^{i} (-1)^{k-1} S_{i-k} P_k
    S = [[1] + [0] * (m_out - 1)]
    for i in range(1, p + 1):
        acc = [Fraction(0)] * m_out
        for k in range(1, i + 1):
            sgn = 1 if k % 2 else -1
            prod = [0] * m_out
            for u, su in enumerate(S[i - k]):
                if su:
                    for v in range(m_out - u):
                        prod[u + v] += su * Pk[k - 1][v]
            acc = [x + sgn * w for x, w in zip(acc, prod)]
        Si = [x / i for x in acc]
        assert all(x.denominator == 1 for x in Si), f"S_{i} not integral"
        S.append([int(x) for x in Si])
    msgs = []
    ypow = [[1] + [0] * (m_out - 1)]
    for t in range(1, m_out):
        ypow.append(
            [sum(ypow[-1][u] * y[v - u] for u in range(v + 1)) for v in range(m_out)]
        )
    for i in range(1, p + 1):
        rem = list(S[i])
        assert rem[0] == 0, f"S_{i} has constant term"
        coeffs = {}
        for t in range(1, m_out):
            c = rem[t]
            if c:
                coeffs[t] = c
                rem = [r - c * w for r, w in zip(rem, ypow[t])]
        degree = max(coeffs) if coeffs else 0
        # finiteness: polynomial degree must leave >= extra-1 checked coefficients beyond it
        assert degree <= p, f"S_{i}: degree {degree} > p, not finite to precision"
        for t, c in coeffs.items():
            v = vp(c, p, 60)
            assert v >= a * (t - 1), f"S_{i}: v_p(c_{t}) = {v} < {a * (t - 1)}"
        if i < p:
            assert coeffs.get(1, 0) % p == 0, f"S_{i}: p does not divide c_1"
        msgs.append(
            f"S_{i}: deg {degree}, min v_p(c_t)-a(t-1) = "
            f"{min(vp(c, p, 60) - a * (t - 1) for t, c in coeffs.items())}"
        )
    return msgs + [f"Lemma 6.1 exact check to q^{m_out - 1}, polynomial degrees <= p: PASS"]


# ---------- main certificate ----------


def run(p: int) -> bool:
    mu, N, b, a, d, rexp = ROWS[p]
    m3, m2 = p**3, p**2
    L = d * (p + 3)
    extra = 2 * d
    n = p * (L + extra) + 1
    print(f"== p = {p}, mu = {mu}: d = {d}, L = {L}, series to q^{n - 1} ==")

    # C0: F from the eta quotient vs the paper's count
    nF = 4 * p * 4 * d + 2
    for mod in (m3, 10007):
        exps: dict[int, int] = {}
        for dl, r in rexp.items():
            exps[dl] = exps.get(dl, 0) + r
            exps[p * dl] = exps.get(p * dl, 0) - r
        s, o = eta_quotient(exps, nF, mod)
        assert o == 1, o
        Pn = P_counts(p, mu, nF, mod)
        assert np.array_equal(s[: nF - 1], Pn[: nF - 1]), f"C0 fails mod {mod}"
    print(f"C0  F = q sum P(n) q^n (eta quotient = product (1.1)) to q^{nF - 1}: PASS")
    P3 = P_counts(p, mu, nF, m3)

    # basis mod p^3
    E = basis(p, p + 3, n, m3)
    rows = [E[r][i] for r in range(p + 3) for i in range(d)]
    D = [[int(e[c]) for c in range(1, L + 1)] for e in rows]
    try:
        Dinv = inverse_mod(D, p, 3)
    except ValueError as exc:
        print(f"C1  D ({L}x{L}) invertible mod {p}: FAIL ({exc})")
        return False
    print(f"C1  D ({L}x{L}) invertible mod {p}: PASS")
    Dp = [[int(e[p * c]) for c in range(1, L + 1)] for e in rows[: p * d]]
    M = matmul(Dp, Dinv, m3)  # (p d) x L

    # C2: block valuations and (5.2)
    w = lambda r: r // 2
    ok = True
    table = []
    for r in range(1, p + 1):
        vals = []
        for s in range(1, p + 4):
            blk = M[(r - 1) * d : r * d, (s - 1) * d : s * d]
            v = min(vp(int(x), p, 3) for x in blk.flat)
            vals.append(v)
            if (r, s) != (1, 1):
                need = 1 + w(s) - w(r)
                if need <= 3 and v < need:
                    ok = False
                    print(f"   (5.2) FAILS at r={r}, s={s}: v={v} < {need}")
                if need > 3:
                    assert s - r - 1 >= need, "(4.3) does not cover this cell"
        table.append(vals)
        print(f"    r={r:2d}: " + " ".join(str(v) for v in vals))
    print(f"C2  inequality (5.2) for r<=p, s<=p+3: {'PASS' if ok else 'FAIL'}")

    # C3: residual of U e_r on coefficients L+1..L+extra
    bad = 0
    for idx, e in enumerate(rows[: p * d]):
        for c in range(L + 1, L + extra + 1):
            lhs = int(e[p * c]) % m3
            rhs = sum(int(M[idx, j]) * int(rows[j][c]) for j in range(L)) % m3
            bad += lhs != rhs
    print(
        f"C3  residual of fitted U e_r on coefficients {L + 1}..{L + extra} mod p^3: "
        f"{'PASS' if bad == 0 else f'FAIL ({bad} mismatches)'}"
    )
    ok &= bad == 0

    # C4: A, and f's coordinates
    A = (M[:d, :d] % p).astype(np.int64)
    A2 = A.dot(A) % p
    if p == 13:
        ok_A = not A.any()
        print(f"C4a A = 0 mod 13: {'PASS' if ok_A else 'FAIL'}")
    else:
        ok_A = not A2.any()
        print(
            f"C4a A^2 = 0 mod 7 (A != 0: {bool(A.any())}): {'PASS' if ok_A else 'FAIL'}"
        )
    ok &= ok_A
    f = [
        int(P3[4 * p * j - 1]) % m2 for j in range(4 * d + 1)
    ]  # f[j] = P(4pj-1), j>=1
    D2 = [
        [int(E[r][i][c]) % m2 for c in range(1, 2 * d + 1)]
        for r in range(2)
        for i in range(d)
    ]
    D2inv = inverse_mod(D2, p, 2)
    coords = matmul([f[1 : 2 * d + 1]], D2inv, m2)[0]
    c1, c2 = [int(x) for x in coords[:d]], [int(x) for x in coords[d:]]
    ok_f = all(x % p == 0 for x in c1) and all(x == 0 for x in c2)
    v = [x // p for x in c1]
    vA = np.array(v, dtype=np.int64).dot(A) % p
    print(f"C4b f coordinates mod p^2: block1 = {c1}, block2 = {c2}")
    print(
        f"    v = {v}, v A = {vA.tolist()}: "
        f"{'PASS' if ok_f and not vA.any() else 'FAIL'}"
    )
    ok &= ok_f and not vA.any()
    badf = 0
    for c in range(2 * d + 1, 4 * d + 1):
        rhs = sum(int(coords[j]) * int(E[j // d][j % d][c]) for j in range(2 * d)) % m2
        badf += (f[c] - rhs) % m2 != 0
    print(
        f"C4c residual of f's two-block fit on coefficients {2 * d + 1}..{4 * d} mod p^2: "
        f"{'PASS' if badf == 0 else f'FAIL ({badf})'}"
    )
    ok &= badf == 0

    # C5: Lemma 6.1
    for line in check_modular_equation(p):
        print("C5  " + line)

    # C6: compare with the printed certificate
    printed_tab = printed_table(p)
    same_tab = printed_tab == table
    print(f"C6b valuation table agrees with program1_output.txt: {'PASS' if same_tab else 'FAIL'}")
    ok &= same_tab
    PA, Pv = PRINTED[p]
    same = np.array_equal(A, PA % p) and v == Pv
    print(
        f"C6  A and v agree with program1_output.txt: {'YES' if same else 'NO'}"
        + ("" if same or not np.array_equal(A.T, PA) else " (printed A is transposed)")
    )
    ok &= same

    # C7: exactness of the exponents for every k (leading block never vanishes mod p)
    M11 = M[:d, :d]
    vv = np.array(v, dtype=object)
    if p == 13:
        # p^{w_s} M_{s1} = 0 mod p^2 for s >= 2 (s > p has w_s >= 2); then u_{k+1} = u_k C
        cond = all(w(s) + table[s - 1][0] >= 2 for s in range(2, p + 1))
        Cm, factor, period = (M11 // p) % p, 1, 12
    else:
        # two steps mod p^2: M_{r1} A = 0 mod p for r = 2, 3; M_{rs} = 0 mod p for r = 2, 3, s >= 2;
        # M_{1s} = 0 mod p^2 for s >= 2; then u -> u C with C = M_11^2 / p
        cond = all(not (M[(r - 1) * d: r * d, :d].dot(A) % p).any() for r in (2, 3))
        cond &= all(min(table[r - 1][1:]) >= 1 for r in (2, 3)) and min(table[0][1:]) >= 2
        Cm, factor, period = (M11.dot(M11) // p) % p, 2, 1
    orbit = [vv % p]
    for _ in range(period):
        orbit.append(orbit[-1].dot(Cm) % p)
    exact = bool(cond) and all(u.any() for u in orbit) and np.array_equal(orbit[-1], factor * vv % p)
    print(f"C7  exact exponents: side conditions {bool(cond)}, v C^{period} = {factor} v mod {p}, "
          f"orbit never 0: {'PASS' if exact else 'FAIL'}")
    print("    orbit first entries:", [int(u[0]) for u in orbit])
    ok &= exact
    print(f"== p = {p}: {'PASS' if ok else 'FAIL'} ==\n")
    return ok


if __name__ == "__main__":
    ps = [int(x) for x in sys.argv[1:]] or [13, 7]
    results = [run(p) for p in ps]
    sys.exit(0 if all(results) else 1)
