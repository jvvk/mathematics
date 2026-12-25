"""Reproduce every numeric claim in ../paper/arrow-32-1to3.tex. Self-contained; exits 0 only if every assertion holds.

    python3 -I verify_paper.py

Lemma numbers in this script follow the working proof: Lemma 1 = paper Lemma 2.1, Lemma 2 = 3.1,
Lemma 3 = 3.2, Lemma 4 = 3.3, Lemma 5 = 4.1; Theorem 2 = paper Theorem 1.2.
"""

from __future__ import annotations

import sys
from collections import Counter
from itertools import combinations, permutations
from math import comb, factorial, pi, sqrt

from sympy import Rational, diff, exp, expand, factor, nsolve, resultant, series, symbols

# ---------------------------------------------------------------- definitions (Zhou-Yu, Section 1)


def hat(p: tuple[int, ...]) -> dict[int, int]:
    """pi-hat = theta^{-1}(pi): cut before each left-to-right maximum, read each block as a cycle."""
    blocks: list[list[int]] = []
    mx = 0
    for v in p:
        if v > mx:
            blocks.append([v])
            mx = v
        else:
            blocks[-1].append(v)
    return {v: b[(i + 1) % len(b)] for b in blocks for i, v in enumerate(b)}


def contains_32_1to3(p: tuple[int, ...]) -> bool:
    """x1 < x2 < x3, x3 left of x2, pi-hat(x1) = x3."""
    pos, f = {v: i for i, v in enumerate(p)}, hat(p)
    for u, v in f.items():
        if v > u and any(pos[w] > pos[v] for w in range(u + 1, v)):
            return True
    return False


def contains_triple(p, nu, b, c) -> bool:
    """General (nu; b->c) for |nu| = 2, size 3, by the triple loop of the definition."""
    pos, f = {v: i for i, v in enumerate(p)}, hat(p)
    for X in combinations(range(1, len(p) + 1), 3):
        if pos[X[nu[0] - 1]] < pos[X[nu[1] - 1]] and f[X[b - 1]] == X[c - 1]:
            return True
    return False


def avoiders(n: int) -> list[tuple[int, ...]]:
    return [p for p in permutations(range(1, n + 1)) if not contains_32_1to3(p)]


# ---------------------------------------------------------------- Lemma 1


def lr_max(p) -> set[int]:
    out, mx = set(), 0
    for v in p:
        if v > mx:
            out.add(v)
            mx = v
    return out


def rl_min(p) -> list[int]:
    out, mn = [], len(p) + 1
    for v in reversed(p):
        if v < mn:
            out.append(v)
            mn = v
    return out[::-1]  # left to right


def lemma1(p) -> bool:
    pos, L = {v: i for i, v in enumerate(p)}, lr_max(p)
    for a, b in zip(p, p[1:]):  # rule (A)
        if a < b and b not in L and any(pos[w] > pos[b] for w in range(a + 1, b)):
            return False
    blocks: list[list[int]] = []
    for v in p:
        (blocks.append([v]) if v in L else blocks[-1].append(v))
    for blk in blocks:  # rule (B)
        M, last = blk[0], blk[-1]
        if len(blk) >= 2 and any(pos[w] > pos[M] for w in range(last + 1, M)):
            return False
    return True


# ---------------------------------------------------------------- Lemmas 2-4: labels and tree


def label(p) -> str:
    L = lr_max(p)
    return "".join("C" if v in L else "N" for v in rl_min(p))


def insert_min(p, g: int) -> tuple[int, ...]:
    q = [v + 1 for v in p]
    return tuple(q[:g] + [1] + q[g:])


def delete_min(p) -> tuple[int, ...]:
    return tuple(v - 1 for v in p if v != 1)


def rule_children(w: str) -> list[str]:
    out = ["C" + w]
    for j, t in enumerate(w):
        out.append("N" + (w[j:] if t == "N" else w[j + 1 :]))
    return out


def predicted_children(p) -> dict[int, str]:
    """Lemmas 3.2-3.3 by gap index: the front gap, the gap before each N-minimum, the gap after each cut point."""
    w, pos = label(p), {v: i for i, v in enumerate(p)}
    out = {0: "C" + w}
    for j, (v, t) in enumerate(zip(rl_min(p), w)):
        out[pos[v] if t == "N" else pos[v] + 1] = "N" + (w[j:] if t == "N" else w[j + 1 :])
    return out


def tree_counts(N: int) -> list[int]:
    level, out = Counter({"C": 1}), [1]
    for _ in range(N - 1):
        nxt: Counter = Counter()
        for w, k in level.items():
            for c in rule_children(w):
                nxt[c] += k
        level = nxt
        out.append(sum(level.values()))
    return out


# ---------------------------------------------------------------- Theorem 1 series


def lagrange(n: int) -> int:
    """(1/n)[t^(n-1)] (1-3t^2) g(t)^n (1-t)^(-n), g = 1+t-t^3, with g^n by the J.C.P. Miller recurrence."""
    m = n - 1
    g = {0: 1, 1: 1, 3: -1}
    G = [1] + [0] * m
    for k in range(1, m + 1):
        s = sum(((n + 1) * i - k) * gi * G[k - i] for i, gi in g.items() if 1 <= i <= k)
        assert s % k == 0
        G[k] = s // k
    q = [comb(n + j - 1, j) for j in range(m + 1)]
    pq = lambda d: sum(G[i] * q[d - i] for i in range(d + 1))
    c = pq(m) - 3 * (pq(m - 2) if m >= 2 else 0)
    assert c % n == 0
    return c // n


def explicit_sum(n: int) -> int:
    def S(top: int) -> int:
        tot = 0
        for k in range(top // 3 + 1):
            for i in range(top - 3 * k + 1):
                mm = top - i - 3 * k
                if i + k > n:
                    continue
                tot += (-1) ** k * factorial(n) // (factorial(i) * factorial(k) * factorial(n - i - k)) * comb(n + mm - 1, mm)
        return tot

    c = S(n - 1) - 3 * (S(n - 3) if n >= 3 else 0)
    assert c % n == 0
    return c // n


# ---------------------------------------------------------------- Theorem 2


def d(n: int) -> int:
    return sum((-1) ** k * factorial(n) // factorial(k) for k in range(n + 1))


def closed(j: int, N: int) -> int:
    return sum((-1) ** i * comb(j, i) * factorial(N + j - i) // factorial(N) for i in range(j + 1))


def zy31(n: int, m: int) -> int:  # Zhou-Yu Thm 3.1 summand
    return sum(comb(n - m, k) * comb(m + k - 1, n - m) * d(k) for k in range(n - m + 1))


def zy55(n: int, m: int) -> int:  # Zhou-Yu Thm 5.5 summand; m = n gives d_{n-1}
    if m == n:
        return d(n - 1)
    return sum(comb(m - 1, r) * comb(n - m + r - 1, r) * factorial(r) * d(m - 1 - r) for r in range(m))


def main() -> None:
    if not __debug__:
        sys.exit("run without -O: the checks are assert statements")
    out: list[str] = []
    say = lambda s: (out.append(s), print(s))

    # Zhou-Yu's worked example of theta^{-1}
    assert hat((2, 5, 3, 7, 1, 6, 4)) == dict(zip((1, 2, 3, 4, 5, 6, 7), (6, 2, 5, 7, 3, 4, 1)))

    # brute force from the definition
    BR = 9
    brute = [len(avoiders(n)) for n in range(1, BR + 1)]
    A_SEQ = [1, 2, 5, 15, 51, 190, 757, 3171, 13798, 61833]
    assert brute == A_SEQ[:BR], brute
    say(f"brute force n<=9: {brute}")

    # Lemma 1, Lemma 2 (closure under deleting 1), Lemmas 3-4 (insertion sites and labels), n <= 8
    for n in range(1, 9):
        for p in permutations(range(1, n + 1)):
            assert lemma1(p) == (not contains_32_1to3(p)), p
        av = set(avoiders(n))
        if n >= 2:
            assert all(delete_min(p) in set(avoiders(n - 1)) for p in av)
        if n <= 7:
            for s in av:
                kids = [insert_min(s, g) for g in range(n + 1)]
                good = sorted(label(k) for k in kids if not contains_32_1to3(k))
                assert good == sorted(rule_children(label(s))), (s, good)
                # gap by gap: Lemma 3.2 names the valid gaps, Lemma 3.3 the label each one gives
                actual = {g: label(k) for g, k in enumerate(kids) if not contains_32_1to3(k)}
                assert actual == predicted_children(s), (s, actual)
    say("Lemma 1 n<=8, Lemma 2 n<=8, Lemmas 3-4 n<=7: PASS")

    # worked example sigma = 1324
    s = (1, 3, 2, 4)
    assert not contains_32_1to3(s) and label(s) == "CNC" and rl_min(s) == [1, 2, 4]
    rows = []
    for g in range(5):
        k = insert_min(s, g)
        rows.append((g, k, not contains_32_1to3(k), label(k) if not contains_32_1to3(k) else "-"))
    say(f"example 1324 label CNC, children: {rows}")
    assert [r[2] for r in rows] == [True, True, True, False, True]
    assert [r[3] for r in rows] == ["CCNC", "NNC", "NNC", "-", "N"]
    assert rule_children("CNC") == ["CCNC", "NNC", "NNC", "N"]

    # first three levels of the tree, with their permutations
    lvl = {(1,): "C"}
    for n in (2, 3):
        new = {}
        for p in lvl:
            for g in range(n):
                k = insert_min(p, g)
                if not contains_32_1to3(k):
                    new[k] = label(k)
                    assert label(k) in rule_children(label(p))
        say(f"level {n}: {sorted(new.items())}")
        lvl = new
    assert sorted(lvl.values()) == sorted(["CCC", "NC", "N", "CN", "NN"])

    # tree counts, Lagrange/Burmann form, explicit double sum, to n = 20
    TN = 14
    tc = tree_counts(TN)
    lg = [lagrange(n) for n in range(1, 21)]
    ex = [explicit_sum(n) for n in range(1, 21)]
    assert tc == lg[:TN] and lg == ex and lg[:10] == A_SEQ
    assert lg[10:12] == [283603, 1325280]
    say(f"tree n<=14 = Lagrange = explicit sum n<=20: {lg[:12]}")

    # cubic, parametrisation, Lemma 5 system, second branch
    x, F, t, Zn = symbols("x F t Z_N")
    cubic = x**3 * F**3 + (1 - x) * (1 - 2 * x) * F**2 - (2 - 3 * x) * F + 1
    Fs = 1 + sum(c * x**k for k, c in enumerate(lg, start=1))
    res = expand(cubic.subs(F, Fs))
    assert all(res.coeff(x, k) == 0 for k in range(21))
    # parametrisation: x = t(1-t)/(1+t-t^3), F = 1+t-t^3 satisfy the cubic identically
    xp, Fp = t * (1 - t) / (1 + t - t**3), 1 + t - t**3
    assert expand(factor(cubic.subs({x: xp, F: Fp}))) == 0
    # Lemma 5: F = 1 + xF + x^2 F Z_N and x Z_N^2 - Z_N + F = 0 eliminate to the cubic
    r = resultant(F - 1 - x * F - x**2 * F * Zn, x * Zn**2 - Zn + F, Zn)
    q = factor(r / cubic)
    assert expand(q - x) == 0, q  # resultant = x * cubic
    say(f"Lemma 5 resultant / cubic = {q}")
    # second power-series branch with F(0) = 1
    b = [1, 2]
    for k in range(2, 8):  # solve coefficient by coefficient
        c = symbols("c")
        trial = sum(bi * x**i for i, bi in enumerate(b)) + c * x**k
        eq = expand(cubic.subs(F, trial)).coeff(x, k + 1)
        from sympy import solve

        sol = solve(eq, c)
        assert len(sol) == 1
        b.append(int(sol[0]))
    resb = expand(cubic.subs(F, sum(bi * x**i for i, bi in enumerate(b))))
    assert all(resb.coeff(x, k) == 0 for k in range(len(b)))
    assert b[:5] == [1, 2, 3, 1, -16]
    say(f"second branch: {b}")

    # asymptotics
    g = 1 + t - t**3
    phi = g / (1 - t)
    char = expand(factor((phi - t * diff(phi, t)) * (1 - t) ** 2))
    assert expand(char - (1 - 2 * t - t**2 + 2 * t**3 - t**4)) == 0
    phic = series(phi, t, 0, 8).removeO()
    assert [phic.coeff(t, k) for k in range(8)] == [1, 2, 2, 1, 1, 1, 1, 1]
    tau = nsolve(char, t, 0.47, prec=30)
    rho = tau * (1 - tau) / g.subs(t, tau)
    quart = 23 * x**4 + 30 * x**3 - 31 * x**2 + 10 * x - 1
    assert abs(quart.subs(x, rho)) < 1e-25
    # the quartic is (up to sign and a power of x) the discriminant of the cubic in F
    from sympy import discriminant

    disc = factor(discriminant(cubic, F))
    assert factor(disc / quart).is_polynomial(x) and not factor(disc / quart).has(F)
    say(f"discriminant of cubic in F = {disc}")
    dF = 1 - 3 * tau**2
    phi2 = diff(phi, t, 2).subs(t, tau)
    const = dF * (phi.subs(t, tau) / (2 * phi2)) ** 0.5 / sqrt(pi)
    say(f"tau={float(tau):.9f} rho={float(rho):.9f} 1/rho={float(1/rho):.7f} 1-3tau^2={float(dF):.6f} c={float(const):.6f}")
    trunc = lambda v, k: int(float(v) * 10**k) / 10**k  # digits as printed with "..." in the paper
    assert trunc(tau, 6) == 0.468989 and trunc(rho, 6) == 0.182334 and trunc(1 / rho, 5) == 5.48443
    assert trunc(dF, 3) == 0.340 and trunc(const, 4) == 0.0555
    # numerical check of a_n ~ c rho^{-n} n^{-3/2}
    for n in (250, 1000, 4000):
        from mpmath import mpf, mp
        mp.dps = 40
        ratio = float(mpf(lagrange(n)) * mpf(str(rho)) ** n * mpf(n) ** 1.5 / mpf(str(const)))
        say(f"n={n}: a_n / (c rho^-n n^-3/2) = {ratio:.6f}")
    assert abs(ratio - 1) < 1e-3

    # direct sums and avoiders starting with n
    def indecomposable(p):
        mx = 0
        for i, v in enumerate(p[:-1]):
            mx = max(mx, v)
            if mx == i + 1:
                return False
        return True

    ind = [sum(indecomposable(p) for p in avoiders(n)) for n in range(1, 9)]
    assert ind == [1, 1, 2, 6, 21, 81, 333, 1432]
    # F = 1/(1-G)
    Gs = sum(c * x**k for k, c in enumerate(ind, start=1))
    ser = series(1 / (1 - Gs), x, 0, 9).removeO()
    assert [ser.coeff(x, k) for k in range(1, 9)] == A_SEQ[:8]
    cat = lambda k: comb(2 * k, k) // (k + 1)
    starts = [sum(p[0] == n for p in avoiders(n)) for n in range(2, 10)]
    assert starts == [cat(n - 2) for n in range(2, 10)]
    say(f"indecomposables n<=8: {ind}; avoiders starting with n, n=2..9: {starts}")

    # Theorem 2: brute force refined by fixed point, n <= 9
    totals = []
    for n in range(1, 10):
        a, bb = [0] * (n + 1), [0] * (n + 1)
        for p in permutations(range(1, n + 1)):
            f = hat(p)
            fp = [v for v in p if f[v] == v]
            if not contains_triple(p, (1, 2), 3, 3):
                a[max(fp) if fp else 0] += 1
            if not contains_triple(p, (2, 3), 1, 1):
                bb[min(fp) if fp else 0] += 1
        assert a[0] == bb[0] == d(n)
        for m in range(1, n + 1):
            assert a[m] == bb[n + 1 - m] == closed(n - m, m - 1) == zy31(n, m) == zy55(n, n + 1 - m)
        totals.append(sum(a))
        assert sum(a) == d(n) + sum(closed(n - m, m - 1) for m in range(1, n + 1))
    assert totals == [1, 2, 5, 17, 75, 412, 2707, 20657, 179237]
    say(f"Theorem 2 brute force n<=9 totals: {totals}")
    # closed form = Zhou-Yu summands = GF coefficient, j, N <= 30 (summands) and <= 8 (GF)
    for j in range(31):
        for N in range(31):
            n = j + N + 1
            assert zy31(n, N + 1) == closed(j, N) == zy55(n, j + 1)
    z, y = symbols("z y")
    Gf = exp(-z) / (1 - y - z)
    for j in range(9):
        for N in range(9):
            c = Gf.diff(z, j).diff(y, N).subs({z: 0, y: 0}) / factorial(N)
            assert c == closed(j, N)
    # Codex's B-side form D(z) sum (y/(1-z))^N and A-side cycle form
    u = z / (1 - y)
    D = exp(-z) / (1 - z)
    assert (D / (1 - y / (1 - z)) - Gf).simplify() == 0
    assert ((1 / (1 - y)) * exp(y * u - u) / (1 - u) - Gf).simplify() == 0
    assert all(closed(0, N) == 1 for N in range(31)) and all(closed(j, 0) == d(j) for j in range(31))  # A(n,n)=1, A(n,1)=d_{n-1}
    say("Theorem 2 closed form = summands (j,N<=30) = GF (j,N<=8): PASS")

    # symmetries of the square, n = 4..7
    def rev(p): return p[::-1]
    def cmp(p): return tuple(len(p) + 1 - v for v in p)
    def inv(p):
        q = [0] * len(p)
        for k, v in enumerate(p):
            q[v - 1] = k + 1
        return tuple(q)
    ops = [lambda p: p, rev, cmp, lambda p: rev(cmp(p)), inv, lambda p: rev(inv(p)),
           lambda p: cmp(inv(p)), lambda p: rev(cmp(inv(p)))]
    for n in range(4, 8):
        P = list(permutations(range(1, n + 1)))
        SA = {p for p in P if not contains_triple(p, (1, 2), 3, 3)}
        SB = {p for p in P if not contains_triple(p, (2, 3), 1, 1)}
        assert len(SA) == len(SB) and not any({o(p) for p in SA} == SB for o in ops)
    say("no symmetry of the square maps one class to the other, n=4..7: PASS")
    print("ALL PAPER CLAIMS VERIFIED")


if __name__ == "__main__":
    main()
