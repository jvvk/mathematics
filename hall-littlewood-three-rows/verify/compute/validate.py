"""Unit 2: validate the Kostka-Foulkes code and b(q,t) against classical facts and 17 selected formulas
and examples from BDHT arXiv 2610.41155 (sizes listed in validation.txt). Writes validation.json and validation.txt."""

from __future__ import annotations

import json
import os

import flint
import hl
from hl import CTX, Q, T, X

HERE = os.path.dirname(os.path.abspath(__file__))
NMAX_BIV = 12
results: list[dict] = []


def record(name: str, ok: bool, checked: int, detail: str = "") -> None:
    results.append({"check": name, "ok": ok, "instances": checked, "detail": detail})
    print(f"[{'PASS' if ok else 'FAIL'}] {name}: {checked} instances {detail}")


def load(n: int):
    d = json.load(open(os.path.join(HERE, "data", f"n{n:02d}.json")))
    parts = [tuple(p) for p in d["partitions"]]
    idx = {p: i for i, p in enumerate(parts)}
    K = [[flint.fmpz_poly(c) for c in row] for row in d["K"]]
    B1 = [[flint.fmpz_poly(c) for c in row] for row in d["b_t1_t"]]
    Bq = None
    if "b_qt" in d:
        Bq = [[hl.mpoly_from_dict(c) for c in row] for row in d["b_qt"]]
    return parts, idx, K, B1, Bq


def qint(m, var):
    return sum((var**i for i in range(m)), CTX.from_dict({}))


def qbinom(n, k, var):
    if k < 0 or k > n:
        return CTX.from_dict({})
    num = CTX.from_dict({(0, 0): 1})
    den = CTX.from_dict({(0, 0): 1})
    for i in range(k):
        num *= 1 - var ** (n - i)
        den *= 1 - var ** (i + 1)
    qq, r = divmod(num, den)
    assert r.is_zero()
    return qq


def tpoly_qint(m):
    return sum((X**i for i in range(m)), hl.ZERO)


zero = CTX.from_dict({})
one = CTX.from_dict({(0, 0): 1})

# V1 charge example (paper Sec 2.10, Figure 3)
Tfig = ((1, 1, 1, 2), (2, 2, 3), (3, 4, 5), (4, 5), (6,))
record(
    "charge of Figure 3 tableau = 6", hl.charge(Tfig) == 6, 1, f"got {hl.charge(Tfig)}"
)

# V2 classical n=4 table
parts, idx, K, B1, Bq = load(4)
table4 = {
    ((4,), (3, 1)): [0, 1],
    ((4,), (2, 2)): [0, 0, 1],
    ((4,), (2, 1, 1)): [0, 0, 0, 1],
    ((4,), (1, 1, 1, 1)): [0, 0, 0, 0, 0, 0, 1],
    ((3, 1), (2, 2)): [0, 1],
    ((3, 1), (2, 1, 1)): [0, 1, 1],
    ((3, 1), (1, 1, 1, 1)): [0, 0, 0, 1, 1, 1],
    ((2, 2), (2, 1, 1)): [0, 1],
    ((2, 2), (1, 1, 1, 1)): [0, 0, 1, 0, 1],
    ((2, 1, 1), (1, 1, 1, 1)): [0, 1, 1, 1],
}
ok = all(K[idx[l]][idx[m]] == flint.fmpz_poly(c) for (l, m), c in table4.items())
record("K(t) for n=4 equals the classical table", ok, len(table4))

# V3 structural: K_ll = 1, triangular, deg K_{lm} = n(m)-n(l), K_{l,1^n} = t^{n(l')}[n]!/prod[h]
cnt = 0
ok = True
for n in range(1, 15):
    parts, idx, K, B1, Bq = load(n)
    for i, l in enumerate(parts):
        ok &= K[i][i] == hl.ONE
        for j, m in enumerate(parts):
            cnt += 1
            if K[i][j] != 0:
                ok &= hl.dominates(l, m) and K[i][j].degree() == hl.n_stat(
                    m
                ) - hl.n_stat(l)
            else:
                ok &= not hl.dominates(l, m)
        # fake degree
        lc = hl.conjugate(l)
        num = hl.ONE
        for a in range(1, n + 1):
            num *= tpoly_qint(a)
        den = hl.ONE
        for r, row in enumerate(l):
            for c in range(row):
                h = (row - c - 1) + (lc[c] - r - 1) + 1
                den *= tpoly_qint(h)
        qq, rr = divmod(num, den)
        ok &= rr == 0 and K[i][idx[(1,) * n]] == qq * X ** hl.n_stat(lc)
record(
    "K_{ll}=1, dominance support, deg = n(mu)-n(lam), K_{lam,1^n} fake-degree formula, n<=14",
    ok,
    cnt,
)

# V4 b(1,t) = sum_T Macdonald psi_T(t)  (paper (1.7) / Theorem 2.3), independent check of K
cnt = 0
ok = True
for n in range(1, 11):
    parts, idx, K, B1, Bq = load(n)
    Kinv = hl.unitri_inverse(K)
    Bm = hl.b_specialised(Kinv, K, hl.ONE)
    acc = {}
    for m in parts:
        for tab in hl.ssyt_content(m):
            key = (hl.shape_of(tab), m)
            acc[key] = acc.get(key, hl.ZERO) + hl.macdonald_psi(tab)
    for i, l in enumerate(parts):
        for j, m in enumerate(parts):
            cnt += 1
            ok &= Bm[i][j] == acc.get((l, m), hl.ZERO)
record("b(1,t) = sum of Macdonald monomial weights psi_T(t), n<=10", ok, cnt)

# V5 b(q,0)=K(q), b(t,t)=I
cnt = 0
ok = True
for n in range(1, NMAX_BIV + 1):
    parts, idx, K, B1, Bq = load(n)
    for i in range(len(parts)):
        for j in range(len(parts)):
            cnt += 1
            ok &= Bq[i][j].subs({"t": 0}) == hl.to_mpoly_q(K[i][j])
            ok &= Bq[i][j].compose(T, T) == (one if i == j else zero)
record("b(q,0) = K(q) and b(t,t) = identity, n<=12", ok, cnt)

# V6 Theorem 5.1 single row
cnt = 0
ok = True
for n in range(1, NMAX_BIV + 1):
    parts, idx, K, B1, Bq = load(n)
    for j, m in enumerate(parts):
        ell = len(m)
        f = Q ** (hl.n_stat(m) - ell * (ell - 1) // 2)
        for i in range(1, ell):
            f *= Q**i - T
        cnt += 1
        ok &= Bq[idx[(n,)]][j] == f
record("Theorem 5.1 single-row product formula, n<=12", ok, cnt)

# V7 Example 6.3
parts, idx, K, B1, Bq = load(4)
ex = {
    (2, 2): Q - T,
    (2, 1, 1): (Q - T) * Q + (Q - T),
    (1, 1, 1, 1): (Q - T) * (Q**2 - T) * (1 + Q + Q**2 + T),
    (3, 1): one,
}
ok = all(Bq[idx[(3, 1)]][idx[m]] == v for m, v in ex.items())
record("Example 6.3, lambda=(3,1), all four mu", ok, 4)

# V8 Theorem 1.1 hook formula, n<=12
cnt = 0
ok = True
bad = []
for n in range(2, NMAX_BIV + 1):
    parts, idx, K, B1, Bq = load(n)
    acc = {}
    for m in parts:
        for tab in hl.ssyt_content(m):
            sh = hl.shape_of(tab)
            if hl.is_hook(sh) and sh[0] > 1:
                acc[(sh, m)] = acc.get((sh, m), zero) + hl.box_weight(tab, with_m=True)
    for l in parts:
        if not (hl.is_hook(l) and l[0] > 1):
            continue
        for m in parts:
            cnt += 1
            if Bq[idx[l]][idx[m]] != acc.get((l, m), zero):
                ok = False
                bad.append((l, m))
record(
    "Theorem 1.1 hook tableau formula (1.10), all hooks lam != 1^n, all mu, n<=12",
    ok,
    cnt,
    f"mismatches {bad[:5]}",
)

# V9 Proposition 6.12 C_{n,k}
cnt = 0
ok = True
for n in range(2, NMAX_BIV + 1):
    parts, idx, K, B1, Bq = load(n)
    for k in range(n - 1):
        g = one
        for i in range(1, n - k):
            g *= Q**i - T
        f = g * sum(
            (qbinom(n - 1 - i, n - k - 1, Q) * T**i for i in range(k + 1)), zero
        )
        cnt += 1
        ok &= Bq[idx[(n - k,) + (1,) * k]][idx[(1,) * n]] == f
record("Proposition 6.12 closed form for b_{(n-k,1^k),(1^n)}, n<=12", ok, cnt)

# V10 Lemma 7.1 two-column alternating formula
cnt = 0
ok = True
for N in range(1, NMAX_BIV + 1):
    parts, idx, K, B1, Bq = load(N)
    for r in range(N // 2 + 1):
        s = N - 2 * r
        f = zero
        for j in range(r + 1):
            D = qbinom(N, j, Q) - qbinom(N, j - 1, Q)
            f += (
                (-1) ** (r - j)
                * T ** ((r - j + 1) * (r - j) // 2)
                * D
                * qbinom(s + r - j, r - j, T)
            )
        cnt += 1
        ok &= Bq[idx[(2,) * r + (1,) * s]][idx[(1,) * N]] == f
record("Lemma 7.1 alternating formula for b_{(2^r 1^s),(1^N)}, N<=12", ok, cnt)


def col(n, mu):
    parts, idx, K, B1, Bq = load(n)
    return {l: Bq[idx[l]][idx[mu]] for l in parts}


def check_column(n, mu, expected):
    c = col(n, mu)
    good = all(c[l] == expected.get(l, zero) for l in c)
    return good


# V11 Proposition 8.1 and Remark 8.2
cnt = 0
ok = True
for k in range(2, 6):
    for n in range(k + 2, 13 - k + 1):
        if n + k > NMAX_BIV:
            continue
        parts, idx, K, B1, Bq = load(n + k)
        cnt += 1
        ok &= Bq[idx[(n, k)]][idx[(n - 1, k, 1)]] == (Q - T) ** 2 + (Q - T)
for k in range(2, 6):
    for n in range(k + 2, 12):
        if n + k + 1 > NMAX_BIV:
            continue
        parts, idx, K, B1, Bq = load(n + k + 1)
        v = Bq[idx[(n, k, 1)]][idx[(n - 1, k, 1, 1)]]
        cnt += 1
        if k >= 3:
            ok &= v == Q * (Q - T) ** 2 + (Q - T) ** 2 + Q * (Q - T) + (Q - T)
        else:
            ok &= v == (Q - T) * (Q**2 + 2 * Q - T**2 - T + 1)
record("Proposition 8.1 (1),(2) and Remark 8.2 (k=2 exception)", ok, cnt)

# V12 Proposition 8.4 full columns
cnt = 0
ok = True
for n in range(4, NMAX_BIV + 1):
    exp = {
        (n,): (Q**2 - T) * (Q - T),
        (n - 1, 1): (Q - T) * (Q + 1),
        (n - 2, 1, 1): one,
    }
    if n - 2 >= 2:
        exp[(n - 2, 2)] = Q - T
    cnt += 1
    ok &= check_column(n, (n - 2, 1, 1), exp)
ok1 = ok
for n in range(6, NMAX_BIV + 1):
    e3 = Q**2 + Q + 1
    exp = {
        (n,): (Q**3 - T) * (Q**2 - T) * (Q - T),
        (n - 1, 1): e3 * (Q**2 - T) * (Q - T),
        (n - 2, 2): e3 * (Q - T) ** 2,
        (n - 2, 1, 1): e3 * (Q - T),
        (n - 3, 3): (Q**2 - T) * (Q - T),
        (n - 3, 2, 1): (Q + T + 1) * (Q - T),
        (n - 3, 1, 1, 1): one,
    }
    cnt += 1
    ok &= check_column(n, (n - 3, 1, 1, 1), exp)
for n in range(3, NMAX_BIV - 2):
    exp = {
        (n + 3,): Q * (Q**2 - T) * (Q - T),
        (n + 2, 1): (Q**2 + Q - T) * (Q - T),
        (n + 1, 2): (Q - T + 1) * (Q - T),
        (n + 1, 1, 1): Q - T,
        (n, 3): Q - T,
        (n, 2, 1): one,
    }
    cnt += 1
    ok &= check_column(n + 3, (n, 2, 1), exp)
record("Proposition 8.4 (1),(2),(3): entire columns of b(q,t)", ok, cnt)

# V13 Theorem 9.1 full columns
cnt = 0
ok = True
for k in range(2, NMAX_BIV):
    for n in range(k + 1, NMAX_BIV):
        N = n + k + 1
        if N > NMAX_BIV:
            continue
        exp = {
            (N,): Q ** (k - 1) * (Q**2 - T) * (Q - T),
            (N - 1, 1): Q ** (k - 2) * (Q - T) * (Q**2 + Q - T),
            (n + 1, k): (Q - T) * (Q - T + 1),
            (n, k + 1): Q - T,
            (n, k, 1): one,
        }
        for j in range(2, k):
            exp[(N - j, j)] = Q ** (k - 1 - j) * (Q + 1) * (Q - T) ** 2
        for j in range(2, k + 1):
            exp[(N - j, j - 1, 1)] = Q ** (k - j) * (Q - T)
        cnt += 1
        ok &= check_column(N, (n, k, 1), exp)
record("Theorem 9.1: entire column mu=(n,k,1), n>=k+1>=3", ok, cnt)

# V14 Corollary 4.4 counterexample text: b_{(3,2),(2,2,1)}(q,1) = q^2-1, b_{(4,2),(3,2,1)}(q,1) = q^2-q
p5 = load(5)
p6 = load(6)
v1 = p5[4][p5[1][(3, 2)]][p5[1][(2, 2, 1)]].compose(Q, CTX.from_dict({(0, 0): 1}))
v2 = p6[4][p6[1][(4, 2)]][p6[1][(3, 2, 1)]].compose(Q, CTX.from_dict({(0, 0): 1}))
record(
    "Corollary 4.4 example: Q'_(221)|h_(32) = q^2-1, Q'_(321)|h_(42) = q^2-q",
    v1 == Q**2 - 1 and v2 == Q**2 - Q,
    2,
    f"got {v1}, {v2}",
)

# V15 Theorem 1.4 b(t+n,n) in Z>=0[t], n=0..5
cnt = 0
ok = True
for n in range(1, NMAX_BIV + 1):
    parts, idx, K, B1, Bq = load(n)
    for s in range(6):
        sc = CTX.from_dict({(0, 0): s})
        for i in range(len(parts)):
            for j in range(len(parts)):
                v = Bq[i][j].compose(T + sc, sc)
                cnt += 1
                ok &= all(c >= 0 for c in v.coeffs())
record("Theorem 1.4: b(t+m, m) has nonnegative coefficients, m=0..5, n<=12", ok, cnt)

# V16 Proposition 4.2 stability, Proposition 4.5 reductions
cnt = 0
ok = True
for n in range(1, NMAX_BIV):
    parts, idx, K, B1, Bq = load(n)
    P2 = load(n + 1)
    for l in parts:
        for m in parts:
            if hl.dominates(l, m) and m[0] > (l[1] if len(l) > 1 else 0):
                l2 = (l[0] + 1,) + l[1:]
                m2 = (m[0] + 1,) + m[1:]
                cnt += 1
                ok &= Bq[idx[l]][idx[m]] == P2[4][P2[1][l2]][P2[1][m2]]
record(
    "Proposition 4.2 stability b_{lam,mu} = b_{lam+(1),mu+(1)} when mu1 > lam2, n<=11",
    ok,
    cnt,
)

cache = {n: load(n) for n in range(0 + 1, NMAX_BIV + 1)}


def bget(l, m):
    l = tuple(x for x in l if x)
    m = tuple(x for x in m if x)
    if not l and not m:
        return one
    n = sum(l)
    if sum(m) != n:
        return None
    parts, idx, K, B1, Bq = cache[n]
    return Bq[idx[l]][idx[m]]


cnt = 0
ok = True
for n in range(2, 11):
    parts = cache[n][0]
    for l in parts:
        for m in parts:
            if not hl.dominates(l, m):
                continue
            L = max(len(l), len(m))
            lp = l + (0,) * (L - len(l))
            mp = m + (0,) * (L - len(m))
            for k in range(1, L):
                if sum(lp[:k]) == sum(mp[:k]):
                    cnt += 1
                    ok &= bget(l, m) == bget(lp[:k], mp[:k]) * bget(lp[k:], mp[k:])
            lc, mc = hl.conjugate(l), hl.conjugate(m)
            L = max(len(lc), len(mc))
            lp = lc + (0,) * (L - len(lc))
            mp = mc + (0,) * (L - len(mc))
            for k in range(1, L):
                if sum(lp[:k]) == sum(mp[:k]):
                    a = bget(
                        hl.conjugate(tuple(x for x in lp[:k] if x)),
                        hl.conjugate(tuple(x for x in mp[:k] if x)),
                    )
                    b = bget(
                        hl.conjugate(tuple(x for x in lp[k:] if x)),
                        hl.conjugate(tuple(x for x in mp[k:] if x)),
                    )
                    cnt += 1
                    ok &= bget(l, m) == a * b
            # complement in rectangle (M^k), M = max first part, k = max length
            M = max(l[0], m[0])
            kk = max(len(l), len(m))
            if M * kk - n >= 1 and M * kk - n <= NMAX_BIV:
                lp = l + (0,) * (kk - len(l))
                mp = m + (0,) * (kk - len(m))
                lcmp = tuple(sorted((M - x for x in lp), reverse=True))
                mcmp = tuple(sorted((M - x for x in mp), reverse=True))
                cnt += 1
                ok &= bget(l, m) == bget(lcmp, mcmp)
record(
    "Proposition 4.5 (1) row cut, (2) column cut, (3) rectangle complement, n<=10",
    ok,
    cnt,
)

json.dump(results, open(os.path.join(HERE, "validation.json"), "w"), indent=1)
with open(os.path.join(HERE, "validation.txt"), "w") as f:
    for r in results:
        f.write(
            f"[{'PASS' if r['ok'] else 'FAIL'}] {r['check']}: {r['instances']} instances {r['detail']}\n"
        )
ok_all = all(r["ok"] for r in results)
print("ALL PASS" if ok_all else "SOME FAIL")
raise SystemExit(0 if ok_all else 1)
