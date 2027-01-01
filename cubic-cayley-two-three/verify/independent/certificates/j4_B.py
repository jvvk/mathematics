#!/usr/bin/env python3
"""J4 independent check, Theorem B (built from parts/B.tex text only).

1. Eligible-pair facts for A5 and SL(2,5).
2. The two base polygons in code/r2/witness.json.
3. The 2 x 252 switch records.
4. The four words in code/r2/words.txt.
"""

import json
import sys
from collections import Counter
from itertools import permutations
from pathlib import Path

if not __debug__:
    raise RuntimeError('Assertions must be enabled: run without -O')

CODE = Path(__file__).resolve().parents[2] / "r2"
FAIL: list[str] = []


def fail(msg: str) -> None:
    FAIL.append(msg)
    print("FAIL", msg)


# ---------- permutations: tuples of images, (pq)(x) = p(q(x)) ----------
def pmul(p, q):
    return tuple(p[q[x]] for x in range(len(q)))


def pinv(p):
    r = [0] * len(p)
    for i, x in enumerate(p):
        r[x] = i
    return tuple(r)


def cyc(n, *cycles):
    img = list(range(n))
    for c in cycles:
        for i, x in enumerate(c):
            img[x] = c[(i + 1) % len(c)]
    return tuple(img)


def sign(p):
    s, seen = 1, [False] * len(p)
    for i in range(len(p)):
        if not seen[i]:
            j, L = i, 0
            while not seen[j]:
                seen[j] = True
                j = p[j]
                L += 1
            if L % 2 == 0:
                s = -s
    return s


# ---------- 2x2 matrices mod 5 ----------
def mmul(A, B):
    return tuple(
        tuple(sum(A[i][k] * B[k][j] for k in range(2)) % 5 for j in range(2))
        for i in range(2)
    )


def minv(A):
    (a, b), (c, d) = A
    det = (a * d - b * c) % 5
    di = pow(det, -1, 5)
    return ((d * di % 5, -b * di % 5), (-c * di % 5, a * di % 5))


def closure(one, gens, mul):
    lst = [one]
    idx = {one: 0}
    i = 0
    while i < len(lst):
        for g in gens:
            y = mul(lst[i], g)
            if y not in idx:
                idx[y] = len(lst)
                lst.append(y)
        i += 1
    return lst, idx


def order(x, one, mul):
    y, k = x, 1
    while y != one:
        y = mul(y, x)
        k += 1
    return k


def eligible(lst, one, mul, inv):
    out = []
    for u in lst:
        ou = order(u, one, mul)
        for v in lst:
            if order(v, one, mul) != ou or order(mul(v, inv(u)), one, mul) != ou:
                continue
            if len(closure(one, (u, v), mul)[0]) == len(lst):
                out.append((u, v))
    return out


def group_facts():
    e5 = tuple(range(5))
    alpha = cyc(5, (0, 1), (2, 3))
    beta = cyc(5, (1, 2, 4))
    b2 = pmul(beta, beta)
    bp = [e5, beta, b2]
    T = [pmul(pmul(bp[j], alpha), bp[j]) for j in range(3)]
    u0 = pmul(T[1], pinv(T[0]))
    v0 = pmul(T[2], pinv(T[0]))
    F0, idx0 = closure(e5, T, pmul)
    print("F0 list size", len(F0))
    if len(F0) != 60 or any(sign(p) != 1 for p in F0):
        fail("F0 list is not A5")
    el0 = eligible(F0, e5, pmul, pinv)
    conj = {
        (pmul(pmul(s, u0), pinv(s)), pmul(pmul(s, v0), pinv(s)))
        for s in permutations(range(5))
    }
    print(
        "F0 eligible",
        len(el0),
        "S5 conjugates",
        len(conj),
        "orders",
        sorted({order(u, e5, pmul) for u, _ in el0}),
    )
    if (
        len(el0) != 120
        or set(el0) != conj
        or {order(u, e5, pmul) for u, _ in el0} != {5}
    ):
        fail("F0 eligible pairs")
    I = ((1, 0), (0, 1))
    U = ((4, 4), (0, 4))
    V = ((4, 0), (1, 4))
    F1, idx1 = closure(I, (U, V), mmul)
    dets = {(A[0][0] * A[1][1] - A[0][1] * A[1][0]) % 5 for A in F1}
    allsl = [
        ((a, b), (c, d))
        for a in range(5)
        for b in range(5)
        for c in range(5)
        for d in range(5)
        if (a * d - b * c) % 5 == 1
    ]
    print("F1 list size", len(F1), "SL2(5) count", len(allsl))
    if len(F1) != 120 or dets != {1} or set(F1) != set(allsl):
        fail("F1 list is not SL2(5)")
    # propagate pi
    pi = {I: e5}
    for g in F1:
        for G, img in ((U, u0), (V, v0)):
            y = mmul(g, G)
            t = pmul(pi[g], img)
            if y in pi and pi[y] != t:
                fail("pi inconsistent")
            pi.setdefault(y, t)
    if len(pi) != 120:
        fail("pi not total")
    for g in F1:
        for h in F1:
            if pi[mmul(g, h)] != pmul(pi[g], pi[h]):
                fail("pi not a homomorphism")
                break
    if set(pi.values()) != set(F0):
        fail("pi not onto")
    ker = [g for g in F1 if pi[g] == e5]
    if sorted(ker) != sorted([I, ((4, 0), (0, 4))]):
        fail(f"kernel {ker}")
    comms = list({mmul(mmul(x, y), minv(mmul(y, x))) for x in F1 for y in F1})
    if len(closure(I, comms, mmul)[0]) != 120:
        fail("F1 not perfect")
    el1 = eligible(F1, I, mmul, minv)
    proj = [(pi[a], pi[b]) for a, b in el1]
    print(
        "F1 eligible",
        len(el1),
        "orders",
        sorted({order(u, I, mmul) for u, _ in el1}),
        "projections bijective",
        len(set(proj)) == len(proj) and set(proj) == set(el0),
    )
    if (
        len(el1) != 120
        or set(proj) != set(el0)
        or len(set(proj)) != 120
        or {order(u, I, mmul) for u, _ in el1} != {10}
    ):
        fail("F1 eligible pairs")
    if pi[U] != u0 or pi[V] != v0:
        fail("pi(U,V) != (u,v)")
    return (F0, idx0, T, pmul), (F1, idx1, [I, U, V], mmul)


# ---------- base graph and polygon ----------
INC = [(0, 0), (1, 0), (0, 1)]


def base_graph(grp):
    lst, idx, T, mul = grp
    n = 2 * len(lst)
    nbr = {v: [] for v in range(n)}  # (neighbour, increment from v)
    for i, g in enumerate(lst):
        for c in range(3):
            b = 2 * idx[mul(g, T[c])] + 1
            nbr[2 * i].append((b, INC[c]))
            nbr[b].append((2 * i, (-INC[c][0], -INC[c][1])))
    return n, nbr


def solve_basis(vec, d, z):
    # vec = r d + b z, det(d,z) = d0 z1 - d1 z0 = 1
    det = d[0] * z[1] - d[1] * z[0]
    r = (vec[0] * z[1] - vec[1] * z[0]) // det
    b = (d[0] * vec[1] - d[1] * vec[0]) // det
    assert r * d[0] + b * z[0] == vec[0] and r * d[1] + b * z[1] == vec[1]
    return r, b


def polygon_data(n, nbr, P, z, d):
    if sorted(P) != list(range(n)) or P[0] != 0:
        fail("polygon not a permutation starting at 0")
        return None
    pos = {v: j for j, v in enumerate(P)}
    H = [(0, 0)]
    tot = (0, 0)
    used = set()
    for j in range(n):
        a, b = P[j], P[(j + 1) % n]
        inc = [i for (x, i) in nbr[a] if x == b]
        if len(inc) != 1:
            fail(f"polygon edge {a}-{b} not a unique edge")
            return None
        tot = (tot[0] + inc[0][0], tot[1] + inc[0][1])
        used.add((a, b))
        used.add((b, a))
        if j < n - 1:
            H.append(tot)
    if tot != z:
        fail(f"polygon total {tot} != z {z}")
    if d[0] * z[1] - d[1] * z[0] != 1:
        fail("det(d,z) != 1")
    chord = {}
    for j in range(n):
        a = P[j]
        cs = [(x, i) for (x, i) in nbr[a] if (a, x) not in used]
        if len(cs) != 1:
            fail("chord not unique")
            return None
        x, delta = cs[0]
        jp = pos[x]
        vec = (H[j][0] + delta[0] - H[jp][0], H[j][1] + delta[1] - H[jp][1])
        r, b = solve_basis(vec, d, z)
        chord[j] = (jp, r, b)
    print(f"polygon n={n} z={z} d={d} total ok={tot == z}")
    return chord


def check_records(n, chord, records):
    cnt = Counter()
    keys = Counter()
    nchords = 0
    for rec in records:
        mode, k, h, param, plist = rec
        ok, msg = one_record(n, chord, mode, k, h, param, plist)
        keys[(mode, k, h, param)] += 1
        if ok:
            cnt[mode] += 1
            nchords += len(plist)
        else:
            fail(f"n={n} record {mode},{k},{h},{param}: {msg}")
    req = set()
    req |= {("tile", kk, 7, 0) for kk in range(4, 14)}
    req |= {("roll", w, 14, s) for w in (2, 3) for s in range(-7, 8)}
    req |= {("fold", 2 * w, 8, w) for w in (2, 3)}
    full = [(w, m) for m in range(2, 7) for w in range(2, m + 1)] + [
        (w, m) for w in (2, 3) for m in range(7, 14)
    ]
    req |= {("full", w, m, s) for (w, m) in full for s in range(m)}
    if set(keys) != req or any(c != 1 for c in keys.values()):
        fail(
            f"n={n}: record keys differ from required set (missing {len(req - set(keys))}, extra {len(set(keys) - req)})"
        )
    print(
        f"n={n} records passing {sum(cnt.values())} of {len(records)} (paper 252) by mode {dict(cnt)} required keys {len(req)} chords {nchords}"
    )
    return sum(cnt.values())


def one_record(n, chord, mode, k, h, param, plist):
    nv = k * n * h
    full = mode == "full"
    w_ = k if mode in ("roll", "full") else None

    def mate(x):
        i, rem = divmod(x, n * h)
        t, j = divmod(rem, n)
        jp, r, b = chord[j]
        i2, t2 = i + r, t + b
        if mode in ("tile", "fold"):
            if not (0 <= i2 < k and 0 <= t2 < h):
                return None
        else:
            q, i2 = divmod(i2, w_)
            t2 += q * param
            if full:
                t2 %= h
            elif not (0 <= t2 < h):
                return None
        return i2 * n * h + t2 * n + jp

    # build circles
    adj = {v: set() for v in range(nv)}

    def link(a, b):
        adj[a].add(b)
        adj[b].add(a)

    L = n * h
    required = []
    if mode == "fold":
        w = param
        if k != 2 * w:
            return False, "fold k != 2w"
        for c in range(w):
            seq = [c * L + l for l in range(L)] + [(c + w) * L + l for l in range(L)]
            for a, b in zip(seq, seq[1:] + seq[:1]):
                link(a, b)
            required += [(c * L + L - 1, (c + w) * L), ((c + w) * L + L - 1, c * L)]
    else:
        for i in range(k):
            for l in range(L):
                link(i * L + l, i * L + (l + 1) % L)
            if not full:
                required.append((i * L + L - 1, i * L))
    if not plist:
        return False, "empty list"
    xs, us = [], []
    for idx, x in enumerate(plist):
        if not (0 <= x < nv) or x % 2:
            return False, f"x={x} not even/in range"
        u = mate(x)
        if u is None:
            return False, f"mate of {x} out of range"
        if u % 2 != 1:
            return False, "mate not odd"
        y = plist[(idx + 1) % len(plist)]
        iu, lu = divmod(u, L)
        iy, ly = divmod(y, L)
        if iu != iy:
            return False, f"u={u}, y={y} in different intervals"
        if abs(lu - ly) == 1 or full and abs(lu - ly) == L - 1:
            pass
        else:
            return False, f"u={u}, y={y} not consecutive"
        xs.append(x)
        us.append(u)
    allv = xs + us
    if len(set(allv)) != len(allv):
        return False, "x,u not distinct"
    for idx, x in enumerate(xs):
        u = us[idx]
        y = plist[(idx + 1) % len(plist)]
        if y not in adj[u]:
            return False, f"removed edge {u}-{y} absent"
        adj[u].discard(y)
        adj[y].discard(u)
    for idx, x in enumerate(xs):
        u = us[idx]
        if u in adj[x]:
            return False, f"inserted edge {x}-{u} not new"
        link(x, u)
    for a, b in required:
        if b not in adj[a]:
            return False, "artificial connection removed"
    if any(len(adj[v]) != 2 for v in range(nv)):
        return False, "degree != 2"
    seen = {0}
    stack = [0]
    while stack:
        v = stack.pop()
        for y in adj[v]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    if len(seen) != nv:
        return False, f"traversal reaches {len(seen)} of {nv}"
    return True, ""


# ---------- four words ----------
def four_words():
    e5 = tuple(range(5))
    alpha = cyc(5, (0, 1), (2, 3))
    beta = cyc(5, (1, 2, 4))
    cases = [
        (e5, e5),  # M = 1
        (alpha, e5),  # M = C2: r = alpha
        (e5, beta),  # M = C3: t = beta
        (alpha, cyc(5, (0, 1, 2))),  # M = A4
    ]
    words = [
        ln.split() for ln in (CODE / "words.txt").read_text().splitlines() if ln.strip()
    ]
    if len(words) != 4:
        fail("words.txt does not have four lines")
    want_len = [20, 40, 60, 240]
    for ci, ((r, t), (num, ln, word)) in enumerate(zip(cases, words)):
        mul = lambda p, q: (pmul(p[0], q[0]), pmul(p[1], q[1]))
        a = (alpha, r)
        b = (beta, t)
        one = (e5, e5)
        G, _ = closure(one, (a, b), mul)
        order_a, order_b = order(a, one, mul), order(b, one, mul)
        b2 = mul(b, b)
        bpow = [one, b, b2]
        steps = [mul(bpow[j], a) for j in range(3)]

        def canon(g):
            return min(
                (mul(g, bp) for bp in bpow), key=lambda x: (list(x[0]), list(x[1]))
            )

        cur = one
        seen = set()
        ok = True
        for ch in word:
            if cur in seen:
                ok = False
                break
            seen.add(cur)
            cur = canon(mul(cur, steps[int(ch)]))
        ok = (
            ok
            and cur == canon(one)
            and len(word) == want_len[ci] == int(ln)
            and len(G) == 3 * len(word)
        )
        ok = ok and order_a == 2 and order_b == 3
        print(
            f"word {num}: |G|={len(G)} length {len(word)} want {want_len[ci]} {'PASS' if ok else 'FAIL'}"
        )
        if not ok:
            fail(f"word {num}")


if __name__ == "__main__":
    g0, g1 = group_facts()
    data = json.loads((CODE / "witness.json").read_text())
    if len(data) != 2:
        fail("witness.json does not have two records")
    table = {120: ((1, -1), (0, -1)), 240: ((-1, 0), (0, 1))}
    for grp, rec in zip((g0, g1), data):
        P, records = rec
        n, nbr = base_graph(grp)
        z, d = table[n]
        if len(P) != n:
            fail("polygon length")
            continue
        chord = polygon_data(n, nbr, P, z, d)
        if chord is None:
            continue
        got = check_records(n, chord, records)
        if got != 252:
            fail(f"n={n}: {got} records pass, paper says 252")
    four_words()
    print("RESULT", "FAIL" if FAIL else "PASS", len(FAIL), "failures")
    sys.exit(1 if FAIL else 0)
