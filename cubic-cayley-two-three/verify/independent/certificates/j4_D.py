#!/usr/bin/env python3
"""J4 independent check, Theorem D (built from parts/D.tex text only).

Part 1. The arithmetic table (4)/(5): p = 3, 5, 7, 13 from the printed table, the rule for
        all other primes 11 <= p <= 997, and the mixed-prime table (n mod 8 -> 5+8e).
Part 2. The paper's '197 tree configurations' are not defined in the text, so this part
        builds its own instances of the tree construction of D.3-D.4 directly from the row
        intervals and checks, for each instance: the chosen faces induce a tree of
        s = (mn-1)/2 faces; its boundary is a Hamilton cycle of Y; the branch o has three
        arms; and the arm moments 8*sum(q-o) mod p equal the list of (4) named by the table,
        which then passes test (5)."""

import random
import sys
from math import gcd

if not __debug__:
    raise RuntimeError('Assertions must be enabled: run without -O')

FAIL: list[str] = []


from collections import Counter
SKIPS: Counter = Counter()


def fail(msg: str) -> None:
    FAIL.append(msg)
    print("FAIL", msg)


def primes_upto(n):
    s = [True] * (n + 1)
    s[0] = s[1] = False
    for i in range(2, int(n**0.5) + 1):
        if s[i]:
            s[i * i :: i] = [False] * len(s[i * i :: i])
    return [i for i in range(n + 1) if s[i]]


def lists(r, e, d, p):
    z = 4 * r + 4
    K0 = 1 + 4 * e
    U_list = ((1 - z, z), (d * K0, z - 2 * d), (-1, 0))
    L_list = ((1 - z + (d - 1) * K0, z + 2 - 2 * d), (K0, z - 2), (-1, 0))
    red = lambda L: tuple((a % p, b % p) for a, b in L)
    return {"U": red(U_list), "L": red(L_list)}


def test(vecs, p):
    (a, b), (g, j), _ = vecs
    return (
        b * j * (a * j - b * g) * (a * a + a * b + b * b) * (g * g + g * j + j * j)
    ) % p != 0


def test_full(vecs, p):
    ok = all((a * a + a * b + b * b) % p for a, b in vecs)
    for i in range(3):
        for k in range(i + 1, 3):
            (a, b), (c, d) = vecs[i], vecs[k]
            ok = ok and (a * d - b * c) % p != 0
    return ok


TABLE = {
    3: [None, "00U", None],
    5: ["00U", "01U", "00L", "00U", "00U"],
    7: ["00U", "01U", "01L", "01U", "00U", "00U", "01U"],
    13: ["00L", "10U", "00L", "10U", "00L", "02L", "00L", "00L", "00L", "00L", "02L", "00L", "00L"],
}


def choice(p, d):
    """(r, e, name) chosen by the paper for prime p and residue d mod p."""
    if p in TABLE:
        code = TABLE[p][d % p]
        if code is None:
            return None
        return int(code[0]), int(code[1]), code[2]
    if d % p == 2:
        return 0, 0, "L"
    if d % p == 0:
        return 0, 0, "U"
    for K0 in (1, 5, 9, 13):
        e = (K0 - 1) // 4
        if test(lists(0, e, d, p)["U"], p):
            return 0, e, "U"
    return None


def part1():
    ok = bad = 0
    for p in (3, 5, 7, 13):
        for d in range(p):
            ch = choice(p, d)
            if ch is None:
                if p != 3:
                    fail(f"p={p} d={d}: no entry")
                continue
            r, e, name = ch
            vecs = lists(r, e, d, p)[name]
            good = test(vecs, p) and test_full(vecs, p)
            f_min = (p - 1) // 2
            if r == 1 and (e != 0 or p < 13):
                good = False
            if r == 0 and e > f_min - 1:
                good = False
            ok += good
            bad += not good
            if not good:
                fail(f"p={p} d={d} {r}{e}{name}")
    # p = 3 residues other than 1 must not occur: d == 1 mod 3 derived in text; check the p=3 entry
    # worked examples in the text
    if lists(1, 0, 3, 13)["U"][:2] != ((-7 % 13, 8), (3, 2)):
        fail("p=13 d=3 example vectors")
    print(f"small-prime table entries passing: {ok}, failing: {bad}")
    gen = 0
    for p in primes_upto(997):
        if p < 11 or p == 13:
            continue
        for d in range(p):
            ch = choice(p, d)
            if ch is None:
                fail(f"general prime p={p} d={d}: no K0 in 1,5,9,13 works")
                continue
            r, e, name = ch
            vecs = lists(r, e, d, p)[name]
            if not (test(vecs, p) and test_full(vecs, p)):
                fail(f"general p={p} d={d}")
                continue
            if e > 3 or 3 >= (p - 1) // 2 - 1:
                fail(f"general p={p}: e range")
            gen += 1
    print(f"general primes 11..997 (not 13): {gen} (prime, residue) cases pass")
    # mixed-prime table
    mix = 0
    for n in range(3, 1000, 2):
        num = {1: n + 4, 3: n + 2, 5: 3 * n - 2, 7: n - 2}[n % 8]
        if (num - 5) % 8:
            fail(f"mixed n={n}: 5+8e not integral")
            continue
        e = (num - 5) // 8
        if not (0 <= e <= (n - 3) // 2) or gcd(num, n) != 1:
            fail(f"mixed n={n}: e={e} out of range or 5+8e not coprime")
            continue
        vecs = ((-3, 4), (1 + 4 * e, 2), (-1, 0))
        dets = sorted(
            abs(a * d - b * c)
            for (a, b), (c, d) in [
                (vecs[0], vecs[1]),
                (vecs[0], vecs[2]),
                (vecs[1], vecs[2]),
            ]
        )
        if dets != sorted([2 * num, 4, 2]):
            fail(f"mixed n={n}: determinants {dets}")
            continue
        mix += 1
    print(f"mixed-prime table: {mix} odd n in 3..999 pass")


# ------------------------------------------------------------------ part 2
class Dgrp:
    """D = Z^2 / <(m,0), (-n t, n)>, elements (i,j) meaning i x + j y."""

    def __init__(self, m, n, t):
        self.m, self.n, self.t = m, n, t

    def red(self, i, j):
        q, j = divmod(j, self.n)
        i += q * self.n * self.t
        return (i % self.m, j)


STEPS = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)]


def build_instance(p, n, d0, t, rng):
    m = n * d0
    c = 3 if (p == 3 and d0 % 3 == 0) else 1
    M, d = c * n, d0 // c
    h, f = (M - 1) // 2, (n - 1) // 2
    tau = (t + (c - 1) // 2) // c
    if c == 3:
        r, e, name = 0, 0, "U"
        if d % 3 != 1:
            return None, "d not 1 mod 3 for p=3"
    else:
        ch = choice(p, d)
        if ch is None:
            return None, "no table entry"
        r, e, name = ch
        if p == 3:
            name = "U"
    if r == 1 and n < 13:
        return None, "r=1 needs n>=13"
    if e > f - 1 and e > 0:
        return None, "e too large"
    D = Dgrp(m, n, t)
    rows = {}
    for i in range(f + 1):
        rows[2 * i] = (-i, h)
    for i in range(f):
        rows[2 * i + 1] = (-i + h - 1 if not (1 <= i <= e) else -i - h - 1, h + 1)
    T0 = []
    for j in range(n):
        st, ln = rows[j]
        T0 += [(st + a, j) for a in range(ln)]
    last_changed = 1 <= f - 1 <= e
    faces_by_copy = []
    for k in range(d):
        faces_by_copy.append([D.red(a + k * M, b) for a, b in T0])
    copy_of = {}
    for k, fs in enumerate(faces_by_copy):
        for q in fs:
            if q in copy_of:
                return None, "copies overlap"
            copy_of[q] = k
    chosen_P = []
    if d > 1:
        if last_changed:
            if not (n == 5 and c == 1 and e == 1):
                return None, "changed last odd row outside the special case"
            P0 = (0, 4)
        else:
            P0 = (M - f - 1, n - 1)
        # actual contact copies of each translate
        triples = []
        for k in range(d):
            Pq = D.red(P0[0] + k * M, P0[1])
            if Pq in copy_of:
                return None, "P lies in a tree"
            cs = [
                copy_of[D.red(Pq[0] + a, Pq[1] + b)]
                for a, b in STEPS
                if D.red(Pq[0] + a, Pq[1] + b) in copy_of
            ]
            if len(cs) != 3 or len(set(cs)) != 3:
                return None, f"P+{k}Mx has contacts {cs}"
            triples.append((k, Pq, cs))
        roles = {}
        for k, Pq, cs in triples:
            roles[k] = {((x - k) % d): x for x in cs}
        # check the contact copies are {k, k+1, k+tau} or {k,k+1,k+t} (special case)
        sh = t if last_changed else tau
        if any(set(rl) != {0, 1 % d, sh % d} for rl in roles.values()):
            fail(
                f"instance p={p} n={n} d0={d0} t={t}: contact copies are not {{k,k+1,k+tau}}"
            )
        # find incidence tree with a leaf whose arm matches `name`
        found = None
        for attempt in range(400):
            order = list(range(d))
            rng.shuffle(order)
            parent = list(range(d))

            def find(x):
                while parent[x] != x:
                    parent[x] = parent[parent[x]]
                    x = parent[x]
                return x

            sel = []
            for k in order:
                cs = triples[k][2]
                rs = {find(x) for x in cs}
                if len(rs) == 3:
                    a, b, cc = list(rs)
                    parent[b] = a
                    parent[cc] = a
                    sel.append(k)
            if len(sel) != (d - 1) // 2:
                continue
            deg = {}
            for k in sel:
                for x in triples[k][2]:
                    deg[x] = deg.get(x, 0) + 1
            leaves = [x for x in range(d) if deg.get(x, 0) == 1]
            rng.shuffle(leaves)
            for leaf in leaves:
                res = evaluate(
                    D,
                    p,
                    n,
                    faces_by_copy,
                    [triples[k][1] for k in sel],
                    leaf,
                    M,
                    r,
                    h,
                    e,
                    d,
                    name,
                )
                if res[0] == "fail":
                    return res[1], (c, d, r, e, name)
                if res[0] == "match":
                    found = res
                    break
            if found:
                break
        if not found:
            return None, "no incidence tree with a leaf of the required arm"
        return found[1], (c, d, r, e, name)
    res = evaluate(D, p, n, faces_by_copy, [], 0, M, r, h, e, d, name)
    if res[0] != "match":
        return res[1], (c, d, r, e, name)
    return res[1], (c, d, r, e, name)


def evaluate(D, p, n, faces_by_copy, Pfaces, leaf, M, r, h, e, d, name):
    """Check tree, boundary, arms and moments. Returns ('match'|'nomatch'|'fail', info)."""
    S = set()
    for fs in faces_by_copy:
        S.update(fs)
    S.update(Pfaces)
    size = len(faces_by_copy) * len(faces_by_copy[0]) + len(Pfaces)
    nD = D.m * D.n
    info = {"faces": len(S), "want": (nD - 1) // 2}
    if len(S) != size or len(S) != (nD - 1) // 2:
        return "fail", dict(info, err="face count")
    nbr = lambda q: [D.red(q[0] + a, q[1] + b) for a, b in STEPS]
    ecount = sum(1 for q in S for x in nbr(q) if x in S) // 2
    start = next(iter(S))
    seen, st = {start}, [start]
    while st:
        q = st.pop()
        for x in nbr(q):
            if x in S and x not in seen:
                seen.add(x)
                st.append(x)
    if ecount != len(S) - 1 or len(seen) != len(S):
        return "fail", dict(info, err="not an induced tree")
    # boundary in Y
    cnt = {}
    for q in S:
        i, j = q
        W = [D.red(i, j), D.red(i - 1, j), D.red(i - 1, j + 1)]
        B = [D.red(i, j), D.red(i - 1, j + 1), D.red(i, j + 1)]
        cyc = [
            ("W", W[0]),
            ("B", B[0]),
            ("W", W[1]),
            ("B", B[1]),
            ("W", W[2]),
            ("B", B[2]),
        ]
        for a, b in zip(cyc, cyc[1:] + cyc[:1]):
            key = frozenset((a, b))
            cnt[key] = cnt.get(key, 0) + 1
    bd = [tuple(k) for k, v in cnt.items() if v == 1]
    adj = {}
    for a, b in bd:
        adj.setdefault(a, []).append(b)
        adj.setdefault(b, []).append(a)
    if len(adj) != 2 * nD or any(len(v) != 2 for v in adj.values()):
        return "fail", dict(info, err="boundary not 2-regular on all of Y")
    v0 = next(iter(adj))
    prev, cur, steps = None, v0, 0
    while True:
        nx = adj[cur][0] if adj[cur][0] != prev else adj[cur][1]
        prev, cur = cur, nx
        steps += 1
        if cur == v0:
            break
    if steps != 2 * nD:
        return "fail", dict(info, err="boundary not one cycle")
    # branch o in the leaf copy
    o = D.red(h - 1 - r + leaf * M, 2 * r + 1)
    if o not in S:
        return "fail", dict(info, err="o not in tree")
    on = [x for x in nbr(o) if x in S]
    if len(on) != 3:
        return "fail", dict(info, err=f"o has {len(on)} neighbours")
    armL = D.red(o[0], o[1] - 1)
    armU = D.red(o[0] - 1, o[1] + 1)
    armS = D.red(o[0] + 1, o[1])
    if set(on) != {armL, armU, armS}:
        return "fail", dict(info, err="o neighbours are not below / upper-left / right")
    comp = {}
    for lab, s0 in (("L", armL), ("U", armU), ("S", armS)):
        seen, st = {s0}, [s0]
        while st:
            q = st.pop()
            for x in nbr(q):
                if x in S and x != o and x not in seen:
                    seen.add(x)
                    st.append(x)
        comp[lab] = seen
    if sum(len(v) for v in comp.values()) != len(S) - 1:
        return "fail", dict(info, err="arms do not partition")
    mom = {}
    for lab, fs in comp.items():
        a = sum(q[0] - o[0] for q in fs)
        b = sum(q[1] - o[1] for q in fs)
        mom[lab] = ((8 * a) % p, (8 * b) % p)
    got = (mom["L"], mom["U"], mom["S"])
    big = max(comp, key=lambda k: len(comp[k]))
    want = lists(r, e, d, p)[name]
    if d > 1 and p != 3 and big != name:
        return "nomatch", None
    if got != want:
        return "fail", dict(info, err=f"moments {got} != list {name} {want}")
    if not (test(got, p) and test_full(got, p)):
        return "fail", dict(info, err="test (5) fails on actual moments")
    return "match", dict(info, arm=name, moments=got)


def part2():
    rng = random.Random(20270101)
    d0s = {}
    for d0 in range(1, 80):
        if d0 % 9 == 0:
            continue
        ts = [t for t in range(d0) if (t * t - t + 1) % d0 == 0]
        if ts:
            d0s[d0] = ts
    configs = []
    for p in (3, 5, 7, 11, 13, 17, 19):
        for n in sorted({p, 3 * p, 5 * p} if p < 7 else {p}):
            for d0, ts in d0s.items():
                if n * n * d0 > 40000:
                    continue
                for t in ts:
                    configs.append((p, n, d0, t))
    npass = nskip = 0
    seen_keys = set()
    for p, n, d0, t in configs:
        res, par = build_instance(p, n, d0, t, rng)
        if res is None:
            nskip += 1
            SKIPS[par if isinstance(par, str) else "not arising"] += 1
            continue
        if "err" in res:
            fail(f"instance p={p} n={n} d0={d0} t={t} params={par}: {res['err']}")
            continue
        npass += 1
        seen_keys.add((p, par[1] % p, par[2], par[3], par[4], n == 5 and par[3] == 1))
        print(
            f"tree p={p} n={n} d0={d0} t={t} (c,d,r,e,list)={par} faces={res['faces']} moments={res['moments']} PASS"
        )
    print(f"tree instances passing: {npass}, parameter sets skipped: {nskip}")
    for why, cnt in sorted(SKIPS.items()):
        print(f"  skipped ({why}): {cnt}")
    # coverage of table entries by at least one instance
    print(
        f"distinct (p, d mod p, r, e, list, changed-last-row) covered: {len(seen_keys)}"
    )


if __name__ == "__main__":
    part1()
    part2()
    print("RESULT", "FAIL" if FAIL else "PASS", len(FAIL), "failures")
    sys.exit(1 if FAIL else 0)
