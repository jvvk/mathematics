"""Checks for Sections 12 and 13 (version 2): the decrease theorem, the base lemma, the two-star theorem, the
bijection of Theorem 13.13 with its weights, and Theorem 13.15 (MMY Conjecture 3.8) as polynomial identities.

Claude, 2026-12-08. Reuses only the rank and index-set helpers of ../claude-e2e/e2e.py (involutions, ranks, K^-);
shares no code with ../codex-bpd/. Keys are computed by Weigandt's inflation, not by pipe labels.
Exit status is 1 if any check fails, 0 otherwise.

  python3 -I bpd.py decrease N   Theorem 12.1 for every 1 != z in I_N, K^- computed in I_{N+1}
  python3 -I bpd.py base N       Proposition 13.10 for every 1 != z in I_{N-1} against every v in I_N
  python3 -I bpd.py twostar n    Theorem 13.9 on every y in S_n and admissible (p, q), raw rank fibres, and the
                                 explicit inverse of Steps 4-5 (I from the unused value e, then J)
  python3 -I bpd.py bij N        Theorem 13.13 for every A in S_N(z), 1 != z in I_{N-1}: ASM, key in K^-,
                                 corner rule, blank and upturn sets, bijectivity onto the union of S_N(v)
  python3 -I bpd.py poly N       Theorem 13.15: hat G_z == B_z for every z in I_N, exact in Z[beta][x]
  python3 -I bpd.py all n        every mode at size n; used by mutants_bpd.toml
"""

from __future__ import annotations

import itertools
import sys
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "claude-e2e"))
from e2e import World, involutions, linv

Perm = tuple[int, ...]
Mat = tuple[tuple[int, ...], ...]


# ------------------------------------------------------------------ permutations and the transition data
def rothe(w: Perm) -> list[tuple[int, int]]:
    inv = {w[i]: i + 1 for i in range(len(w))}
    return [
        (i, c) for i in range(1, len(w) + 1) for c in range(1, w[i - 1]) if inv[c] > i
    ]


def max_rothe(w: Perm):
    D = rothe(w)
    return max(D) if D else None


def eta(z: Perm) -> tuple[Perm, int, int, str]:
    """MMY Def. 2.18: y = eta(z), with (q, p) the maximal Rothe element."""
    q, p = max_rothe(z)
    pp, qq = z[p - 1], z[q - 1]
    y = list(z)
    if p == q:
        case = "A"
        y[q - 1], y[pp - 1] = q, pp
    elif qq == q:
        case = "B"
        y[p - 1], y[q - 1], y[pp - 1] = q, p, pp
    else:
        case = "C"
        y[p - 1], y[q - 1], y[qq - 1], y[pp - 1] = q, p, pp, qq
    return tuple(y), p, q, case


def Pmat(w: Perm) -> Mat:
    n = len(w)
    return tuple(tuple(int(w[i] == j + 1) for j in range(n)) for i in range(n))


def madd(X: Mat, Y: Mat, s: int = 1) -> Mat:
    return tuple(tuple(a + s * b for a, b in zip(r, t)) for r, t in zip(X, Y))


# ------------------------------------------------------------------ ASMs, tiles, keys
def is_asm(A: Mat) -> bool:
    for lines in (A, tuple(zip(*A))):
        for r in lines:
            s = 0
            for x in r:
                if x not in (-1, 0, 1):
                    return False
                s += x
                if s not in (0, 1):
                    return False
            if s != 1:
                return False
    return True


def sym_asms(n: int) -> list[Mat]:
    """All symmetric n x n ASMs: fill the upper triangle row by row, mirror, prune on partial sums."""
    out: list[Mat] = []
    A = [[0] * n for _ in range(n)]
    cells = [(i, j) for i in range(n) for j in range(i, n)]

    def ok_partial(i: int, j: int) -> bool:
        # row i prefix through column j, and column j prefix through row i (both filled by symmetry)
        s = sum(A[i][: j + 1])
        t = sum(A[k][j] for k in range(i + 1))
        return s in (0, 1) and t in (0, 1)

    def rec(idx: int) -> None:
        if idx == len(cells):
            M = tuple(map(tuple, A))
            if is_asm(M):
                out.append(M)
            return
        i, j = cells[idx]
        for x in (0, 1, -1):
            A[i][j] = A[j][i] = x
            if ok_partial(i, j) and ok_partial(j, i) and (j < n - 1 or sum(A[i]) == 1):
                rec(idx + 1)
        A[i][j] = A[j][i] = 0

    rec(0)
    return out


def tile(A: Mat, a: int, b: int) -> str:
    """Weigandt's Phi, 0-based position: 'R' elbow (+1), 'J' upturn (-1), '.' blank, '+', '-', '|'."""
    x = A[a][b]
    if x == 1:
        return "R"
    if x == -1:
        return "J"
    h = sum(A[a][:b])
    s = sum(A[i][b] for i in range(a + 1))
    return {(0, 0): ".", (1, 1): "+", (1, 0): "-", (0, 1): "|"}[(h, s)]


def pivots(A: Mat, a: int, b: int) -> list[tuple[int, int]]:
    """Weigandt pivots of (a, b), 0-based: 1-entries weakly NW whose rectangle to (a, b) has no other nonzero."""
    out = []
    for i in range(a + 1):
        for j in range(b + 1):
            if (i, j) == (a, b) or A[i][j] != 1:
                continue
            if all(
                A[r][c] == 0 or (r, c) in ((i, j), (a, b))
                for r in range(i, a + 1)
                for c in range(j, b + 1)
            ):
                out.append((i, j))
    return sorted(out)


def inflate(A: Mat, a: int, b: int) -> Mat:
    pv = pivots(A, a, b)
    k = len(pv)
    region = {
        (r, c)
        for l in range(k - 1)
        for r in range(pv[l][0], a + 1)
        for c in range(pv[l + 1][1], b + 1)
    }
    assert all(A[r][c] >= 0 for (r, c) in region if (r, c) != (a, b)), "not removable"
    M = [list(r) for r in A]
    for i, j in pv:
        M[i][j] = 0
    M[a][b] = 0
    for l in range(k - 1):
        M[pv[l][0]][pv[l + 1][1]] = 1
    return tuple(map(tuple, M))


def key(A: Mat) -> Perm:
    """Lascoux's key: inflate the leftmost -1 of the topmost row containing a -1, until none is left."""
    while True:
        neg = [(i, j) for i in range(len(A)) for j in range(len(A)) if A[i][j] == -1]
        if not neg:
            return tuple(r.index(1) + 1 for r in A)
        A = inflate(A, *min(neg))


# ------------------------------------------------------------------ free rises, cycles, rank fibres
def C(u: Perm) -> tuple[int, ...]:
    n = len(u)
    return tuple(
        sum(1 for s in range(a) if u[s] > b) for a in range(n + 1) for b in range(n + 1)
    )


def Afr(u: Perm, h: int) -> list[int]:
    return [
        i
        for i in range(1, h)
        if u[i - 1] < u[h - 1]
        and not any(u[i - 1] < u[t - 1] < u[h - 1] for t in range(i + 1, h))
    ]


def Hst(u: Perm, h: int) -> set[tuple[int, int]]:
    return {
        (a, b)
        for i in Afr(u, h)
        for a in range(i, h)
        for b in range(u[i - 1], u[h - 1])
    }


def cyc(u: Perm, h: int, I) -> Perm:
    """u c_I^(h), c = (h i_k ... i_1)."""
    if not I:
        return u
    seq = [h] + sorted(I, reverse=True)
    c = {a: b for a, b in zip(seq, seq[1:] + seq[:1])}
    return tuple(u[c.get(i, i) - 1] for i in range(1, len(u) + 1))


# ------------------------------------------------------------------ modes
def mode_decrease(N: int) -> int:
    W = World(N + 1)
    pairs = bad = 0
    for z0 in involutions(N):
        z = z0 + (N + 1,)
        if z == tuple(range(1, N + 2)):
            continue
        y, p, q, _ = eta(z)
        for v in W.Kminus(y, p, q):
            pairs += 1
            tail = all(v[r - 1] == y[r - 1] for r in range(q + 1, N + 2))
            inc = all(v[r - 1] < v[r] for r in range(q + 1, N + 1))
            m = max_rothe(v)
            if not (tail and inc and v[q - 1] <= p and (m is None or m < (q, p))):
                bad += 1
                print("FAIL decrease", z, v)
    print(
        f"decrease, z in I_{N} inside I_{N + 1}: {pairs} pairs (z, v), failures {bad}"
    )
    return bad


def mode_base(N: int) -> int:
    W = World(N)
    pairs = bad = 0
    for z in W.inv:
        if z[-1] != N or z == tuple(range(1, N + 1)):
            continue
        y, p, q, _ = eta(z)
        K = set(W.Kminus(y, p, q))
        Pz, Py = Pmat(z), Pmat(y)
        for v in W.inv:
            pairs += 1
            Bv = madd(madd(Pmat(v), Py, -1), Pz)
            good = is_asm(Bv) and key(Bv) == z
            if good != (v in K) or (good and (Bv[q - 1][p - 1] == 0) != (v == y)):
                bad += 1
                print("FAIL base", z, v)
    print(f"base lemma, z in I_{N - 1}, v in I_{N}: {pairs} pairs, failures {bad}")
    return bad


def mode_twostar(n: int) -> int:
    import numpy as np

    perms = list(itertools.permutations(range(1, n + 1)))
    CM = np.array([C(u) for u in perms], dtype=np.int16)
    idx = {(a, b): a * (n + 1) + b for a in range(n + 1) for b in range(n + 1)}
    cases = bad = inv_bad = members = 0
    for yi, y in enumerate(perms):
        Dall = CM - CM[yi]
        nonneg = (Dall >= 0).all(axis=1)
        for p in range(1, n + 1):
            for q in range(p + 1, n + 1):
                if not y[p - 1] > y[q - 1]:
                    continue
                cases += 1
                mask = np.ones((n + 1) ** 2, dtype=bool)
                for cell in Hst(y, p) | Hst(y, q):
                    mask[idx[cell]] = False
                ok = nonneg & ~(Dall[:, mask] != 0).any(axis=1)
                lhs = {perms[i] for i in np.nonzero(ok)[0]}
                rhs = set()
                for r in range(len(Afr(y, q)) + 1):
                    for I in itertools.combinations(Afr(y, q), r):
                        u = cyc(y, q, I)
                        Ap = Afr(u, p)
                        for s in range(len(Ap) + 1):
                            for J in itertools.combinations(Ap, s):
                                rhs.add(cyc(u, p, J))
                members += len(lhs)
                if lhs != rhs:
                    bad += 1
                    print("FAIL twostar", y, p, q)
                for v in lhs:  # the inverse of Steps 4-5
                    rem = (set(y[:p]) | {y[q - 1]}) - set(v[:p])
                    if len(rem) != 1:
                        inv_bad += 1
                        continue
                    e = rem.pop()
                    I = [
                        i
                        for i in Afr(y, q)
                        if v[i - 1] != y[i - 1] and (i > p or y[i - 1] >= e)
                    ]
                    u = cyc(y, q, I)
                    J = [j for j in range(1, p) if v[j - 1] != u[j - 1]]
                    if not set(J) <= set(Afr(u, p)) or cyc(u, p, J) != v:
                        inv_bad += 1
    print(
        f"two stars, S_{n}: {cases} cases, {members} fibre members, set failures {bad}, inverse failures {inv_bad}"
    )
    return bad + inv_bad


def lower_sets(A: Mat):
    n = len(A)
    bl = {(a, b) for a in range(n) for b in range(a + 1) if tile(A, a, b) == "."}
    up = {(a, b) for a in range(n) for b in range(a + 1) if A[a][b] == -1}
    return bl, up


def mode_bij(N: int) -> int:
    W = World(N)
    by_key: dict[Perm, list[Mat]] = defaultdict(list)
    for A in sym_asms(N):
        by_key[key(A)].append(A)
    maps = bad = 0
    for z in W.inv:
        if z[-1] != N or z == tuple(range(1, N + 1)):
            continue
        y, p, q, _ = eta(z)
        K = set(W.Kminus(y, p, q))
        R = madd(Pmat(y), Pmat(z), -1)
        c = (q - 1, p - 1)
        images = set()
        for A in by_key[z]:
            maps += 1
            T = madd(A, R)
            ok = is_asm(T) and T == tuple(zip(*T))
            v = key(T) if ok else None
            ok = (
                ok
                and v in K
                and A[c[0]][c[1]] in (0, -1)
                and ((v == y) == (A[c[0]][c[1]] == 0))
            )
            if ok:
                blA, upA = lower_sets(A)
                blT, upT = lower_sets(T)
                if A[c[0]][c[1]] == 0:
                    ok = blT == blA - {c} and upT == upA and c in blA
                else:
                    ok = blT == blA and upT == upA - {c} and c in upA
            if not ok:
                bad += 1
                print("FAIL bij", z, A)
            images.add(T)
        target = sum(len(by_key[v]) for v in K)
        if len(images) != len(by_key[z]) or len(images) != target:
            bad += 1
            print("FAIL bijectivity", z, len(by_key[z]), len(images), target)
    print(
        f"bijection, N = {N}: {sum(map(len, by_key.values()))} symmetric ASMs, {maps} maps, failures {bad}"
    )
    return bad


def mode_poly(N: int) -> int:
    import sympy as sp

    xs = sp.symbols(f"x1:{N + 1}")
    b = sp.Symbol("b")
    gens = (*xs, b)
    P = lambda e: sp.Poly(e, *gens, domain="ZZ")
    oplus = lambda f, g: f + g + b * f * g

    def D(f, d):
        xd, xe = xs[d - 1], xs[d]
        sf = sp.Poly(
            f.as_expr().subs({xd: xe, xe: xd}, simultaneous=True), *gens, domain="ZZ"
        )
        qt, r = (f - sf).div(P(xd - xe))
        assert r.is_zero
        return -P(b) * f + P(1 + b * xd) * qt

    def theta(u, d):
        s = lambda x: d + 1 if x == d else (d if x == d + 1 else x)
        if (u[d - 1], u[d]) in ((d, d + 1), (d + 1, d)):
            return tuple(s(u[i]) for i in range(len(u)))
        return tuple(s(u[s(i + 1) - 1]) for i in range(len(u)))

    top = sp.Integer(1)  # MMY's dominant product for w0
    for i in range(1, N // 2 + 1):
        t = xs[i - 1]
        for h in range(i + 1, N - i + 1):
            t *= oplus(xs[i - 1], xs[h - 1])
        top *= t
    inv = sorted(involutions(N), key=lambda u: -linv(u))
    G = {inv[0]: P(sp.expand(top))}
    for z in inv[1:]:
        d = next(d for d in range(1, N) if z[d - 1] < z[d])
        G[z] = D(G[theta(z, d)], d)

    xo = lambda a, c: xs[a - 1] if a == c else oplus(xs[a - 1], xs[c - 1])
    B: dict[Perm, sp.Expr] = defaultdict(lambda: sp.Integer(0))
    for A in sym_asms(N):
        z = key(A)
        bl, up = lower_sets(A)
        w = sp.Integer(1)
        for a, c in bl:
            w *= xo(c + 1, a + 1)
        for a, c in up:
            w *= 1 + b * xo(c + 1, a + 1)
        B[z] += b ** (len(bl) - linv(z)) * w
    bad = 0
    for z in inv:
        if P(sp.expand(B[z])) != G[z]:
            bad += 1
            print("FAIL poly", z)
    print(f"Theorem 13.15, I_{N}: {len(inv)} involutions, failures {bad}")
    return bad


def mode_all(n: int) -> int:
    """Every mode at size n: the quick run used by mutants_bpd.toml."""
    runs = ((mode_decrease, n), (mode_base, n), (mode_twostar, n), (mode_bij, n), (mode_poly, n))
    return sum(f(m) for f, m in runs)


if __name__ == "__main__":
    mode, n = sys.argv[1], int(sys.argv[2])
    fn = {
        "decrease": mode_decrease,
        "base": mode_base,
        "twostar": mode_twostar,
        "bij": mode_bij,
        "poly": mode_poly,
        "all": mode_all,
    }
    sys.exit(1 if fn[mode](n) else 0)
