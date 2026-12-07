"""Independent end-to-end check (Claude, 2026-12-07). Shares no code with the Codex check or earlier scripts.

Written against the working proof R2_PROOF.md; its numbering maps to the paper (paper/main.pdf) as follows:
  Theorem 1 = Thm 2.3; Lemma 2.1 = Lemma 3.1; Lemma T = Lemma 3.4; Lemma 9.1 = Lemma 10.1;
  Theorems 9.3, 9.4, 9.6, 9.8 = Theorems 10.3, 10.4, 10.6, 10.8; Section 10 = Section 11.
Exit status is 1 if any check fails, 0 otherwise.

Everything is built from the definitions of the paper's Sections 2 and 3:
  * tau_ij from the six-row table of Section 1.1 (fresh implementation);
  * Phi^- and Phi^+ from their definitions (covers by l_inv), the plus side NOT obtained by reversal;
  * K(y, R) by enumerating involutions x >= y and comparing cut ranks;
  * hat G by downward recursion from w0 with Lemma 2.1 (D hat G_v = hat G_{theta v} at a descent), starting from
    MMY's dominant product for w0; stability under I_N -> I_{N+1} is checked as a sanity test of that start.

Modes:
  python3 e2e.py poly N      Theorem 1 as exact polynomial identities, all y in I_{N-1} inside I_N, all marks.
  python3 e2e.py sets N      Lemma T rows (as used by Section 10) and Theorems 9.3, 9.4, 9.6, 9.8 as set
                             statements, all v in I_N.
"""

from __future__ import annotations

import sys

Perm = tuple[int, ...]  # 1-based values, position p -> u[p-1]


def involutions(N: int) -> list[Perm]:
    out: list[Perm] = []

    def rec(u: list[int], free: list[int]) -> None:
        if not free:
            out.append(tuple(u))
            return
        a = free[0]
        rest = free[1:]
        u[a - 1] = a
        rec(u, rest)
        for idx, b in enumerate(rest):
            u[a - 1], u[b - 1] = b, a
            rec(u, rest[:idx] + rest[idx + 1 :])
        u[a - 1] = 0

    rec([0] * N, list(range(1, N + 1)))
    return out


def length(u: Perm) -> int:
    n = len(u)
    return sum(1 for a in range(n) for b in range(a + 1, n) if u[a] > u[b])


def linv(u: Perm) -> int:
    kappa = sum(1 for i, x in enumerate(u, 1) if x > i)
    L = length(u) + kappa
    assert L % 2 == 0
    return L // 2


def ranks(u: Perm) -> tuple[tuple[int, ...], ...]:
    N = len(u)
    rows = []
    for p in range(N + 1):
        rows.append(tuple(sum(1 for s in range(p) if u[s] > q) for q in range(N + 1)))
    return tuple(rows)


def geq(Cx, Cy) -> bool:
    return all(a >= b for ra, rb in zip(Cx, Cy) for a, b in zip(ra, rb))


def supp(Cx, Cy) -> frozenset:
    return frozenset(
        (p, q)
        for p, (ra, rb) in enumerate(zip(Cx, Cy))
        for q, (a, b) in enumerate(zip(ra, rb))
        if a != b
    )


# ---------------------------------------------------------------- tau, from the table of Section 1.1
def tau(z: Perm, i: int, j: int) -> Perm:
    assert i < j
    A = sorted({i, j, z[i - 1], z[j - 1]})
    arcs = {(x, z[x - 1]) for x in A if z[x - 1] > x}
    fixed = {x for x in A if z[x - 1] == x}
    new_arcs = None
    if len(A) == 2:
        a, b = A
        if fixed == {a, b} and (i, j) == (a, b):
            new_arcs, new_fixed = [(a, b)], []
    elif len(A) == 3:
        a, b, c = A
        if arcs == {(a, b)} and fixed == {c} and (i, j) in {(b, c), (a, c)} or arcs == {(b, c)} and fixed == {a} and (i, j) in {(a, b), (a, c)}:
            new_arcs, new_fixed = [(a, c)], [b]
    elif len(A) == 4:
        a, b, c, d = A
        if arcs == {(a, b), (c, d)}:
            if (i, j) == (b, c):
                new_arcs, new_fixed = [(a, c), (b, d)], []
            elif (i, j) in {(a, c), (b, d), (a, d)}:
                new_arcs, new_fixed = [(a, d)], [b, c]
        elif arcs == {(a, c), (b, d)} and (i, j) in {(a, b), (c, d), (a, d)}:
            new_arcs, new_fixed = [(a, d), (b, c)], []
    if new_arcs is None:
        return z
    u = list(z)
    for x in new_fixed:
        u[x - 1] = x
    for p, q in new_arcs:
        u[p - 1], u[q - 1] = q, p
    return tuple(u)


def phi_minus(y: Perm, j: int, k: int) -> list[Perm]:
    L = linv(y)
    out = []
    for i in range(1, j):
        g = tau(y, i, j)
        if g != y and linv(g) == L + 1 and g not in out:
            out.append(g)
    return out


def phi_plus(y: Perm, j: int, k: int) -> list[Perm]:
    L = linv(y)
    out = []
    for l in range(k + 1, len(y) + 1):
        g = tau(y, k, l)
        if g != y and linv(g) == L + 1 and g not in out:
            out.append(g)
    return out


class World:
    def __init__(self, N: int):
        self.N = N
        self.inv = involutions(N)
        self.C = {u: ranks(u) for u in self.inv}
        self.L = {u: linv(u) for u in self.inv}

    def region(self, y: Perm, gens: list[Perm]) -> frozenset:
        R: set = set()
        for g in gens:
            R |= supp(self.C[g], self.C[y])
        return frozenset(R)

    def K(self, y: Perm, R: frozenset) -> list[Perm]:
        Cy = self.C[y]
        out = []
        for x in self.inv:
            Cx = self.C[x]
            if geq(Cx, Cy) and supp(Cx, Cy) <= R:
                out.append(x)
        return out

    def Kminus(self, y, j, k):
        return self.K(y, self.region(y, phi_minus(y, j, k)))

    def Kplus(self, y, j, k):
        return self.K(y, self.region(y, phi_plus(y, j, k)))


def marks(y: Perm):
    return [(j, y[j - 1]) for j in range(1, len(y) + 1) if y[j - 1] >= j]


def theta(u: Perm, d: int) -> Perm:
    s = lambda x: d + 1 if x == d else (d if x == d + 1 else x)
    v = list(u)
    if (u[d - 1], u[d]) in ((d, d + 1), (d + 1, d)):  # commutes with s: u maps {d, d+1} to itself
        return tuple(s(u[p - 1]) for p in range(1, len(u) + 1))  # s u
    return tuple(s(u[s(p) - 1]) for p in range(1, len(u) + 1))  # s u s


def desc(u: Perm, d: int) -> bool:
    return u[d - 1] > u[d]


# ---------------------------------------------------------------- polynomials
def poly_mode(N: int) -> int:
    import sympy as sp

    xs = sp.symbols(f"x1:{N + 1}")
    b = sp.Symbol("b")
    gens = (*xs, b)
    P = lambda e: sp.Poly(e, *gens, domain="ZZ")
    oplus = lambda f, g: f + g + b * f * g

    def D(f: sp.Poly, d: int) -> sp.Poly:
        xd, xe = xs[d - 1], xs[d]
        sf = sp.Poly(
            f.as_expr().subs({xd: xe, xe: xd}, simultaneous=True), *gens, domain="ZZ"
        )
        q, r = (f - sf).div(P(xd - xe))
        assert r.is_zero
        return -P(b) * f + P(1 + b * xd) * q

    def top(n: int):
        expr = sp.Integer(1)
        for i in range(1, n // 2 + 1):
            t = xs[i - 1]
            for h in range(i + 1, n - i + 1):
                t = t * oplus(xs[i - 1], xs[h - 1])
            expr *= t
        return P(sp.expand(expr))

    def all_G(n: int) -> dict:
        inv = sorted(involutions(n), key=lambda u: -linv(u))
        w0 = tuple(range(n, 0, -1))
        assert inv[0] == w0
        G = {w0: top(n)}
        for z in inv[1:]:
            d = next(d for d in range(1, n) if not desc(z, d))
            G[z] = D(G[theta(z, d)], d)
        return G

    G = all_G(N)
    # stability sanity check of the starting product: G computed in I_{N-1} equals G of z x 1 in I_N
    Gs = all_G(N - 1)
    bad = [z for z in Gs if Gs[z] != G[z + (N,)]]
    print(f"stability I_{N - 1} -> I_{N}: {len(Gs)} involutions, mismatches {len(bad)}")
    failed = len(bad)

    W = World(N)
    cases = fails = 0
    for y0 in involutions(N - 1):
        y = y0 + (N,)
        for j, k in marks(y0):
            Km, Kp = W.Kminus(y, j, k), W.Kplus(y, j, k)
            Sm = sum((P(b ** (W.L[v] - W.L[y])) * G[v] for v in Km), P(0))
            Sp = sum((P(b ** (W.L[v] - W.L[y])) * G[v] for v in Kp), P(0))
            F = (
                P(1 + b * xs[j - 1])
                if j == k
                else P(1 + b * oplus(xs[j - 1], xs[k - 1]))
            )
            cases += 1
            if F * Sm != Sp:
                fails += 1
                print("FAIL", y, j, k)
    print(f"Theorem 1, y in I_{N - 1} inside I_{N}: {cases} cases, {fails} failures")
    return failed + fails


# ---------------------------------------------------------------- set statements
def sets_mode(N: int) -> int:
    W = World(N)
    tally: dict[str, list[int]] = {}

    def rec(name: str, ok: bool, info=None) -> None:
        t = tally.setdefault(name, [0, 0])
        t[0] += 1
        if not ok:
            t[1] += 1
            if t[1] <= 3:
                print("FAIL", name, info)

    def TD(Kv, Kw, d) -> bool:
        S = set(Kv)
        if any(theta(u, d) not in S for u in Kv if not desc(u, d)):
            return False
        return {theta(u, d) for u in Kv if desc(u, d) and theta(u, d) not in S} == set(
            Kw
        )

    def TDb(Kv, Kw, d) -> bool:
        Dv = [u for u in Kv if desc(u, d)]
        return set(Dv) | {theta(u, d) for u in Dv} == set(Kw)

    for v in W.inv:
        for d in range(1, N):
            e = d + 1
            if not desc(v, d) or v[d - 1] == e:
                continue
            w = theta(v, d)
            s = lambda x: e if x == d else (d if x == e else x)
            for j, k in marks(v):
                jw, kw = sorted((s(j), s(k)))
                sides = {"minus": (phi_minus, W.Kminus), "plus": (phi_plus, W.Kplus)}
                for side, (phi, Kf) in sides.items():
                    Kv, Kw = Kf(v, j, k), Kf(w, jw, kw)
                    marked = {d, e} & {j, k}
                    if not marked:
                        nd = sum(1 for g in phi(v, j, k) if desc(g, d))
                        na = len(phi(v, j, k)) - nd
                        if na == 0 or nd == 1:
                            rec(
                                f"far {side} TD (all-desc or one desc)",
                                TD(Kv, Kw, d),
                                (v, d, j, k),
                            )
                        continue
                    dm = d in marked
                    want_b = (dm and side == "minus") or ((not dm) and side == "plus")
                    name = f"adj {'d' if dm else 'd+1'} marked {side} {'TDb' if want_b else 'TD'}"
                    rec(name, (TDb if want_b else TD)(Kv, Kw, d), (v, d, j, k))
                    if dm and side == "minus":
                        # Theorems 9.3, 9.4, 9.6, 9.8 directly
                        Cv, Cw = W.C[v], W.C[w]
                        J = supp(Cv, Cw)
                        G = phi_minus(v, j, k)
                        H = [g for g in G if desc(g, d)]
                        RH = W.region(v, H)
                        RG = W.region(v, G)
                        Rw = W.region(w, phi_minus(w, jw, kw))
                        rec("Thm 9.3 R(w) = R_H u J", Rw == RH | J, (v, d))
                        rec(
                            "Lemma 9.1 H = {g(d) > b}",
                            set(H) == {g for g in G if g[d - 1] > v[e - 1]},
                            (v, d),
                        )
                        rec(
                            "Thm 9.4 alpha",
                            all(theta(u, d) in set(Kw) for u in Kw if not desc(u, d)),
                            (v, d),
                        )
                        rec(
                            "Thm 9.6 b1", set(W.K(v, RH | J)) == set(W.K(v, RH)), (v, d)
                        )
                        rec(
                            "Thm 9.8 b2",
                            {x for x in W.K(v, RG) if desc(x, d)}
                            == {x for x in W.K(v, RH) if desc(x, d)},
                            (v, d),
                        )
    for name, (n, f) in sorted(tally.items()):
        print(f"{name:45s} {n:6d} cases  {f} failures")
    return sum(f for _, f in tally.values())


if __name__ == "__main__":
    mode, N = sys.argv[1], int(sys.argv[2])
    sys.exit(1 if {"poly": poly_mode, "sets": sets_mode}[mode](N) else 0)
