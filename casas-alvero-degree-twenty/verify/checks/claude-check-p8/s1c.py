"""PROOF8 Section 1 'higher' leaves (r = 9): Claude's own S = q^(1/2) lift + E test. 2026-12-12."""
from itertools import product
from p8engine import Field, Epoly
from p8ser import Ser, E, G
import p8ser
Fd0 = Field(14)
class Fw:   # adapter: Ser expects Fd.el
    def __init__(s, F): s.F = F
    def el(s, n): return s.F.F(n % 19)
Fd = Fw(Fd0)
H9 = [12, 5] + [0] * 9 + [-17]
R = [Fd.el(0)] + [x for x, e in Fd0.roots(H9)]
mult = {x: e for x, e in Fd0.roots(H9)}
LEAVES = [((9, 10, 12, 13), 1, {8: 1, 11: 8, 18: 0}), ((9, 12, 13, 17), 2, {8: 1, 10: 6, 11: 1, 15: 1, 16: 1}),
 ((9, 11, 13, 14, 16), 1, {8: 1, 10: 6, 12: 8, 18: 6}), ((9, 12, 13, 17, 18), 2, {8: 1, 10: 6, 11: 1, 15: 8, 16: 1}),
 ((9, 12, 14, 15, 16), 1, {8: 1, 11: 6, 13: 8, 18: 8}), ((9, 12, 14, 15, 16), 1, {8: 1, 11: 8, 13: 1, 18: 8}),
 ((9, 10, 12, 13, 16, 18), 1, {8: 1, 11: 0, 15: 0, 17: 6}), ((9, 10, 12, 13, 16, 18), 1, {8: 1, 11: 0, 15: 1, 17: 8}),
 ((9, 10, 12, 13, 16, 18), 1, {8: 1, 11: 8, 15: 6, 17: 0}), ((9, 11, 13, 14, 15, 16), 1, {8: 1, 10: 8, 12: 1, 18: 8}),
 ((9, 11, 12, 13, 15, 16, 17), 1, {8: 1, 10: 6, 14: 6, 18: 8})]
m = 9
zero = Fd.el(0)
def lift(J, res, signs):
    """res: k -> residue (nonzero) for off-J k >= 9; signs: k -> +-1 for double-root labels.
    Returns dict k -> Ser Z_k solving G(Z_k) = 0 to S-order m-1, or None if inconsistent."""
    coef = {k: [z] + [zero] * (m - 1) for k, z in res.items()}
    def Zs(): return {k: Ser(Fd, m, c) for k, c in coef.items()}
    dbl = [k for k in res if mult[res[k]] > 1]
    # stage 1: double roots, solve S^2 coefficient quadratic in c1 (same c1^2 for all; sign per witness)
    if dbl:
        k0 = dbl[0]
        def g2(c):
            for k in dbl: coef[k][1] = c * signs[k]
            return G(Fd, m, J, Zs(), Zs()[k0]).c[2]
        v0, v1, vm = g2(zero), g2(Fd.el(1)), g2(Fd.el(-1))
        a2 = (v1 + vm) * Fd.el(2) ** -1 - v0; a1 = (v1 - vm) * Fd.el(2) ** -1
        assert a1 == 0 and a2 != 0, (a1, a2)
        kap = -v0 * a2 ** -1; assert kap != 0, "kappa = 0 (C(8) = 0)"
        x = Fd0.PR.gen(); rts = (x ** 2 - kap).roots()
        assert rts, "kappa not a square in GF(19^14)"
        c1 = rts[0][0]
        for k in dbl: coef[k][1] = c1 * signs[k]
    # stage 2: order by order linear solve for remaining coefficients
    for lev in range(1, m - 2):
        unk = [(k, lev + (1 if mult[res[k]] > 1 else 0)) for k in res]  # which coefficient index is solved at S-order lev+2 (simple: S^(lev)? )
        # simple root: G order j involves c_j via H'(z) c_j  -> solve c_lev from order lev (lev>=1; order lev+... )
        eqs = []
        for k in res:
            ordr = lev if mult[res[k]] == 1 else lev + 2
            idx = lev if mult[res[k]] == 1 else lev + 1
            if idx >= m: continue
            eqs.append((k, ordr, idx))
        def resid():
            Z = Zs(); return [G(Fd, m, J, Z, Z[k]).c[o] for k, o, i in eqs]
        f0 = resid(); cols = []
        for k, o, i in eqs:
            coef[k][i] += Fd.el(1); cols.append([a - b for a, b in zip(resid(), f0)]); coef[k][i] -= Fd.el(1)
        n = len(eqs)
        Mx = [[cols[j][r] for j in range(n)] + [-f0[r]] for r in range(n)]
        for c in range(n):
            p = next((r for r in range(c, n) if Mx[r][c] != 0), None)
            if p is None: return None
            Mx[c], Mx[p] = Mx[p], Mx[c]; iv = Mx[c][c] ** -1; Mx[c] = [v * iv for v in Mx[c]]
            for r in range(n):
                if r != c and Mx[r][c] != 0:
                    f = Mx[r][c]; Mx[r] = [v - f * w for v, w in zip(Mx[r], Mx[c])]
        for j, (k, o, i) in enumerate(eqs): coef[k][i] += Mx[j][n]
    Z = Zs()
    for k in res:
        g = G(Fd, m, J, Z, Z[k]).c
        assert all(g[o] == 0 for o in range(m - 2)), (k, g)
    return Z
for J, d, a in LEAVES:
    V, Ep = Epoly(J)
    assigned = {k: Fd.el(v) for k, v in a.items() if k != 8}
    free = sorted({V[n] for mono in Ep for n in range(len(V)) if mono[n] and sum(mono) <= d + 1} - set(a))
    worst = []
    for vals in product(R, repeat=len(free)):
        res = dict(assigned); res.update(zip(free, vals))
        nz = {k: z for k, z in res.items() if z != 0}
        dbl = [k for k in nz if mult[nz[k]] > 1]
        for sg in product((1, -1), repeat=len(dbl)):
            if dbl and sg[0] == -1: continue      # overall sign symmetry of the square root
            Z = lift(J, nz, dict(zip(dbl, sg)))
            if Z is None: worst.append(("singular", vals)); continue
            e = E(Fd, m, J, Z).c
            first = next((o for o in range(m) if e[o] != 0), None)
            assert first is None or first >= 2 * d, (J, first)
            if first is None or first > 2 * d + 2: worst.append((vals, sg, first))
    print(J, d, a, "free:", free, "branches surviving through S^(2d+2):", len(worst), worst[:3])
