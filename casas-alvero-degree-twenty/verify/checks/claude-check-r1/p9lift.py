"""General Hensel-lift + E-test for PROOF9 Sections 5-6 (Claude's own design, 2026-12-12).
Series variable S with q = S^e (e = 1 normally, e = 2 for the ramified u = 10 case). Witness y_k = q * Z_k(S)."""
from math import comb
from itertools import product
from p9engine import Ser, A, Field
from p9_validate import CASES

def coeffs_S(Fd, m, J, Y):
    one = Ser.const(Fd, m, 1); b = {20: one, 19: -one}
    for k in range(18, 8, -1):
        y = one if k in J else Y.get(k, Ser(Fd, m))
        b[k] = -sum((comb(20 - k, i - k) * b[i] * y ** (i - k) for i in range(k + 1, 21)), Ser(Fd, m))
    return b

def E_S(Fd, m, J, Y):
    b = coeffs_S(Fd, m, J, Y); return sum((A[i] * b[i] for i in range(9, 19)), Ser.const(Fd, m, -1))

def Gt(Fd, m, J, Y, Z, q):
    """root equation, lambda eliminated through the root Z = 1 (y_9 = q)"""
    b = coeffs_S(Fd, m, J, Y)
    frac = (Ser.const(Fd, m, 20) - q * Z) * (Ser.const(Fd, m, 20) - q).inv()
    return sum((A[i] * b[i] * q ** (i - 9) * (Z ** (i - 9) - Z ** 10 * frac) for i in range(9, 19)), Ser(Fd, m))

def build(Fd, m, e, groups, coefs):
    """groups: list of (indices, residue, is_q); coefs[g] = list of correction coeffs (in S) for group g"""
    q = Ser(Fd, m, [Fd.el(0)] * e + [Fd.el(1)])
    Y, Zs = {}, []
    for g, (idx, z0, isq) in enumerate(groups):
        Z = Ser.const(Fd, m, 1) if isq else Ser(Fd, m, [z0] + coefs[g])
        Zs.append(Z)
        for i in idx: Y[i] = q * Z
    return Y, Zs, q

def lift(Fd, m, e, J, groups, base, levels):
    """Solve root equations order by order. base = S-order at which residues are fixed (e*(r-9)).
    Returns coefs or None if a Jacobian is singular / residual inconsistent."""
    G = [g for g, (idx, z0, isq) in enumerate(groups) if not isq]
    coefs = {g: [] for g in range(len(groups))}
    zero = Fd.el(0)
    Y, Zs, q = build(Fd, m, e, groups, {g: [zero] * levels for g in range(len(groups))})
    res0 = [Gt(Fd, m, J, Y, Zs[g], q) for g in G]
    for g, r_ in zip(G, res0):
        if any(r_.c[k] != 0 for k in range(base + 1)): return None, ("residue eq fails", g, r_.c[:base + 1])
    for lev in range(1, levels + 1):
        def resid(eps):
            cf = {g: coefs[g] + [eps.get(g, zero)] + [zero] * (levels - lev) for g in range(len(groups))}
            Y, Zs, q = build(Fd, m, e, groups, cf)
            return [Gt(Fd, m, J, Y, Zs[g], q).c[base + lev] for g in G]
        f0 = resid({})
        cols = []
        for g in G:
            fg = resid({g: Fd.el(1)}); cols.append([a - b for a, b in zip(fg, f0)])
        n = len(G)
        M = [[cols[j][i] for j in range(n)] + [-f0[i]] for i in range(n)]
        for c in range(n):  # Gaussian elimination
            p = next((r for r in range(c, n) if M[r][c] != 0), None)
            if p is None: return None, ("singular Jacobian at level", lev)
            M[c], M[p] = M[p], M[c]; inv = M[c][c] ** -1; M[c] = [x * inv for x in M[c]]
            for r in range(n):
                if r != c and M[r][c] != 0:
                    f = M[r][c]; M[r] = [x - f * y for x, y in zip(M[r], M[c])]
        sol = {G[i]: M[i][n] for i in range(n)}
        for g in range(len(groups)): coefs[g].append(sol.get(g, zero))
        chk = resid({})  # with the new coefficient appended the residual at this level must vanish
    # verify all root equations to order base+levels
    Y, Zs, q = build(Fd, m, e, groups, coefs)
    for g in G:
        r_ = Gt(Fd, m, J, Y, Zs[g], q)
        assert all(r_.c[k] == 0 for k in range(base + levels + 1)), (g, r_.c)
    return coefs, None

def E_after(Fd, m, e, J, groups, coefs):
    Y, Zs, q = build(Fd, m, e, groups, coefs); return E_S(Fd, m, J, Y)
