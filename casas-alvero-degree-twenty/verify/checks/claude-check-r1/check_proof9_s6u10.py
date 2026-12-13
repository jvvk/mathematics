"""PROOF9 Section 6.2: r = 11, u = 10 (double root of F; H(0;10) = 0). Ramified expansion q = S^2. Claude, 2026-12-12.
Witnesses: q-group (Z = 1 exact), U-group {10} with Z = 10 + c1 S + c2 S^2 + ..., others Z = x + d1 S + ...
Zero residue: branch exact zero / genuine root (0 is a simple root of H(z;10))."""
SURV: list = []  # survivors (referee fix round 2026-12-13)
import time
from itertools import product
from p9lift import *
exec(open("check_proof9_s1.py").read().split("# centroid sets at 19")[0])
def compat(n, groups, zeros):
    J = CASES[n]
    for c0, s in labels:
        if not all(s[i - 9] == (1 if c0 else 0) for i in J): continue
        if not all(s[i - 9] == 0 for i in zeros): continue
        if all(len({s[i - 9] for i in idx}) == 1 for idx in groups): return True
    return False
Fd = Field(20)          # contains GF(19^10) (roots of H(z;10)) and square roots of its elements
zero, one = Fd.el(0), Fd.el(1)
u = Fd.el(10)
Hc = [Fd.el(5) * (Fd.el(110) * u - Fd.el(55)), -Fd.el(150) * u, Fd.el(5)] + [zero] * 7
Hc.append(-(Hc[0] + Hc[1] + Hc[2]))
X = Fd.P.gen(); Hp = sum((c * X ** i for i, c in enumerate(Hc)), Fd.P(0))
rts = Hp.roots(); assert len(rts) == 10 and all(e == 1 for r_, e in rts)
R = [r_ for r_, e in rts]; assert zero in R
print("H(z;10): 10 distinct roots, 0 among them; H_z(0;10) =", Hc[1])
e = 2; r = 11; base = e * (r - 9); m = base + 7
def model(J, spec, coefs):
    """spec: list of (indices, residue, kind) kind in {'q','U','x','zero'}; coefs[g] list (S^1, S^2, ...)"""
    q = Ser(Fd, m, [zero, zero, one]); Y = {}; Zs = []
    for g, (idx, z0, kind) in enumerate(spec):
        if kind == 'zero': Zs.append(None); continue
        Z = Ser.const(Fd, m, 1) if kind == 'q' else Ser(Fd, m, [z0] + coefs[g])
        Zs.append(Z)
        for i in idx: Y[i] = q * Z
    return Y, Zs, q
def residuals(J, spec, coefs, order):
    Y, Zs, q = model(J, spec, coefs)
    return {g: Gt(Fd, m, J, Y, Zs[g], q).c[order] for g, (idx, z0, k) in enumerate(spec) if k in ('U', 'x')}
def solve_level(J, spec, coefs, lev, order, unknown_groups):
    """unknowns: coefficient at S^lev for each g in unknown_groups; equations: residuals at `order` for those groups"""
    G = unknown_groups
    def f(eps):
        cf = {g: list(coefs[g]) for g in coefs}
        for g in G: cf[g][lev - 1] = eps.get(g, zero)
        rr = residuals(J, spec, cf, order); return [rr[g] for g in G]
    f0 = f({}); cols = []
    for g in G:
        fg = f({g: one}); cols.append([a - b for a, b in zip(fg, f0)])
    n = len(G); M = [[cols[j][i] for j in range(n)] + [-f0[i]] for i in range(n)]
    for c in range(n):
        p = next((rr for rr in range(c, n) if M[rr][c] != 0), None)
        if p is None: return False
        M[c], M[p] = M[p], M[c]; inv = M[c][c] ** -1; M[c] = [x * inv for x in M[c]]
        for rr in range(n):
            if rr != c and M[rr][c] != 0:
                fct = M[rr][c]; M[rr] = [x - fct * y for x, y in zip(M[rr], M[c])]
    for i, g in enumerate(G): coefs[g][lev - 1] = M[i][n]
    return True
def run_tuple(n, spec):
    J = CASES[n]; L = 6
    xs = [g for g, s in enumerate(spec) if s[2] == 'x']; ug = next(g for g, s in enumerate(spec) if s[2] == 'U')
    rr0 = residuals(J, spec, {g: [zero] * L for g in range(len(spec))}, base)
    assert all(v == 0 for v in rr0.values()), "residue equations fail"
    # U-group residual at order base+1 must vanish identically (double root); c1 enters quadratically at base+2
    def u_res(c1):
        cf = {g: [zero] * L for g in range(len(spec))}; cf[ug][0] = c1
        if xs: assert solve_level(J, spec, cf, 1, base + 1, xs)
        r1 = residuals(J, spec, cf, base + 1)[ug]
        if xs: assert solve_level(J, spec, cf, 2, base + 2, xs)
        return r1, residuals(J, spec, cf, base + 2)[ug], cf
    pts = [Fd.el(k) for k in range(5)]
    vals = [u_res(p) for p in pts]
    assert all(v[0] == 0 for v in vals), "order base+1 of U-equation not identically zero"
    # interpolate degree <= 4 polynomial in c1; require degree exactly 2
    import flint
    poly = Fd.P.interpolate(pts, [v[1] for v in vals]) if hasattr(Fd.P, 'interpolate') else None
    if poly is None:
        # Lagrange by hand
        poly = Fd.P(0); Xp = Fd.P.gen()
        for i, xi in enumerate(pts):
            term = Fd.P(vals[i][1])
            for j, xj in enumerate(pts):
                if j != i: term = term * (Xp - xj) * (xi - xj) ** -1
            poly = poly + term
    assert poly.degree() == 2, ("c1-equation not quadratic", poly)
    out = []
    for c1, mult in poly.roots():
        _, _, cf = u_res(c1)
        ok = True
        for lev in range(3, L):   # level lev for x-groups at order base+lev; U-group level lev-1 at the same order
            if not solve_level(J, spec, cf, lev, base + lev, xs + [ug]) if False else None: pass
            cf_try = cf
            # joint: x-groups level lev and U level lev-1
            G = xs + [ug]
            def f(eps):
                c2 = {g: list(cf[g]) for g in cf}
                for g in xs: c2[g][lev - 1] = eps.get(g, zero)
                c2[ug][lev - 2] = eps.get(ug, zero)
                rr = residuals(J, spec, c2, base + lev); return [rr[g] for g in G]
            f0 = f({}); cols = []
            for g in G:
                fg = f({g: one}); cols.append([a - b for a, b in zip(fg, f0)])
            nn = len(G); M = [[cols[j][i] for j in range(nn)] + [-f0[i]] for i in range(nn)]
            for c in range(nn):
                p = next((rr for rr in range(c, nn) if M[rr][c] != 0), None)
                if p is None: ok = False; break
                M[c], M[p] = M[p], M[c]; inv = M[c][c] ** -1; M[c] = [x * inv for x in M[c]]
                for rr in range(nn):
                    if rr != c and M[rr][c] != 0:
                        fct = M[rr][c]; M[rr] = [x - fct * y for x, y in zip(M[rr], M[c])]
            if not ok: break
            for i, g in enumerate(xs): cf[g][lev - 1] = M[i][nn]
            cf[ug][lev - 2] = M[len(xs)][nn]
        if not ok: out.append(("singular", str(c1))); continue
        Y, Zs, q = model(J, spec, cf)
        Ev = E_S(Fd, m, J, Y)
        out.append((Ev.val(), str(c1)))
    return poly, out
for n in (6, 7, 19):
    J = CASES[n]; free = [i for i in range(11, 19) if i not in J]
    Lf = {}
    for i in [9, 10] + free:
        c1 = E_S(Fd, 2, J, {i: Ser(Fd, 2, [zero, one])}).c[1]
        if c1 != 0: Lf[i] = c1
    Rz = R  # residues: roots of H(z;10) (0 included)
    cnt = 0; worst = None; t0 = time.time()
    for t in product(Rz, repeat=len(free)):
        zz = dict(zip(free, t)); zz[9] = one; zz[10] = u
        if sum((Lf[i] * zz[i] for i in Lf), zero) != 0: continue
        zidx = [i for i in free if zz[i] == 0]
        for mask in product((0, 1), repeat=len(zidx)):        # 1 = genuine root with residue 0
            exact0 = [i for i, mk in zip(zidx, mask) if mk == 0]
            grp = {}
            for i, v in zz.items():
                if i in exact0: continue
                grp.setdefault(str(v), []).append(i)
            groups = list(grp.values())
            if not compat(n, [sorted(g) for g in groups], exact0): continue
            spec = []
            for g in groups:
                g = sorted(g)
                kind = 'q' if 9 in g else 'U' if 10 in g else 'x'
                spec.append((g, zz[g[0]], kind))
            if any(k == 'q' and 10 in g for g, _, k in spec): continue   # residue 10 != 1, never
            cnt += 1
            poly, out = run_tuple(n, spec)
            vmin = min((v if v is not None else 99) for v, c in out) if out else None
            if worst is None or (vmin is not None and vmin > worst[0]): worst = (vmin, {i: str(v) for i, v in zz.items()}, exact0, str(poly))
            if any((v is None or v > 5) for v, c in out): print("  SURVIVOR", n, zz, exact0, out, flush=True); SURV.append(n)
    print(f"case {n}, u = 10: label-compatible tuples (with zero-branching): {cnt}; highest first-nonzero S-order of E: {worst[0] if worst else None} ({time.time()-t0:.0f}s)", flush=True)
    if worst: print("   e.g.", worst)
import sys
print("PASS" if not SURV else f"FAIL {SURV}"); sys.exit(0 if not SURV else 1)
