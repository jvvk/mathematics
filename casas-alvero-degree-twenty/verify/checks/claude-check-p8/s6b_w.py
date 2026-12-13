"""PROOF8 Section 6, unit centroid at 17: two-cluster lowest-weight elimination (Claude's own engine). 2026-12-12.
Witnesses off J at orders 8..16: zero cluster (y = q z, v = t = 1/(17-r)) or one cluster (y = 1 + delta, v = 1/2,
delta = sigma * delta0, sigma = +-1). E17 = f(1)/17 = sum_{8}^{16} A_i b_i - 57 (exact; b17 = -1, b18 = 1, b19 = -1).
Weights in units of 1/(2(17-r)): y -> 2, delta -> 17 - r. Contradiction when the lowest part (weight < 2(17-r))
is nonzero at the residues."""
from math import comb
from itertools import product
import json, sys, flint
D = json.load(open("s1.json")); KEPT = [(tuple(J), r) for J, r in D["kept"]]
LAB = [(c0, tuple(s)) for c0, s in D["labels"]]; LAB = [(c0, s) for c0, s in LAB if not (s[0] == 0 and s[1] == 0)]
REST = sorted([k for k in KEPT if k[1] not in (8, 9)], key=lambda k: (len(k[0]), k[0]))
p = 17; A = {i: comb(20, i) // 17 for i in range(8, 17)}
ROWS = {2: ['000011101', '011010100', '011010111', '100000110', '100001110', '101010111', '110010100', '110100100', '110110111', '111110111'],
        10: ['110110111', '111110111'], 11: ['000011101']}
def first_unit(I):
    Y = {k: (1 if k in I else 0) for k in range(8, 17)}
    b = {20: 1, 19: -1, 18: 1, 17: -1}
    for k in range(16, 7, -1): b[k] = -sum(comb(20 - k, i - k) * b[i] * Y[k] ** (i - k) for i in range(k + 1, 21))
    return next(i for i in range(8, 17) if b[i] % 17)
def Epoly(J, I, r, wmax):
    """variables: off-J orders 8..16; monomial = exponent tuple; weight cut at wmax"""
    V = [k for k in range(8, 17) if k not in J]; pos = {k: n for n, k in enumerate(V)}
    wt = [17 - r if k in I else 2 for k in V]
    def W(m): return sum(e * w for e, w in zip(m, wt))
    z0 = (0,) * len(V)
    def mulvar(poly, k, e):
        """multiply by y_k^e (zero cluster) or (1 + delta_k)^e (one cluster)"""
        out = {}
        n = pos[k]
        if k in I:
            for m, c in poly.items():
                for j in range(e + 1):
                    m2 = list(m); m2[n] += j; m2 = tuple(m2)
                    if W(m2) > wmax: continue
                    out[m2] = out.get(m2, 0) + c * comb(e, j)
        else:
            for m, c in poly.items():
                m2 = list(m); m2[n] += e; m2 = tuple(m2)
                if W(m2) > wmax: continue
                out[m2] = out.get(m2, 0) + c
        return out
    b = {20: {z0: 1}, 19: {z0: -1}, 18: {z0: 1}, 17: {z0: -1}}
    for k in range(16, 7, -1):
        acc = {}
        for i in range(k + 1, 21):
            term = b[i] if k in J else mulvar(b[i], k, i - k)
            for m, c in term.items(): acc[m] = acc.get(m, 0) - comb(20 - k, i - k) * c
        b[k] = {m: c for m, c in acc.items() if c}
    E = {z0: -57}
    for i in range(8, 17):
        for m, c in b[i].items(): E[m] = E.get(m, 0) + A[i] * c
    return V, wt, {m: c for m, c in E.items() if c % 17 or sum(m) == 0}
def roots_scaled(r):
    if r == 8: return [1] + [0] * 8 + [-1]
    if r == 9: return [-180, 3] + [0] * 7 + [177]
    raise ValueError(r)
for n, rows in ROWS.items():
    J = REST[n][0]
    labs = [(c0, s) for c0, s in LAB if all(s[i - 8] == c0 for i in J)]
    for bits in rows:
        I = [k for k, bt in zip(range(8, 17), bits) if bt == "1"]
        r = first_unit(I)
        print("index", n, "row", bits, "I", I, "r", r, "min I", min(I)); sys.stdout.flush()
        if r >= 12: print("   -> special row, handled separately"); continue
        assert r == min(I)
        wmax = 2 * (17 - r)
        V, wt, E = Epoly(J, I, r, wmax)
        assert E.get((0,) * len(V), 0) % 17 == 0
        Hc = roots_scaled(r)
        from math import lcm
        Rr = flint.fmpz_mod_poly_ctx(17)(Hc % 17 if False else [c % 17 for c in Hc])
        k = 1
        for g, e in Rr.factor()[1]: k = lcm(k, g.degree())
        F = flint.fq_default_ctx(17, k); PR = flint.fq_default_poly_ctx(F)
        rts = PR([F(c % 17) for c in Hc]).roots(); assert sum(e for _, e in rts) == 9 and all(e == 1 for _, e in rts)
        R = [F(0)] + [x for x, e in rts]
        zc = [kk for kk in V if kk not in I]; oc = [kk for kk in V if kk in I]
        pivot = 8 if r == 9 else None
        if r == 9: assert 8 in zc
        leaves = []; nodes = [0]; WSEEN = []
        def node(assign):
            nodes[0] += 1
            zeros = {kk for kk in zc if kk in assign and assign[kk] == 0}
            classes = {}
            for kk, x in assign.items():
                if kk in zc and x != 0: classes.setdefault(("z", x), []).append(kk)
                if kk in oc: classes.setdefault(("o", x), []).append(kk)
            cls = [c for c in classes.values() if len(c) > 1]
            # 5-adic compatibility (exact zeros, equal witnesses); one-cluster witnesses are units at 17, no zero
            if not any(all(s[i - 8] == 0 for i in zeros) and all(len({s[i - 8] for i in c}) == 1 for c in cls) for c0, s in labs): return
            rep = {i: c[0] for c in cls for i in c}
            E2 = {}
            for m, c in E.items():
                if any(m[j] and V[j] in zeros for j in range(len(V))): continue
                m2 = [0] * len(V)
                for j, e in enumerate(m):
                    if e: m2[V.index(rep.get(V[j], V[j]))] += e
                m2 = tuple(m2); E2[m2] = (E2.get(m2, 0) + c) % 17
            E2 = {m: c for m, c in E2.items() if c and sum(m)}
            if not E2: leaves.append(("all higher", dict(assign))); return
            w = min(sum(e * x for e, x in zip(m, wt)) for m in E2); WSEEN.append((w, len({sum(mm[j] for j in range(len(V)) if V[j] in I) for mm in E2 if sum(e * x for e, x in zip(mm, wt)) == w})))
            if w >= wmax: leaves.append(("weight >= 1", w)); return
            Pw = {m: c for m, c in E2.items() if sum(e * x for e, x in zip(m, wt)) == w}
            args = sorted({V[j] for m in Pw for j in range(len(V)) if m[j]})
            new = [a for a in args if a not in assign]
            def ev(a):
                tot = F(0)
                for m, c in Pw.items():
                    t = F(c)
                    for j, e in enumerate(m):
                        if e: t *= a[V[j]] ** e
                    tot += t
                return tot
            if not new:
                if ev(assign) != 0: return
                leaves.append((w, {kk: str(x) for kk, x in assign.items()})); return
            first_sign_free = not any(kk in oc for kk in assign)
            doms = []
            for j, a_ in enumerate(new):
                if a_ in oc: doms.append([F(1)] if (first_sign_free and a_ == min(x for x in new if x in oc)) else [F(1), F(-1)])
                else: doms.append(R)
            for vals in product(*doms):
                a = dict(assign); a.update(zip(new, vals))
                if ev(a) == 0: node(a)
        node({8: F(1)} if r == 9 else {})
        print("   r", r, "nodes", nodes[0], "leaves", leaves, "weights seen (w, #delta-degrees at w):", sorted(set(WSEEN))); sys.stdout.flush()
