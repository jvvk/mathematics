"""The two (u,v) = (1,18) leaves at r = 11: changed parameter X = Z_10 - 18. Claude 2026-12-12."""
exec(open("s5c.py").read().split("\nfor k0, g1, g2 in comps:\n")[0])
import lift
from lift import lift_param, Eof, QSER
for k0, g1, g2 in comps:
    if k0 > 1: continue
    F0, u0, v0 = point_in(k0, g1, g2)
    if not (u0 == F0(1) and v0 == F0(18)): continue
    k1 = splitting(F0, flint.fq_default_poly_ctx(F0), evalH(F0, hc, {u: u0, v: v0}))
    F, uu, vv = point_in(k0 * k1, g1, g2); Hv = evalH(F, hc, {u: uu, v: vv})
    PR = flint.fq_default_poly_ctx(F); rts = PR(Hv).roots(); mult = {x: e for x, e in rts}
    print("H roots at (1,18):", sorted((str(x), e) for x, e in rts), " field degree", k0 * k1)
    R = [F(0)] + [x for x, e in rts if x != 0]; m0 = mult.get(F(0), 0)
    for n, (J, r) in enumerate(REST):
        if n not in (3, 9): continue
        lv, nn = search(J, 11, F, Hv, {8: F(1), 9: uu, 10: vv}, "r11")
        for d, a, w in lv:
            m = 12
            V, Ep = Epoly(J)
            # with q = c X^2, a witness at distance dist influences from X-order 2*dist; test E through X-order m-1
            extra = [k for k in V if k not in a and 2 * dist(J, k) <= m - 1]
            bad = []
            for vals in product(R, repeat=len(extra)):
                aa = dict(a); aa.update(zip(extra, vals))
                zr = [k for k in extra if aa[k] == 0]
                for ch in product(range(m0 + 1), repeat=len(zr)):
                    ww = dict(w); ww.update({k: c for k, c in zip(zr, ch) if c})
                    groups = {}
                    for k, x in aa.items():
                        if x == 0 and k not in ww: continue
                        key = ("w", ww[k]) if x == 0 else ("r", x)
                        assert x == 0 or mult[x] == 1
                        groups.setdefault(key, []).append(k)
                    classes = []; pk = None
                    for key, idx in groups.items():
                        kind = "pivot" if 8 in idx else "simple"
                        if 10 in idx: pk = len(classes)
                        classes.append((tuple(idx), F(1) if kind == "pivot" else aa[idx[0]], kind))
                    QSER.clear()
                    Z, qs, err = lift_param(F, m, J, 11, classes, pk)
                    if Z is None: bad.append(("FAIL", err)); QSER.clear(); continue
                    oq = qs.first(); e = Eof(F, m, J, 11, Z); ne = e.first(); QSER.clear()
                    ok = oq is not None and ne is not None and ne < oq * 8 and ne <= m - 1
                    if not ok: bad.append(("SURV", oq, ne, {k: str(x) for k, x in aa.items()}))
                    else: bad.append(("x", oq, ne))
            exc = [b for b in bad if b[0] == "x"]
            print("index", n, {k: str(x) for k, x in a.items()}, "branches", len(bad), "excluded", len(exc),
                  "ord_X(q) / first E order:", sorted({(b[1], b[2]) for b in exc}), "others:", [b for b in bad if b[0] != "x"][:3])
