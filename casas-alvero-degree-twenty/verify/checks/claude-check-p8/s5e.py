"""Later pivot (r = 11, x8 = 0, x9 = 1, x10 = 10): lift all leaves with W1 = y8/q, W2 the other small root,
X = Z10 - 10, q unknown. Claude 2026-12-12."""
exec(open("s5.py").read().split("t0 = time.time()")[0])
from lift import lift_later, Eof, QSER
hcb, Dvb, ab = Hcoef(11, {8: sp.Integer(0), 9: sp.Integer(1), 10: v})
F0 = flint.fq_default_ctx(P, 1); k1 = splitting(F0, flint.fq_default_poly_ctx(F0), evalH(F0, hcb, {v: F0(10)}))
F = flint.fq_default_ctx(P, k1); Hv = evalH(F, hcb, {v: F(10)})
PR = flint.fq_default_poly_ctx(F); rts = PR(Hv).roots(); mult = {x: e for x, e in rts}
print("later pivot H roots:", sorted((str(x), e) for x, e in rts))
R = [F(0)] + [x for x, e in rts if x != 0]
for n, (J, r) in enumerate(REST):
    if n not in (3, 9): continue
    lv, nn = search(J, 11, F, Hv, {8: F(0), 9: F(1), 10: F(10)}, "later", forcedW={8: 1})
    V, Ep = Epoly(J)
    for d, a, w in lv:
        m = 10
        extra = [k for k in V if k not in a and 2 * dist(J, k) <= m - 1]
        res = []
        for vals in product(R, repeat=len(extra)):
            aa = dict(a); aa.update(zip(extra, vals))
            zr = [k for k in extra if aa[k] == 0]
            for ch in product(range(3), repeat=len(zr)):
                ww = dict(w); ww.update({k: c for k, c in zip(zr, ch) if c})
                groups = {}
                for k, x in aa.items():
                    if x == 0 and k not in ww: continue
                    key = ("w", ww[k]) if x == 0 else ("r", x)
                    assert x == 0 or mult[x] == 1, "double nonzero residue"
                    groups.setdefault(key, []).append(k)
                classes = []; pk = None
                for key, idx in groups.items():
                    if 9 in idx: kind = "pivot"
                    elif key == ("w", 1): kind = "small1"
                    elif key == ("w", 2): kind = "small2"
                    else: kind = "simple"
                    if 10 in idx: pk = len(classes)
                    classes.append((tuple(idx), F(1) if kind == "pivot" else aa[idx[0]], kind))
                QSER.clear()
                Z, qs, err = lift_later(F, m, J, 11, classes, pk)
                if Z is None: res.append(("FAIL", err)); QSER.clear(); continue
                oq = qs.first(); e = Eof(F, m, J, 11, Z); ne = e.first(); QSER.clear()
                ok = oq is not None and ne is not None and ne < 8 * oq and ne <= m - 1
                res.append(("x", oq, ne) if ok else ("SURV", oq, ne, {k: str(x) for k, x in aa.items()}, ww))
        print("index", n, "d", d, {k: str(x) for k, x in a.items()}, w, "branches", len(res), "excluded",
              sum(1 for x in res if x[0] == "x"), sorted({x[1:3] for x in res if x[0] == "x"}), [x for x in res if x[0] != "x"][:2]); sys.stdout.flush()
