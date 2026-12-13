"""Check 20 at 19 (r = 11, pivot 7, D != 0), the form chain on every entry (Claude 2026-12-13, own code).
For each label orbit (x8, x9, x10) = (u, v, w) with x10 != 0 (compparts_19_11.jsonl, and c20gen.out from msolve for
the generic pattern) work in K = F19[t]/(f), f the orbit polynomial. P = z H(z) over K.
If P is squarefree every label has a unique witness (label 0 = exact zero since H(0) != 0), so equal labels merge.
Index 3 (J = 11,13,16,18): F1 = 15w + 3X - Y + 2Z (X, Y, Z = x12, x15, x17 roots of P). Index 4 (J = 11,14,15,16):
F1 = w + 2X - 3Y (x13, x18). Index 10 (J = 11,12,15,16,17): F1 = 9w + 3X + 7Y (x14, x18).
Root sets are found without splitting P: R(X) = Res_Y(P(Y), G(X, Y)) by evaluation at deg + 1 points of K and Newton
interpolation, then gcd(P(X), R(X)); each linear factor X - x0 gives gcd(P(Y), G(x0, Y)).
After the forced merges the next forms are computed from engine.Epoly (not taken from NOTE_CORE).
Writes c20chain.jsonl (one line per entry; resumable)."""

import json
import os
import time

import flint
import sympy as sp
from engine import Epoly
from low7 import Hpoly, z

P_ = 19
SETS = {3: [11, 13, 16, 18], 4: [11, 14, 15, 16], 10: [11, 12, 15, 16, 17]}
x8s, x9s, x10s = sp.symbols("x8 x9 x10")
h, D, a = Hpoly(11, {7: sp.Integer(1), 8: x8s, 9: x9s, 10: x10s})
H = sp.expand(h - D * z**12)
Hco = [sp.Poly(sp.Poly(H, z).coeff_monomial(z**k), x8s, x9s, x10s) for k in range(13)]
Dpo = sp.Poly(D, x8s, x9s, x10s)
FORMS = {}
for idx, J in SETS.items():
    V, E = Epoly(J, 7)
    Y = {k: sp.Symbol(f"y{k}") for k in V}
    F = {}
    for mm, c in E.items():
        d = sum(mm)
        if 1 <= d <= 5:
            F[d] = F.get(d, 0) + c * sp.Mul(*[Y[V[n]] ** e for n, e in enumerate(mm)])
    FORMS[idx] = (V, Y, F)


def orbits():
    out = []
    for line in open("compparts_19_11.jsonl"):
        rec = json.loads(line)
        if rec["key"][2] == "0":
            continue
        for o in rec["orbits"]:
            out.append(
                dict(
                    src=rec["key"], poly=o["poly"], x8=o["x8"], x9=o["x9"], x10=o["x10"]
                )
            )
    s = open("c20gen.out").read().strip().rstrip(":")
    body = eval(s.replace("\n", ""))[1]
    par = body[5][1]
    elim = flint.nmod_poly(par[0][1], P_)
    dE = flint.nmod_poly(par[1][1], P_)
    params = par[2]
    _, fac = elim.factor()
    for f, _e in fac:
        xs = {}
        assert dE.degree() == 0
        cinv = pow(int(dE[0]), -1, P_)
        for name, prm in zip(("x8", "x9", "x10"), params[:3]):
            # msolve over F_p: x_i = -num_i(t) / c, c the constant in the second slot (checked: H(x_i) = 0 below)
            num = flint.nmod_poly(prm[0][1], P_)
            val = (-num * cinv) % f
            xs[name] = [int(t) for t in val.coeffs()] if val.degree() >= 0 else [0]
        out.append(
            dict(src=["v1", "v2", "v3"], poly=[int(t) for t in f.coeffs()], **xs)
        )
    return out


class Fld:
    def __init__(self, poly):
        f = flint.fmpz_mod_poly_ctx(P_)(poly)
        self.deg = f.degree()
        self.K = (
            flint.fq_default_ctx(P_, self.deg, "t", modulus=f)
            if self.deg > 1
            else flint.fq_default_ctx(P_, 1)
        )
        self.R = flint.fq_default_poly_ctx(self.K)
        g = self.K.gen() if self.deg > 1 else self.K(-poly[0] * pow(poly[1], -1, P_))
        self.g = g

    def el(self, coeffs):
        acc = self.K(0)
        for c in reversed(coeffs):
            acc = acc * self.g + self.K(c)
        return acc


def evpoly(Fd, poly, vals):
    acc = Fd.K(0)
    for mon, c in poly.terms():
        t = Fd.K(int(c) % P_)
        for v, e in zip(vals, mon):
            if e:
                t *= v**e
        acc += t
    return acc


def res(a, b, K):
    """resultant of a, b in K[Y]: Res(a, b) = (-1)^(da db) lc(b)^(da - dr) Res(b, a mod b)."""
    acc = K(1)
    while True:
        da, db = a.degree(), b.degree()
        if db < 0:
            return K(0)
        if db == 0:
            return acc * b.leading_coefficient() ** da
        r = a % b
        if r.degree() < 0:
            return K(0)
        acc = acc * b.leading_coefficient() ** (da - r.degree())
        if (da * db) % 2:
            acc = -acc
        a, b = b, r


def interp(Fd, xs, ys):
    """Newton interpolation over K."""
    n = len(xs)
    coef = list(ys)
    for j in range(1, n):
        for i in range(n - 1, j - 1, -1):
            coef[i] = (coef[i] - coef[i - 1]) / (xs[i] - xs[i - j])
    X = Fd.R.gen()
    p = Fd.R(coef[-1])
    for i in range(n - 2, -1, -1):
        p = p * (X - xs[i]) + coef[i]
    return p


def roots_of(Fd, Pp, G2, degX):
    """All (x0, [y...]) with P(x0) = 0 and P(y) = G2(x0, y) = 0, x0 in K. G2(xval) returns a K[Y] poly.
    Returns (list, extra) where extra lists nonlinear factors of gcd(P, R) (roots outside K)."""
    pts = []
    for n in range(degX + 1):  # distinct elements sum d_i g^i (base-19 digits of n), deg K >= 2
        e, k, acc = n, 0, Fd.K(0)
        while e:
            acc += Fd.K(e % 19) * Fd.g**k
            e //= 19
            k += 1
        pts.append(acc)
    assert (degX + 1) <= 19 ** Fd.deg
    assert len(set(str(p) for p in pts)) == len(pts), "interpolation points not distinct"
    vals = [res(Pp, G2(p), Fd.K) for p in pts]
    Rx = interp(Fd, pts, vals)
    g = Pp.gcd(Rx)
    sols, extra = [], []
    if g.degree() > 0:
        for fct, e in g.factor()[1]:
            if fct.degree() == 1:
                x0 = -fct.constant_coefficient() / fct.leading_coefficient()
                gy = Pp.gcd(G2(x0))
                ys = [
                    -q.constant_coefficient() / q.leading_coefficient()
                    for q, _ in gy.factor()[1]
                    if q.degree() == 1
                ]
                nl = [q.degree() for q, _ in gy.factor()[1] if q.degree() > 1]
                sols.append((x0, ys, nl))
            else:
                extra.append(fct.degree())
    return sols, extra


def run_entry(o):
    t0 = time.time()
    Fd = Fld(o["poly"])
    u, v, w = Fd.el(o["x8"]), Fd.el(o["x9"]), Fd.el(o["x10"])
    # the point lies on the low system: H(u) = H(v) = H(w) = 0 where nonzero, D != 0
    Hk = [evpoly(Fd, c, (u, v, w)) for c in Hco]
    Hp = Fd.R(Hk)
    for lab in (u, v, w):
        assert lab == 0 or Hp(lab) == 0
    assert evpoly(Fd, Dpo, (u, v, w)) != 0 and w != 0 and Hp(Fd.K(1)) == 0
    Pp = Hp * Fd.R.gen()
    sqf = Pp.gcd(Pp.derivative()).degree() == 0
    rec = dict(src=o["src"], deg=Fd.deg, H0=str(Hk[0] != 0), sqf=sqf)
    if not sqf:
        rec["verdict"] = "P not squarefree: lifting route"
        return rec
    if Fd.deg < 2:
        rec["verdict"] = "field too small for interpolation: splitting route"
        return rec
    X = Fd.R.gen()
    one = Fd.K(1)
    lab = {7: one, 8: u, 9: v, 10: w}
    out = {}
    for idx in (3, 4, 10):
        V, Y, F = FORMS[idx]
        steps = []
        if idx == 3:
            # Z = (Y - 15w - 3X)/2
            inv2 = Fd.K(pow(2, -1, P_))
            G2 = lambda x0: Pp.compose((X - 15 * w - 3 * x0) * inv2)
            sols, extra = roots_of(Fd, Pp, G2, 169)
        elif idx == 4:
            inv3 = Fd.K(pow(3, -1, P_))
            gg = Pp.gcd(Pp.compose((w + 2 * X) * inv3))
            sols = [
                (-q.constant_coefficient() / q.leading_coefficient(), None, [])
                for q, _ in gg.factor()[1]
                if q.degree() == 1
            ]
            extra = [q.degree() for q, _ in gg.factor()[1] if q.degree() > 1]
        else:
            inv7 = Fd.K(pow(7, -1, P_))
            gg = Pp.gcd(Pp.compose(-(9 * w + 3 * X) * inv7))
            sols = [
                (-q.constant_coefficient() / q.leading_coefficient(), None, [])
                for q, _ in gg.factor()[1]
                if q.degree() == 1
            ]
            extra = [q.degree() for q, _ in gg.factor()[1] if q.degree() > 1]
        diag_only = (
            not extra
            and all(
                s[0] == w and (s[1] is None or all(y == w for y in s[1])) and not s[2]
                for s in sols
            )
            and sols
        )
        steps.append(
            f"F1: solutions {'only the diagonal (all = w)' if diag_only else [(str(s[0]), [str(y) for y in (s[1] or [])], s[2]) for s in sols] + [('nonlinear', extra)]}"
        )
        if not diag_only:
            out[idx] = dict(steps=steps, verdict="UNDECIDED at F1")
            continue
        if idx == 3:
            out[idx] = dict(
                steps=steps,
                verdict="dead: y15 = y10 contradicts s10 != 0, s15 = 0 (5-adic, (2))",
            )
            continue
        merged = {12: None}
        lin = [13, 18] if idx == 4 else [14, 18]
        sub = {Y[k]: Y[10] for k in lin}
        F2 = sp.Poly(sp.expand(F[2].subs(sub)), *[Y[k] for k in V], modulus=P_)
        free2 = [
            k for k in V if k not in (7, 8, 9, 10) + tuple(lin) and F2.degree(Y[k]) > 0
        ]
        # evaluate F2 as a polynomial in the free slots over K
        if idx == 4:
            # unknowns x12, x17
            Xs, Ys = Y[12], Y[17]

            def G2(x0):
                p = sp.Poly(F2.as_expr(), Ys)
                cs = []
                for kdeg in range(p.degree() + 1):
                    cpoly = sp.Poly(
                        p.coeff_monomial(Ys**kdeg), Y[7], Y[8], Y[9], Y[10], Xs
                    )
                    cs.append(evpoly(Fd, cpoly, (one, u, v, w, x0)))
                return Fd.R(cs)

            sols, extra = roots_of(Fd, Pp, G2, 26)
            ok = not extra and all(
                s[0] == w and all(y == w for y in s[1]) and not s[2] for s in sols
            )
            steps.append(
                f"F2 (free {free2}): solutions {[(str(s[0]), [str(y) for y in s[1]], s[2]) for s in sols]} extra {extra}, v == w: {v == w}"
            )
            if not sols:
                out[idx] = dict(steps=steps, verdict="dead at F2 (no root pair)")
                continue
            if not (ok and v == w):
                out[idx] = dict(steps=steps, verdict="UNDECIDED at F2")
                continue
            sub2 = {**sub, Y[12]: Y[10], Y[17]: Y[10], Y[9]: Y[10]}
        else:
            # unknown x13: F2 univariate in x13
            p = sp.Poly(F2.as_expr(), Y[13])
            cs = [
                evpoly(
                    Fd,
                    sp.Poly(p.coeff_monomial(Y[13] ** kdeg), Y[7], Y[8], Y[9], Y[10]),
                    (one, u, v, w),
                )
                for kdeg in range(p.degree() + 1)
            ]
            gg = Pp.gcd(Fd.R(cs))
            rts = [
                -q.constant_coefficient() / q.leading_coefficient()
                for q, _ in gg.factor()[1]
                if q.degree() == 1
            ]
            nl = [q.degree() for q, _ in gg.factor()[1] if q.degree() > 1]
            steps.append(
                f"F2 (free {free2}): x13 in {[str(r_) for r_ in rts]} nonlinear {nl}; x13 = v: {rts == [v]}"
            )
            if not rts and not nl:
                out[idx] = dict(steps=steps, verdict="dead at F2")
                continue
            if nl or rts != [v]:
                out[idx] = dict(steps=steps, verdict="UNDECIDED at F2")
                continue
            sub2 = {**sub, Y[13]: Y[9]}
        # all lower forms vanish identically after the merges?
        for d in (1, 2):
            assert sp.Poly(
                sp.expand(F[d].subs(sub2)), *[Y[k] for k in V], modulus=P_
            ).is_zero
        rest = [k for k in V if k not in (7, 8, 9, 10) and Y[k] not in sub2]
        done = False
        for d in (3, 4, 5):
            Fd_ = sp.Poly(sp.expand(F[d].subs(sub2)), *[Y[k] for k in V], modulus=P_)
            if any(Fd_.degree(Y[k]) > 0 for k in rest):
                steps.append(
                    f"F{d} involves unresolved slots {[k for k in rest if Fd_.degree(Y[k]) > 0]}"
                )
                out[idx] = dict(steps=steps, verdict=f"UNDECIDED at F{d}")
                done = True
                break
            val = evpoly(
                Fd, sp.Poly(Fd_.as_expr(), Y[7], Y[8], Y[9], Y[10]), (one, u, v, w)
            )
            steps.append(f"F{d} at labels = {val}")
            if val != 0:
                out[idx] = dict(steps=steps, verdict=f"dead at F{d}")
                done = True
                break
            # vanishing: does it vanish identically after merging equal labels?
            eq = {}
            if u == w:
                eq[Y[8]] = Y[10]
            if u == 1:
                eq[Y[8]] = Y[7]
            if v == w:
                eq[Y[9]] = Y[10]
            if w == 1:
                eq[Y[10]] = Y[7]
            sub2 = {**{k_: v_.subs(eq) for k_, v_ in sub2.items()}, **eq}
            if not sp.Poly(
                sp.expand(F[d].subs(sub2)), *[Y[k] for k in V], modulus=P_
            ).is_zero:
                out[idx] = dict(
                    steps=steps,
                    verdict=f"UNDECIDED: F{d} vanishes at labels without merging",
                )
                done = True
                break
        if not done:
            out[idx] = dict(steps=steps, verdict="UNDECIDED through F5")
    rec["idx"] = out
    rec["secs"] = round(time.time() - t0, 1)
    rec["verdict"] = (
        "all dead"
        if all(o_["verdict"].startswith("dead") for o_ in out.values())
        else "some undecided"
    )
    return rec


if __name__ == "__main__":
    OUT = "c20chain.jsonl"
    done = set()
    if os.path.exists(OUT):
        done = {tuple(json.loads(l)["key"]) for l in open(OUT)}
    ents = orbits()
    print("entries", len(ents), flush=True)
    for n, o in enumerate(ents):
        key = (n, len(o["poly"]) - 1)
        if key in done:
            continue
        rec = run_entry(o)
        rec["key"] = list(key)
        with open(OUT, "a") as fh:
            fh.write(json.dumps(rec) + "\n")
        print(
            n,
            rec["src"],
            "deg",
            rec["deg"],
            rec["verdict"],
            rec.get("secs"),
            flush=True,
        )
