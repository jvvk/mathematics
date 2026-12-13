"""Multiplicity 7, the four extra sets of Check 15, treated at the prime 17 (Claude 2026-12-13; port of
claude-check-p8/s6a.py and s6b.py from m = 8 to m = 7).

Sets: J1 = {7,12,13,14,17,18}; J2 = {8,10,11,13,14,16,18}; J3 = {9,10,11,13,14,16,18}; J4 = {8,9,10,11,13,14,16,18}.
All contain 18, so b18 = c^2 and f = x^17 N17 mod 17 with N17 = (x - c)^3 + b17 + c^3.
(1) small centroid (v(c) > 0): impossible if 17 in J; else y17 = 1 by scaling, witnesses at 7..16 reduce to 0 or a cube
    root of unity, 0 on J, and L = (f(1) - N17(1))/17 = 0 mod 17.
(2) unit centroid (c = 1): slots I in [7,16] reducing to 1 (containing J n [7,16]); indicator recursion; need
    f(1) = 0 mod 17^2.
(3) every unit row: two-cluster lowest-weight search (zero cluster weight 2, one cluster weight 17 - r, in units of
    1/(2(17 - r))), contradiction when the lowest part below weight 2(17 - r) is nonzero at the residues.
5-adic labels: s_i = c0 on J, exact zeros, equal witnesses; y7, y8, y9 not all reducing to 0 at 5 (NOTE_CORE §1).
"""

import json
import sys
from itertools import product
from math import comb, lcm

import flint

m = 7
SETS = json.loads(sys.argv[1]) if len(sys.argv) > 1 else {
    "J1": (7, 12, 13, 14, 17, 18),
    "J2": (8, 10, 11, 13, 14, 16, 18),
    "J3": (9, 10, 11, 13, 14, 16, 18),
    "J4": (8, 9, 10, 11, 13, 14, 16, 18),
}
SETS = {k: tuple(v) for k, v in SETS.items()}
D = json.load(open("sieve7.json"))
kept = {tuple(J) for J, r in D["kept"]}
assert all(J in kept for J in SETS.values())
LAB = [(c0, tuple(s)) for c0, s in D["labels"]]
LAB = [(c0, s) for c0, s in LAB if not (s[0] == 0 and s[1] == 0 and s[2] == 0)]
print(
    "Lucas at 17: C(20,i) nonzero mod 17 for i in",
    [i for i in range(21) if comb(20, i) % 17],
)
mul = {
    i: ((comb(20, i) - (comb(3, i - 17) if i >= 17 else 0)) // 17) % 17
    for i in range(m, 21)
}
assert all(
    (comb(20, i) - (comb(3, i - 17) if i >= 17 else 0)) % 17 == 0 for i in range(m, 21)
)
F2 = flint.fq_default_ctx(17, 2)
x2 = flint.fq_default_poly_ctx(F2).gen()
cube = [r_ for r_, e in (x2**3 - 1).roots()]
assert len(cube) == 3

print("== (1) small centroid")
small = {}
for name, J in SETS.items():
    if 17 in J:
        print(
            name,
            "17 in J: small centroid impossible (b17 = -c^3 has residue 0, no unit root)",
        )
        continue
    off = [k for k in range(m, 17) if k not in J]
    surv = []
    for vals in product([F2(0)] + cube, repeat=len(off)):
        Y = dict(zip(off, vals))
        Y.update({k: F2(0) for k in J if k < 17})
        Y[17] = F2(1)
        b = {20: F2(1), 19: F2(0), 18: F2(0), 17: F2(-1)}
        for k in range(16, m - 1, -1):
            b[k] = -sum(
                (
                    F2(comb(20 - k, i - k)) * b[i] * Y[k] ** (i - k)
                    for i in range(k + 1, 21)
                ),
                F2(0),
            )
        if sum((F2(mul[i]) * b[i] for i in range(m, 21)), F2(0)) == 0:
            surv.append({k: str(Y[k]) for k in range(m, 17)})
    small[name] = surv
    print(name, "off", off, "survivors", len(surv))
    for s in surv:
        print("   ", [s[k] for k in range(m, 17)])

print("== (2) unit centroid rows")
rows = {}
for name, J in SETS.items():
    req = [k for k in J if k <= 16]
    rows[name] = []
    for bits in product((0, 1), repeat=10):
        I = [k for k, bt in zip(range(m, 17), bits) if bt]
        if not all(k in I for k in req):
            continue
        Y = {k: (1 if k in I else 0) for k in range(m, 17)}
        b = {20: 1, 19: -1, 18: 1, 17: -1}
        for k in range(16, m - 1, -1):
            b[k] = -sum(
                comb(20 - k, i - k) * b[i] * Y[k] ** (i - k) for i in range(k + 1, 21)
            )
        f1 = sum(comb(20, i) * b[i] for i in range(m, 21))
        if f1 % 289 == 0:
            fp = sum(i * comb(20, i) * b[i] for i in range(m, 21))
            assert fp % 17 == 0
            r = next(i for i in range(m, 17) if b[i] % 17)
            rows[name].append((I, r, (fp // 17) % 17))
    print(
        name,
        "rows",
        len(rows[name]),
        [
            ("".join("1" if k in I else "0" for k in range(m, 17)), r, bp)
            for I, r, bp in rows[name]
        ],
    )

print("== (3) two-cluster lowest-weight search on the unit rows")
A = {i: comb(20, i) // 17 for i in range(m, 17)}


def Epoly(J, I, r, wmax):
    V = [k for k in range(m, 17) if k not in J]
    pos = {k: n for n, k in enumerate(V)}
    wt = [17 - r if k in I else 2 for k in V]
    W = lambda mm: sum(e * w for e, w in zip(mm, wt))
    z0 = (0,) * len(V)

    def mulvar(poly, k, e):
        out = {}
        n = pos[k]
        for mm, c in poly.items():
            if k in I:
                for j in range(e + 1):
                    m2 = list(mm)
                    m2[n] += j
                    m2 = tuple(m2)
                    if W(m2) <= wmax:
                        out[m2] = out.get(m2, 0) + c * comb(e, j)
            else:
                m2 = list(mm)
                m2[n] += e
                m2 = tuple(m2)
                if W(m2) <= wmax:
                    out[m2] = out.get(m2, 0) + c
        return out

    b = {20: {z0: 1}, 19: {z0: -1}, 18: {z0: 1}, 17: {z0: -1}}
    for k in range(16, m - 1, -1):
        acc = {}
        for i in range(k + 1, 21):
            term = b[i] if k in J else mulvar(b[i], k, i - k)
            for mm, c in term.items():
                acc[mm] = acc.get(mm, 0) - comb(20 - k, i - k) * c
        b[k] = {mm: c for mm, c in acc.items() if c}
    E = {z0: -57}
    for i in range(m, 17):
        for mm, c in b[i].items():
            E[mm] = E.get(mm, 0) + A[i] * c
    return V, wt, {mm: c for mm, c in E.items() if c % 17 or sum(mm) == 0}


def stage4(name, I, r, bp, V, wt, wmax, E, zc, oc, k, leaves):
    """(4) Valuation-one test at leaves whose reduced form has no term below weight wmax.
    With q a near-zero root and delta a displacement: q^(17-r)/17 = A_r bbar_r and delta^2/17 = -bbar' (f is
    x^17 (x-1)^3 mod 17, so the third Taylor coefficient at 1 is 1). A monomial of weight wmax with e_o displacement
    factors, divided by 17, is therefore A_r bbar_r s^e_o times its labels, where A_r bbar_r s^2 + bbar' = 0.
    The constant contributes E(0)/17. Slots first entering at weight wmax are enumerated; the labels of the slots
    already assigned are re-enumerated over the extension field subject to the leaf's equalities and zeros."""
    Yr = {kk: (1 if kk in I else 0) for kk in range(m, 17)}
    bi = {20: 1, 19: -1, 18: 1, 17: -1}
    for kk in range(16, m - 1, -1):
        bi[kk] = -sum(comb(20 - kk, i - kk) * bi[i] * Yr[kk] ** (i - kk) for i in range(kk + 1, 21))
    Arb = (A[r] * bi[r]) % 17
    c0 = E[(0,) * len(V)]
    assert c0 % 17 == 0
    for lf in leaves:
        if lf[0] != "weight >= 1":
            continue
        _, w, assign, E2 = lf
        Fs = flint.fq_default_ctx(17, 2 * k)
        PRs = flint.fq_default_poly_ctx(Fs)
        ten = [Fs(0)] + [x for x, e in PRs([Fs(1)] + [Fs(0)] * (16 - r) + [Fs(-1)]).roots()]
        srts = PRs([Fs(bp), Fs(0), Fs(Arb)]).roots()
        assert len(srts) == 2
        assert all(sum(e * x for e, x in zip(mm, wt)) >= wmax for mm in E2)
        Pw = {mm: c for mm, c in E2.items() if sum(e * x for e, x in zip(mm, wt)) == wmax}
        args = sorted({V[j] for mm in Pw for j in range(len(V)) if mm[j]})
        zs = [a for a in args if a in zc]
        os_ = [a for a in args if a in oc]
        hits = []
        for zv in product(ten, repeat=len(zs)):
            for sv in product([Fs(1), Fs(-1)], repeat=len(os_)):
                a = dict(zip(zs, zv))
                a.update(zip(os_, sv))
                okk = True
                for k1, x1 in assign.items():
                    if k1 in a and (x1 == 0) != (a[k1] == 0):
                        okk = False
                    for k2, x2 in assign.items():
                        if k1 in a and k2 in a and ((x1 == x2) != (a[k1] == a[k2])):
                            okk = False
                if not okk:
                    continue
                for s0, _ in srts:
                    tot = Fs(c0 // 17)
                    for mm, c in Pw.items():
                        t = Fs(c) * Fs(Arb)
                        for j, e in enumerate(mm):
                            if e:
                                t *= a[V[j]] ** e
                                if V[j] in oc:
                                    t *= s0 ** e
                        tot += t
                    if tot == 0:
                        hits.append({kk: str(v) for kk, v in a.items()})
        print("   (4) valuation-one test: leaf", {kk: str(v) for kk, v in assign.items()}, "args", args,
              "E(0)/17 =", (c0 // 17) % 17, "A_r bbar_r =", Arb, "monomials", len(Pw),
              "solutions", len(hits), hits[:4], flush=True)


for name, J in SETS.items():
    labs = [(c0, s) for c0, s in LAB if all(s[i - m] == c0 for i in J)]
    for I, r, bp in rows[name]:
        # The witnesses reducing to 1 are roots of f near 1; since J is nonempty, 1 itself is a root, and when
        # bbar' != 0 the other two have displacement of valuation exactly 1/2 (signs +-). bbar' = 0 is handled apart.
        if r not in (7, 8) or r != min(I) or bp == 0:
            print(name, "row", "".join("1" if k in I else "0" for k in range(m, 17)), "r", r, "NOT HANDLED HERE", flush=True)
            continue
        # r = 7: near-zero roots of f/x^7 all have valuation t = 1/(17 - r), label 0 means exact zero.
        # r = 8: b7 = 0 mod 17, so f/x^7 also has one root tau with v(tau) = v(b7) >= 1; a witness labelled 0 is exact 0
        # or tau, and tau enters E only at weight >= wmax. Exact-zero 5-adic constraints are then dropped (conservative).
        exact0 = r == 7
        wmax = 2 * (17 - r)
        V, wt, E = Epoly(J, I, r, wmax)
        assert E.get((0,) * len(V), 0) % 17 == 0
        # scaled near-zero polynomial: 17 A_r b_r + (unit) x^(17-r): b_r = 1 at indicators, coefficient of x^17 is
        # C(20,17) b17 = -1 mod 17 -> roots of A_r - (q^(17-r)/17)^-1 ... ratios are (17-r)-th roots of unity
        k = 1
        Rr = flint.fmpz_mod_poly_ctx(17)([1] + [0] * (16 - r) + [-1])
        for g, e in Rr.factor()[1]:
            k = lcm(k, g.degree())
        F = flint.fq_default_ctx(17, k)
        PR = flint.fq_default_poly_ctx(F)
        rts = PR([F(1)] + [F(0)] * (16 - r) + [F(-1)]).roots()
        assert len(rts) == 17 - r and all(e == 1 for _, e in rts)
        R = [F(0)] + [x for x, e in rts]
        zc = [kk for kk in V if kk not in I]
        oc = [kk for kk in V if kk in I]
        leaves = []
        nodes = [0]

        def node(assign):
            nodes[0] += 1
            zl = {kk for kk in zc if kk in assign and assign[kk] == 0}  # contribute nothing below wmax
            zeros = zl if exact0 else set()  # exact-zero 5-adic constraint only when label 0 means exact 0
            classes = {}
            for kk, x in assign.items():
                if kk in zc and x != 0:
                    classes.setdefault(("z", x), []).append(kk)
                if kk in oc:
                    classes.setdefault(("o", x), []).append(kk)
            cls = [c for c in classes.values() if len(c) > 1]
            if not any(
                all(s[i - m] == 0 for i in zeros)
                and all(len({s[i - m] for i in c}) == 1 for c in cls)
                for c0, s in labs
            ):
                return
            rep = {i: c[0] for c in cls for i in c}
            E2 = {}
            for mm, c in E.items():
                if any(mm[j] and V[j] in zl for j in range(len(V))):
                    continue
                m2 = [0] * len(V)
                for j, e in enumerate(mm):
                    if e:
                        m2[V.index(rep.get(V[j], V[j]))] += e
                m2 = tuple(m2)
                E2[m2] = (E2.get(m2, 0) + c) % 17
            E2 = {mm: c for mm, c in E2.items() if c and sum(mm)}
            if not E2:
                leaves.append(("all higher", {kk: str(v) for kk, v in assign.items()}))
                return
            w = min(sum(e * x for e, x in zip(mm, wt)) for mm in E2)
            if w >= wmax:
                leaves.append(("weight >= 1", w, dict(assign), dict(E2)))
                return
            Pw = {
                mm: c for mm, c in E2.items() if sum(e * x for e, x in zip(mm, wt)) == w
            }
            args = sorted({V[j] for mm in Pw for j in range(len(V)) if mm[j]})
            new = [a for a in args if a not in assign]

            def ev(a):
                tot = F(0)
                for mm, c in Pw.items():
                    t = F(c)
                    for j, e in enumerate(mm):
                        if e:
                            t *= a[V[j]] ** e
                    tot += t
                return tot

            if not new:
                if ev(assign) != 0:
                    return
                leaves.append((w, {kk: str(x) for kk, x in assign.items()}))
                return
            first_sign_free = not any(kk in oc for kk in assign)
            first_zero_free = not any(kk in zc and assign[kk] != 0 for kk in assign)
            doms = []
            for a_ in new:
                if a_ in oc:
                    doms.append(
                        [F(1)]
                        if (first_sign_free and a_ == min(x for x in new if x in oc))
                        else [F(1), F(-1)]
                    )
                else:
                    doms.append(R)
            for vals in product(*doms):
                a = dict(assign)
                a.update(zip(new, vals))
                if ev(a) == 0:
                    node(a)

        node({})
        print(
            name,
            "row",
            "".join("1" if k in I else "0" for k in range(m, 17)),
            "r",
            r,
            "bbar'",
            bp,
            "nodes",
            nodes[0],
            "leaves",
            [lf[:2] for lf in leaves[:5]],
            "(total",
            len(leaves),
            ")",
        )
        sys.stdout.flush()
        stage4(name, I, r, bp, V, wt, wmax, E, zc, oc, k, leaves)
