"""PROOF9 Section 6 (r = 11: cases 6, 7, 19), u != 10. Claude's own enumeration + Hensel lift + E test. 2026-12-12."""
import sys, time
from math import comb
from itertools import product
import flint
from p9lift import *
exec(open("check_proof9_s1.py").read().split("# centroid sets at 19")[0])  # labels (own code)
def compat(n, groups, zeros):
    J = CASES[n]
    for c0, s in labels:
        if not all(s[i - 9] == (1 if c0 else 0) for i in J): continue
        if not all(s[i - 9] == 0 for i in zeros): continue
        if all(len({s[i - 9] for i in idx}) == 1 for idx, z, isq in groups): return True
    return False
# h, H for r = 11 as integer polys in (z, u):  h = 5(110u - 55) - 150 u z + 5 z^2
Rx = flint.fmpz_mod_poly_ctx(19)
x = Rx.gen()
hx1 = 5 * (110 * x - 55) - 150 * x + 5            # h(1;x)
Fx = 5 * (110 * x - 55) - 150 * x * x + 5 * x * x - hx1 * x ** 10   # F(x) = H(x;x)
fac = Fx.factor(); print("F factorisation over F19:", fac)
reps = []
for g, mult in fac[1]:
    d = g.degree()
    for D in range(d, 400, d):
        Fd = Field(D); P = Fd.P; X = P.gen()
        gp = sum((Fd.el(int(c)) * X ** i for i, c in enumerate(g.coeffs())), P(0))
        u = gp.roots()[0][0]
        H = [Fd.el(5) * (Fd.el(110) * u - Fd.el(55)), -Fd.el(150) * u, Fd.el(5)] + [Fd.el(0)] * 7
        h1 = H[0] + H[1] + H[2]; H.append(-h1)
        Hp = sum((c * X ** i for i, c in enumerate(H)), P(0))
        rts = Hp.roots()
        if len(rts) == 10:
            assert all(e == 1 for r_, e in rts); reps.append((g, mult, D, Fd, u, [r_ for r_, e in rts])); break
for g, mult, D, Fd, u, rts in reps: print("factor", g, "mult", mult, "-> H(z;u) splits with 10 distinct roots in GF(19^%d)" % D)
results = {}
for g, mult, D, Fd, u, rts in reps:
    if mult == 2: print("skipping double root (u = 10 handled separately):", g); continue
    R = [Fd.el(0)] + rts; one = Fd.el(1)
    for n in (6, 7, 19):
        J = CASES[n]; free = [i for i in range(11, 19) if i not in J]
        # linear form (own): coefficient of T in E for unit witness
        L = {}
        for i in [9, 10] + free:
            c1 = E_S(Fd, 2, J, {i: Ser(Fd, 2, [Fd.el(0), one])}).c[1]
            if c1 != 0: L[i] = c1
        t0 = time.time(); cand = surv = 0; survivors = []
        for t in product(R, repeat=len(free)):
            zz = dict(zip(free, t)); zz[9] = one; zz[10] = u
            if sum((L[i] * zz[i] for i in L), Fd.el(0)) != 0: continue
            # groups by equal nonzero residue
            grp = {}
            for i, v in zz.items():
                if v != 0: grp.setdefault(str(v), []).append(i)
            zeros = [i for i, v in zz.items() if v == 0]
            groups = [(sorted(ix), zz[ix[0]], 9 in ix) for ix in grp.values()]
            if not compat(n, groups, zeros): continue
            cand += 1
            cf, err = lift(Fd, 6, 1, J, groups, 2, 3)
            if cf is None: survivors.append(("LIFTFAIL", err, {k: str(v) for k, v in zz.items()})); continue
            e = E_after(Fd, 6, 1, J, groups, cf)
            k = e.val()
            if k is None or k > 3: survivors.append((k, {i: str(v) for i, v in zz.items()}))
        results[(str(g), n)] = (cand, survivors)
        print(f"u-factor {g}  case {n}: label-compatible tuples with L=0: {cand}; survivors to order 3: {survivors}  ({time.time()-t0:.0f}s)", flush=True)
import sys
bad = [k for k, (c, sv) in results.items() if sv]
print("PASS" if not bad else f"FAIL {bad}"); sys.exit(0 if not bad else 1)
