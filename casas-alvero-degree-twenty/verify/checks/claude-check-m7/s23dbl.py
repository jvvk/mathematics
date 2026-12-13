"""Check 23 (a): index 2, row I = {9,10,12,14}, r = 9, u = x8 = 8, where 8 is a double root of H(z; 8) (Claude,
2026-12-13). Witnesses at a double residue are at most two distinct roots: each witness at that residue other than
slot 8 either equals y8 exactly (class A) or is the second root (class B), with the divided difference
(g(qZ_B) - g(qZ_8)) / (Z_B - Z_8) = 0 as its equation. Then the q-series lift of s17gen.Lift17 (displacements 0,
E through degree T) with this system. Prints every branch and whether E fails."""
import json
import sys
from itertools import product
from math import comb

import s17gen as G17
from lift3 import solve_lin

P, m = 17, 7


class LiftD(G17.Lift17):
    def gcoeffs(self, b):
        """Series coefficients g_n of num(Z) = S(qZ) - S(q) Z^10 T(qZ) / T(q) as a polynomial in Z."""
        pr, q = self.prec, self.q
        A = G17.A

        def S(x):
            acc, xp = self.PR(0), self.c(1)
            for i in range(m, 17):
                acc += (self.c(A[i]) * b[i]).mul_low(xp, pr)
                xp = xp.mul_low(x, pr)
            return acc.truncate(pr)

        Tq = self.PR(0)
        qp = self.c(1)
        for i in range(17, 21):
            Tq += (self.c(comb(20, i)) * b[i]).mul_low(qp, pr)
            qp = qp.mul_low(q, pr)
        ratio = S(q).mul_low(Tq.truncate(pr).inverse_series_trunc(pr), pr)
        g = [self.PR(0)] * 14
        for j in range(10):
            g[j] = (self.c(A[j + 7]) * b[j + 7]).mul_low(q**j, pr)
        for i in range(17, 21):
            g[10 + i - 17] = -(ratio.mul_low(self.c(comb(20, i)) * b[i], pr)).mul_low(q ** (i - 17), pr)
        return g

    def cut(self, ser):
        co = ser.truncate(self.prec).coeffs() + [self.F(0)] * self.prec
        sh = self.r - 7
        assert all(co[j] == 0 for j in range(sh)), "not divisible"
        return co[sh: sh + self.T + 1]

    def Gp(self, g, Z):
        acc, zp = self.PR(0), self.c(1)
        for n in range(14):
            acc += g[n].mul_low(zp, self.prec)
            zp = zp.mul_low(Z, self.prec)
        return self.cut(acc)

    def DD(self, g, Za, Zb):
        pr = self.prec
        acc = self.PR(0)
        pa = [self.c(1)]
        pb = [self.c(1)]
        for _ in range(13):
            pa.append(pa[-1].mul_low(Za, pr))
            pb.append(pb[-1].mul_low(Zb, pr))
        for n in range(1, 14):
            h = sum((pa[a].mul_low(pb[n - 1 - a], pr) for a in range(n)), self.PR(0))
            acc += g[n].mul_low(h, pr)
        return self.cut(acc)

    def run_cls(self, labels, pivot, slot_of, eqs):
        """slot_of: slot -> representative unknown (or pivot); eqs: rep -> ('G',) or ('DD', other rep)."""
        F = self.F
        reps = sorted(eqs)
        Zc = {k: [labels[k]] + [F(0)] * self.T for k in reps}
        assert pivot not in reps
        ser = lambda cs: sum((self.PR(v) * self.q**i for i, v in enumerate(cs) if v != 0), self.PR(0))

        def resid(Zc_):
            Zr = {k: ser(v) for k, v in Zc_.items()}
            Zr[pivot] = self.c(1)
            Z = {s: Zr[slot_of[s]] for s in slot_of}
            b = self.bs(Z)
            g = self.gcoeffs(b)
            out = {}
            for k in reps:
                if eqs[k][0] == "G":
                    out[k] = self.Gp(g, Zr[k])
                    assert out[k] == self.G(b, Zr[k]), "Gp != G"
                else:
                    out[k] = self.DD(g, Zr[eqs[k][1]], Zr[k])
            return out, self.E(b)

        g0, e0 = resid(Zc)
        assert all(g0[k][0] == 0 for k in reps), ("labels not roots", {k: g0[k][0] for k in reps})
        if e0[0] != 0:
            return ("dead", 0)
        n = len(reps)
        cols = []
        for k in reps:
            Z2 = {kk: v[:] for kk, v in Zc.items()}
            Z2[k][1] += F(1)
            g1, _ = resid(Z2)
            cols.append([g1[kk][1] - g0[kk][1] for kk in reps])
        M = [[cols[j][i] for j in range(n)] for i in range(n)]
        if solve_lin(M, [F(0)] * n, F, n)[1]:
            return ("singular", 1)
        for j in range(1, self.T + 1):
            g, _ = resid(Zc)
            x, _ = solve_lin(M, [-g[k][j] for k in reps], F, n)
            for c_, k in enumerate(reps):
                Zc[k][j] += x[c_]
            g, e = resid(Zc)
            assert all(g[k][j] == 0 for k in reps), "Jacobian step failed"
            if e[j] != 0:
                return ("dead", j)
        return ("survives", self.T)


def branches(J, I, r, T, ctx, a, mutant=False):
    labels = {k: v for k, v in a.items() if k not in I and v != 0}
    pivot = 7
    out = []
    dbl = sorted({x for x in labels.values() if ctx.mult.get(x, 1) > 1})
    assert dbl, "no double label"
    per = []
    for x in dbl:
        ks = sorted(k for k, v in labels.items() if v == x and k != pivot)
        if labels.get(pivot) == x:
            ks = [pivot] + ks  # class A is the pivot itself (Z = 1 exactly)
        per.append((x, ks))
    choices = [list(product("AB", repeat=len(ks) - 1)) for _, ks in per]
    for ch in product(*choices):
        slot_of, eqs = {}, {}
        for k, v in labels.items():
            if k == pivot or ctx.mult.get(v, 1) == 1:
                slot_of[k] = k
                if k != pivot:
                    eqs[k] = ("G",)
        desc = []
        for (x, ks), c in zip(per, ch):
            a0 = ks[0]
            slot_of[a0] = a0
            if a0 != pivot:
                eqs[a0] = ("G",)
            bset = [k for k, cc in zip(ks[1:], c) if cc == "B"]
            for k, cc in zip(ks[1:], c):
                if cc == "A":
                    slot_of[k] = a0
                else:
                    slot_of[k] = bset[0]
            if bset:
                eqs[bset[0]] = ("DD", a0)
                if mutant:  # mutant: plain root equation for B instead of the divided difference
                    eqs[bset[0]] = ("G",)
            desc.append(f"{x}: A={[a0] + [k for k, cc in zip(ks[1:], c) if cc == 'A']} B={bset}")
        st = LiftD(J, I, r, ctx, T).run_cls(labels, pivot, slot_of, eqs)
        out.append(("; ".join(desc), st))
    return out


if __name__ == "__main__":
    G17.run_set("i2", (14, 17, 18))
    print("singular leaves:", len(G17.SING), flush=True)
    bad = 0
    for J, I, r, T, ctx, a in G17.SING:
        print("leaf", {k: str(v) for k, v in sorted(a.items())}, flush=True)
        for desc, st in branches(J, I, r, T, ctx, a, mutant=len(sys.argv) > 1):
            print("   ", desc, st, flush=True)
            bad += st[0] != "dead"
    print("branches not dead:", bad)
    if bad:  # every branch must be dead; a mutant run (any argument) that leaves branches open is detected (fix round 3)
        print("FAIL: branches not dead" + (" (mutant: plain root equation for the second root)" if len(sys.argv) > 1 else ""))
        sys.exit(1)
