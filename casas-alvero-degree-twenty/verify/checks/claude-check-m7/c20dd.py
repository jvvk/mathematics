"""Check 20, second lifting pass with explicit witness classes (Claude 2026-12-13, own code; NOTE_CORE Check 20:
'branch between that witness and a second one at the same residue; use a divided difference for the second root').
For every leaf of c20lift.search on the 28 entries: slots at a simple residue are one witness (tied); residue 1
simple -> Z = 1 exactly; at a double residue x the first slot is class A (root of G), every other slot is A or the
second root B, whose equation is the divided difference (G(Z_B) - G(Z_A))/(Z_B - Z_A) (B against the pivot when
x = 1). Newton in q with the order-0 Jacobian (finite difference at order 1, exact since residuals are affine in
the top coefficients); E = f(1)/19 tested through degree 18 - r = 7; unassigned slots enter at their gap.
A singular Jacobian is reported as undecided. Progress: c20dd_progress.jsonl. Usage: python3 c20dd.py [entries]"""

import hashlib
import json
import os
import sys
import time
from itertools import product
from math import lcm

import flint

import c20chain as C
import c20lift as L
from engine import Field, P
from lift7 import A, Eng, inverse, labels_ok, m

MUT = os.environ.get("MUT", "")
PROG = "c20dd_progress.jsonl" if not MUT else f"mut/c20dd_{MUT}.jsonl"


class Eng4(Eng):
    def coefs(self, b, prec):
        """q^r G(z) = sum_i c_i z^i (c_i series mod q^prec), 19 eliminated through the root q (Z = 1)."""
        R, q = self.R, self.q
        c = [R(0)] * 21
        qp = self.c(1)
        S0 = R(0)
        for i in range(19):
            if i >= m:
                c[i] = (self.c(A[i]) * b[i]).mul_low(qp, prec)
                S0 += c[i]
            qp = qp.mul_low(q, prec)
        inv = (self.c(20) - q).inverse_series_trunc(prec)
        c[19] = (-self.c(20) * S0).mul_low(inv, prec)
        c[20] = (q * S0).truncate(prec).mul_low(inv, prec)
        return c

    def ev(self, cs, z, prec):
        acc = self.R(0)
        for ci in reversed(cs):
            acc = (acc.mul_low(z, prec) + ci).truncate(prec)
        return acc

    def dd(self, cs, za, zb, prec):
        acc = self.R(0)
        for i in range(1, 21):
            if cs[i].is_zero():
                continue
            h = self.R(0)
            pa = self.c(1)
            for j in range(i):
                h += pa.mul_low(zb.pow_trunc(i - 1 - j, prec), prec)
                pa = pa.mul_low(za, prec)
            acc += cs[i].mul_low(h, prec)
        return acc.truncate(prec)

    def resid(self, Z, eqs, prec):
        b = self.bs(self.Ys(Z, prec), prec)
        cs = self.coefs(b, prec)
        out = []
        for kind, k, k2 in eqs:
            s = (
                self.ev(cs, Z[k], prec)
                if kind == "G" or MUT == "G2"
                else self.dd(cs, Z[k2], Z[k], prec)
            )
            co = s.coeffs() + [self.F(0)] * prec
            assert all(co[j] == 0 for j in range(self.r)), "not divisible by q^r"
            out.append(co[self.r : prec])
        return out

    def solve2(self, res, cls, ordp):
        """res: slot -> nonzero residue; cls: slot -> (rep, kind, partner) with kind in fix/G/dd.
        Returns Z (slot -> series mod q^ordp) or 'singular'."""
        R, F = self.R, self.F
        reps = sorted({cls[k][0] for k in res})
        Zr = {k: R(res[k]) for k in reps}
        unk = [k for k in reps if cls[k][1] != "fix"]
        eqs = [(cls[k][1] if cls[k][1] == "G" else "dd", k, cls[k][2]) for k in unk]
        full = lambda Zr_: {k: Zr_[cls[k][0]] for k in res}
        if not unk or ordp <= 1:
            return full(Zr)
        prec = ordp + self.r + 1
        r0 = self.resid(full(Zr), eqs, prec)
        if any(v[0] != 0 for v in r0):
            return "notroot"
        base = [v[1] for v in r0]
        cols = []
        for l in unk:
            Z2 = dict(Zr)
            Z2[l] = Zr[l] + self.q
            cols.append(
                [
                    a - c
                    for a, c in zip(
                        [v[1] for v in self.resid(full(Z2), eqs, prec)], base
                    )
                ]
            )
        n = len(unk)
        M = [[cols[jj][ii] for jj in range(n)] for ii in range(n)]
        Minv = inverse(M, F)
        if Minv is None:
            return "singular"
        for j in range(1, ordp):
            rv = [v[j] for v in self.resid(full(Zr), eqs, prec)]
            for i, k in enumerate(unk):
                dl = sum((Minv[i][t] * (-rv[t]) for t in range(n)), F(0))
                Zr[k] = Zr[k] + R(dl) * self.q**j
        assert all(
            all(x == 0 for x in v[:ordp]) for v in self.resid(full(Zr), eqs, prec)
        ), "Newton residual"
        return full(Zr)


def classes(eng, res):
    """All admissible witness-class structures for the nonzero residues res (slot -> residue)."""
    one = eng.F(1)
    by = {}
    for k in sorted(res):
        by.setdefault(res[k], []).append(k)
    per = []
    for x, ks in by.items():
        mu = eng.mult.get(x, 1) if x != one else max(eng.mult.get(one, 1), 1)
        if mu == 1:
            if x == one:
                per.append(
                    [{k: (7, "fix", None) for k in ks}]
                    if 7 in ks
                    else [{k: (ks[0], "fix", None) for k in ks}]
                )
            else:
                per.append([{k: (ks[0], "G", None) for k in ks}])
            continue
        assert mu == 2, "multiplicity > 2"
        first = 7 if (x == one and 7 in ks) else ks[0]
        others = [k for k in ks if k != first]
        opts = []
        for bits in product((0, 1), repeat=len(others)):
            d = {first: (first, "fix" if first == 7 else "G", None)}
            Brep = next((k for k, bt in zip(others, bits) if bt), None)
            for k, bt in zip(others, bits):
                d[k] = (first, d[first][1], None) if not bt else (Brep, "dd", first)
            opts.append(d)
        per.append(opts)
    for choice in product(*per):
        d = {}
        for c in choice:
            d.update(c)
        yield d


def run_leaf2(eng, assign, l0):
    st = {"dead": 0, "survivors": [], "singular": []}

    def ok(a):
        zeros = {k for k, x in a.items() if x == 0}
        cls = {}
        for k, x in a.items():
            if x != 0 and eng.mult.get(x, 1) == 1:
                cls.setdefault(x, []).append(k)
        return labels_ok(zeros, [c for c in cls.values() if len(c) > 1], eng.labs)

    def rec(a, l):
        if l >= eng.N:
            st["survivors"].append({k: str(v) for k, v in a.items()})
            return
        new = [k for k in eng.off if k not in a and eng.gap[k] <= l]
        for vals in product(eng.dom, repeat=len(new)):
            a2 = dict(a)
            a2.update(zip(new, vals))
            if new and not ok(a2):
                continue
            res = {k: x for k, x in a2.items() if x != 0}
            for cl in classes(eng, res):
                Z = eng.solve2(res, cl, l)
                if Z == "notroot":  # counted; never expected (residues are roots by construction)
                    st["notroot"] = st.get("notroot", 0) + 1
                    continue
                if Z == "singular":
                    st["singular"].append(
                        (
                            {k: str(v) for k, v in a2.items()},
                            {k: v[1] for k, v in cl.items()},
                            l,
                        )
                    )
                    continue
                prec = l + 1
                b = eng.bs(eng.Ys(Z, prec), prec)
                e = eng.E(b, prec)
                if MUT != "noE" and any(e[j] != 0 for j in range(l + 1)):
                    st["dead"] += 1
                    continue
                rec(a2, l + 1)

    rec(dict(assign), l0)
    return st


def main():
    todo = [json.loads(l) for l in open("c20chain.jsonl")]
    todo = [t["key"][0] for t in todo if t["verdict"] != "all dead"]
    if len(sys.argv) > 1:
        todo = [n for n in todo if n in set(map(int, sys.argv[1].split(",")))]
    ents = C.orbits()
    done = (
        {tuple(json.loads(l)["key"]) for l in open(PROG)}
        if os.path.exists(PROG)
        else set()
    )
    el = lambda F, g, cs: sum((F(int(c)) * g**i for i, c in enumerate(cs)), F(0))
    for n in todo:
        if all((n, idx) in done for idx in L.SETS):
            continue
        o = ents[n]
        f = flint.nmod_poly(o["poly"], P)
        k0 = f.degree()
        F0 = flint.fq_default_ctx(P, k0) if k0 > 1 else flint.fq_default_ctx(P, 1)
        PR0 = flint.fq_default_poly_ctx(F0)
        g0 = PR0([F0(int(c)) for c in o["poly"]]).roots()[0][0]
        u0, v0, w0 = (el(F0, g0, o[k]) for k in ("x8", "x9", "x10"))
        H0 = [C.evpoly(type("X", (), {"K": F0})(), c, (u0, v0, w0)) for c in C.Hco]
        k1 = lcm(*[g.degree() for g, e in PR0(H0).factor()[1]])
        Fl = Field(k0 * k1)
        F = Fl.F
        g = flint.fq_default_poly_ctx(F)([F(int(c)) for c in o["poly"]]).roots()[0][0]
        u, v, w = (el(F, g, o[k]) for k in ("x8", "x9", "x10"))
        Hv = [C.evpoly(type("X", (), {"K": F})(), c, (u, v, w)) for c in C.Hco]
        t0 = time.time()
        for idx, J in L.SETS.items():
            if (n, idx) in done:
                continue
            leaves, nodes, rts = L.search(J, F, Hv, {7: F(1), 8: u, 9: v, 10: w})
            eng = Eng4(J, L.r, Fl, rts)
            tot = {"dead": 0, "survivors": [], "singular": [], "notroot": 0}
            for d, asg in leaves:
                st = run_leaf2(eng, asg, d)
                tot["dead"] += st["dead"]
                tot["survivors"] += st["survivors"]
                tot["singular"] += st["singular"]; tot["notroot"] += st.get("notroot", 0)
            row = dict(
                key=[n, idx],
                J=J,
                leaves=len(leaves),
                mult=sorted(e for _, e in rts),
                **tot,
            )
            with open(PROG, "a") as fh:
                fh.write(json.dumps(row, default=str) + "\n")
            print(
                f"entry {n} index {idx}: leaves {len(leaves)}, dead {tot['dead']}, survivors {len(tot['survivors'])},"
                f" singular {len(tot['singular'])} {tot['singular'][:2]} ({round(time.time() - t0)} s)",
                flush=True,
            )


# Singular branches of the control run, closed separately (lift3.py, as recorded in VERIFY_M7.md). Any other
# singular branch, or a different count, is an unexpected outcome (fix round 2, 2026-12-13).
# Fix round 3: the expected singular branches are identified, not only counted: (count, sha256 prefix of the sorted
# canonical JSON of the branches), from the verified control run.
EXPECTED_SINGULAR = {(12, 3): (23, "5fde5fb363bd6520"), (12, 10): (10, "982f23f3bf0cfdc8")}
FIELDS = {"key", "J", "leaves", "mult", "dead", "survivors", "singular", "notroot"}


def signature(branches):
    c = sorted(json.dumps(b, sort_keys=True) for b in branches)
    return len(c), hashlib.sha256("\n".join(c).encode()).hexdigest()[:16]


def summary(entries=None) -> int:
    """Completeness and outcome from the progress file, for the requested entries only (all entries when none are
    given): every requested entry is a chain entry that needs this test, every (entry, index) unit is present exactly
    once with exactly the expected fields, a known index and its J, no survivors, no non-roots, and the singular branches are exactly the expected ones (compared by
    signature, restricted to the requested entries)."""
    chain = [json.loads(l) for l in open("c20chain.jsonl")]
    todo = [t["key"][0] for t in chain if t["verdict"] != "all dead"]
    all_todo = set(todo)
    unknown = sorted(set(entries) - set(todo)) if entries is not None else []
    if entries is not None:
        todo = [n for n in todo if n in entries]
    recs = [json.loads(l) for l in open(PROG)]

    def entry_of(r):  # the record's entry number if it can be read (fix round 5), else None
        k = r.get("key")
        return k[0] if isinstance(k, list) and k and type(k[0]) is int else None

    def in_scope(r):  # a full run checks every record; a subset run the records of its entries and unreadable ones
        return entries is None or entry_of(r) is None or entry_of(r) in todo

    def valid(r):  # exact fields, a known index, and the J of that index
        k = r.get("key")
        return (set(r) == FIELDS and isinstance(k, list) and len(k) == 2 and type(k[0]) is int and k[0] in all_todo
                and type(k[1]) is int and k[1] in L.SETS
                and r["J"] == L.SETS[k[1]] and isinstance(r["notroot"], int) and isinstance(r["survivors"], list)
                and isinstance(r["singular"], list))

    scoped = [r for r in recs if in_scope(r)]
    incomplete = [r.get("key") for r in scoped if not valid(r)]
    keys = [tuple(r["key"]) for r in scoped if valid(r)]
    duplicates = sorted({k for k in keys if keys.count(k) > 1})
    rows = {tuple(r["key"]): r for r in scoped if valid(r)}
    missing = [(n, i) for n in todo for i in L.SETS if (n, i) not in rows]
    extra = sorted(set(rows) - {(n, i) for n in todo for i in L.SETS})  # key sets must be equal (fix round 5)
    surv = sum(len(r["survivors"]) for r in rows.values())
    sing = {k: signature(r["singular"]) for k, r in rows.items() if r["singular"]}
    expected = {k: c for k, c in EXPECTED_SINGULAR.items() if k[0] in todo}
    nr = sum(r["notroot"] for r in rows.values())
    print(f"SUMMARY entries {len(todo)}, units {len(rows)}/{len(todo) * len(L.SETS)}, unknown entries {unknown}, "
          f"incomplete records {incomplete}, duplicate records {duplicates}, extra records {extra}, missing {missing}, survivors {surv}, notroot {nr}, singular branches "
          f"{sum(c for c, _ in sing.values())} at {sorted(sing.items())} (expected {sorted(expected.items())})",
          flush=True)
    bad = bool(unknown or incomplete or duplicates or extra or missing or surv or nr or sing != expected)
    if bad:
        print("FAIL: unknown entries, incomplete, duplicate or extra records, missing units, survivors, non-roots or unexpected singular branches")
    return 1 if bad else 0

if __name__ == "__main__":
    main()
    code = summary(set(map(int, sys.argv[1].split(","))) if len(sys.argv) > 1 else None)
    sys.stdout.flush()
    os._exit(code)  # skip interpreter teardown (python-flint aborted there with exit 134 after a complete run)
