"""Check 21, index 3, D = 0 outer pattern (Claude 2026-12-13): chart test with msolve, replacing the slow Singular
std of c21d.py for y14 = new. The homogeneous exact-pattern system (s17proj.gpoly / divdiffs) has only the origin as
zero over the algebraic closure of F_1009 iff every affine chart X_j = 1 is inconsistent (reduced GB = [1]).
Cross-check: the four cases c21d.py found finite must also give [1] in every chart.
Mutants: drop each equation of the y14 = new system; some chart must become consistent."""
import json
import os
import re
import subprocess
import sys
import tempfile

import sympy as sp

from s17proj import Xs, divdiffs, gpoly

J = (11, 13, 16, 18)
base = {7: 1, 8: 1, 10: 1, 9: 0, 17: 2, 12: 3, 15: 3}
CASES = {f"y14 = {lab}": {**base, 14: v} for lab, v in (("0", 0), ("q", 1), ("r0", 2), ("s", 3), ("new", 4))}
PR = 1009


def chart_consistent(eqs, n, j):
    vs = [v for i, v in enumerate(Xs[: n + 1]) if i != j]
    sub = {Xs[j]: 1}
    polys = []
    for e in eqs:
        p = sp.Poly(sp.expand(e.subs(sub)), *vs, modulus=PR)
        if not p.is_zero:
            polys.append(p)
    if any(p.is_ground for p in polys):
        return False
    body = ",\n".join(str(p.as_expr()).replace("**", "^") for p in polys)
    with tempfile.NamedTemporaryFile("w", suffix=".ms", delete=False) as f:
        f.write(",".join(map(str, vs)) + f"\n{PR}\n" + body + "\n")
        fn = f.name
    r = subprocess.run(["msolve", "-g", "2", "-f", fn], capture_output=True, text=True, timeout=1800)
    if r.returncode != 0:
        raise RuntimeError(f"msolve exit {r.returncode}: {r.stderr[:300]}")  # a crash is never read as an answer
    body = "".join(ln.strip() for ln in r.stdout.splitlines() if ln.strip() and not ln.startswith("#"))
    if not (body.startswith("[") and body.endswith("]:")):
        raise RuntimeError(f"malformed msolve output: {r.stdout[:300]}")
    if body == "[1]:":
        return False
    # Every basis element must be a polynomial in the ring's variables with no constant element (fix round 2;
    # round 3 checks the terms by a grammar instead of a sympy parse, which took minutes on large bases).
    names = {str(v) for v in vs}
    elems = body[1:-2].split(",")
    if not elems or not all(well_formed(e, names) for e in elems):
        raise RuntimeError(f"malformed msolve basis: {body[:300]}")
    return True


FACTOR = re.compile(r"(\d+)|([A-Za-z_]\w*)(?:\^(\d+))?")


_F = r"(?:\d+|[A-Za-z_]\w*(?:\^\d+)?)"
TERM = re.compile(_F + r"(?:\*" + _F + r")*")
EXPR = re.compile(r"[+-]?" + TERM.pattern + r"(?:[+-]" + TERM.pattern + r")*")


def parse_poly(e: str, names: list[str]) -> dict[tuple[int, ...], int] | None:
    """Parse a sum of terms c*v^k*... into {exponent vector: coefficient mod PR}, combining like terms; None unless
    the whole string matches the grammar  [+-]? term ([+-] term)*  with term = factor (* factor)*, factor = integer
    or variable[^integer], and no whitespace or repeated signs (msolve prints none), and every variable is one of
    the ring's. Fix round 5: "X 1", "1 2*X1" and "++X1" are rejected. Zero coefficients are dropped."""
    if EXPR.fullmatch(e) is None:
        return None
    idx = {v: i for i, v in enumerate(names)}
    out: dict[tuple[int, ...], int] = {}
    for sign, term in re.findall(r"([+-]?)([^+-]+)", e):
        coef, exps = (-1 if sign == "-" else 1), [0] * len(names)
        for f in term.split("*"):
            m = FACTOR.fullmatch(f)
            if m.group(1):
                coef *= int(m.group(1))
            else:
                if m.group(2) not in idx:
                    return None
                exps[idx[m.group(2)]] += int(m.group(3) or 1)
        key = tuple(exps)
        out[key] = (out.get(key, 0) + coef) % PR
    return {k: c for k, c in out.items() if c}


def well_formed(e: str, names: set[str] | list[str]) -> bool:
    """True iff e parses as a polynomial in the ring's variables that is nonconstant after combining terms mod PR."""
    P = parse_poly(e, sorted(names))
    return P is not None and any(any(k) for k in P)


def charts(Ymap, drop=None):
    n = max(Ymap.values())
    Y = {k: (Xs[v] if v else sp.Integer(0)) for k, v in Ymap.items()}
    eqs = divdiffs(gpoly(J, Y), n)
    if drop is not None:
        eqs = eqs[:drop] + eqs[drop + 1 :]
    return [chart_consistent(eqs, n, j) for j in range(n + 1)], len(eqs)


PROGRESS = "c21f_progress.jsonl"  # one line per finished unit; with RESUME=1 a rerun skips finished units


def run_unit(key: str, done: dict) -> list[bool]:
    if key in done:
        return done[key]["res"]
    if key.startswith("drop "):
        res, ne = charts(CASES["y14 = new"], int(key[5:]))
    else:
        res, ne = charts(CASES[key])
    rec = {"key": key, "res": res, "ne": ne}
    with open(PROGRESS, "a") as f:
        f.write(json.dumps(rec) + "\n")
    done[key] = rec
    return res


if __name__ == "__main__":
    which = sys.argv[1:] or list(CASES)
    done: dict = {}
    # Expected shapes, from the case definitions alone: a case with top index n has n + 1 divided differences
    # (equations) and n + 1 charts; a drop-one mutant of y14 = new has one equation fewer. Fix round 5: cached
    # records must match these exactly, and the mutants iterated are fixed here, not read from the cache.
    n_new = max(CASES["y14 = new"].values())
    MUTANTS = [f"drop {k}" for k in range(n_new + 1)]
    expect = {k: (max(Y.values()) + 1, max(Y.values()) + 1) for k, Y in CASES.items()}  # (equations, charts)
    expect.update({m: (n_new, n_new + 1) for m in MUTANTS})
    valid_keys = set(expect)
    if not sys.argv[1:] and os.environ.get("RESUME") != "1" and os.path.exists(PROGRESS):
        os.replace(PROGRESS, PROGRESS + ".prev")  # a fresh run by default; RESUME=1 resumes an interrupted one
    if not sys.argv[1:] and os.path.exists(PROGRESS):
        for ln in open(PROGRESS):
            rec = json.loads(ln)
            k = rec.get("key")
            if (set(rec) != {"key", "res", "ne"} or k not in valid_keys or k in done
                    or type(rec["ne"]) is not int or rec["ne"] != expect[k][0]
                    or not isinstance(rec["res"], list) or len(rec["res"]) != expect[k][1]
                    or not all(isinstance(x, bool) for x in rec["res"])):
                raise RuntimeError(f"invalid or duplicate checkpoint record: {ln.strip()[:200]}")
            done[k] = rec
    fail = False
    for name in which:
        res = run_unit(name, done) if not sys.argv[1:] else charts(CASES[name])[0]
        ne = done[name]["ne"] if name in done else charts(CASES[name])[1]
        if ne != expect[name][0]:
            raise RuntimeError(f"{name}: {ne} equations, expected {expect[name][0]}")
        fail |= any(res)
        print(f"{name}: charts consistent {res} -> {'empty: excluded' if not any(res) else 'NOT empty'} ({ne} equations)", flush=True)
    if not sys.argv[1:]:
        for k, m in enumerate(MUTANTS):  # every equation of the y14 = new system
            res = run_unit(m, done)
            if done[m]["ne"] != expect[m][0]:
                raise RuntimeError(f"{m}: {done[m]['ne']} equations, expected {expect[m][0]}")
            fail |= not any(res)
            print(f"   mutant (y14 = new) drop eq {k}: {'detected' if any(res) else 'NOT detected'} {res}", flush=True)
    sys.exit(1 if fail else 0)
