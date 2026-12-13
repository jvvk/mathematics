"""PROOF8 Section 3 claims: A_i units at 17 and 19; with D = 0 the low systems for r = 9, 10, 11 have no solution
for any pivot j (Claude's own equations, Singular over GF(p)). 2026-12-12."""
from math import comb
import re, subprocess, sympy as sp
for p in (17, 19):
    A = {i: comb(20, i) // p for i in range(8, p)}
    assert all(comb(20, i) % p == 0 for i in range(8, p))
    print(p, "A_i mod p:", {i: A[i] % p for i in A}, "all units:", all(A[i] % p for i in A), " A9-12A8:", (A[9] - 12 * A[8]) % p)
def system(p, r, j):
    """variables x_{j+1}..x_{r-1}; returns (vars, list of polys) for the D = 0 case"""
    A = {i: comb(20, i) // p for i in range(8, p)}
    xs = {i: (sp.Integer(0) if i < j else sp.Integer(1) if i == j else sp.Symbol(f"x{i}")) for i in range(8, r)}
    a = {r: sp.Integer(1)}
    for k in range(r - 1, 7, -1):
        a[k] = sp.expand(-sum(comb(20 - k, i - k) * a[i] * xs[k] ** (i - k) for i in range(k + 1, r + 1)))
    z = sp.Symbol("z")
    h = sum(A[i] * a[i] * z ** (i - 8) for i in range(8, r + 1))
    eqs = [sp.expand(h.subs(z, 1))]                          # D = h(1) = 0
    for i in range(j + 1, r): eqs.append(sp.expand(xs[i] * h.subs(z, xs[i])))
    if j > 8: eqs.append(a[9])                               # (A9 - 12 A8) a9 = 0, multiplier a unit
    V = [xs[i] for i in range(j + 1, r)]
    return V, eqs
# Singular output validation (fix round 5): print(G) gives one polynomial per line, with a comma at the end of every
# line but the last; each must be a polynomial in the ring's own variables, so "garbage" or a bare dimension fails.
_SF = r"(?:\d+|[A-Za-z_]\w*(?:\^\d+)?)"
_ST = _SF + r"(?:\*" + _SF + r")*"
_SE = re.compile(r"-?" + _ST + r"(?:[+-]" + _ST + r")*")


def sing_poly(s, names):
    return _SE.fullmatch(s) is not None and set(re.findall(r"[A-Za-z_]\w*", s)) <= set(map(str, names))


def sing_basis(lines, names):
    n = len(lines)
    return n > 0 and all(ln.endswith(",") == (i < n - 1) and sing_poly(ln[:-1] if i < n - 1 else ln, names)
                         for i, ln in enumerate(lines))

def singular_unit(p, V, eqs):
    if not V:
        return all(sp.Integer(e) % p != 0 for e in eqs if e.is_number) and any(e.is_number and sp.Integer(e) % p for e in eqs) or \
               any(e.is_number and sp.Integer(e) % p != 0 for e in eqs)
    vs = ",".join(str(v) for v in V)
    src = f"ring R = {p},({vs}),dp; ideal I = " + ",".join(str(e).replace("**", "^") for e in eqs) + "; ideal G = std(I); print(vdim(G)); print(size(G)); print(G[1]); quit;"
    r = subprocess.run(["Singular", "-q"], input=src, capture_output=True, text=True, timeout=600)
    out = r.stdout.split()
    # Singular reports errors on stdout with exit 0: require exactly vdim, size and G[1] (fix round 4).
    if (r.returncode != 0 or r.stderr.strip() or "?" in r.stdout or len(out) != 3
            or not re.fullmatch(r"-?\d+", out[0]) or not re.fullmatch(r"\d+", out[1])
            or not sing_poly(out[2], V) or out[1] == "0"
            or (out[2] == "1") != (out[0] == "0") or (out[2] == "1" and out[1] != "1")):  # consistent (fix round 5)
        raise RuntimeError(f"Singular failed (exit {r.returncode}): {r.stdout[:300]} {r.stderr[-300:]}")
    return out
NOTUNIT = []
for p in (19, 17):
    for r in (9, 10, 11):
        for j in range(8, r):
            V, eqs = system(p, r, j)
            if not V:
                consts = [int(e) % p for e in eqs if e.is_number]
                print(p, r, j, "no free vars; constant equations mod p:", consts, "-> unit" if any(c for c in consts) else "-> NOT unit")
                if not any(c for c in consts): NOTUNIT.append((p, r, j))
            else:
                out = singular_unit(p, V, eqs)
                print(p, r, j, V, "Singular vdim,size,G[1]:", out, "-> unit" if out[-1] == "1" else "-> CHECK")
                if out[-1] != "1": NOTUNIT.append((p, r, j))
import sys
print("PASS: D = 0 impossible for every r, pivot, p" if not NOTUNIT else f"FAIL {NOTUNIT}")
sys.exit(1 if NOTUNIT else 0)
