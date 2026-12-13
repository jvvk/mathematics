"""Low systems at 19 for multiplicity 7 (Claude 2026-12-13). Scaled reduction (NOTE_CORE (4)), own derivation:
pivot j (x_i = 0 below j, x_j = 1), a_r = 1, a_k = -sum_{k<i<=r} C(20-k,i-k) a_i x_k^(i-k), h = sum_{i=7}^r A_i a_i z^(i-7),
D = h(1), H = h - D z^12 (d = t) or H = h (D = 0, d > t). Every low label x_i (j < i < r) is 0 or a root of H;
a nonzero low witness with label 0 needs H(0) = 0. For j > 7 the root equation at Z_7 gives (A_8 - 13 A_7) a_8 = 0.
Usage: python3 low7.py <r>  -> prints the pivot analysis and writes Singular prime components to low7_r<r>.out."""

import re
import subprocess
import sys
from math import comb

import sympy as sp

P = 19
m = 7
A = {i: comb(20, i) // P for i in range(m, 19)}
z = sp.Symbol("z")
X = {i: sp.Symbol(f"x{i}") for i in range(m, 19)}


def Hpoly(r, xs):
    a = {r: sp.Integer(1)}
    for k in range(r - 1, m - 1, -1):
        a[k] = sp.expand(
            -sum(
                comb(20 - k, i - k) * a[i] * xs[k] ** (i - k)
                for i in range(k + 1, r + 1)
            )
        )
    h = sp.expand(sum(A[i] * a[i] * z ** (i - m) for i in range(m, r + 1)))
    D = sp.expand(h.subs(z, 1))
    return h, D, a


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

def sing(eqs, vars_, extra=""):
    src = (
        f"ring R = 19,({','.join(vars_)}),dp; ideal I = "
        + ",".join(str(e).replace("**", "^") for e in eqs)
        + "; ideal G = std(I); print(vdim(G)); print(G); "
        + extra
        + " quit;"
    )
    r = subprocess.run(["Singular", "-q"], input=src, capture_output=True, text=True, timeout=1500)
    lines = r.stdout.strip().splitlines()
    # Singular reports errors on stdout with exit 0: require vdim (an integer) then basis lines (fix round 4).
    basis = [ln.strip() for ln in lines[1:]]
    if (r.returncode != 0 or r.stderr.strip() or "?" in r.stdout or extra or not lines
            or not re.fullmatch(r"-?\d+", lines[0]) or not sing_basis(basis, vars_)
            or (basis == ["1"]) != (lines[0] == "0")):  # vdim 0 exactly for the unit ideal (fix round 5)
        raise RuntimeError(f"Singular failed (exit {r.returncode}): {r.stdout[:300]} {r.stderr[-300:]}")
    return r.stdout


if __name__ == "__main__":
    r = int(sys.argv[1])
    print(
        "A_i mod 19:",
        {i: A[i] % 19 for i in A},
        " A8 - 13 A7 mod 19 =",
        (A[8] - 13 * A[7]) % 19,
    )
    for j in range(m, r):
        xs = {
            i: (sp.Integer(0) if i < j else sp.Integer(1) if i == j else X[i])
            for i in range(m, r)
        }
        free = [X[i] for i in range(j + 1, r)]
        h, D, a = Hpoly(r, xs)
        for Dzero in (False, True):
            H = h if Dzero else sp.expand(h - D * z**12)
            eqs = [sp.expand(X[i] * H.subs(z, X[i])) for i in range(j + 1, r)]
            if Dzero:
                eqs.append(D)
            if j > m:
                eqs.append(
                    a[m + 1] if m + 1 < r else sp.Integer(0)
                )  # (A8 - 13A7) a_8 = 0 with A8-13A7 a unit
            # d = t needs D != 0: saturate with an inverse variable
            vars_ = [str(x) for x in free]
            if not Dzero:
                eqs.append(sp.expand(sp.Symbol("w") * D - 1))
                vars_.append("w")
            if not vars_:
                vals = [sp.expand(e) % 19 for e in eqs]
                print(
                    f"r={r} pivot {j} {'D=0' if Dzero else 'D!=0'}: no free vars; eq values mod 19 {vals}"
                )
                continue
            out = sing(eqs, vars_)
            first = out.splitlines()[0] if out else "?"
            print(f"r={r} pivot {j} {'D=0' if Dzero else 'D!=0'}: vdim {first}")
            print("   basis:", " ".join(out.splitlines()[1:])[:400])
