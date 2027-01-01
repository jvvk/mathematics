"""Claude: exact zero test of a sympy expression in Wolfram Engine (wolframscript): Simplify after TrigExpand and
Together, with the reals assumed for every symbol. True only when Wolfram returns exactly 0. One kernel per call;
callers run one at a time (two-kernel ceiling)."""

import os
import subprocess
import tempfile

import sympy as sp
from sympy.printing.mathematica import mathematica_code


def wl_zero(exprs, timeout=1800, assume=""):
    """exprs: list of sympy expressions. Returns a list of bools (True: proved 0)."""
    names = sorted({str(x) for e in exprs for x in sp.sympify(e).free_symbols})
    rn = {nm: f"v{i}" for i, nm in enumerate(names)}
    body = []
    for e in exprs:
        e = sp.sympify(e).subs({sp.Symbol(nm): sp.Symbol(rn[nm]) for nm in names}, simultaneous=True)
        e = e.xreplace({x: sp.Symbol(rn.get(str(x), str(x))) for x in e.free_symbols})
        body.append(mathematica_code(e))
    vars_ = ", ".join(rn.values()) or "dummy"
    code = (
        f"vars = {{{vars_}}};\n"
        "z[e_] := Module[{a = TrigExpand[e], r},\n"
        "  r = Simplify[Together[a], Element[vars, Reals]" + (f" && {assume}" if assume else "") + "];\n"
        "  If[r === 0, True, r2 = FullSimplify[r, Element[vars, Reals]]; r2 === 0]];\n"
        "res = {" + ", ".join(f"z[{b}]" for b in body) + "};\n"
        'Print["RESULT ", StringRiffle[ToString /@ res, " "]];\n'
    )
    with tempfile.NamedTemporaryFile("w", suffix=".wl", delete=False) as f:
        f.write(code)
        path = f.name
    try:
        out = subprocess.run(["wolframscript", "-file", path], capture_output=True, text=True, timeout=timeout)
    finally:
        os.unlink(path)
    line = [ln for ln in out.stdout.splitlines() if ln.startswith("RESULT ")]
    if not line:
        raise RuntimeError("wolfram: " + (out.stdout + out.stderr)[-500:])
    toks = line[0].split()[1:]
    return [tk == "True" for tk in toks]
