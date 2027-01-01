"""Claude: exact constants in sympy.lambdify for ball arithmetic (fix of Codex referee finding 7, 31 Dec 2026).

Plain sympy.lambdify with dictionary modules prints a rational 81/2500 as the Python expression (81/2500), a binary
float, and pi as math.pi; Arb then encloses the float, not the rational. Importing this module replaces sympy.lambdify
(and sympy.utilities.lambdify.lambdify) by a wrapper that, whenever the modules are not "mpmath"/"numpy"/"math"
strings, prints every Rational as _Q(p, q) = arb(p)/arb(q) (a ball containing p/q at the working precision), every
Float as the exact rational of its binary value, and pi, E as arb.pi(), arb.const_e(). Integers stay Python ints
(exact). The generated source is checked to contain no float literal. Import it before any lambdify call."""

import re

import sympy
import sympy.utilities.lambdify  # noqa: F401  (loads the module)
import sys
from flint import arb
from sympy.printing.pycode import PythonCodePrinter

_L = sys.modules["sympy.utilities.lambdify"]
_ORIG = _L.lambdify


def _q(p: int, q: int) -> arb:
    return arb(p) / arb(q)


_ACTIVE = [False]


def _wrap(name, exact):
    orig = getattr(PythonCodePrinter, name)

    def method(self, e):
        return exact(e) if _ACTIVE[0] else orig(self, e)

    setattr(PythonCodePrinter, name, method)


def _exact_rational(e):
    r = sympy.Rational(e)
    return f"_Q({int(r.p)}, {int(r.q)})"


_wrap("_print_Rational", _exact_rational)
_wrap("_print_Half", _exact_rational)
_wrap("_print_Float", _exact_rational)
_wrap("_print_Pi", lambda e: "_PI()")
_wrap("_print_Exp1", lambda e: "_E()")


_FLOAT = re.compile(r"(?<![\w.])\d+\.\d*(e[-+]?\d+)?|(?<![\w.])\d+e[-+]?\d+")


def _is_numeric_backend(modules) -> bool:
    mods = modules if isinstance(modules, (list, tuple)) else [modules]
    return any(
        isinstance(m, str) and m in ("mpmath", "numpy", "math", "scipy", "sympy")
        for m in mods
    )


def lambdify(args, expr, modules=None, printer=None, **kw):
    if modules is None or printer is not None or _is_numeric_backend(modules):
        return _ORIG(args, expr, modules=modules, printer=printer, **kw)
    mods = list(modules) if isinstance(modules, (list, tuple)) else [modules]
    mods = [{"_Q": _q, "_PI": arb.pi, "_E": arb.const_e}] + mods
    _ACTIVE[0] = True
    try:
        f = _ORIG(args, expr, modules=mods, **kw)
    finally:
        _ACTIVE[0] = False
    import inspect

    code = inspect.getsource(f)
    body = code.split(":", 1)[1]
    if _FLOAT.search(body):
        raise ValueError(f"float literal left in lambdified code: {body[:200]}")
    return f


sympy.lambdify = lambdify
_L.lambdify = lambdify
