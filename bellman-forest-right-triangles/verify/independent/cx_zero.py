"""Claude: exact zero test by complex exponentials (own code). Every angle x of a trig function is a Z-linear
combination of atoms: inverse-trig terms, pi and free symbols. e^{ix} is then algebraic:
  e^{i atan a} = (1 + i a)/sqrt(1 + a^2),  e^{i asin a} = sqrt(1 - a^2) + i a,  e^{i acos a} = a + i sqrt(1 - a^2),
  e^{i pi} = -1, and a free angle symbol x gets a symbol X = e^{ix} (X conj = 1/X).
sin, cos need e^{ix} (integer coefficients); tan, cot need only e^{2ix}, so they allow half-integer coefficients.
Every identity used is exact for principal values: no branch assumption enters (folds of asin(sin), acos(cos) etc.
are range-checked where they are made). The result is an algebraic expression; its numerator is reduced modulo
r_j^2 = (radicand_j) for each square root r_j (innermost first) and must vanish identically. True = proved zero;
False = undecided (the test is sufficient, not necessary)."""

import sympy as sp

I_ = sp.I


class Undecided(Exception):
    pass


def _lin(x):
    """x as {atom: rational coefficient} plus a rational multiple of pi."""
    x = sp.expand(x)
    out = {}
    for term in sp.Add.make_args(x):
        coef, rest = term.as_coeff_Mul()
        if not coef.is_Rational:
            raise Undecided(f"non-rational coefficient {term}")
        if rest == 1:
            raise Undecided(f"constant angle {term}")
        out[rest] = out.get(rest, 0) + coef
    return out


class CX:
    def __init__(self, generic=lambda a: False):
        self.ex_cache = {}
        self.generic = generic

    def expi_atom(self, a):
        if a in self.ex_cache:
            return self.ex_cache[a]
        if a == sp.pi:
            r = sp.Integer(-1)
        elif self.generic(a):
            r = sp.Symbol(f"X_g{len(self.ex_cache)}")
        elif a.func == sp.atan:
            A = self.conv(a.args[0])
            r = (1 + I_ * A) / sp.sqrt(1 + A**2)
        elif a.func == sp.asin:
            A = self.conv(a.args[0])
            r = sp.sqrt(1 - A**2) + I_ * A
        elif a.func == sp.acos:
            A = self.conv(a.args[0])
            r = A + I_ * sp.sqrt(1 - A**2)
        elif a.is_Symbol:
            r = sp.Symbol("X_" + str(a))
        else:
            raise Undecided(f"atom {a}")
        self.ex_cache[a] = r
        return r

    def expi(self, x, mult=1):
        """e^{i mult x}; mult x must have integer coefficients."""
        r = sp.Integer(1)
        for atom, cf in _lin(x).items():
            n = cf * mult
            if not n.is_integer:
                raise Undecided(f"half angle {x}")
            r = r * self.expi_atom(atom) ** int(n)
        return r

    def conv(self, e):
        e = sp.sympify(e)
        if e.is_Atom:
            return e
        f = e.func
        if f in (sp.sin, sp.cos):
            E = self.expi(e.args[0])
            return (E - 1 / E) / (2 * I_) if f == sp.sin else (E + 1 / E) / 2
        if f in (sp.tan, sp.cot):
            E2 = self.expi(e.args[0], 2)
            t_ = (E2 - 1) / (I_ * (E2 + 1))
            return t_ if f == sp.tan else 1 / t_
        if f in (sp.atan, sp.asin, sp.acos):
            raise Undecided(f"bare inverse trig {e}")
        return f(*[self.conv(a) for a in e.args])


def _radicals(e):
    """square roots in e, innermost first."""
    rs = [
        p for p in sp.preorder_traversal(e) if p.is_Pow and p.exp == sp.Rational(1, 2)
    ]
    rs = list(dict.fromkeys(rs))
    rs.sort(key=lambda p: sp.count_ops(p))
    return rs


def cx_zero(expr, verbose=False, generic=lambda a: False):
    """generic(atom) True: treat that inverse-trig atom as a free angle (a stronger, generic identity)."""
    try:
        e = CX(generic).conv(sp.sympify(expr))
    except Undecided as ex:
        if verbose:
            print("undecided:", ex)
        return False
    num, _ = sp.fraction(sp.together(e))
    num = sp.expand(num)
    if num == 0:
        return True
    # generic roots: r_j symbols with r_j^2 = radicand (radicands rewritten in earlier r's), innermost first
    rads = _radicals(num)
    syms, rel = [], []
    sub = {}
    for j, r in enumerate(rads):
        rj = sp.Symbol(f"r{j}")
        rad = sp.together(r.base.xreplace(sub))
        rn, rd = sp.fraction(rad)
        syms.append(rj)
        rel.append((rj, sp.expand(rn), sp.expand(rd)))
        sub[r] = rj
    # also the reciprocal roots
    for r, rj in list(sub.items()):
        sub[1 / r] = 1 / rj
    n2 = sp.together(num.xreplace(sub))
    n2, _ = sp.fraction(n2)
    n2 = sp.expand(n2)
    # reduce: r_j^2 -> rn/rd, clearing rd (rd is nonzero): repeated pseudo-division from the outermost root in
    for rj, rn, rd in reversed(rel):
        P = sp.Poly(n2, rj)
        out = sp.Integer(0)
        deg = P.degree()
        for (d_,), cf in P.terms():
            q_, rem = divmod(d_, 2)
            out += cf * rn**q_ * rd ** (deg // 2 + 1 - q_) * rj**rem
        n2 = sp.expand(out)
        if n2 == 0:
            return True
    if verbose:
        print("residual ops", sp.count_ops(n2))
    return sp.expand(n2) == 0
