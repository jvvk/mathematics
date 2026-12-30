"""Independent symbolic check of the boxed expansion of q_n (Claude, 29 Dec 2026; no Codex code).
From A(1+s) = pi: pi s + sin(pi s) = sum_i D(pi (1+s) X_i), D(x) = x - sin x, solve for s by weight (S_{2j+1} has
weight j), expand E(1+s)^m = sum_h C(m,h) E s^h through weight 3, evaluate E of products of power sums exactly for X
uniform on the m-simplex (E prod X_j^a_j = prod a_j! / m^(rising sum a)), and expand in 1/m."""
import itertools
import sympy as sp

m, w, e = sp.symbols("m w e", positive=True)
L = 3
S = {j: sp.Symbol(f"S{2*j+1}") for j in range(1, L + 1)}

def D_series(x, upto):
    return sum((-1) ** (j + 1) * x ** (2 * j + 1) / sp.factorial(2 * j + 1) for j in range(1, upto + 1))

def trunc(expr):
    P = sp.Poly(sp.expand(expr), e)
    return sum(c * e ** k for (k,), c in P.terms() if k <= L)

s = sp.Integer(0)
for _ in range(L + 1):
    rhs = sum((-1) ** (j + 1) * w ** j / (2 * sp.factorial(2 * j + 1)) * (trunc(s ** (2 * j + 1)) + trunc((1 + s) ** (2 * j + 1)) * e ** j * S[j])
              for j in range(1, L + 1))
    s = trunc(rhs)

def partitions(seq):
    if not seq:
        yield []
        return
    first, rest = seq[0], seq[1:]
    for p in partitions(rest):
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]
        yield [[first]] + p

def expect_series(mono, h, x):
    """binomial(m, h) * E[mono] as a series in x = 1/m through x^3."""
    ks = []
    for j, Sj in S.items():
        ks += [2 * j + 1] * int(sp.degree(mono, Sj))
    tot = sum(ks)
    num = sum(sp.prod([1 / x - i for i in range(len(P))]) * sp.prod([sp.factorial(sum(B)) for B in P]) for P in partitions(ks)) if ks else 1
    den = sp.prod([1 / x + i for i in range(tot)]) if ks else 1
    binom = sp.prod([1 / x - i for i in range(h)]) / sp.factorial(h)
    return sp.series(sp.together(binom * num / den), x, 0, 4).removeO()

x = sp.symbols("x", positive=True)  # x = 1/m
ser = sp.Integer(1)
for h in range(1, L + 1):
    sh = sp.expand(trunc(s ** h)).subs(e, 1)
    for term in sp.Add.make_args(sp.expand(sh)):
        coeff, mono = term.as_independent(*S.values())
        ser += coeff * expect_series(mono, h, x)
ser = sp.expand(ser)
claim = 1 + w * x / 2 + w * (w - 12) * x ** 2 / 8 + w * (w ** 2 + 30 * w + 168) * x ** 3 / 48
diff = sp.simplify(sp.expand(ser - claim))
lines = ["E R^m = 1 + " + " + ".join(f"({sp.factor(ser.coeff(x, k))}) m^-{k}" for k in (1, 2, 3)),
         f"difference from the boxed formula through m^-3: {diff}"]
print("\n".join(lines))
from pathlib import Path
import os
if not os.environ.get("MUTATION_RUN"):  # mutation runs never overwrite the archived output
    (Path(__file__).resolve().parent / "expansion.txt").write_text("\n".join(lines) + "\n")
assert diff == 0, "expansion differs from the paper"
