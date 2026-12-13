"""Checks 24-25 setup (Claude 2026-12-13): the common row I = {12,13,14,16} at 17, indices 12 (J = {12,13,14,17,18})
and 2 (J = {14,17,18}). Forms of E = f(1)/17 by weight: near-zero witness weight 2 (valuation t = 1/5),
displacement weight 5 (valuation 1/2), through weight 10 (valuation 1). Coefficients mod 17, constant E(0)/17."""
import s17gen as G17
for name, J in (("i12", (12, 13, 14, 17, 18)), ("i2", (14, 17, 18))):
    rw = [x for x in G17.rows(J) if sorted(x[0]) == [12, 13, 14, 16]]
    print(name, "row", rw)
    I = [12, 13, 14, 16]
    V, wt, E = G17.Epoly(J, I, lambda k: 5 if k in I else 2, 10)
    W = lambda mm: sum(e * w for e, w in zip(mm, wt))
    z0 = (0,) * len(V)
    print("  V", V, "weights", wt, " E(0) =", E[z0], " E(0)/17 mod 17 =", (E[z0] // 17) % 17)
    for w in range(1, 11):
        terms = {mm: c % 17 for mm, c in E.items() if W(mm) == w and c % 17}
        if terms:
            fm = " + ".join(f"{c}*" + "*".join(f"{'d' if V[j] in I else 'y'}{V[j]}" + (f"^{e}" if e > 1 else "") for j, e in enumerate(mm) if e) for mm, c in sorted(terms.items()))
            print(f"  weight {w}: {fm}")
    lin_int = {V[j]: E.get(tuple(1 if t == j else 0 for t in range(len(V))), 0) for j in range(len(V)) if V[j] in I}
    print("  displacement linear coefficients over Z:", lin_int)
