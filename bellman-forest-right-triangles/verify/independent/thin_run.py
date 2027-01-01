"""Claude: driver for thin_cons (bracketed root of Codex's equation; geometry rebuilt in thin_cons)."""

from mpmath import findroot, mp, mpf

from thin_cons import residual


def F_safe(k, x, mode):
    try:
        return residual(k, x, mode)[0]
    except (AttributeError, AssertionError, TypeError, ZeroDivisionError):
        return None


def root(k, mode, lo="0.50", hi="0.56", n=60):
    k = mpf(k)
    xs = [mpf(lo) + (mpf(hi) - mpf(lo)) * i / n for i in range(n + 1)]
    vals = [F_safe(k, x, mode) for x in xs]
    br = [
        (xs[i], xs[i + 1])
        for i in range(n)
        if vals[i] is not None and vals[i + 1] is not None and vals[i] * vals[i + 1] < 0
    ]
    roots = [
        findroot(lambda xx: residual(k, xx, mode)[0], b, solver="anderson") for b in br
    ]
    return roots


if __name__ == "__main__":
    for mode, ks in (
        ("S", ["0.001", "0.01", "0.05", "0.1", "0.2", "0.278"]),
        ("D0", ["0.001", "0.01", "0.03", "0.0558", "0.056"]),
        ("D1", ["0.0558", "0.056", "0.1", "0.2", "0.23321"]),
    ):
        for kk in ks:
            rs = root(kk, mode)
            for x in rs:
                F, Esc, g, ex = residual(mpf(kk), x, mode)
                pcs = [v for _, v in g["pR"] + g["pL"]]
                print(
                    mode,
                    kk,
                    "x",
                    mp.nstr(x, 16),
                    "E/q",
                    mp.nstr(Esc, 16),
                    "len-E/q",
                    mp.nstr(g["length"] - Esc, 3),
                    "min piece",
                    mp.nstr(min(pcs), 5),
                    "E",
                    mp.nstr(g["q"] * Esc, 16),
                    "angR",
                    [mp.nstr(v, 6) for v in g["angR"]],
                    "angL",
                    [mp.nstr(v, 6) for v in g["angL"]],
                )
            if not rs:
                print(mode, kk, "no root")
