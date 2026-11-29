"""Exact certificate for "The quiz show bound only gets better" (standard library only).

Run:  python3 certificate.py

1. Rebuilds Tables 1 and 2 of Yao-Lidbetter-Baykal-Gursoy (arXiv 2607.12867v1) exactly from the planar form
   (Lemma 2): v = max of M s + u over F, v_k from Theorem 4 written literally.
2. For every family in a grid of rational probabilities, checks the theorem over ALL M > 0: v and v_k are
   piecewise linear in M, so between consecutive breakpoints v = A1 M + B1 and v_k = A2 M + B2, and v/v_k is
   non-decreasing there exactly when A1 B2 - A2 B1 >= 0.
3. On every piece, checks the key lemma (the maximiser of F has u <= c_k s) and that v_k equals the largest
   corner line sigma_j (M + c_j) (Lemma 3).
All arithmetic is in Fraction. Checks raise SystemExit, so they also run under python -O.
"""

import sys
from fractions import Fraction as Fr
from itertools import combinations, combinations_with_replacement
from math import prod


def need(cond: bool, msg: str) -> None:
    if not cond:
        raise SystemExit("FAIL: " + msg)


def clip(poly: list, a: Fr, b: Fr, d: Fr) -> list:
    """Sutherland-Hodgman: keep the part of a convex polygon with a s + b u <= d."""
    out = []
    for i, p in enumerate(poly):
        q = poly[(i + 1) % len(poly)]
        fp, fq = a * p[0] + b * p[1] - d, a * q[0] + b * q[1] - d
        if fp <= 0:
            out.append(p)
        if fp * fq < 0:
            t = fp / (fp - fq)
            out.append((p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1])))
    dedup = []
    for p in out:
        if not dedup or dedup[-1] != p:
            dedup.append(p)
    if len(dedup) > 1 and dedup[0] == dedup[-1]:
        dedup.pop()
    return dedup


def polygon(alpha: list, only_v: bool) -> list:
    """F (all subsets) or G (whole set only). Each max-constraint is the set of its n+1 linear branches."""
    n = len(alpha)
    c = [(1 - a) / a for a in alpha]
    poly = [(Fr(0), Fr(0)), (Fr(2), Fr(0)), (Fr(2), Fr(2)), (Fr(0), Fr(2))]
    subsets = (
        [tuple(range(n))]
        if only_v
        else [S for r in range(1, n + 1) for S in combinations(range(n), r)]
    )
    for S in subsets:
        gS = 1 - prod((alpha[i] for i in S), start=Fr(1))
        for p in range(-1, n):
            a = sum((c[i] for i in S if i <= p), Fr(0))
            b = Fr(sum(1 for i in S if i > p))
            poly = clip(poly, a, b, gS)
    return poly


def best(poly: list, M: Fr) -> tuple:
    return max(poly, key=lambda q: M * q[0] + q[1])


def theorem4(alpha: list, M: Fr) -> tuple:
    """Theorem 4 of the source, 1-indexed as printed: a_i = M alpha_i/(1-alpha_i), b_i = 1."""
    n = len(alpha)
    a = [M * x / (1 - x) for x in alpha]
    b = [Fr(1)] * n
    k = min(
        l
        for l in range(1, n + 1)
        if sum((1 / b[i] for i in range(l, n)), Fr(0))
        <= sum(1 / a[i] for i in range(l))
    )
    lam = (a[k - 1] + b[k - 1]) / (
        a[k - 1] * sum(1 / a[i] for i in range(k))
        + b[k - 1] * sum((1 / b[i] for i in range(k, n)), Fr(0))
    )
    return k, lam, lam * (1 - prod(alpha, start=Fr(1)))


def check_family(alpha: list) -> int:
    n = len(alpha)
    c = [(1 - x) / x for x in alpha]
    C = [sum(c[:p], Fr(0)) for p in range(n + 1)]
    f = 1 - prod(alpha, start=Fr(1))
    PF, PG = polygon(alpha, False), polygon(alpha, True)
    brk = set()
    for P in (PF, PG):
        for p, q in combinations(P, 2):
            if p[0] != q[0]:
                M = (q[1] - p[1]) / (p[0] - q[0])
                if M > 0:
                    brk.add(M)
    pts = sorted(brk)
    tests = [pts[0] / 2] if pts else [Fr(1)]
    tests += [(x + y) / 2 for x, y in zip(pts, pts[1:])] + (
        [pts[-1] + 1] if pts else []
    )
    for M in tests:
        sF, uF = best(PF, M)
        sG, uG = best(PG, M)
        need(
            sF * uG - sG * uF >= 0,
            f"ratio decreases on the piece through M={M} for alpha={alpha}",
        )
        k, lam, vk = theorem4(alpha, M)
        need(M * sG + uG == vk, f"v_k is not G's support value at M={M}, alpha={alpha}")
        corner = [f * (M + c[j]) / (C[j] + (n - j) * c[j]) for j in range(n)]
        need(
            max(corner) == vk,
            f"v_k is not the largest corner line at M={M}, alpha={alpha}",
        )
        for q in PF:  # every maximiser, not just one
            if M * q[0] + q[1] == M * sF + uF:
                need(
                    q[1] <= c[k - 1] * q[0],
                    f"key lemma fails at M={M}, alpha={alpha}, point {q}",
                )
    return len(tests)


def tables() -> None:
    T1 = [
        ("0.001", 1, ".3094", ".1002", "32.39"),
        ("0.1", 1, ".3171", ".1151", "36.30"),
        ("1", 1, ".3867", ".2505", "64.78"),
        ("1.9", 1, ".4563", ".3860", "84.59"),
        ("2.1", 2, ".4773", ".4161", "87.18"),
        ("5.4", 2, ".9147", ".9129", "99.80"),
        ("5.6", 3, ".9445", ".9445", "100.00"),
        ("10", 3, "1.6722", "1.6722", "100.00"),
        ("100", 3, "16.5570", "16.5570", "100.00"),
    ]
    T2 = [
        ("0.1", 1, ".2925", ".1164", "39.79"),
        ("1", 1, ".3567", ".2640", "74.01"),
        ("1.9", 1, ".4209", ".4116", "97.79"),
        ("2.1", 2, ".4470", ".4470", "100.00"),
        ("4.2", 2, ".8465", ".8465", "100.00"),
        ("4.3", 3, ".8658", ".8658", "100.00"),
        ("10", 3, "1.9846", "1.9846", "100.00"),
    ]
    for alpha, T in (
        ([Fr(1, 5), Fr(2, 5), Fr(9, 10)], T1),
        ([Fr(1, 5), Fr(4, 5), Fr(9, 10)], T2),
    ):
        PF = polygon(alpha, False)
        print("alpha =", [str(x) for x in alpha])
        for Ms, k0, vk0, v0, pct in T:
            M = Fr(Ms)
            k, lam, vk = theorem4(alpha, M)
            s, u = best(PF, M)
            v = M * s + u
            need(
                k == k0
                and round(float(vk), 4) == float(vk0)
                and round(float(v), 4) == float(v0),
                f"table row M={Ms} does not reproduce",
            )
            mark = (
                "" if f"{float(100 * v / vk):.2f}" == pct else f"   <- printed {pct}%"
            )
            print(
                f"  M={Ms:>6} k={k} lambda={float(lam):.4f} v_k={vk} v={v} ratio={float(100 * v / vk):.2f}%{mark}"
            )
    k, lam, _ = theorem4([Fr(1, 5), Fr(2, 5), Fr(9, 10)], Fr(10))
    need(lam == Fr(182, 101), "lambda_3 at M=10 is not 182/101")
    print(
        "  Table 1 prints lambda_3 = 1.8200 at M = 10; exactly it is",
        lam,
        f"= {float(lam):.4f}",
    )


def main() -> int:
    tables()
    grid = [Fr(1, 10), Fr(1, 4), Fr(1, 2), Fr(3, 4), Fr(9, 10)]
    fams = [
        list(t) for n in range(1, 5) for t in combinations_with_replacement(grid, n)
    ]
    fams += [
        [Fr(1, 1000), Fr(1, 2), Fr(999, 1000)],
        [Fr(1, 3), Fr(1, 3), Fr(1, 3), Fr(1, 3), Fr(1, 3)],
        [Fr(1, 20), Fr(2, 7), Fr(3, 7), Fr(5, 8), Fr(19, 20)],
        [Fr(1, 2), Fr(3, 5), Fr(2, 3), Fr(5, 7), Fr(7, 9), Fr(9, 10)],
    ]
    pieces = sum(check_family(a) for a in fams)
    print(
        f"families={len(fams)} (all sorted 1-4 question families from {[str(x) for x in grid]} plus 4 extra, n<=6)"
    )
    print(
        f"linear pieces checked={pieces}: ratio non-decreasing on every piece, key lemma at every maximiser,"
    )
    print(
        "v_k (Theorem 4, literal) = support value of G = largest corner line on every piece"
    )
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
