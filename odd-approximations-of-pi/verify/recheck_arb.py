"""Independent recheck of every number in Theorems C and D of the MO 354383 note, including the two
remainder budgets of 10^-1500 in the proof of Theorem D.

Written from the paper, not from the Sage certificate: python-flint (Arb ball arithmetic) instead of Sage MPFI,
a different continued-fraction routine, a Clenshaw-free direct evaluation of g_M with an exact arb derivative
bound, and its own tail sums.  Every comparison below is a rigorous ball comparison; any failure raises.

Run: python3 -I recheck_arb.py      (python-flint >= 0.6; a few seconds on one core)
"""

from __future__ import annotations

import sys

from flint import arb, ctx


def cf_one_over_two_pi(terms: int, prec_bits: int) -> list[int]:
    """Partial quotients of 1/(2 pi) that are certain at this precision."""
    old = ctx.prec
    ctx.prec = prec_bits
    try:
        x = 1 / (2 * arb.pi())
        out: list[int] = []
        while len(out) < terms:
            lo, hi = x.lower().floor(), x.upper().floor()
            if lo.mid() != hi.mid():
                break
            a = int(lo.unique_fmpz())
            out.append(a)
            frac = x - a
            if frac.contains(0):
                break
            x = 1 / frac
        return out
    finally:
        ctx.prec = old


def denominators(a: list[int]) -> list[int]:
    q = [1, a[1]]
    for ai in a[2:]:
        q.append(ai * q[-1] + q[-2])
    return q


def check(name: str, ok: bool, detail: str) -> None:
    print(f"[{'PASS' if ok else 'FAIL'}] {name}: {detail}")
    if not ok:
        sys.exit(1)


def main() -> None:
    # 1. Continued fraction of alpha = 1/(2 pi).
    a = cf_one_over_two_pi(3000, 12000)
    q = denominators(a)
    check("3000 certain partial quotients", len(a) == 3000, f"got {len(a)}")
    check(
        "head of expansion",
        a[:12] == [0, 6, 3, 1, 1, 7, 2, 146, 3, 6, 1, 1],
        str(a[:12]),
    )
    check("largest quotient 10387", max(a[1:]) == 10387, str(max(a[1:])))
    check("q_R has 1531 digits", len(str(q[-1])) == 1531, str(len(str(q[-1]))))
    check(
        "denominators 1,6,19,25,44,333,710,103993",
        q[:8] == [1, 6, 19, 25, 44, 333, 710, 103993],
        str(q[:8]),
    )

    ctx.prec = 160
    pi = arb.pi()

    def b(j: int) -> arb:  # b_j for odd j: 4 / (pi j |j^2-4| |sin(j/2)|)
        return 4 / (pi * j * abs(arb(j * j - 4)) * abs((arb(j) / 2).sin()))

    # 2. B_J0 for J0 = 200001.
    J0 = 200_001
    B = 1 / (4 * arb(1).sin())
    for j in range(1, J0 + 1, 2):
        B += b(j)
    check(
        "B_J0 = 1.3110915239...", abs(B - arb("1.3110915239")) < arb("1e-10"), B.str(12)
    )

    # 3a. Dyadic block tail: on (A, 2A] with q_r <= 2A < q_{r+1}: sum b_j <= 2 q_{r+1} (1 + ln A) w / A^3.
    w = 2 / (pi * (1 - arb(4) / arb(J0) ** 2))
    tail, A = arb(0), J0
    while 2 * A < q[-2]:
        r = max(i for i in range(len(q)) if q[i] <= 2 * A)
        tail += 2 * arb(q[r + 1]) * (1 + arb(A).log()) * w / arb(A) ** 3
        A *= 2
    J = A
    check("dyadic tail <= 4.9e-9", tail.upper() < arb("4.9e-9"), tail.str(4))
    check("J ~ 10^1530", len(str(J)) - 1 == 1530, f"10^{len(str(J)) - 1}")

    # 3b. Range-lemma tail (Lemma 4.1) over ranges r0..R-1, odd-multiple term only for odd q_r.
    r0 = max(i for i in range(len(q)) if q[i] <= J0)
    tail2, worst, per_range = arb(0), arb(0), {}
    for r in range(r0, len(q) - 1):
        qr, qn = arb(q[r]), arb(q[r + 1])
        k = 1 / (1 - 4 / qr**2)
        t = (2 / pi) * k * qr / (qr - 2) ** 2 + (1 / pi) * k * qn / (qn / 2 - 2) ** 2
        if q[r] % 2:
            t += pi**3 / 24 * k * qn / qr**3
            if q[r] >= 103993:
                worst = max(worst, (qn / qr**3).upper(), key=lambda z: float(z.mid()))
        tail2 += t
        per_range[r] = t
    check("range-lemma tail <= 1.5e-5", tail2.upper() < arb("1.5e-5"), tail2.str(4))
    check(
        "odd q_r >= 103993 have q_{r+1}/q_r^3 <= 2.8e-10",
        worst < arb("2.8e-10"),
        worst.str(4),
    )
    big_odd = [r for r in range(r0, len(q) - 1) if q[r] % 2 and q[r] > 10**30]
    lim = arb(10) ** -3000
    check(
        "odd q_r in the far certified range have ratio < 1e-3000",
        all(arb(q[r + 1]) / arb(q[r]) ** 3 < lim for r in big_odd if q[r] > 10**1500),
        f"{len(big_odd)} odd ranges",
    )

    # 3c. The two remainder budgets in the proof of Theorem D (each must be below 10^-1500).
    # (i) modes J < m < q_R: covered by the Lemma 4.1 bounds of every range with q_{r+1} > J.
    rem1 = sum((per_range[r] for r in per_range if q[r + 1] > J), arb(0))
    check("modes J < m < q_R add < 1e-1500", rem1 < arb(10) ** -1500, rem1.str(3))
    # (ii) non-multiple terms of the ranges r >= R: each range adds at most (2k/pi) q_r/(q_r-2)^2 +
    # (k/pi) q_{r+1}/(q_{r+1}/2-2)^2 <= 6.01/(pi q_r) since q_r > 10^1530, and sum_{r>=R} 1/q_r <= 4/q_R
    # because q_{r+2} >= 2 q_r.
    qR = arb(q[-1])
    check("q_R > 10^1530", qR > arb(10) ** 1530, f"{len(str(q[-1]))} digits")
    rem2 = arb("6.01") * 4 / (pi * qR)
    check("non-multiple terms of ranges r >= R add < 1e-1500", rem2 < arb(10) ** -1500, rem2.str(3))
    check("certified sum exceeds 1.30 (so the false target B_inf <= 1.30 is rejected)", B > arb("1.30"), B.str(6))

    # 4. E_n <= 2 for n <= 10^3061: B_J + n T_J with T_J <= (1 + 4/J^2) / (pi (J - 1)^2).
    TJ = (1 + arb(4) / arb(J) ** 2) / (pi * (arb(J) - 1) ** 2)
    n0 = arb(10) ** 3061
    check(
        "E_n <= 2 for all n <= 10^3061",
        (B + tail + n0 * TJ).upper() < 2,
        (B + tail + n0 * TJ).str(10),
    )

    # 5. osc(g_601): g(x) = -sum_m c_m sin(m (x - 1/2)), c_m = fhat(m)/sin(m/2), m = 2 and odd m <= 601.
    M, N = 601, 8192

    def fhat(m: int) -> arb:
        if m == 2:
            return arb(1) / 8
        return -2 * (pi * m / 2).sin() / (pi * m * (m * m - 4))

    modes = [2] + list(range(1, M + 1, 2))
    c = {m: fhat(m) / (arb(m) / 2).sin() for m in modes}
    d2 = sum((arb(m) ** 2 * abs(c[m]) for m in modes), arb(0))
    h = 2 * pi / N
    gmax = gmin = None
    for i in range(N):
        y = h * i - arb(1) / 2
        g = -sum((c[m] * (m * y).sin() for m in modes), arb(0))
        dg = -sum((c[m] * m * (m * y).cos() for m in modes), arb(0))
        slack = abs(dg) * h / 2 + d2 * h * h / 8
        hi, lo = (g + slack).upper(), (g - slack).lower()
        gmax = hi if gmax is None or hi > gmax else gmax
        gmin = lo if gmin is None or lo < gmin else gmin
    osc = gmax - gmin
    check("osc(g_601) <= 1.046634831", osc.upper() < arb("1.046634831"), osc.str(12))
    BM = 1 / (4 * arb(1).sin()) + sum((b(j) for j in range(1, M + 1, 2)), arb(0))
    rest = B - BM + tail
    check("modes above 601 add <= 3.53e-6", rest.upper() < arb("3.53e-6"), rest.str(5))
    n1 = arb(10) ** 3050
    total = osc + rest + n1 * TJ
    check(
        "E_n <= 1.0466384 for all n <= 10^3050",
        total.upper() < arb("1.0466384"),
        total.str(10),
    )

    # 6. Lower bound E_693 >= 1.0466327 at theta = 4.858379.
    th, s = arb("4.858379"), arb(0)
    for k in range(1, 694):
        cv = (th + k).cos()
        if cv > 0:
            s += cv * cv
        elif not cv < 0:
            sys.exit(f"cos(theta + {k}) straddles 0")
    E693 = s - arb(693) / 4
    check("E_693 >= 1.0466327", E693.lower() > arb("1.0466327"), E693.str(10))

    # 7. Threshold in Theorem D: (2 - 1.0466384) / (pi^3/24) > 0.7379.
    thr = (2 - arb("1.0466384")) / (pi**3 / 24)
    check("S threshold > 0.7379", thr.lower() > arb("0.7379"), thr.str(6))
    print("ALL PASS")


if __name__ == "__main__":
    main()
