# Audited copy, 2026-09-28: final range endpoint excluded; guaranteed exponents rounded down.
"""q/354383 certificate: lambda_n := max_{x>=0} |sum_k x_k e^{ik}|^2/|x|^2 <= n/4 + C for all n <= N0 (explicit).

Reduction: lambda_n = max_theta S_n(theta), S_n(theta) = sum_{k=1}^n cos_+(k+theta)^2.
Fourier: cos_+^2 = 1/4 + cos(2x)/4 + (1/2) sum_{j odd} beta_j cos(jx), |beta_j| = 8/(pi j |j^2-4|).
|sum_{k=1}^n cos(j(k+theta))| <= min(n, 1/|sin(j/2)|). Hence for every J:
  E_n := lambda_n - n/4 <= B_J + n T_J,  B_J = 1/(4 sin 1) + sum_{j odd<=J} 4/(pi j|j^2-4| |sin(j/2)|),
  T_J = sum_{j odd > J} 4/(pi j (j^2-4)) <= (1+eps)/(pi (J-1)^2).
B_J: exact terms (interval arithmetic) for j <= J0; for J0 < j <= J the dyadic-block lemma with alpha = 1/(2 pi):
  |sin(j/2)| = |sin(pi j alpha)| >= 2||j alpha||; on (A, 2A] with q_r <= 2A < q_{r+1} (convergent denominators of
  alpha) the points j alpha are (1/(2 q_{r+1}))-separated and ||j alpha|| >= 1/(2 q_{r+1}), so
  sum_{A<j<=2A} 1/||j alpha|| <= 4 q_{r+1} (1 + ln A) and the block adds <= 2 q_{r+1}(1 + ln A) w / A^3,
  w = 2/(pi (1 - 4/J0^2)) (from 4/(pi j|j^2-4| * 2||j alpha||) <= w/(j^3 ||j alpha||)).
Run: sage -python certify.py    (SageMath 10; a few seconds)
"""

from math import ceil, floor

from sage.all import ZZ, RealIntervalField

BITS = 12000
R = RealIntervalField(BITS)
RI = RealIntervalField(128)


def cf_alpha(maxterms: int) -> list[int]:
    """Guaranteed partial quotients of alpha = 1/(2 pi): stop when the interval's floor is ambiguous."""
    x = 1 / (2 * R.pi())
    a = []
    while len(a) < maxterms:
        lo, hi = x.lower().floor(), x.upper().floor()
        if lo != hi:
            break
        a.append(int(lo))
        f = x - lo
        if f.contains_zero():
            break
        x = 1 / f
    return a


def main() -> None:
    a = cf_alpha(3000)
    q = [ZZ(1), ZZ(a[1])]  # a[0] = 0; q_0 = 1, q_1 = a_1
    for i in range(2, len(a)):
        q.append(a[i] * q[-1] + q[-2])
    print(
        f"CF of 1/(2pi): {len(a)} guaranteed partial quotients, head {a[:12]}, max {max(a[1:])}; "
        f"q_last has {len(str(q[-1]))} digits"
    )
    assert q[1:6] == [6, 19, 25, 44, 333]

    J0 = 200_001
    pi = RI.pi()
    B = 1 / (4 * RI(1).sin())
    for j in range(1, J0 + 1, 2):
        B += 4 / (pi * j * abs(RI(j * j - 4)) * abs((RI(j) / 2).sin()))
    assert len(a) == 3000 and max(a[1:]) == 10387 and len(str(q[-1])) == 1531
    assert B > RI("1.3110915238") and B < RI("1.3110915240"), B
    print(f"B_J0 (J0 = {J0}) in [{float(floor(B.lower() * 10**12)) / 10**12:.12f}, {float(ceil(B.upper() * 10**12)) / 10**12:.12f}]")

    w = 2 / (pi * (1 - RI(4) / RI(J0) ** 2))
    tail, A, blocks = RI(0), ZZ(J0), 0
    # blocks (A, 2A] need q_{r+1} with q_r <= 2A; stop while 2A < q[-2] so q_{r+1} is known
    while 2 * A < q[-2]:
        r = max(i for i in range(len(q)) if q[i] <= 2 * A)
        tail += 2 * RI(q[r + 1]) * (1 + RI(A).log()) * w / RI(A) ** 3
        A, blocks = 2 * A, blocks + 1
    J = A  # B_J covers all j <= J
    Btot = B + tail
    print(
        f"dyadic tail over {blocks} blocks up to J ~ 10^{len(str(J)) - 1}: <= {float(tail.upper()):.3e}"
    )
    assert tail < RI("4.9e-9"), tail
    print(f"B_J <= {float(ceil(Btot.upper() * 10**12)) / 10**12:.12f}")

    # Odd-only range lemma (sharper, parity-aware): for odd j in [q_r, q_{r+1}),
    #   sum term_j <= [q_r odd] (4/pi)(pi^4/96) k q_{r+1}/q_r^3 + (2/pi) k q_r/(q_r-2)^2 + (1/pi) k q_{r+1}/(q_{r+1}/2-2)^2  [sum_{odd j>=X} j^-3 <= 1/(4(X-2)^2)]
    # (multiples m q_r, m odd; non-multiples with m <= a/2 have ||j alpha|| >= 1/(4 q_r); the rest have j >= q_{r+1}/2).
    r0 = max(i for i in range(len(q)) if q[i] <= J0)
    tail2, odd_ratio = RI(0), []
    for r in range(r0, len(q) - 1):
        qr, qn = RI(q[r]), RI(q[r + 1])
        k = 1 / (1 - 4 / qr**2)
        t = (2 / pi) * k * qr / (qr - 2) ** 2 + (1 / pi) * k * qn / (qn / 2 - 2) ** 2
        if q[r] % 2:
            t += (4 / pi) * (pi**4 / 96) * k * qn / qr**3
            odd_ratio.append(float((qn / qr**3).upper()))
        tail2 += t
    assert tail2 < RI("1.5e-5") and max(odd_ratio) <= 2.8e-10, (tail2, max(odd_ratio))
    J2 = q[-1] - 1  # ranges cover j < q_R; j = q_R (odd?) needs q_{R+1}, unknown, so it goes to the n*T tail
    B2 = B + tail2
    print(f"range lemma: tail over ranges r = {r0}..{len(q) - 2} (J up to 10^{len(str(J2)) - 1}) <= {float(tail2.upper()):.3e}; "
          f"B <= {float(ceil(B2.upper() * 10**12)) / 10**12:.12f}; max q_(r+1)/q_r^3 over odd q_r >= q_(r0): {max(odd_ratio):.3e}")
    for C in (2, RI("1.32")):
        N2 = (RI(C) - B2) * pi * (RI(J2) - 1) ** 2 * (1 - RI(4) / RI(J2) ** 2)
        print(f"  (range lemma) E_n <= {C} for all n <= 10^{N2.lower().log10().floor()} "
              f"(log10 N lower bound: {N2.lower().log10()})")
    thr = (2 - B2 - RI("1e-6")) / ((4 / pi) * (pi**4 / 96) * RI("1.0000001"))
    print(f"CONDITIONAL: if sum over odd q_r beyond the certified range of q_(r+1)/q_r^3 <= {float(thr.lower()):.4f} "
          f"(plus O(1/q_r) terms < 1e-6), then E_n <= 2 for ALL n")
    for C in (2, RI("1.32")):
        C = RI(C)
        eps = RI(4) / RI(J) ** 2
        N0 = (C - Btot) * pi * (RI(J) - 1) ** 2 / (1 + eps / (1 - eps))
        assert N0.lower() > 0
        if C == 2:
            assert float(N0.lower().log10()) > 3061, N0
        print(
            f"E_n <= {float(C.lower())} for all n <= N0, log10 N0 >= {float(N0.lower().log10()):.1f}"
        )


if __name__ == "__main__":
    main()
