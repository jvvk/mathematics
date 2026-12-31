"""Independent check (Claude) of Codex's Moscow-cats certificates. Shares no code with certificates.py.

Each certificate file holds the first half of a word; the full word is half + reversed(half). Position i gets
q^i, digit = part. Claim: for P with a root q in (0,1), all k part sums agree at q. Checked two ways:
(1) exact: F_j - F_0 is divisible by P in Q[x] (sympy rem); (2) numeric: 60-digit root, part sums agree.
Also: P is irreducible over Q, has exactly one root in (0,1) (Sturm count), and N is the least length for which
1 + x + ... + x^(N-1) has integer remainder mod P with every coefficient divisible by k (the filter of Lemma 5).
The file labels are arbitrary (the k8 word starts with 2); the note relabels so that 0 lies in A_0.
"""
import sys
from pathlib import Path
from sympy import Poly, symbols, QQ
import mpmath as mp

x = symbols("x")
CERT = Path(__file__).resolve().parents[1] / "certificates"
POLYS = {
    "A": x**10 - x**7 - x**5 - x**3 + 1,
    "B": x**10 + x**9 - x**7 - x**6 - x**5 - x**4 - x**3 + x + 1,
    "D": 1 + x - sum(x**i for i in range(3, 8)) + sum(x**i for i in range(9, 14)) - sum(x**i for i in range(15, 20)) + x**21 + x**22,
    "C": x**18 - x**16 + x**14 - x**12 - x**9 - x**6 + x**4 - x**2 + 1,
}
CASES = [("k5short", 5, "A", 780), ("k5", 5, "B", 1638), ("k6", 6, "B", 5084), ("k7", 7, "C", 17200), ("k8", 8, "D", 8188)]

def first_admissible(P: Poly, k: int, limit: int) -> int:
    """Least m <= limit with S_m = 1 + ... + x^(m-1) = 0 in (Z/kZ)[x]/(P); P monic up to sign, so remainders are integral."""
    lc = int(P.LC())
    Pz = Poly(P.as_expr() * lc, x, domain=QQ)        # leading coefficient +1, same ideal
    s = Poly(0, x, domain=QQ)
    for m in range(1, limit + 1):
        s = (s * Poly(x, x, domain=QQ) + 1).rem(Pz)
        if all(int(c) % k == 0 for c in s.all_coeffs()):
            return m
    return -1

def main() -> int:
    mp.mp.dps = 60
    bad = 0
    for name, k, pname, N in CASES:
        half = (CERT / f"{name}.txt").read_text().strip()
        w = half + half[::-1]
        P = Poly(POLYS[pname], x, domain=QQ)
        ok_len = len(w) == N and set(w) == {str(j) for j in range(k)}
        F = []
        for j in range(k):
            coeffs = {i: 1 for i, c in enumerate(w) if c == str(j)}
            F.append(Poly.from_dict({(i,): 1 for i in coeffs}, x, domain=QQ))
        exact = all((F[j] - F[0]).rem(P).is_zero for j in range(1, k))
        f = lambda t: mp.polyval([int(c) for c in Poly(POLYS[pname], x).all_coeffs()], t)
        assert f(0) > 0 and f(1) < 0
        q = mp.findroot(f, (mp.mpf("0.0001"), mp.mpf("0.9999")), solver="anderson")
        sums = [mp.fsum(q**i for i, c in enumerate(w) if c == str(j)) for j in range(k)]
        spread = max(sums) - min(sums)
        irreducible = P.is_irreducible
        one_root = Poly(POLYS[pname], x).count_roots(0, 1) == 1
        first = first_admissible(P, k, N)
        good = ok_len and exact and 0 < q < 1 and spread < mp.mpf(10) ** -40 and irreducible and one_root and first == N
        bad += not good
        print(f"{name}: k={k} P={pname} N={len(w)} (n={len(w)-1}) parts={k} exact_divisible={exact} "
              f"q={mp.nstr(q, 15)} part_sum={mp.nstr(sums[0], 15)} spread={mp.nstr(spread, 3)} irreducible={irreducible} one_root_in_(0,1)={one_root} first_admissible_N={first} {'OK' if good else 'FAIL'}")
    print("ALL OK" if not bad else f"{bad} FAILED")
    return 1 if bad else 0

if __name__ == "__main__":
    sys.exit(main())
