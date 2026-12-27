"""Independent end-to-end check of both theorems of box-search.tex. Shares no code with construct_agl.py,
closed.py, verify_writeup.py or verify_agl_writeup.py.

For each instance it lists every order of the strategy with its probability (weights typed in from the note),
computes for every pair of boxes the expected time until both are opened, straight from the definition of the
game, and compares it with T - e3/e2, where e2 and e3 are summed over all pairs and triples of boxes.
Exact rational arithmetic throughout. Negative controls at the end must fail.

    python3 recheck_independent.py        # ends RECHECK PASSED
"""

from __future__ import annotations
import sys as _sysO
if _sysO.flags.optimize:
    raise SystemExit("run without -O: the checks use assert")

from fractions import Fraction as Q
from itertools import combinations, product


# ---------- finite field GF(p^e): elements are tuples of coefficients, low degree first ----------
class GF:
    def __init__(self, q: int):
        p = next(d for d in range(2, q + 1) if q % d == 0)
        e, t = 0, 1
        while t < q:
            t *= p
            e += 1
        if t != q:
            raise ValueError(f"{q} is not a prime power")
        self.p, self.e, self.q = p, e, q
        self.mod = self._irreducible()
        self.elems = list(product(range(p), repeat=e))

    def _mul_raw(self, x, y, mod):
        p, e = self.p, self.e
        r = [0] * (2 * e)
        for i, xi in enumerate(x):
            for j, yj in enumerate(y):
                r[i + j] = (r[i + j] + xi * yj) % p
        for d in range(
            2 * e - 1, e - 1, -1
        ):  # reduce by the monic modulus x^e + mod[e-1] x^(e-1) + ...
            coef = r[d]
            if coef:
                r[d] = 0
                for k in range(e):
                    r[d - e + k] = (r[d - e + k] - coef * mod[k]) % p
        return tuple(r[:e])

    def _irreducible(self):
        p, e = self.p, self.e
        if e == 1:
            return (0,)
        zero = tuple([0] * e)
        nonzero = [x for x in product(range(p), repeat=e) if x != zero]
        for mod in product(range(p), repeat=e):
            # irreducible iff the quotient ring has no zero divisors
            if all(self._mul_raw(x, y, mod) != zero for x in nonzero for y in nonzero):
                return mod
        raise RuntimeError

    def add(self, x, y):
        return tuple((a + b) % self.p for a, b in zip(x, y))

    def mul(self, x, y):
        if self.e == 1:
            return ((x[0] * y[0]) % self.p,)
        return self._mul_raw(x, y, self.mod)


# ---------- the game ----------
def check_strategy(m: int, a: Q, b: Q, orders: list[tuple[Q, list[int]]]) -> bool:
    """orders: (probability, list of box ids in opening order); boxes 0..m-1 have time a, m..2m-1 time b."""
    t = [a] * m + [b] * m
    n = 2 * m
    assert sum(pr for pr, _ in orders) == 1 and all(pr > 0 for pr, _ in orders)
    for _, o in orders:
        assert sorted(o) == list(range(n))
    e2 = sum(t[x] * t[y] for x, y in combinations(range(n), 2))
    e3 = sum(t[x] * t[y] * t[z] for x, y, z in combinations(range(n), 3))
    value = sum(t) - e3 / e2
    exp = {H: Q(0) for H in combinations(range(n), 2)}
    for pr, o in orders:
        done = {}
        clock = Q(0)
        for box in o:
            clock += t[box]
            done[box] = clock
        for x, y in exp:
            exp[x, y] += pr * max(done[x], done[y])
    return all(v == value for v in exp.values())


def place(word: str, p_box_of_rank: list[int], q_box_of_rank: list[int]) -> list[int]:
    """the order: the j-th P of the word opens the P-box of rank j (and so for Q); ranks 1..m, lists 0-based."""
    o, jp, jq = [], 0, 0
    for letter in word:
        if letter == "P":
            o.append(p_box_of_rank[jp])
            jp += 1
        else:
            o.append(q_box_of_rank[jq])
            jq += 1
    return o


def lam_mu(m: int, a: Q, b: Q) -> tuple[Q, Q]:
    D = (m - 1) * (a * a + b * b) + 2 * m * a * b
    E = (m * m - 1) * (a * a + b * b) + 2 * (m * m - m + 1) * a * b
    lam = ((m + 1) * (a * a + b * b) + 2 * (m - 2) * a * b) / ((m + 1) * D)
    mu = (
        (m - 2) * (m + 1) * a * a
        + 6 * (m * m - m + 1) * a * b
        + (5 * m - 4) * (m + 1) * b * b
    ) / (6 * E)
    return lam, mu


def theta(m: int, a: Q, b: Q) -> Q:
    if m % 2 == 0:
        return ((m * m + 2) * a + (m * m - 4) * b) / (3 * m * (m * a + (m - 2) * b))
    return (m + 1) * (a + b) / (3 * ((m + 1) * a + (m - 1) * b))


def words(m: int) -> dict[str, str]:
    return {
        "A": "P" * m + "Q" * m,
        "B": "Q" * m + "P" * m,
        "C": "PQ" * m,
        "D": "QP" * m,
    }


# ---------- Theorem 1: m a prime power ----------
def theorem1(
    m: int, a: Q, b: Q, *, th_override=None, lam_shift=Q(0)
) -> list[tuple[Q, list[int]]]:
    F = GF(m)
    els = F.elems  # P-box i and Q-box i both correspond to element els[i]
    idx = {
        x: i for i, x in enumerate(els)
    }  # rank of a field element = its index + 1 here
    lam, mu = lam_mu(m, a, b)
    lam += lam_shift
    tC = theta(m, a, b) if th_override is None else th_override
    tD = theta(m, b, a) if th_override is None else th_override
    W = words(m)
    cols = [
        ("A", False, lam * (1 - mu)),
        ("B", False, lam * mu),
        ("C", False, (1 - lam) * (1 - mu) * tC),
        ("C", True, (1 - lam) * (1 - mu) * (1 - tC)),
        ("D", False, (1 - lam) * mu * tD),
        ("D", True, (1 - lam) * mu * (1 - tD)),
    ]
    zero = tuple([0] * F.e)
    units = [u for u in els if u != zero]
    maps = len(units) * len(els)
    out = []
    for w, flip, pr in cols:
        if pr == 0:
            continue
        for u in units:
            for c in els:
                rank = [
                    idx[F.add(F.mul(u, x), c)] for x in els
                ]  # 0-based rank of box i
                p_of = [0] * m
                q_of = [0] * m
                for i in range(m):
                    p_of[rank[i]] = i
                    rq = (m - 1 - rank[i]) if flip else rank[i]
                    q_of[rq] = m + i
                out.append((pr / maps, place(W[w], p_of, q_of)))
    return out


# ---------- Theorem 2: 2m+1 prime ----------
def theorem2(m: int, a: Q, b: Q) -> list[tuple[Q, list[int]]]:
    ell = 2 * m + 1
    fold = lambda x: min(x % ell, ell - x % ell)
    lam, mu = lam_mu(m, a, b)
    W = words(m)
    probs = {
        "A": lam * (1 - mu),
        "B": lam * mu,
        "C": (1 - lam) * (1 - mu),
        "D": (1 - lam) * mu,
    }
    rankings = []
    for v in range(1, m + 1):  # representatives of F_ell^* / {+-1}
        rk = [fold(v * z) for z in range(1, m + 1)]  # rank of box z (1..m)
        assert sorted(rk) == list(range(1, m + 1))
        rankings.append(rk)
    out = []
    for w, pr in probs.items():
        for rP in rankings:
            for rQ in rankings:
                p_of = [0] * m
                q_of = [0] * m
                for z in range(m):
                    p_of[rP[z] - 1] = z
                    q_of[rQ[z] - 1] = m + z
                out.append((pr / (m * m), place(W[w], p_of, q_of)))
    return out


def is_prime(x: int) -> bool:
    return x > 1 and all(x % d for d in range(2, int(x**0.5) + 1))


if __name__ == "__main__":
    ratios = [(1, 1), (1000, 1), (1, 997), (3, 7), (22, 5)]
    ok = True
    for m in [2, 3, 4, 5, 7, 8, 9, 11]:
        for a, b in ratios:
            orders = theorem1(m, Q(a), Q(b))
            r = check_strategy(m, Q(a), Q(b), orders)
            ok &= r
            print(
                f"Theorem 1  m={m:2d} a:b={a}:{b}  orders={len(orders)} (bound {6 * m * (m - 1)})  {'OK' if r else 'FAIL'}",
                flush=True,
            )
    for m in [2, 3, 5, 6, 8, 9, 11, 14]:
        assert is_prime(2 * m + 1)
        for a, b in ratios:
            orders = theorem2(m, Q(a), Q(b))
            r = check_strategy(m, Q(a), Q(b), orders)
            ok &= r
            print(
                f"Theorem 2  m={m:2d} a:b={a}:{b}  orders={len(orders)} (bound {4 * m * m})  {'OK' if r else 'FAIL'}",
                flush=True,
            )
    # negative controls: each must FAIL
    controls = {
        "Theorem 1 without the reversed coupling (theta = 1)": lambda: check_strategy(
            5, Q(3), Q(7), theorem1(5, Q(3), Q(7), th_override=Q(1))
        ),
        "Theorem 1 with theta = 1/2": lambda: check_strategy(
            4, Q(3), Q(7), theorem1(4, Q(3), Q(7), th_override=Q(1, 2))
        ),
        "Theorem 1 with lambda shifted by 1/100": lambda: check_strategy(
            5, Q(3), Q(7), theorem1(5, Q(3), Q(7), lam_shift=Q(1, 100))
        ),
    }
    for name, run in controls.items():
        r = run()
        ok &= not r
        print(f"control: {name}: {'rejected (good)' if not r else 'ACCEPTED (bad)'}")
    try:  # composite modulus: the folded maps are not rankings, or the strategy fails
        r = check_strategy(4, Q(3), Q(7), theorem2(4, Q(3), Q(7)))
        ok &= not r
        print(
            f"control: Theorem 2 with 2m+1 = 9: {'rejected (good)' if not r else 'ACCEPTED (bad)'}"
        )
    except AssertionError:
        print("control: Theorem 2 with 2m+1 = 9: rejected (good, not a ranking)")
    print("RECHECK PASSED" if ok else "RECHECK FAILED")
    raise SystemExit(0 if ok else 1)
