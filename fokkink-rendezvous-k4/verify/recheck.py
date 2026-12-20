"""Independent recheck (gate J4). Shares no code with upper/, lower/ or coupling/.

Rebuilds from the definitions in the paper and in Du, arXiv:2612.11388v1, (35)-(45):
  1. the six-word counts S_0..S_5 and the bound 82837381/23265724;
  2. the 1,850-word counts and the upper bound of Theorem 1.1;
  3. Theorem 1.2(1): the exact value of Du's matrix on the 147-leaf witness law,
     with an independent coordinator recursion, for Du's charges and formal charge r,
     and the fixed-point ceiling a/(1-b).
Usage: python3 recheck.py DU_ZIP      (Du's archive is only read, never executed)
"""

import csv
import hashlib
import io
import sys
import zipfile
from fractions import Fraction as Fr
from functools import cache
from itertools import permutations
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
PERMS = [p for p in permutations(range(4)) if p[0] != 0]  # pi(0) != 0, |P| = 18
DERANG = [p for p in PERMS if all(p[i] != i for i in range(4))]  # 9 derangements


def survivors_upper(words, weights, h):
    """S_t = sum_{u,v} w_u w_v #{derangements pi : u_i != pi(v_i), i <= t}, exact in int64."""
    W = np.array(weights, dtype=np.int64)
    arr = np.array([[int(c) for c in w] for w in words])
    alive = np.ones((len(DERANG), len(words), len(words)), dtype=bool)
    S = []
    for t in range(h + 1):
        count = alive.sum(axis=0, dtype=np.int64)          # <= 9 per pair
        inner = count @ W                                   # <= 9 * 10^8 per entry
        assert int(W.sum())*9*int(W.max()) < 2**63
        S.append(int(W @ inner))
        if t == h:
            break
        for k, p in enumerate(DERANG):
            pv = np.array([p[b] for b in arr[:, t]])
            alive[k] &= arr[:, t][:, None] != pv[None, :]
    return S


def renewal(S, p, q):
    A = Fr(sum(S[:-1]), S[0])
    B = Fr(S[-1], S[0])
    a = lambda x: (4 * x - x * x) / (1 - x * x)
    k = lambda x: (1 - x) / (1 + x)
    R = (a(p) + k(p) * (Fr(43, 18) + (a(q) + k(q) * A) / 2)) / (1 - k(p) * k(q) * B / 2)
    return 1 + Fr(3, 4) * R


def check_upper():
    six = ["12333", "13201", "21333", "23120", "31210", "32102"]
    S = survivors_upper(six, [1] * 6, 5)
    assert S == [324, 252, 198, 162, 114, 74], S
    m6 = renewal(S, Fr(8, 25), Fr(8, 25))
    assert m6 == Fr(82837381, 23265724)
    with (HERE / "upper" / "strategy.csv").open() as f:
        rows = [r for r in csv.reader(f) if r and r[0][0].isdigit()]
    words = [r[0] for r in rows]
    weights = [int(r[1]) for r in rows]
    assert len(words) == 1850 and sum(weights) == 10**8
    S = survivors_upper(words, weights, 18)
    assert (
        S[0] == 9 * 10**16
        and sum(S[:-1]) == 358173669184241742
        and S[-1] == 151230524633214
    )
    m = renewal(S, Fr(31961, 100000), Fr(31266, 100000))
    assert m == Fr(
        8642218548713593653140190754107302755, 2429685841137956067665655775020875756
    )
    print("upper: six words", float(m6), "| long law", float(m))


# ---------- Du's matrix (40)-(45), rebuilt independently ----------
INDEX = {p: i for i, p in enumerate(PERMS)}
MEET = {
    (a, b): frozenset(i for i, p in enumerate(PERMS) if p[b] == a)  # E_ab: pi(b) = a
    for a in range(4)
    for b in range(4)
}


@cache
def D(S):
    """Coordinated cost (40); S is a frozenset of surviving permutation indices."""
    if not S:
        return 0
    return len(S) + min(D(S - E) for E in MEET.values() if S & E)


@cache
def D_fixed(S, w):
    """(41): the second player's next visits w are prescribed; the first is free."""
    if not S:
        return 0
    if not w:
        return D(S)
    return len(S) + min(D_fixed(S - MEET[a, w[0]], w[1:]) for a in range(4))


def F_raw(u, v):
    """18 * F(u, v) for u != v (42): first player u, second v, shorter word first."""
    if len(u) > len(v):  # invert pi: swap roles, E_ab <-> E_ba
        u, v = v, u
    S = frozenset(range(18))
    elapsed = 0
    for a, b in zip(u, v):
        elapsed += len(S)
        S = S - MEET[int(a), int(b)]
    return elapsed + D_fixed(S, tuple(int(c) for c in v[len(u) :]))


def f_raw(p, charges):
    """18 * f_p (43): elapsed identical-history survival plus m_k q_k."""
    state, elapsed = 0, 0
    for c in p:
        elapsed += (18, 14, 11, 9)[state]
        state = max(state, int(c))
    return elapsed + (18, 14, 11, 9)[state] * charges[state]


def check_ceiling(archive):
    sha = hashlib.sha256(Path(archive).read_bytes()).hexdigest()
    assert sha == "fe71481daf8f216255bd87c70acc8c106a33e1a9f9e3442a37206da1cd402de1"
    root = "anc/proof/anc/k4_global/"
    with zipfile.ZipFile(archive) as z:
        leaves = np.load(
            io.BytesIO(z.read(root + "certificates/global_certificate.npz"))
        )["leaves"]
        b = np.load(io.BytesIO(z.read(root + "v17/final_Laplacian_certificate.npz")))
        beta = {
            str(k): Fr(int(v), int(b["prefix_denominator"]))
            for k, v in zip(b["prefix_words"], b["prefix_numerators"])
        }
    tree = {"".join(str(int(c)) for c in row if c >= 0) for row in leaves}
    with (HERE / "du_plan_witness.csv").open() as f:
        law = [(w, int(k)) for w, k in csv.reader(f)]
    assert all(w in tree for w, _ in law)
    total = sum(k for _, k in law)

    def value(q1):
        charges = (q1, Fr(13, 4), Fr(161, 50), Fr(3251, 1000))
        acc = Fr(0)
        for u, ku in law:
            for v, kv in law:
                common = [
                    u[:i]
                    for i in range(1, min(len(u), len(v)) + 1)
                    if u[:i] == v[:i] and u[:i] in beta
                ]  # proper prefixes only
                stop = sum(beta[p] for p in common)
                term = f_raw(u, charges) if u == v else F_raw(u, v)
                acc += (
                    ku
                    * kv
                    * (
                        (1 - stop) * term
                        + sum(beta[p] * f_raw(p, charges) for p in common)
                    )
                )
        return acc / (18 * total * total)

    s = Fr(30240239, 9000000)
    at0, ats = value(Fr(0)), value(s)
    slope = (ats - at0) / s
    fixed = 1 + Fr(3, 4) * at0 / (1 - slope)
    print("ceiling: at s", float(1 + Fr(3, 4) * ats), "| fixed point", float(fixed))
    assert fixed == Fr(
        420160483673799370034166655340831, 119280965184064483553209724880000
    )


if __name__ == "__main__":
    check_upper()
    check_ceiling(sys.argv[1])
    print("recheck passed")
