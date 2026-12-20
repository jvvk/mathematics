"""Independent recheck of the lower bound 42253559/12000000 (gate J4).

Shares no code with lower/ or coupling/ (Codex). Rebuilt from the definitions in the paper
(Section 4) and Du, arXiv:2612.11388v1, (40)-(45) and (53)-(55):

  1. Du's matrix C_beta(s) on his 6,298-leaf tree, all 39.7M entries, from his tree, plan and
     charges, with a vectorised walk over 18-bit permutation masks and a cached coordinator.
  2. The decomposition C - sJ = G + N: G = 450 Z Z^T plus edge Laplacians, N >= 0.
  3. The small-mass bound for r <= 0.018 (plan stopping at 000 and 123).
  4. The refined matrix: each of the 860 exceptional leaves split into four children;
     N~ = C' - sJ - P^T G P >= 0 entrywise, computed directly from C' (not from Delta).
  5. The plane inequalities of Lemma 4.3 for both intervals, with the exact variance term
     (no rounding), and the exact minimum of each family.

Exact arithmetic: integer matrix products run through float64 BLAS on 24-bit digits, where
every partial sum is an integer below 2^53 (asserted), hence exact in any summation order;
products are recombined as Python integers. A random sample is re-derived in pure Python.

Usage: python3 lower_recheck.py DU_ZIP
"""

from __future__ import annotations

import hashlib
import io
import random
import sys
import time
import zipfile
from fractions import Fraction as Fr
from functools import cache
from itertools import permutations
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
SHA = "fe71481daf8f216255bd87c70acc8c106a33e1a9f9e3442a37206da1cd402de1"
T0 = time.time()

# ---------- model ----------
PERMS = [p for p in permutations(range(4)) if p[0] != 0]  # |P| = 18
FULL = (1 << 18) - 1
# MEETMASK[a][b]: permutations with pi(b) = a (player one at a, player two at b, they meet)
MEETMASK = [
    [sum(1 << i for i, p in enumerate(PERMS) if p[b] == a) for b in range(4)]
    for a in range(4)
]
POP = np.array([bin(m).count("1") for m in range(1 << 18)], dtype=np.int64)
M = (18, 14, 11, 9)  # posterior sizes m_k

S_FORMAL = Fr(30240239, 9000000)
CHARGES = (S_FORMAL, Fr(13, 4), Fr(161, 50), Fr(3251, 1000))
UNIT = 18 * 10**6 * 10**10  # matrix entries are integers over UNIT
SJ = int(S_FORMAL * UNIT)
TARGET = Fr(37, 25000)
SMALL_END = Fr(18, 1000)  # small-mass case covers r <= SMALL_END
Q = 10**8  # plane coordinates have denominator Q


def log(*a):
    print(f"[{time.time() - T0:6.1f}s]", *a, flush=True)


def mu_charge(k: int) -> int:
    """m_k q_k in millionths."""
    v = M[k] * CHARGES[k] * 10**6
    assert v.denominator == 1
    return int(v)


@cache
def coord(mask: int) -> int:
    """(40): coordinator who sees both histories chooses both visits."""
    if not mask:
        return 0
    return bin(mask).count("1") + min(
        coord(mask & ~MEETMASK[a][b])
        for a in range(4)
        for b in range(4)
        if mask & MEETMASK[a][b]
    )


@cache
def coord_fixed(mask: int, suffix: tuple) -> int:
    """(41): player two's visits `suffix` are prescribed, player one's are chosen."""
    if not mask:
        return 0
    if not suffix:
        return coord(mask)
    return bin(mask).count("1") + min(
        coord_fixed(mask & ~MEETMASK[a][suffix[0]], suffix[1:]) for a in range(4)
    )


def f_micro(p: str) -> int:
    """18 * f_p in millionths (43)."""
    state = elapsed = 0
    for c in p:
        elapsed += M[state]
        state = max(state, int(c))
    return elapsed * 10**6 + mu_charge(state)


def F_slow(u: str, v: str) -> int:
    """18 * F(u, v), u != v, pure Python reference (shorter word's player is free)."""
    if len(u) > len(v):
        u, v = v, u  # F is symmetric: pi -> pi^{-1} preserves P
    mask, el = FULL, 0
    for a, b in zip(u, v):
        el += bin(mask).count("1")
        mask &= ~MEETMASK[int(a)][int(b)]
    return el + coord_fixed(mask, tuple(int(c) for c in v[len(u) :]))


# ---------- data ----------
def load(archive: str):
    data = Path(archive).read_bytes()
    assert hashlib.sha256(data).hexdigest() == SHA
    root = "anc/proof/anc/k4_global/"
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        g = np.load(
            io.BytesIO(z.read(root + "certificates/global_certificate.npz")),
            allow_pickle=False,
        )
        b = np.load(
            io.BytesIO(z.read(root + "v17/final_Laplacian_certificate.npz")),
            allow_pickle=False,
        )
        leaves = ["".join(str(int(c)) for c in row if c >= 0) for row in g["leaves"]]
        factor = np.array(g["factor"], dtype=np.int64)
        assert int(g["factor_scale"]) == 2 * 10**7
        assert (
            int(b["prefix_denominator"]) == 10**10
            and int(b["charge_denominator"]) == 10**6
        )
        assert [int(x) for x in b["charge_numerators"]] == [
            mu_charge(k) for k in range(4)
        ]
        beta = {
            str(w): int(v) for w, v in zip(b["prefix_words"], b["prefix_numerators"])
        }
    n = len(leaves)
    assert n == 6298 == len(set(leaves)) and factor.shape == (n, n)
    assert min(beta.values()) >= 0 and not set(leaves) & set(beta)
    for w in leaves:  # every proper nonempty prefix is a plan node; budgets <= 1
        assert all(w[:i] in beta for i in range(1, len(w)))
        assert sum(beta[w[:i]] for i in range(1, len(w))) <= 10**10
    # completeness: children of every internal node are exactly the canonical letters
    nodes = set(leaves) | set(beta)
    for u in [""] + list(beta):
        kids = {w[-1] for w in nodes if len(w) == len(u) + 1 and w.startswith(u)}
        assert kids == set("0123"[: 2 + max([0] + [int(c) for c in u])]), u
    return leaves, beta, factor


def encode(words: list[str]):
    L = max(map(len, words))
    arr = np.full((len(words), L), -1, dtype=np.int64)
    for i, w in enumerate(words):
        arr[i, : len(w)] = [int(c) for c in w]
    return arr, np.array([len(w) for w in words], dtype=np.int64)


MEET_NP = np.array(MEETMASK, dtype=np.int64)


def F_block(A: list[str], B: list[str]) -> np.ndarray:
    """18 * F(u, v) for all u in A, v in B (u != v assumed; diagonal handled by caller)."""
    a, la = encode(A)
    b, lb = encode(B)
    W = max(a.shape[1], b.shape[1])
    a = np.pad(a, ((0, 0), (0, W - a.shape[1])), constant_values=-1)
    b = np.pad(b, ((0, 0), (0, W - b.shape[1])), constant_values=-1)
    out = np.empty((len(A), len(B)), dtype=np.int64)
    for r0 in range(0, len(A), 400):
        aa, ll = a[r0 : r0 + 400], la[r0 : r0 + 400]
        short = np.minimum(ll[:, None], lb[None, :])
        mask = np.full(short.shape, FULL, dtype=np.int64)
        el = np.zeros(short.shape, dtype=np.int64)
        for t in range(W):
            act = t < short
            x, y = aa[:, t][:, None], b[:, t][None, :]
            # orientation: letters of the shorter word are player one's (free) letters
            first_is_a = ll[:, None] <= lb[None, :]
            p1 = np.where(first_is_a, x, y)
            p2 = np.where(first_is_a, y, x)
            hit = MEET_NP[np.clip(p1, 0, 3), np.clip(p2, 0, 3)]
            el += np.where(act, POP[mask], 0)
            mask = np.where(act, mask & ~hit, mask)
        # suffix code of the longer word beyond the shorter length, base 5 (digit+1)
        code = np.zeros(short.shape, dtype=np.int64)
        for t in range(W - 1, -1, -1):
            longer = np.where(
                ll[:, None] <= lb[None, :], b[:, t][None, :], aa[:, t][:, None]
            )
            inside = (t >= short) & (longer >= 0)
            code = np.where(inside, code * 5 + longer + 1, code)
        key = mask * (5**13) + code
        uk, inv = np.unique(key, return_inverse=True)
        vals = np.empty(len(uk), dtype=np.int64)
        for k, kv in enumerate(uk.tolist()):
            m, c = divmod(kv, 5**13)
            suf = []
            while c:
                c, d = divmod(c, 5)
                suf.append(d - 1)
            vals[k] = coord_fixed(m, tuple(suf))
        out[r0 : r0 + 400] = el + vals[inv.reshape(short.shape)]
    return out


def lcp(A: list[str], B: list[str]) -> np.ndarray:
    a, _ = encode(A)
    b, _ = encode(B)
    W = max(a.shape[1], b.shape[1])
    a = np.pad(a, ((0, 0), (0, W - a.shape[1])), constant_values=-2)
    b = np.pad(b, ((0, 0), (0, W - b.shape[1])), constant_values=-3)
    out = np.zeros((len(A), len(B)), dtype=np.int64)
    alive = np.ones(out.shape, dtype=bool)
    for t in range(W):
        alive &= a[:, t][:, None] == b[:, t][None, :]
        out += alive
    return out


def cum_tables(words: list[str], beta: dict, depth: int):
    """cumB[i, l], cumBF[i, l]: sums of beta_p and beta_p * f_p over prefixes of length 1..l."""
    cb = np.zeros((len(words), depth + 1), dtype=np.int64)
    cbf = np.zeros((len(words), depth + 1), dtype=object)
    for i, w in enumerate(words):
        sb = sbf = 0
        for l in range(1, depth + 1):
            if l < len(w):
                sb += beta[w[:l]]
                sbf += beta[w[:l]] * f_micro(w[:l])
            cb[i, l], cbf[i, l] = sb, sbf
    assert int(max(max(r) for r in cbf)) < 2**62
    return cb, cbf.astype(np.int64)


def assemble(Fraw, L, cbA, cbfA, rowsA):
    """C = (1e10 - cumB) * F * 1e6 + cumBF over common proper prefixes (length L)."""
    B = np.take_along_axis(cbA[rowsA], L, axis=1)
    BF = np.take_along_axis(cbfA[rowsA], L, axis=1)
    assert Fraw.max() < 2**62 // (10**16)
    return (10**10 - B) * Fraw * 10**6 + BF


# ---------- exact integer products via float64 digits ----------
def digits(X: np.ndarray, bits: int, nd: int) -> list[np.ndarray]:
    """X (int64) = sum_d D_d 2^{bits d}; D_d in [0, 2^bits) except the signed top digit."""
    X = X.astype(np.int64).copy()
    out = []
    for _ in range(nd - 1):
        out.append(X & ((1 << bits) - 1))
        X >>= bits
    out.append(X)
    return out


def fmm(A: np.ndarray, B: np.ndarray) -> np.ndarray:
    """Exact integer product through float64 BLAS. Every partial sum is bounded by
    max_i sum_k |A_ik| * max |B|, asserted < 2^53, so each is an exact integer."""
    assert int(np.abs(A).sum(axis=1).max()) * int(np.abs(B).max()) < 2**53
    return (A.astype(np.float64) @ B.astype(np.float64)).astype(np.int64)


def matmul_digits(A: np.ndarray, Bd: list[np.ndarray], bits: int) -> list[np.ndarray]:
    """A @ (sum_d Bd[d] 2^{bits d}) as normalised base-2^bits int64 digits (signed top)."""
    P = [fmm(A, D) for D in Bd]
    out, carry = [], np.zeros_like(P[0])
    for X in P:
        X = X + carry
        assert np.abs(X).max() < 2**62
        out.append(X & ((1 << bits) - 1))
        carry = X >> bits
    while np.abs(carry).max() >= (1 << bits):
        out.append(carry & ((1 << bits) - 1))
        carry >>= bits
    out.append(carry)
    return out


def to_obj(Dl: list[np.ndarray], bits: int, rows=slice(None), cols=slice(None)) -> np.ndarray:
    acc = None
    for d, D in enumerate(Dl):
        t = D[rows][:, cols].astype(object) * (1 << (bits * d))
        acc = t if acc is None else acc + t
    return acc


# ---------- the checks ----------
def main(archive: str):
    leaves, beta, Z = load(archive)
    n = len(leaves)
    depth = max(map(len, leaves)) + 1
    log("data loaded", n, "leaves,", len(beta), "plan nodes")

    # 1. Du's matrix
    Fraw = F_block(leaves, leaves)
    assert np.array_equal(Fraw, Fraw.T)
    L = lcp(leaves, leaves)
    np.fill_diagonal(L, [len(w) - 1 for w in leaves])
    cb, cbf = cum_tables(leaves, beta, depth)
    term = Fraw * 10**6
    np.fill_diagonal(term, [f_micro(w) for w in leaves])
    C = (10**10 - np.take_along_axis(cb, L, axis=1)) * term + np.take_along_axis(
        cbf, L, axis=1
    )
    assert np.array_equal(C, C.T)
    assert 0 <= C.min() and C.max() < 2**62
    rng = random.Random(1)
    for _ in range(300):  # pure-Python spot checks of (42) and (45)
        i, j = rng.randrange(n), rng.randrange(n)
        u, v = leaves[i], leaves[j]
        com = [u[:k] for k in range(1, min(len(u), len(v))) if u[:k] == v[:k]]
        tb = sum(beta[p] for p in com)
        t = f_micro(u) if u == v else F_slow(u, v) * 10**6
        assert C[i, j] == (10**10 - tb) * t + sum(beta[p] * f_micro(p) for p in com)
    log("Du's matrix rebuilt; min entry", C.min() / UNIT, "days")

    # 2. decomposition C - sJ = G + N
    Zd = digits(Z, 12, 3)
    ZZ = np.zeros((n, n), dtype=np.int64)
    for d1, A in enumerate(Zd):
        for d2, B in enumerate(Zd):
            ZZ += fmm(A, B.T) << (12 * (d1 + d2))
    for _ in range(50):
        i, j = rng.randrange(n), rng.randrange(n)
        assert int(ZZ[i, j]) == sum(int(x) * int(y) for x, y in zip(Z[i], Z[j]))
    assert int((Z.astype(object) ** 2).sum(axis=1).max()) < 2**62  # no int64 overflow (Cauchy-Schwarz)
    assert UNIT % (2 * 10**7) ** 2 == 0
    k = UNIT // (2 * 10**7) ** 2  # = 450
    assert np.abs(ZZ).max() < 2**63 // k
    G = ZZ * k
    assert int(C.max()) + SJ + int(np.abs(G).max()) < 2**63  # C - sJ - G cannot overflow int64
    del ZZ
    h = C - SJ - G
    d = np.maximum(-h, 0)
    np.fill_diagonal(d, 0)
    rowsum = max(sum(r) for r in (d[i].tolist() for i in range(n)))  # exact Python ints
    assert rowsum + int(np.abs(G).max()) < 2**63  # Laplacian diagonal cannot overflow
    G = G - d
    G[np.diag_indices(n)] += d.sum(axis=1)
    N = C - SJ - G
    assert N.min() >= 0, N.min()
    assert np.array_equal(G, G.T)
    log("decomposition: N >= 0, edge weights", int((d > 0).sum()) // 2)
    del h, d

    # 3. small exceptional mass
    reg0 = np.array([w.startswith("000") for w in leaves])
    reg1 = np.array([w.startswith("123") for w in leaves])
    exc = np.flatnonzero(~(reg0 | reg1))
    assert len(exc) == 860
    assert np.all(C[np.ix_(np.flatnonzero(reg0), np.flatnonzero(reg1))] == 2 * (UNIT))
    assert C.min() >= 2 * UNIT
    A_ = Fr(f_micro("000"), 18 * 10**6)
    B_ = Fr(f_micro("123"), 18 * 10**6)
    assert A_ == 3 + S_FORMAL and B_ == Fr(43, 18) + CHARGES[3] / 2
    av = C[np.ix_(exc, np.flatnonzero(reg0))].min(axis=1)
    bv = C[np.ix_(exc, np.flatnonzero(reg1))].min(axis=1)
    def floor_val(a: Fr, b: Fr, r: Fr) -> Fr:
        """min over real p of A p^2 + 4 p v + B v^2 + 2 r^2 + 2 r (a p + b v), v = 1 - r - p."""
        hh = 1 - r
        c2 = A_ - 4 + B_
        c1 = 4 * hh - 2 * B_ * hh + 2 * r * (a - b)
        c0 = B_ * hh * hh + 2 * r * r + 2 * r * b * hh
        assert c2 > 0
        return c0 - c1 * c1 / (4 * c2)

    worst = None
    for ai, bi in set(zip(av.tolist(), bv.tolist())):
        a, b = Fr(ai, UNIT), Fr(bi, UNIT)
        # floor_val is quadratic in r; a nonpositive second difference makes it concave,
        # so its minimum on [0, 0.018] is at an endpoint
        assert floor_val(a, b, Fr(0)) + floor_val(a, b, Fr(1)) <= 2 * floor_val(a, b, Fr(1, 2))
        for r in (Fr(0), SMALL_END):
            v = floor_val(a, b, r)
            worst = v if worst is None else min(worst, v)
    assert worst == Fr(867850605965396981, 258163825500000000), worst
    assert worst - S_FORMAL >= TARGET
    log("small mass: gain", float(worst - S_FORMAL))

    # 4. refined matrix
    ext = [leaves[e] + str(a) for e in exc for a in range(4)]
    base = np.repeat(exc, 4)
    regcols = np.flatnonzero(reg0 | reg1)
    assert len(regcols) == n - 860
    colwords = [leaves[j] for j in regcols] + ext
    colbase = np.concatenate([regcols, base])
    m, nc = len(ext), len(colwords)
    Fext = F_block(ext, colwords)
    Lx = lcp(ext, colwords)
    same = base[:, None] == colbase[None, :]
    same[:, : len(regcols)] = False
    # different base leaves: common prefixes are those of the base pair (a proper prefix of both)
    Lx = np.where(same, 0, Lx)
    assert np.all(
        Lx[~same] < np.array([len(w) for w in ext])[:, None].repeat(nc, 1)[~same] - 1
    )
    Cx = (10**10 - np.take_along_axis(cb[base], Lx, axis=1)) * (
        Fext * 10**6
    ) + np.take_along_axis(cbf[base], Lx, axis=1)
    Cx[same] = np.repeat(np.diag(C)[base][:, None], nc, axis=1)[same]
    for _ in range(300):
        i, j = rng.randrange(m), rng.randrange(nc)
        u, v = ext[i], colwords[j]
        if same[i, j]:
            continue
        com = [u[:k] for k in range(1, min(len(u), len(v))) if u[:k] == v[:k]]
        tb = sum(beta.get(p, 0) for p in com)
        assert Cx[i, j] == (10**10 - tb) * F_slow(u, v) * 10**6 + sum(
            beta.get(p, 0) * f_micro(p) for p in com
        )
    assert 0 <= Cx.min() and int(Cx.max()) + SJ + int(np.abs(G).max()) < 2**63
    Ntil = Cx - SJ - G[np.ix_(base, colbase)]
    assert Ntil.min() >= 0
    Delta = Cx - C[np.ix_(base, colbase)]
    assert (
        Delta.min() >= 0
    )  # refinement only raises costs (sanity; not needed for validity)
    isE = np.zeros(nc, dtype=bool)
    isE[len(regcols) :] = True
    assert np.array_equal(Ntil[:, len(regcols) :], Ntil[:, len(regcols) :].T)
    log("refined matrix:", m, "refined exceptional rows,", nc, "columns; N~ >= 0")
    del C, Fraw, L, Fext, Lx, Cx, Delta

    # 5. planes
    planes = np.load(HERE / "coupling" / "planes.npz", allow_pickle=False)
    Gd = digits(G, 24, 3)
    results = {}
    nreg = len(regcols)
    cases = [("low", 18, 215, 3000), ("high", 215, 1000, 0)]
    # the three cases tile r in [0, 1]: small mass [0, 0.018], then [Lambda, U] intervals
    assert Fr(cases[0][1], 1000) == SMALL_END and cases[0][2] == cases[1][1] and cases[1][2] == 1000
    for key, lam, U, tm in cases:
        Zp = planes[key].astype(np.int64)
        assert Zp.shape == (m, n)
        Yd = matmul_digits(Zp, Gd, 24)  # Y[i] = G z_i (G symmetric), over UNIT * Q
        for _ in range(5):
            i, j = rng.randrange(m), rng.randrange(n)
            yij = to_obj(Yd, 24, [i], [j])[0, 0]
            assert yij == sum(int(Zp[i, k]) * int(G[k, j]) for k in np.flatnonzero(Zp[i]))
        Wd = matmul_digits(Zp, [D.T for D in Yd], 24)  # W[i, k] = z_i^T G z_k, over UNIT * Q^2
        W = to_obj(Wd, 24)
        del Wd
        for _ in range(3):
            i, k = rng.randrange(m), rng.randrange(m)
            yi = to_obj(Yd, 24, [i])[0]
            assert W[i, k] == sum(int(Zp[k, j]) * yi[j] for j in np.flatnonzero(Zp[k]))
        nrm = np.array([W[i, i] for i in range(m)], dtype=object)
        dist = nrm[:, None] + nrm[None, :] - 2 * W  # ||z_i - z_k||_G^2
        assert min(dist.ravel().tolist()) >= 0 and min(nrm.tolist()) >= 0
        del W
        Tq = Q * Q
        T = UNIT * Tq * 10**9
        # H_ij * T = 2 Q 1e9 y_i[bar j] - 1e9 |z_i|^2 + lam 1e6 Q^2 D_ij + tm UNIT Q^2 (1000 [j in E'] - U)
        tcol = (tm * UNIT * Tq) * np.where(isE, 1000 - U, -U).astype(object)
        reg_min, HE = None, np.empty((m, m), dtype=object)
        for r0 in range(0, m, 430):
            rs = slice(r0, r0 + 430)
            Ych = to_obj(Yd, 24, rs, colbase)
            Dch = Ntil[rs].astype(object) * np.where(isE, 1, 2).astype(object)
            Hch = 2 * Q * 10**9 * Ych - (10**9 * nrm[rs])[:, None] + (lam * 10**6 * Tq) * Dch + tcol[None, :]
            v = min(Hch[:, :nreg].ravel().tolist())
            reg_min = v if reg_min is None else min(reg_min, v)
            HE[rs] = Hch[:, nreg:]
            del Ych, Dch, Hch
        del Yd
        # regular columns: K = H.  E' pairs: 2K = H_ik + H_ki + dist / U  (U in thousandths)
        pair = U * (HE + HE.T) + 10**12 * dist
        pair_min = min(pair.ravel().tolist())
        g_reg = Fr(reg_min, T)
        g_pair = Fr(pair_min, 2 * U * T)
        gain = min(g_reg, g_pair)
        results[key] = gain
        log(f"{key}: Lambda={lam}/1000 U={U}/1000 t={tm}e-6 gain {float(gain):.10f}"
            f" (regular {float(g_reg):.10f}, pairs {float(g_pair):.10f})")
        assert gain >= TARGET
        del HE, dist, pair
    # exact agreement with the integer floors printed by Codex's coupling/global_check.py
    assert int(results["low"] * 10**12) == 1550177154, results["low"]
    assert int(results["high"] * 10**12) == 1482403816, results["high"]
    R = S_FORMAL + TARGET
    M4 = 1 + Fr(3, 4) * R
    assert M4 == Fr(42253559, 12000000)
    log("lower bound M4 >=", M4, float(M4), "| independent recheck passed")


if __name__ == "__main__":
    main(sys.argv[1])
