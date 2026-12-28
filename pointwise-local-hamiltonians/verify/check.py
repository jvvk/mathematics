"""Numerical test of the theorem: pointwise local on a qubit subspace implies uniformly local.

Run: python3 check.py   (numpy; a few seconds). Evidence for the statement, not a proof.

For a subspace W (orthonormal basis V) and S = real span of I and the single-site Paulis:
  Q   = { V* K V : K in S, K W ⊆ W }                    (uniformly local compressions)
  P_s = { h Hermitian on W : V h w ∈ S·Vw for sampled w }
        (pointwise test at the d basis vectors of W and at d² + 6 random complex w)
Q ⊆ P ⊆ P_s, so dim P_s = dim Q proves P = Q for that W (up to floating-point rank decisions).
A mismatch would be a candidate counterexample. The cases include repeated subspaces.

Sampling check: one qubit, W = C², S' = span{I, X, Z}. Here P = Q = S' (testing at w = e1
already rules out a Y coefficient), but generic random complex samples miss this and give
dim P_s = 4 > dim Q = 3. The run requires that random-only sampling reports this mismatch
and that adding the basis vectors removes it, so the comparison is shown able to fail and
the deterministic samples are shown to matter.
"""

import sys
from functools import reduce

import numpy as np

RNG = np.random.default_rng(20261228)
PAULI = {
    "X": np.array([[0, 1], [1, 0]], complex),
    "Y": np.array([[0, -1j], [1j, 0]], complex),
    "Z": np.array([[1, 0], [0, -1]], complex),
}
TOL = 1e-8


def site_op(m: np.ndarray, j: int, L: int) -> np.ndarray:
    return reduce(np.kron, [m if k == j else np.eye(2) for k in range(L)])


def local_basis(L: int, letters: str = "XYZ") -> list[np.ndarray]:
    return [np.eye(2**L, dtype=complex)] + [
        site_op(PAULI[c], j, L) for j in range(L) for c in letters
    ]


def herm_basis(d: int) -> list[np.ndarray]:
    out = []
    for i in range(d):
        e = np.zeros((d, d), complex)
        e[i, i] = 1
        out.append(e)
        for k in range(i + 1, d):
            e = np.zeros((d, d), complex)
            e[i, k] = e[k, i] = 1
            out.append(e)
            e = np.zeros((d, d), complex)
            e[i, k] = 1j
            e[k, i] = -1j
            out.append(e)
    return out


def realify(v: np.ndarray) -> np.ndarray:
    return np.concatenate([v.real.ravel(), v.imag.ravel()])


def rank(m: np.ndarray) -> int:
    if m.size == 0:
        return 0
    s = np.linalg.svd(m, compute_uv=False)
    return int((s > TOL * max(1.0, s[0])).sum())


def dims(
    V: np.ndarray, S: list[np.ndarray], basis_samples: bool = True
) -> tuple[int, int]:
    D, d = V.shape
    Hb = herm_basis(d)
    Pperp = np.eye(D) - V @ V.conj().T
    # Q: coefficients c with (I - VV*) K V = 0, then image V* K V
    inv = np.array([realify(Pperp @ A @ V) for A in S]).T
    _, sv, vt = np.linalg.svd(inv)
    r = rank(inv)
    ker = vt[r:].T if r < len(S) else np.zeros((len(S), 0))
    img = np.array([realify(V.conj().T @ A @ V) for A in S]).T @ ker
    dimQ = rank(img)
    # P_s: h with V h w in real span of {A V w}, for every sampled w
    rows = []
    samples = [np.eye(d, dtype=complex)[k] for k in range(d)] if basis_samples else []
    samples += [RNG.normal(size=d) + 1j * RNG.normal(size=d) for _ in range(d * d + 6)]
    for w in samples:
        M = np.array([realify(A @ V @ w) for A in S]).T
        u, _, _ = np.linalg.svd(M)
        perp = u[:, rank(M) :].T  # orthogonal complement of the real span
        rows.append(perp @ np.array([realify(V @ hb @ w) for hb in Hb]).T)
    C = np.vstack(rows)
    dimP = len(Hb) - rank(C)
    return dimP, dimQ


def orth(cols: np.ndarray) -> np.ndarray:
    q, _ = np.linalg.qr(cols)
    return q


def cases():
    """Subspaces where the test is not trivial, plus random ones."""
    for L in (1, 2, 3, 4):
        D = 2**L
        yield f"full space L={L}", np.eye(D, dtype=complex)
        for _ in range(60):
            # sums of eigenvectors of a random local K: invariant subspaces with real structure
            K = sum(RNG.normal() * A for A in local_basis(L))
            _, ev = np.linalg.eigh(K)
            k = RNG.integers(2, min(D, 6) + 1)
            idx = RNG.choice(D, size=k, replace=False)
            yield f"eigenvectors of local K, L={L}, dim {k}", ev[:, idx]
        for _ in range(30):
            k = RNG.integers(1, min(D, 5) + 1)
            yield (
                f"random, L={L}, dim {k}",
                orth(RNG.normal(size=(D, k)) + 1j * RNG.normal(size=(D, k))),
            )
    for L in (
        2,
        3,
        4,
        5,
    ):  # Dicke subspaces (fixed numbers of ones), single and in pairs
        D = 2**L
        dicke = []
        for wt in range(L + 1):
            v = np.array(
                [1.0 if bin(i).count("1") == wt else 0.0 for i in range(D)], complex
            )
            dicke.append(v / np.linalg.norm(v))
        for a in range(L + 1):
            for b in range(a + 1, L + 1):
                yield f"Dicke pair ({a},{b}), L={L}", np.array([dicke[a], dicke[b]]).T
    yield (
        "flat code |0000>+|1111>, |0011>+|1100>",
        orth(
            np.array(
                [
                    [1 if i in (0, 15) else 0 for i in range(16)],
                    [1 if i in (3, 12) else 0 for i in range(16)],
                ],
                complex,
            ).T
        ),
    )


failures, nontrivial, total = 0, 0, 0
for name, V in cases():
    L = int(np.log2(V.shape[0]))
    dP, dQ = dims(V, local_basis(L))
    total += 1
    nontrivial += dQ > 1
    if dP != dQ:
        failures += 1
        print("MISMATCH", name, dP, dQ)
print(
    f"test cases (with repeats): {total}; with dim Q > 1: {nontrivial}; mismatches: {failures}"
)

I2 = np.eye(2, dtype=complex)
rP, rQ = dims(I2, local_basis(1, "XZ"), basis_samples=False)
bP, bQ = dims(I2, local_basis(1, "XZ"))
print(f"sampling check, S without Y, W = C^2: random samples only dim P_s = {rP}, dim Q = {rQ}")
print(f"sampling check, S without Y, W = C^2: with basis vectors  dim P_s = {bP}, dim Q = {bQ}")
if failures or not rP > rQ or bP != bQ:
    print("FAILED")
    sys.exit(1)
print("ALL CHECKS PASSED")
