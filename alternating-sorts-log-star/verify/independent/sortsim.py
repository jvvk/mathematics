"""MO q/513971: alternate lexicographic row sort (R) and column sort (C) on a binary n x n matrix.
T(A) = min t >= 1 with R(A_t) = A_t = C(A_t), where A_1 = R(A), A_2 = C(A_1), ...
Rows are compared as big-endian packed words so np.lexsort gives true lexicographic order."""
import sys
import numpy as np

def lex_order(M: np.ndarray) -> np.ndarray:
    """Permutation sorting the rows of boolean M lexicographically (column 0 most significant)."""
    n, m = M.shape
    pad = (-m) % 64
    P = np.ascontiguousarray(np.packbits(np.pad(M, ((0, 0), (0, pad))), axis=1))  # big-endian bytes
    W = P.view(">u8").astype(np.uint64)                              # words, most significant first
    return np.lexsort(W.T[::-1])                                     # last key = primary -> reverse

def is_sorted_rows(M: np.ndarray) -> bool:
    o = lex_order(M)
    return bool(np.array_equal(M[o], M))

def T(A: np.ndarray, cap: int = 10_000) -> int:
    M = A[lex_order(A)]; t = 1
    while True:
        rows_ok = is_sorted_rows(M)
        cols_ok = is_sorted_rows(M.T)
        if rows_ok and cols_ok: return t
        if t % 2 == 1:   # A_t was a row sort; next is a column sort
            M = M[:, lex_order(M.T)]
        else:
            M = M[lex_order(M)]
        t += 1
        assert t < cap

if __name__ == "__main__":
    n, trials, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    rng = np.random.default_rng(seed)
    ts = [T(rng.random((n, n)) < 0.5) for _ in range(trials)]
    ts = np.array(ts)
    print(f"n={n} trials={trials} mean={ts.mean():.4f} se={ts.std(ddof=1)/np.sqrt(trials):.4f} "
          f"dist={dict(zip(*np.unique(ts, return_counts=True)))}", flush=True)
