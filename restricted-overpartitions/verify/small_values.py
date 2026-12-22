"""Exact small values quoted in the introduction. Exits nonzero if any of them is wrong (numpy)."""
import numpy as np
def check(ok, what):
    print(("PASS " if ok else "FAIL ") + what)
    if not ok: raise SystemExit(1)
def P(l, mu, n):
    a = np.zeros(n + 1, dtype=object); a[0] = 1
    for j in range(1, n + 1):
        if j % l == 0: continue
        for s in range(j, n + 1, j): a[s:s + j] += a[s - j:s][: len(a[s:s + j])]
        if j % mu: a[j:] = a[j:] + a[:-j].copy()
    return a
def P_mod(l, mu, n, m):
    a = np.zeros(n + 1, dtype=np.int64); a[0] = 1
    for j in range(1, n + 1):
        if j % l == 0: continue
        pad = -(n + 1) % j
        a = np.cumsum(np.append(a, np.zeros(pad, dtype=np.int64)).reshape(-1, j), axis=0).ravel()[: n + 1] % m
        if j % mu: a[j:] = (a[j:] + a[:-j].copy()) % m
    return a
def v(x, p):
    if x == 0: raise SystemExit("FAIL zero value: no exact power")
    k = 0
    while x % p == 0: x //= p; k += 1
    return k
check(P(3, 2, 4)[4] == 6, "P_{3,2}(4) = 6")
A, B = P(13, 2, 675), P(7, 4, 1371)
check(A[51] == 13 * 150794 and B[27] == 7 * 3446, "P_{13,2}(51) = 13*150794, P_{7,4}(27) = 7*3446")
check([v(A[51], 13), v(A[675], 13), v(B[27], 7), v(B[195], 7)] == [1, 2, 1, 2], "exact powers 13, 13^2, 7, 7^2")
check(B[1371] % 343 == 196, "P_{7,4}(1371) = 196 mod 343")
x = int(P_mod(13, 2, 4 * 13**3 - 1, 13**6)[-1])
check(x != 0 and v(x, 13) == 5, "13^5 exactly divides P_{13,2}(4*13^3 - 1)")
