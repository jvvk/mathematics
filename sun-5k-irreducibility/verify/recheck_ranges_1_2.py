"""Independent recheck of Theorem 1.2 on ranges I and II (Props 5.1 and 5.2). Shares no code with
verify_prime_intervals.py / verify_prime_powers.py: only their prime lists are read, as data.
  N <= 200: P_N factored directly over Z (flint fmpz_poly.factor).
  Range I : for each group T, no two positive integers meet every S_p^+ (p in T); union of ranges covers 22..56094.
  Range II: for every 56095 <= N <= 140236 and 1 <= d <= N/2, d must lie in S_p + (L u (n-L)) at all six primes;
            survivors must satisfy d > N - 2^floor(log2 N) (Corollary 1.5).
Factor degrees are cached in recheck_degrees.json (resumable).
"""
import ast, json, os, sys, time
from math import factorial
from flint import nmod_poly, fmpz_poly

HERE = os.path.dirname(os.path.abspath(__file__))
CACHE = os.path.join(HERE, "recheck_degrees.json")

def groups() -> list[list[int]]:
    src = open(os.path.join(HERE, "verify_prime_intervals.py")).read()
    node = next(n for n in ast.parse(src).body if isinstance(n, ast.Assign) and n.targets[0].id == "GROUPS")
    return [list(g) for g in ast.literal_eval(node.value)]

def is_prime(n: int) -> bool:
    return n > 1 and all(n % q for q in range(2, int(n**0.5) + 1))

def degrees(p: int, cache: dict) -> list[int]:
    if str(p) in cache: return cache[str(p)]
    m = p // 5; c = [1]
    for j in range(1, m + 1):
        num = 1
        for i in range(5): num = num * (5*j - i) % p
        c.append(c[-1] * num * pow(j, -5, p) % p)
    _, fac = nmod_poly(c, p).factor()
    out = sorted(g.degree() for g, e in fac for _ in range(e))
    assert sum(out) == m
    cache[str(p)] = out
    json.dump(cache, open(CACHE, "w"))
    return out

def sums(degs: list[int], positive: bool) -> int:
    b = 1
    for g in degs: b |= b << g
    return b & ~1 if positive else b

def small_direct() -> None:
    A = [factorial(5*k) // factorial(k)**5 for k in range(201)]
    for N in range(1, 201):
        _, fac = fmpz_poly(A[:N+1]).factor()
        assert len(fac) == 1 and fac[0][1] == 1 and fac[0][0].degree() == N, N
    print("N = 1..200: P_N irreducible by direct factorisation over Z", flush=True)

def range_one(cache: dict) -> None:
    covered = set()
    for T in groups():
        assert all(is_prime(p) and p > 5 for p in T)
        S = {p: sums(degrees(p, cache), True) for p in T}
        lo, hi = max(T)//5 + 1, (2*min(T) - 1)//5
        for N in (lo, hi): assert all(5*N/2 < p <= 5*N for p in T)
        union = 0
        for p in T: union |= S[p]
        ok = True
        cand = [d for d in range(1, union.bit_length())] + [None]     # None: a d lying in no S_p
        for d in cand:
            miss = [p for p in T if d is None or not S[p] >> d & 1]
            if not miss: ok = False; break
            inter = -1
            for p in miss: inter &= S[p]
            if inter: ok = False; break
        assert ok, T
        covered |= set(range(lo, hi + 1))
        print(f"group of {len(T)} primes: N = {lo}..{hi}", flush=True)
    assert set(range(22, 56095)) <= covered
    print("range I: 22..56094 covered", flush=True)

def spread(x: int, width: int) -> int:
    """OR of x << s for 0 <= s <= width."""
    y, w = x, 1
    while w <= width:
        step = min(w, width + 1 - w)
        y |= y << step
        w += step
    return y

def range_two(cache: dict) -> None:
    P = groups()[-1]
    S0 = {p: sums(degrees(p, cache), False) for p in P}
    survivors = []
    for N in range(56095, 140237):
        allowed = (1 << (N // 2 + 1)) - 2
        for p in P:
            assert p / 5 < N < p and 5 * N < p * p
            m = p // 5; n = N - m; l = 5 * N // p
            a, b, c = 2*p//5 - m, 3*p//5 - m, 4*p//5 - m; beta = max(2*a, b)
            pts = {0}; ivs = []
            if l >= 2 and n % 2 == 0 and l in (2, 4): pts.add(n // 2)
            if l == 2: pts.add(a)
            if l == 3:
                pts |= {b, a - 1, a}
                if n % 3 == 0: pts.add(n // 3)
            if l == 4:
                pts.add(c)
                if n % 4 == 0: pts.add(n // 4)
                ivs = [(c - beta, a), (c - a, beta)]
            sp = 0                                     # S_p + (L u (n - L)), L = pts u intervals
            for x in pts:
                if 0 <= x <= n: sp |= (S0[p] << x) | (S0[p] << (n - x))
            for u, v in ivs:
                u, v = max(u, 0), min(v, n)
                if u <= v:
                    sp |= spread(S0[p] << u, v - u) | spread(S0[p] << (n - v), v - u)
            allowed &= sp
            if not allowed: break
        d = 0
        while allowed:
            low = allowed & -allowed; d = low.bit_length() - 1; allowed ^= low
            Q = 1 << (N.bit_length() - 1)
            assert d > N - Q, (N, d)
            survivors.append((N, d))
    print("range II: survivors (all excluded by d <= N - Q):", survivors, flush=True)

if __name__ == "__main__":
    t = time.time()
    cache = json.load(open(CACHE)) if os.path.exists(CACHE) else {}
    small_direct(); range_one(cache); range_two(cache)
    print(f"ranges I and II rechecked independently ({time.time()-t:.0f}s)")
