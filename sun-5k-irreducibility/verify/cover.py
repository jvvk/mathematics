"""Independent certificate: for 1 <= d <= 17 and 10^6 < N < T_d, every N lies in modular intervals whose
distinct primes p (each with d not in S(H_p)+S(P_k mod p)) multiply to more than 3125^d; and for N >= T_d the
root bound closes the argument. Reads ddf_tables.jsonl; prints its results (recorded in cover.log) and exits 1 if
any segment is uncovered.
Usage: python3 cover.py [DMIN DMAX]
"""
import json, math, os, sys
from collections import defaultdict
from math import prod

HERE = os.path.dirname(os.path.abspath(__file__))
START, DMAX, B = 10**6 + 1, 17, 3125
SCALE = 1 << 40

def closure(degs: list[int]) -> int:
    bits = 1
    for j in degs:
        for _ in range(DMAX // j):
            bits |= bits << j
        bits &= (1 << (DMAX + 1)) - 1
    return bits

def sumset(a: int, b: int) -> int:
    r = 0
    for j in range(DMAX + 1):
        if b >> j & 1: r |= a << j
    return r & ((1 << (DMAX + 1)) - 1)

def T(d: int) -> int:
    return 10 ** max(46, 4 * d + 2)

def load() -> dict:
    tab = {}
    for line in open(os.path.join(HERE, "ddf_tables.jsonl")):
        r = json.loads(line); tab[r["p"]] = r
    return tab

def tests(tab: dict) -> dict[int, list[tuple[int, int]]]:
    """d -> list of (p, k) with d not in S(H_p)+S(P_k)."""
    out = defaultdict(list)
    for p, r in tab.items():
        sh = closure(r["H"])
        ks = [(0, 1)] + [(int(k), closure(v)) for k, v in r["P"].items()]
        for k, sk in ks:
            s = sumset(sh, sk)
            for d in range(1, DMAX + 1):
                if not s >> d & 1: out[d].append((p, k))
    return out

def check(d: int, pairs: list[tuple[int, int]]) -> str:
    end = T(d)
    ev = defaultdict(list)
    for p, k in pairs:
        m, q, L = p // 5, p, 1
        while True:
            lo, hi = k * q + m * L, (k + 1) * q          # [lo, hi)
            if lo >= end: break
            lo, hi = max(lo, START), min(hi, end)
            if lo < hi:
                ev[lo].append(p); ev[hi].append(-p)
            q, L = q * p, L * p + 1
    pts = sorted(set(ev) | {START, end})
    lg = {}
    target = math.ceil(d * math.log(B) * SCALE) + 2
    cnt: dict[int, int] = defaultdict(int); s = 0; worst = None; exact_calls = 0
    for a, b in zip(pts, pts[1:]):
        for e in ev.get(a, ()):
            p = abs(e)
            if p not in lg: lg[p] = math.floor(math.log(p) * SCALE) - 2   # lower bound
            if e > 0:
                cnt[p] += 1
                if cnt[p] == 1: s += lg[p]
            else:
                cnt[p] -= 1
                if cnt[p] == 0: s -= lg[p]; del cnt[p]
        if s > target:
            margin = s - target
        else:
            exact_calls += 1
            v = prod(cnt)
            if v <= B ** d:
                return f"d={d}: FAIL uncovered [{a},{b}) product {v} <= {B}^{d}"
            margin = 0
        if worst is None or s < worst[0]: worst = (s, a, b, len(cnt))
    ws, wa, wb, wn = worst
    return (f"d={d}: OK on [{START},10^{len(str(end))-1}), {len(pts)-1} segments, {len(pairs)} tests; "
            f"min log-product {ws/SCALE:.3f} vs {d*math.log(B):.3f} at [{wa},{wb}) with {wn} primes; exact checks {exact_calls}")

def large_n() -> list[str]:
    """Interval-arithmetic checks of the root-bound constants (Lemma 2.3 and the proof of Theorem 1.3 in the paper)."""
    from mpmath import iv, mpf
    iv.dps = 50
    out = []
    N0 = iv.mpf(10) ** 43
    u = 6 * iv.log(N0) / N0
    assert u.b <= 0.1; out.append("6 log N/N <= 0.1 at 10^43 (decreasing beyond)")
    # log(1+u) >= 0.9u on [0,0.1]: log(1+u) >= u - u^2/2 >= u(1-0.05)
    b1 = iv.mpf(120) / 3125
    t1 = 2 / (b1 * N0 ** iv.mpf("0.7"))        # 2/(b_N R^{N/2}) <= 2 N^2 /(b_1 N^2.7)
    t2 = iv.mpf(32) / (6 * iv.log(N0))           # 32/(N(R-1)) <= 32/(6 log N)
    assert t1.b < 0.25 and t2.b < 0.25 and (t1 + t2).b < 1
    out.append(f"tails at 10^43: {float(t1.b):.3e} + {float(t2.b):.4f} < 1 (both decreasing in N)")
    for d in range(1, DMAX + 1):
        Td = iv.mpf(T(d))
        v = 6 * d * iv.mpf(B) ** d * iv.log(Td) / Td
        assert v.b < 1, d
    out.append("6 d 3125^d log(T_d)/T_d < 1 for d=1..17 (log N/N decreasing)")
    return out

def main() -> None:
    lo, hi = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (1, DMAX)
    tab = load()
    ps = sorted(tab)
    lines = [f"table: {len(ps)} primes, {ps[0]}..{ps[-1]}"] + large_n()
    tt = tests(tab)
    for d in range(lo, hi + 1):
        lines.append(check(d, tt[d])); print(lines[-1], flush=True)
    print("\n".join(lines[:4]))
    if any("FAIL" in ln for ln in lines):
        sys.exit("cover.py: some degree is not covered")
    print("all degrees covered")

if __name__ == "__main__":
    main()
