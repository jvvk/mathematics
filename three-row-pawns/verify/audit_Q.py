"""Audit: the certificate's family Q (certificate/candidate.json) equals the exact P-set from cores.cpp on every
position with at most three A-columns and at most T pawns. Shares no code with checker.py.
Usage: python3 audit_Q.py T P.txt [candidate.json]   (P.txt from ./cores T)"""
import json, itertools, sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
Q = json.load(open(sys.argv[3] if len(sys.argv) > 3 else HERE / "certificate/candidate.json"))["cores"]
def main() -> None:
    T = int(sys.argv[1])
    P = set()
    for line in open(sys.argv[2]):
        p = line.split(); K = p[0] if len(p) == 4 else ""; P.add((K,) + tuple(map(int, p[-3:])))
    def fold(x, n0, p): return x if x < n0 else n0 + (x - n0) % p
    def inQ(K, b, c, d):
        t = Q[K].get(str(c - b))
        if t is None: return False
        return [fold(b, t["nb"], t["p"]), fold(d, t["nd"], t["p"])] in t["cells"]
    cores = [''.join(x) for n in range(4) for x in itertools.combinations_with_replacement('1357', n)]
    assert set(cores) == set(Q), (set(cores) ^ set(Q))
    pw = lambda K: sum(bin(int(t)).count("1") for t in K)
    n = bad = 0
    for K in cores:
        cells = {tuple(x) for t in Q[K].values() for x in t["cells"]}
        for b in range(T + 1):
            for c in range(T + 1 - b):
                for d in range((T - pw(K) - b - c) // 2 + 1):
                    n += 1
                    if inQ(K, b, c, d) != ((K, b, c, d) in P):
                        bad += 1
                        if bad <= 5: print("MISMATCH", K or "-", b, c, d, "Q" if inQ(K, b, c, d) else "notQ")
    print(f"{n} positions with <= {T} pawns; mismatches: {bad}")
    assert bad == 0, "Q differs from the exact P-set"


if __name__ == "__main__":
    try:
        main()
    except AssertionError as e:  # a failed check: the only way this program reports a rejection
        print("REJECTED:", e, flush=True)
        sys.exit(3)
