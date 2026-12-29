"""Independent recheck of the decision theorem (shares no code with averaging.py / verify.py).

For every list of nonnegative integers with least entry 0, gcd 1 and largest entry <= M, it compares
  (i)  the criterion of Theorem 1: n = 3 -> arithmetic progression; n != 3 -> oddpart(n) | sum, and
  (ii) breadth-first search over multisets of values (exact fractions), up to a depth and state cap.
It asserts: criterion true  -> search finds a solution;  search finds a solution -> criterion true.
Search failure is never read as a proof of unsolvability; the second assertion is what catches a
criterion that is too strict, the first one that is too loose.  Usage: recheck.py [--mutant NAME]
"""
from __future__ import annotations
import itertools, math, sys
from fractions import Fraction

def oddpart(n: int) -> int:
    while n % 2 == 0:
        n //= 2
    return n

def criterion(t: tuple[int, ...], mutant: str | None = None) -> bool:
    n = len(t)
    if mutant == "no-three-exception":
        return sum(t) % oddpart(n) == 0
    if n == 3:
        a, b, c = sorted(t)
        return b - a == c - b
    if mutant == "full-n":
        return sum(t) % n == 0
    if mutant == "mean-integer-only":
        return sum(t) % n == 0 or oddpart(n) == 1
    if mutant == "odd-only-sum":
        return oddpart(n) == 1 or sum(t) % oddpart(n) == 0 and sum(t) % 2 == 0
    return sum(t) % oddpart(n) == 0

def search(t: tuple[int, ...], depth: int, cap: int) -> bool:
    start = tuple(sorted(Fraction(x) for x in t))
    if start[0] == start[-1]:
        return True
    seen = {start}
    frontier = [start]
    for _ in range(depth):
        nxt = []
        for s in frontier:
            vals = sorted(set(s))
            for a, b in itertools.combinations(vals, 2):
                l = list(s); l.remove(a); l.remove(b)
                m = (a + b) / 2
                u = tuple(sorted(l + [m, m]))
                if u[0] == u[-1]:
                    return True
                if u not in seen:
                    seen.add(u); nxt.append(u)
                    if len(seen) > cap:
                        return False
        frontier = nxt
    return False

# (n, largest entry, depth, cap): ranges chosen to finish in about a minute in total.
SUITE = [(3, 8, 6, 20000), (4, 6, 6, 50000), (5, 5, 12, 120000), (6, 3, 12, 60000)]

def main() -> int:
    args = sys.argv[1:]
    mutant = args[args.index("--mutant") + 1] if "--mutant" in args else None
    only = int(args[args.index("--n") + 1]) if "--n" in args else None
    failures = 0
    for n, M, depth, cap in SUITE:
        if only is not None and n != only:
            continue
        yes = no = 0
        for t in itertools.combinations_with_replacement(range(M + 1), n):
            if t[0] != 0 or t[-1] == 0 or math.gcd(*t) != 1:
                continue
            c = criterion(t, mutant)
            s = search(t, depth, cap)
            if c and not s:
                failures += 1; print(f"  criterion yes, search found nothing: {t}")
            if s and not c:
                failures += 1; print(f"  search solved, criterion no: {t}")
            yes += c; no += not c
        print(f"n={n} entries<={M}: {yes} criterion-yes (all solved by search), {no} criterion-no (none solved)", flush=True)
    print("PASS" if failures == 0 else f"FAIL ({failures})")
    return 0 if failures == 0 else 1

if __name__ == "__main__":
    sys.exit(main())
