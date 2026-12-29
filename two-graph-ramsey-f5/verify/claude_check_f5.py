"""Independent check of 'A Ramsey number for two-graphs: 25 <= f(5) <= 29' (shares no code with check24.py).

1. Builds the F_23 system from its description (b, b+a, b+ra; a a nonzero square mod 23; r in {2,3,5,13};
   infinity = 23 isolated), not from witness24.json; checks every five-set has an odd four-subset; counts k(F),
   the number of even four-subsets (expected 18216 with k = 1 and 24288 with k = 3); compares with witness24.json.
2. f(4) = 5: every triple system on 5 points has an even four-set, and some system on 4 points has none.
3. The pair-count identity sum_F k(k-1) = sum_T d_T(d_T - 1) on random systems of 7, 8, 9 points, and
   P_29(d) = (d - 10)(d - 39/4), P_28(d) = (d - 9)(d - 10).
Usage: python3 claude_check_f5.py [witness24.json] [--mutant drop13|r7]     (about 10 seconds)
A mutant changes the system; the check must then FAIL (exit 1).
"""
import itertools, json, random, sys
from collections import Counter
from fractions import Fraction

args = [a for a in sys.argv[1:] if not a.startswith("--")]
MUT = sys.argv[sys.argv.index("--mutant") + 1] if "--mutant" in sys.argv else ""
if MUT: args = [a for a in args if a != MUT]
p = 23
QR = {(x * x) % p for x in range(1, p)}
R = {"": (2, 3, 5, 13), "drop13": (2, 3, 5), "r7": (2, 3, 5, 7)}[MUT]
T = {frozenset({b, (b + a) % p, (b + r * a) % p}) for b in range(p) for a in QR for r in R}
T = {t for t in T if len(t) == 3}

def even(Q, Ts): return sum(frozenset(t) in Ts for t in itertools.combinations(Q, 3)) % 2 == 0

ok = True
evens = {Q for Q in itertools.combinations(range(24), 4) if even(Q, T)}
k = Counter(sum(Q in evens for Q in itertools.combinations(F, 4)) for F in itertools.combinations(range(24), 5))
print(f"triples {len(T)}, even four-sets {len(evens)}, five-sets by k: {dict(sorted(k.items()))}")
if k.get(5, 0) or len(T) != 1012 or k != Counter({1: 18216, 3: 24288}):
    print("FAIL: the system has a nice five-set or the counts differ"); ok = False
if args:
    w = json.load(open(args[0]))
    same = w["n"] == 24 and {frozenset(t) for t in w["triples"]} == T
    print("matches witness24.json:", same); ok &= same

# f(4) = 5
all5 = list(itertools.combinations(range(5), 3))
f4 = all(any(even(Q, {frozenset(all5[i]) for i in range(10) if m >> i & 1}) for Q in itertools.combinations(range(5), 4))
         for m in range(1 << 10))
f4 &= not even(range(4), {frozenset({0, 1, 2})})
print("f(4) = 5:", f4); ok &= f4

# identity
def identity(n, Ts):
    B = {Q for Q in itertools.combinations(range(n), 4) if even(Q, Ts)}
    d = Counter(t for Q in B for t in itertools.combinations(Q, 3))
    lhs = sum(m * (m - 1) for m in (sum(Q in B for Q in itertools.combinations(F, 4)) for F in itertools.combinations(range(n), 5)))
    return lhs == sum(x * (x - 1) for x in d.values())
random.seed(1)
for n in (7, 8, 9):
    Ts = {frozenset(t) for t in itertools.combinations(range(n), 3) if random.random() < 0.5}
    good = identity(n, Ts); print(f"n={n} pair-count identity: {good}"); ok &= good
P = lambda n, x: x * x - Fraction(3 * n - 8, 4) * x + Fraction(3 * (n - 3) * (n - 4), 20)
fac = all(P(29, x) == (x - 10) * (x - Fraction(39, 4)) and P(28, x) == (x - 9) * (x - 10) for x in range(-5, 60))
pos = all(P(29, x) > 0 for x in range(0, 400) if x != 10)
print("P_29 = (d-10)(d-39/4), P_28 = (d-9)(d-10), P_29 > 0 off 10:", fac and pos); ok &= fac and pos
print("40 + 21*1_Q parity: Q odd gives", 25 * 0 + 4 * 10, "Q even gives", 25 + 4 * 9)
print("PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)
